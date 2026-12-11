import Mathlib

open Matrix

def wishpool_target_prop : Prop :=
  let t : ℝ := -13 + 3 * Real.sqrt 33
  let d : ℝ := (2 / 3) *
    (4 - 4 * Real.rpow 2 (2 / 3) / Real.rpow t (1 / 3) + Real.rpow (2 * t) (1 / 3))
  let diagonal (k : ℝ) (r : ℕ) : ℝ :=
    -2 * Real.cos (k - (r : ℝ) * Real.pi / 3)
  let bloch (k₁ k₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    let phase : ℂ := -Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)
    !![((diagonal k₁ 0 + d / 2 : ℝ) : ℂ), -1, 0, 0, 0, phase;
       -1, ((diagonal k₁ 1 : ℝ) : ℂ), -1, 0, 0, 0;
       0, -1, ((diagonal k₁ 2 - d : ℝ) : ℂ), -1, 0, 0;
       0, 0, -1, ((diagonal k₁ 3 : ℝ) : ℂ), -1, 0;
       0, 0, 0, -1, ((diagonal k₁ 4 + d / 2 : ℝ) : ℂ), -1;
       star phase, 0, 0, 0, -1, ((diagonal k₁ 5 : ℝ) : ℂ)]
  let hermitian (k₁ k₂ : ℝ) : (bloch k₁ k₂).IsHermitian := by
    have realEntry (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    change Matrix.conjTranspose (bloch k₁ k₂) = bloch k₁ k₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bloch, Matrix.conjTranspose_apply, realEntry, Complex.conj_ofReal]
  let band (k₁ k₂ : ℝ) (j : Fin 6) : ℝ :=
    (hermitian k₁ k₂).eigenvalues₀ j.rev
  let μ : ℝ := band (-Real.pi / 3) 0 1
  ∃ δ : ℝ, 0 < δ ∧ ∀ k₁ k₂ : ℝ, ∀ j : Fin 6,
    j ≠ 1 → j ≠ 2 → δ ≤ |band k₁ k₂ j - μ|
