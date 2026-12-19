import Target

open Matrix Complex

private noncomputable def tVal : ℝ := -13 + 3 * Real.sqrt 33

private noncomputable def dVal : ℝ :=
  (2 / 3) * (4 - 4 * Real.rpow 2 (2 / 3) / Real.rpow tVal (1 / 3) + Real.rpow (2 * tVal) (1 / 3))

private lemma tVal_pos : 0 < tVal := by
  unfold tVal
  have h33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ 3 * Real.sqrt 33 := by positivity
  nlinarith

private lemma tVal_sq : tVal ^ 2 + 26 * tVal - 128 = 0 := by
  unfold tVal
  have h33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma dVal_cubic : dVal ^ 3 - 8 * dVal ^ 2 + 32 * dVal - 32 = 0 := by
  have ht : 0 < tVal := tVal_pos
  have htne : tVal ≠ 0 := ne_of_gt ht
  set u : ℝ := (2 * tVal) ^ ((1 : ℝ) / 3)
  set v : ℝ := 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) / tVal ^ ((1 : ℝ) / 3)
  have hu3 : u ^ 3 = 2 * tVal := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * tVal)]
    norm_num
  have ht13_pos : 0 < tVal ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
  have ht13_ne : tVal ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt ht13_pos
  have ht13_3 : (tVal ^ ((1 : ℝ) / 3)) ^ 3 = tVal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have h2_23_3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hv3 : v ^ 3 = 256 / tVal := by
    dsimp only [v]
    rw [div_pow, mul_pow, h2_23_3, ht13_3]
    norm_num
  have huv : u * v = 8 := by
    dsimp only [u, v]
    rw [Real.mul_rpow (by norm_num) (le_of_lt ht)]
    have h2prod : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    field_simp [ht13_ne]
    linear_combination 4 * h2prod
  have hsub3 : u ^ 3 - v ^ 3 = -52 := by
    rw [hu3, hv3]
    have htsq := tVal_sq
    field_simp [htne]
    linarith
  have hd : dVal = (2 / 3) * (4 - v + u) := rfl
  have hw : (u - v) ^ 3 + 24 * (u - v) + 52 = 0 := by
    linear_combination hsub3 - 3 * (u - v) * huv
  rw [hd]
  linear_combination (8 / 27 : ℝ) * hw

private lemma dVal_bounds : (140880 : ℝ) / 100000 < dVal ∧ dVal < (140881 : ℝ) / 100000 := by
  have hc := dVal_cubic
  have hmono : ∀ a b : ℝ, a < b →
      a ^ 3 - 8 * a ^ 2 + 32 * a - 32 < b ^ 3 - 8 * b ^ 2 + 32 * b - 32 := by
    intro a b hab
    have hpos : 0 < b ^ 2 + a * b + a ^ 2 - 8 * (a + b) + 32 := by
      nlinarith [sq_nonneg (a + b - 16 / 3), sq_nonneg (a - b)]
    nlinarith
  constructor
  · by_contra h
    have hle : dVal ≤ 140880 / 100000 := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hc; norm_num at hc
    · have := hmono dVal (140880 / 100000) hlt; norm_num at this; linarith
  · by_contra h
    have hle : 140881 / 100000 ≤ dVal := le_of_not_gt h
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hc; norm_num at hc
    · have := hmono (140881 / 100000) dVal hlt; norm_num at this; linarith

private lemma det_fin4_sparse (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    pow_zero, pow_one, pow_two, one_mul, neg_one_mul]
  have h1 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
  have h10 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  have h11 : ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

private lemma det_periodic_tridiag6 (a0 a1 a2 a3 a4 a5 z zi : ℂ) (hz : z * zi = 1) :
    (!![a0, -1, 0, 0, 0, -z;
        -1, a1, -1, 0, 0, 0;
        0, -1, a2, -1, 0, 0;
        0, 0, -1, a3, -1, 0;
        0, 0, 0, -1, a4, -1;
        -zi, 0, 0, 0, -1, a5] : Matrix (Fin 6) (Fin 6) ℂ).det =
      a0 * a1 * a2 * a3 * a4 * a5
        - a0 * a1 * a2 * a3 - a0 * a1 * a2 * a5 - a0 * a1 * a4 * a5
        - a0 * a3 * a4 * a5 - a1 * a2 * a3 * a4 - a2 * a3 * a4 * a5
        + a0 * a1 + a0 * a3 + a0 * a5 + a1 * a2 + a1 * a4
        + a2 * a3 + a2 * a5 + a3 * a4 + a4 * a5
        - 2 - z - zi := by
  let M : Matrix (Fin 6) (Fin 6) ℂ :=
    !![a0, -1, 0, 0, 0, -z;
       -1, a1, -1, 0, 0, 0;
       0, -1, a2, -1, 0, 0;
       0, 0, -1, a3, -1, 0;
       0, 0, 0, -1, a4, -1;
       -zi, 0, 0, 0, -1, a5]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hM00 : M 0 0 = a0 := rfl
  have hM01 : M 0 1 = -1 := rfl
  have hM02 : M 0 2 = 0 := rfl
  have hM03 : M 0 3 = 0 := rfl
  have hM04 : M 0 4 = 0 := rfl
  have hM05 : M 0 5 = -z := rfl
  rw [hM00, hM01, hM02, hM03, hM04, hM05]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, neg_one_mul, zero_mul, mul_zero, add_zero]
  have h5_0 : (M.submatrix Fin.succ (0 : Fin 6).succAbove).det =
      a1 * a2 * a3 * a4 * a5 - a1 * a2 * a3 - a1 * a2 * a5 - a1 * a4 * a5 - a3 * a4 * a5
        + a1 + a3 + a5 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  have h5_1 : (M.submatrix Fin.succ (1 : Fin 6).succAbove).det =
      -(a2 * a3 * a4 * a5 - a2 * a3 - a2 * a5 - a4 * a5 + 1) - zi := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  have h5_5 : (M.submatrix Fin.succ (5 : Fin 6).succAbove).det =
      -1 - zi * (a1 * a2 * a3 * a4 - a1 * a2 - a1 * a4 - a3 * a4 + 1) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, det_fin4_sparse]
    norm_num [M, Fin.succAbove, Fin.succ]
    ring
  rw [h5_0, h5_1, h5_5]
  have h5p : ((-1 : ℂ) ^ (5 : Fin 6).val) = -1 := by norm_num
  rw [h5p]
  linear_combination -(a1 * a2 * a3 * a4 - a1 * a2 - a1 * a4 - a3 * a4 + 1) * hz

private noncomputable def Qx (x d lam : ℝ) : ℝ :=
  d ^ 3 * lam ^ 3 / 4 - 3 * d ^ 3 * lam / 4 + 2 * d ^ 3 * x ^ 3 - 3 * d ^ 3 * x / 2
    - 3 * d ^ 2 * lam ^ 4 / 4 - 3 * d ^ 2 * lam ^ 3 * x / 2 + 15 * d ^ 2 * lam ^ 2 / 4
    - 6 * d ^ 2 * lam * x ^ 3 + 15 * d ^ 2 * lam * x / 2
    - 12 * d ^ 2 * x ^ 4 + 12 * d ^ 2 * x ^ 2 - 3 * d ^ 2
    + 3 * d * lam ^ 4 * x + 6 * d * lam ^ 3 * x ^ 2 - 3 * d * lam ^ 3
    - 12 * d * lam ^ 2 * x + 24 * d * lam * x ^ 4 - 30 * d * lam * x ^ 2 + 6 * d * lam
    + 48 * d * x ^ 5 - 60 * d * x ^ 3 + 18 * d * x
    + lam ^ 6 - 12 * lam ^ 4 + 24 * lam ^ 2 - 64 * x ^ 6 + 96 * x ^ 4 - 36 * x ^ 2 - 2

private lemma Qx_neg_m2 (x : ℝ) (hx : |x| ≤ 1) : Qx x dVal (-2) + 2 < 0 := by
  have hd := dVal_bounds
  let d0 : ℝ := 14088 / 10000
  have hd_diff : |dVal - d0| ≤ 1 / 100000 := by
    rw [abs_le]; dsimp only [d0]; constructor <;> linarith
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx4 : |x ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx5 : |x ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  set A : ℝ := x ^ 3 - 5283 / 10000 * x ^ 2 - 409 / 500 * x + 199 / 1000
  set B : ℝ := -5669 / 5000 * x ^ 2 + 1769 / 10000 * x + 1243 / 5000
  have hP0 : -(Qx x d0 (-2) + 2) =
      64 * (A ^ 2 + B ^ 2)
        + (0.00839616 * x ^ 4 + 0.004987821056 * x ^ 3 - 0.01365568 * x ^ 2
           - 0.003146305792 * x + 10.002645524736) := by
    dsimp only [Qx, A, B, d0]; ring
  have hrem0 : 9 < -(Qx x d0 (-2) + 2) := by
    rw [hP0]
    have hsq : 0 ≤ 64 * (A ^ 2 + B ^ 2) := by positivity
    linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  let c3 : ℝ := dVal ^ 2 + dVal * d0 + d0 ^ 2
  let c2 : ℝ := dVal + d0
  let t3 : ℝ := 2 * x ^ 3 - 3 / 2 * x - 1 / 2
  let t2 : ℝ := -12 * x ^ 4 + 12 * x ^ 3 + 12 * x ^ 2 - 3 * x
  let t1 : ℝ := 48 * x ^ 5 - 48 * x ^ 4 - 60 * x ^ 3 + 12 * x ^ 2 + 18 * x + 12
  have hdiff : Qx x dVal (-2) - Qx x d0 (-2) = (dVal - d0) * (c3 * t3 + c2 * t2 + t1) := by
    dsimp only [Qx, c3, c2, t3, t2, t1]; ring
  have h1 : |c3| ≤ 10 := by
    rw [abs_le]; dsimp only [c3, d0]; constructor <;> nlinarith [hd.1, hd.2]
  have h2 : |c2| ≤ 4 := by
    rw [abs_le]; dsimp only [c2, d0]; constructor <;> linarith [hd.1, hd.2]
  have h3 : |t3| ≤ 4 := by
    rw [abs_le]; dsimp only [t3]; constructor <;> linarith [abs_le.mp hx3, abs_le.mp hx]
  have h4 : |t2| ≤ 40 := by
    rw [abs_le]; dsimp only [t2]; constructor <;> linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have h5 : |t1| ≤ 200 := by
    rw [abs_le]; dsimp only [t1]; constructor <;> linarith [abs_le.mp hx5, abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have hR_le : |c3 * t3 + c2 * t2 + t1| ≤ 500 := by
    have hab : |c3 * t3 + c2 * t2 + t1| ≤ |c3 * t3| + |c2 * t2| + |t1| := by
      linarith [abs_add_le (c3 * t3 + c2 * t2) t1, abs_add_le (c3 * t3) (c2 * t2)]
    rw [abs_mul, abs_mul] at hab
    nlinarith [abs_nonneg c3, abs_nonneg c2, abs_nonneg t3, abs_nonneg t2]
  have hpert : |Qx x dVal (-2) - Qx x d0 (-2)| ≤ 500 / 100000 := by
    rw [hdiff, abs_mul]
    calc |dVal - d0| * |c3 * t3 + c2 * t2 + t1|
        ≤ (1 / 100000) * 500 := mul_le_mul hd_diff hR_le (abs_nonneg _) (by norm_num)
      _ = 500 / 100000 := by norm_num
  have hlt := (abs_le.mp hpert).2
  generalize Qx x d0 (-2) = q0 at hrem0 hlt
  generalize Qx x dVal (-2) = q1 at hlt ⊢
  linarith

private lemma Qx_p04_sos (x : ℝ) :
    -(Qx x (14088 / 10000) (1 / 25) + 2) =
      64 * ((x ^ 3 - 5283 / 10000 * x ^ 2 - 74029 / 100000 * x + 2441 / 10000) ^ 2
            + (-5727 / 25000 * x ^ 2 + 6453 / 100000 * x + 16917 / 100000) ^ 2)
        + (9959 / 39062500 * x ^ 4 - 153814 / 244140625 * x ^ 3 + 8047 / 78125000 * x ^ 2
           + 40448701 / 97656250000 * x + 74207499493 / 15258789062500) := by
  dsimp only [Qx]; ring

private lemma Qx_p04_diff (x d d0 : ℝ) :
    Qx x d (1 / 25) - Qx x d0 (1 / 25) = (d - d0) *
      ((d ^ 2 + d * d0 + d0 ^ 2) * (2 * x ^ 3 - 3 / 2 * x - 937 / 31250)
       + (d + d0) * (-12 * x ^ 4 - 6 / 25 * x ^ 3 + 12 * x ^ 2 + 4686 / 15625 * x - 1169532 / 390625)
       + (48 * x ^ 5 + 24 / 25 * x ^ 4 - 60 * x ^ 3 - 18744 / 15625 * x ^ 2 + 7023753 / 390625 * x + 3747 / 15625)) := by
  dsimp only [Qx]; ring

private lemma Qx_neg_p04 (x : ℝ) (hx : |x| ≤ 1) : Qx x dVal (1 / 25) + 2 < 0 := by
  have hd := dVal_bounds
  have hd_diff : |dVal - (14088 / 10000 : ℝ)| ≤ 1 / 100000 := by
    rw [abs_le]; constructor <;> linarith
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx3 : |x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx4 : |x ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hx5 : |x ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hrem0 : (34 / 10000 : ℝ) < -(Qx x (14088 / 10000) (1 / 25) + 2) := by
    rw [Qx_p04_sos]
    have hsq : 0 ≤ 64 * ((x ^ 3 - 5283 / 10000 * x ^ 2 - 74029 / 100000 * x + 2441 / 10000) ^ 2
            + (-5727 / 25000 * x ^ 2 + 6453 / 100000 * x + 16917 / 100000) ^ 2) := by positivity
    have h4 : -26 / 100000 ≤ 9959 / 39062500 * x ^ 4 := by
      have := (abs_le.mp hx4).1; nlinarith
    have h3 : -64 / 100000 ≤ -(153814 / 244140625 * x ^ 3) := by
      have := (abs_le.mp hx3).2; nlinarith
    have h2 : -11 / 100000 ≤ 8047 / 78125000 * x ^ 2 := by
      have := (abs_le.mp hx2).1; nlinarith
    have h1 : -42 / 100000 ≤ 40448701 / 97656250000 * x := by
      have := (abs_le.mp hx).1; nlinarith
    have h0 : (486 / 100000 : ℝ) ≤ 74207499493 / 15258789062500 := by norm_num
    linarith
  set c3 : ℝ := dVal ^ 2 + dVal * (14088 / 10000) + (14088 / 10000) ^ 2
  set c2 : ℝ := dVal + (14088 / 10000)
  set t3 : ℝ := 2 * x ^ 3 - 3 / 2 * x - 937 / 31250
  set t2 : ℝ := -12 * x ^ 4 - 6 / 25 * x ^ 3 + 12 * x ^ 2 + 4686 / 15625 * x - 1169532 / 390625
  set t1 : ℝ := 48 * x ^ 5 + 24 / 25 * x ^ 4 - 60 * x ^ 3 - 18744 / 15625 * x ^ 2 + 7023753 / 390625 * x + 3747 / 15625
  have h1 : |c3| ≤ 7 := by
    rw [abs_le]; dsimp only [c3]; constructor <;> nlinarith [hd.1, hd.2]
  have h2 : |c2| ≤ 3 := by
    rw [abs_le]; dsimp only [c2]; constructor <;> linarith [hd.1, hd.2]
  have h3 : |t3| ≤ 4 := by
    rw [abs_le]; dsimp only [t3]; constructor <;> linarith [abs_le.mp hx3, abs_le.mp hx]
  have h4 : |t2| ≤ 30 := by
    rw [abs_le]; dsimp only [t2]; constructor <;> linarith [abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have h5 : |t1| ≤ 130 := by
    rw [abs_le]; dsimp only [t1]; constructor <;> linarith [abs_le.mp hx5, abs_le.mp hx4, abs_le.mp hx3, abs_le.mp hx2, abs_le.mp hx]
  have hR_le : |c3 * t3 + c2 * t2 + t1| ≤ 300 := by
    have hab : |c3 * t3 + c2 * t2 + t1| ≤ |c3 * t3| + |c2 * t2| + |t1| := by
      linarith only [abs_add_le (c3 * t3 + c2 * t2) t1, abs_add_le (c3 * t3) (c2 * t2)]
    rw [abs_mul, abs_mul] at hab
    nlinarith only [hab, h1, h2, h3, h4, h5, abs_nonneg c3, abs_nonneg c2, abs_nonneg t3, abs_nonneg t2]
  have hpert : |Qx x dVal (1 / 25) - Qx x (14088 / 10000) (1 / 25)| ≤ 300 / 100000 := by
    rw [Qx_p04_diff, abs_mul]
    have hmul : |dVal - (14088 / 10000 : ℝ)| * |c3 * t3 + c2 * t2 + t1| ≤ (1 / 100000) * 300 :=
      mul_le_mul hd_diff hR_le (abs_nonneg _) (by norm_num)
    change |dVal - (14088 / 10000 : ℝ)| * |c3 * t3 + c2 * t2 + t1| ≤ 300 / 100000
    linarith only [hmul]
  have hlt := (abs_le.mp hpert).2
  generalize Qx x (14088 / 10000) (1 / 25) = q0 at hrem0 hlt
  generalize Qx x dVal (1 / 25) = q1 at hlt ⊢
  linarith

private noncomputable def diagEntry (k : ℝ) (r : ℕ) : ℝ :=
  -2 * Real.cos (k - (r : ℝ) * Real.pi / 3)

private noncomputable def blochMat (k₁ k₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let phase : ℂ := -Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)
  !![((diagEntry k₁ 0 + dVal / 2 : ℝ) : ℂ), -1, 0, 0, 0, phase;
     -1, ((diagEntry k₁ 1 : ℝ) : ℂ), -1, 0, 0, 0;
     0, -1, ((diagEntry k₁ 2 - dVal : ℝ) : ℂ), -1, 0, 0;
     0, 0, -1, ((diagEntry k₁ 3 : ℝ) : ℂ), -1, 0;
     0, 0, 0, -1, ((diagEntry k₁ 4 + dVal / 2 : ℝ) : ℂ), -1;
     star phase, 0, 0, 0, -1, ((diagEntry k₁ 5 : ℝ) : ℂ)]

private lemma blochMat_det_sub_smul (k₁ k₂ lam : ℝ) :
    (blochMat k₁ k₂ - (lam : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (((6 * k₂ : ℝ) : ℂ) * Complex.I)
  set zi : ℂ := star z
  have hz_eq : z = (Real.cos (6 * k₂) : ℂ) + (Real.sin (6 * k₂) : ℂ) * Complex.I := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzi_eq : zi = (Real.cos (6 * k₂) : ℂ) - (Real.sin (6 * k₂) : ℂ) * Complex.I := by
    dsimp only [zi]
    rw [hz_eq]
    change starRingEnd ℂ ((Real.cos (6 * k₂) : ℂ) + (Real.sin (6 * k₂) : ℂ) * Complex.I) = _
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hz_mul : z * zi = 1 := by
    rw [hz_eq, hzi_eq]
    have hcs := Real.cos_sq_add_sin_sq (6 * k₂)
    have hcs' : ((Real.cos (6 * k₂) : ℂ) ^ 2 + (Real.sin (6 * k₂) : ℂ) ^ 2) = 1 := by
      exact_mod_cast hcs
    linear_combination hcs' - (Real.sin (6 * k₂) : ℂ) ^ 2 * Complex.I_sq
  have hz_add : z + zi = ((2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
    rw [hz_eq, hzi_eq]
    push_cast; ring
  have hsub : blochMat k₁ k₂ - (lam : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      !![(((diagEntry k₁ 0 + dVal / 2 - lam : ℝ) : ℂ)), -1, 0, 0, 0, -z;
         -1, (((diagEntry k₁ 1 - lam : ℝ) : ℂ)), -1, 0, 0, 0;
         0, -1, (((diagEntry k₁ 2 - dVal - lam : ℝ) : ℂ)), -1, 0, 0;
         0, 0, -1, (((diagEntry k₁ 3 - lam : ℝ) : ℂ)), -1, 0;
         0, 0, 0, -1, (((diagEntry k₁ 4 + dVal / 2 - lam : ℝ) : ℂ)), -1;
         -zi, 0, 0, 0, -1, (((diagEntry k₁ 5 - lam : ℝ) : ℂ))] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochMat, z, zi, Matrix.one_apply, Complex.ofReal_sub]
  rw [hsub, det_periodic_tridiag6 _ _ _ _ _ _ z zi hz_mul]
  set θ : ℝ := k₁ + Real.pi / 3
  set x : ℝ := Real.cos θ
  set y : ℝ := Real.sin θ
  set w : ℝ := Real.sqrt 3 * y
  have hd0 : diagEntry k₁ 0 = -x - w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((0 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - Real.pi / 3 := by ring
    rw [harg, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hd1 : diagEntry k₁ 1 = x - w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((1 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - 2 * Real.pi / 3 := by ring
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [harg, Real.cos_sub, hc23, hs23]; ring
  have hd2 : diagEntry k₁ 2 = 2 * x := by
    dsimp only [diagEntry, x, θ]
    have harg : k₁ - ((2 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi]; ring
  have hd3 : diagEntry k₁ 3 = x + w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((3 : ℕ) : ℝ) * Real.pi / 3 = ((k₁ + Real.pi / 3) - Real.pi / 3) - Real.pi := by ring
    rw [harg, Real.cos_sub_pi, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hd4 : diagEntry k₁ 4 = -x + w := by
    dsimp only [diagEntry, x, w, y, θ]
    have harg : k₁ - ((4 : ℕ) : ℝ) * Real.pi / 3 = ((k₁ + Real.pi / 3) - 2 * Real.pi / 3) - Real.pi := by ring
    have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [harg, Real.cos_sub_pi, Real.cos_sub, hc23, hs23]; ring
  have hd5 : diagEntry k₁ 5 = -2 * x := by
    dsimp only [diagEntry, x, θ]
    have harg : k₁ - ((5 : ℕ) : ℝ) * Real.pi / 3 = (k₁ + Real.pi / 3) - 2 * Real.pi := by ring
    rw [harg, Real.cos_sub_two_pi]
  have hw2 : w ^ 2 = 3 * (1 - x ^ 2) := by
    dsimp only [w, x, y]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hcs := Real.cos_sq_add_sin_sq θ
    linarith
  have hreal :
      ((-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) *
        (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) * (x + w - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (x - w - lam) * (2 * x - dVal - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam)
      - (2 * x - dVal - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      + (-x - w + dVal / 2 - lam) * (x - w - lam)
      + (-x - w + dVal / 2 - lam) * (x + w - lam)
      + (-x - w + dVal / 2 - lam) * (-2 * x - lam)
      + (x - w - lam) * (2 * x - dVal - lam)
      + (x - w - lam) * (-x + w + dVal / 2 - lam)
      + (2 * x - dVal - lam) * (x + w - lam)
      + (2 * x - dVal - lam) * (-2 * x - lam)
      + (x + w - lam) * (-x + w + dVal / 2 - lam)
      + (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - 2) = Qx x dVal lam := by
    dsimp only [Qx]
    have hw2' : w ^ 2 - 3 * (1 - x ^ 2) = 0 := by linarith
    have hw4' : w ^ 4 - 9 * (1 - x ^ 2) ^ 2 = 0 := by nlinarith
    linear_combination
      (dVal * lam + 2 * dVal * x + lam ^ 2 - 4 * x ^ 2) * hw4'
      + (-dVal ^ 3 * lam / 4 - dVal ^ 3 * x / 2 + 3 * dVal ^ 2 * lam ^ 2 / 4
         + 3 * dVal ^ 2 * lam * x + 3 * dVal ^ 2 * x ^ 2 - dVal ^ 2
         - dVal * lam ^ 3 - 3 * dVal * lam ^ 2 * x - 6 * dVal * lam * x ^ 2
         - dVal * lam - 8 * dVal * x ^ 3 - 2 * lam ^ 4 + 6 * lam ^ 2 * x ^ 2
         + 2 * lam ^ 2 + 8 * x ^ 4) * hw2'
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  have hreal_c : (((-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) *
        (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) * (x + w - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (2 * x - dVal - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x - w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (-x - w + dVal / 2 - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - (x - w - lam) * (2 * x - dVal - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam)
      - (2 * x - dVal - lam) * (x + w - lam) * (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      + (-x - w + dVal / 2 - lam) * (x - w - lam)
      + (-x - w + dVal / 2 - lam) * (x + w - lam)
      + (-x - w + dVal / 2 - lam) * (-2 * x - lam)
      + (x - w - lam) * (2 * x - dVal - lam)
      + (x - w - lam) * (-x + w + dVal / 2 - lam)
      + (2 * x - dVal - lam) * (x + w - lam)
      + (2 * x - dVal - lam) * (-2 * x - lam)
      + (x + w - lam) * (-x + w + dVal / 2 - lam)
      + (-x + w + dVal / 2 - lam) * (-2 * x - lam)
      - 2 : ℝ) : ℂ) = ((Qx x dVal lam : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [Complex.ofReal_sub (Qx x dVal lam) (2 * Real.cos (6 * k₂)), ← hz_add]
  have hreal_c' :
      (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - dVal - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - dVal - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      - (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((2 * x - dVal - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ)) *
        (((-x + w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - (((x - w - lam : ℝ) : ℂ)) * (((2 * x - dVal - lam : ℝ) : ℂ)) *
        (((x + w - lam : ℝ) : ℂ)) * (((-x + w + dVal / 2 - lam : ℝ) : ℂ))
      - (((2 * x - dVal - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ)) *
        (((-x + w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x - w - lam : ℝ) : ℂ))
      + (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      + (((-x - w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((x - w - lam : ℝ) : ℂ)) * (((2 * x - dVal - lam : ℝ) : ℂ))
      + (((x - w - lam : ℝ) : ℂ)) * (((-x + w + dVal / 2 - lam : ℝ) : ℂ))
      + (((2 * x - dVal - lam : ℝ) : ℂ)) * (((x + w - lam : ℝ) : ℂ))
      + (((2 * x - dVal - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      + (((x + w - lam : ℝ) : ℂ)) * (((-x + w + dVal / 2 - lam : ℝ) : ℂ))
      + (((-x + w + dVal / 2 - lam : ℝ) : ℂ)) * (((-2 * x - lam : ℝ) : ℂ))
      - 2 = ((Qx x dVal lam : ℝ) : ℂ) := by
    exact_mod_cast hreal
  linear_combination hreal_c'

private lemma isHermitian_det_sub_smul_fin6
    {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (A - (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det =
      ∏ i : Fin 6, ((hA.eigenvalues₀ i : ℂ) - (μ : ℂ)) := by
  have hspec := hA.spectral_theorem
  set U : Matrix (Fin 6) (Fin 6) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 6) (Fin 6) ℂ)
  have hUU : U * star U = 1 := hA.eigenvectorUnitary.2.2
  have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hspec
  have hdiag_const : Matrix.diagonal (fun _ : Fin 6 => (μ : ℂ)) = (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hsub : A - (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) - (μ : ℂ)) * star U := by
    conv_lhs => rw [hA_eq]
    have h1 : (μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) =
        U * Matrix.diagonal (fun _ : Fin 6 => (μ : ℂ)) * star U := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rfl
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 6)).symm _ _
    (fun i => by simp [Matrix.IsHermitian.eigenvalues]; rfl)

private lemma det_bloch_real (k₁ k₂ lam : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - lam) =
      Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) := by
  have hc := isHermitian_det_sub_smul_fin6 hH lam
  rw [blochMat_det_sub_smul] at hc
  have hc' : ((∏ i : Fin 6, (hH.eigenvalues₀ i - lam) : ℝ) : ℂ) =
      ((Qx (Real.cos (k₁ + Real.pi / 3)) dVal lam - 2 * Real.cos (6 * k₂) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_prod, Complex.ofReal_sub] using hc.symm
  exact_mod_cast hc'

private lemma det_bloch_neg_m2 (k₁ k₂ : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - (-2)) < 0 := by
  rw [det_bloch_real]
  have hx : |Real.cos (k₁ + Real.pi / 3)| ≤ 1 := Real.abs_cos_le_one _
  have hq := Qx_neg_m2 (Real.cos (k₁ + Real.pi / 3)) hx
  have hcos : -1 ≤ Real.cos (6 * k₂) := Real.neg_one_le_cos _
  linarith

private lemma det_bloch_neg_p04 (k₁ k₂ : ℝ) (hH : (blochMat k₁ k₂).IsHermitian) :
    ∏ i : Fin 6, (hH.eigenvalues₀ i - (1 / 25)) < 0 := by
  rw [det_bloch_real]
  have hx : |Real.cos (k₁ + Real.pi / 3)| ≤ 1 := Real.abs_cos_le_one _
  have hq := Qx_neg_p04 (Real.cos (k₁ + Real.pi / 3)) hx
  have hcos : -1 ≤ Real.cos (6 * k₂) := Real.neg_one_le_cos _
  linarith

private lemma weyl_upper_fin6 {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin 6) :
    hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
  let e : Fin 6 ≃ Fin 6 := Fintype.equivOfCardEq (Fintype.card_fin 6)
  let u : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) := hA.eigenvectorBasis.reindex e.symm
  let v : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) := hB.eigenvectorBasis.reindex e.symm
  let V : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
    Submodule.span ℂ (Set.range fun i : {i : Fin 6 // i ≤ k} => u i.1)
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 6)) :=
    Submodule.span ℂ (Set.range fun i : {i : Fin 6 // k ≤ i} => v i.1)
  have hV_dim : Module.finrank ℂ V = Fintype.card {i : Fin 6 // i ≤ k} := by
    apply finrank_span_eq_card
    exact u.toBasis.linearIndependent.comp (fun i : {i : Fin 6 // i ≤ k} => i.1) Subtype.val_injective
  have hW_dim : Module.finrank ℂ W = Fintype.card {i : Fin 6 // k ≤ i} := by
    apply finrank_span_eq_card
    exact v.toBasis.linearIndependent.comp (fun i : {i : Fin 6 // k ≤ i} => i.1) Subtype.val_injective
  have hcard : Fintype.card {i : Fin 6 // i ≤ k} + Fintype.card {i : Fin 6 // k ≤ i} = 7 := by
    fin_cases k <;> decide
  have htot : Module.finrank ℂ (EuclideanSpace ℂ (Fin 6)) = 6 := by simp
  have hinf_pos : 0 < Module.finrank ℂ (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    have h2 : Module.finrank ℂ (V ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) ≤ 6 := by
      simpa [htot] using Submodule.finrank_le (V ⊔ W)
    omega
  have hinf_ne : (V ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin 6))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  set w : EuclideanSpace ℂ (Fin 6) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hwV : w ∈ V := Submodule.smul_mem V _ hx_mem.1
  have hwW : w ∈ W := Submodule.smul_mem W _ hx_mem.2
  have hu_orth : ∀ i : Fin 6, k < i → inner ℂ (u i) w = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwV
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact u.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hj hi))
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hv_orth : ∀ i : Fin 6, i < k → inner ℂ (v i) w = 0 := by
    intro i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwW
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact v.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hi hj))
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hquad : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : M.IsHermitian)
      (b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))),
      (∀ i, M *ᵥ (b i).ofLp = (hM.eigenvalues₀ i : ℂ) • (b i).ofLp) →
      (inner ℂ w (WithLp.toLp 2 (M *ᵥ w.ofLp))).re =
        ∑ i : Fin 6, hM.eigenvalues₀ i * ‖inner ℂ (b i) w‖ ^ 2 := by
    intro M hM b hb
    have hw_exp : w = ∑ i : Fin 6, inner ℂ (b i) w • b i := (b.sum_repr' w).symm
    have hMw : WithLp.toLp 2 (M *ᵥ w.ofLp) =
        ∑ i : Fin 6, (inner ℂ (b i) w * (hM.eigenvalues₀ i : ℂ)) • b i := by
      conv_lhs => rw [hw_exp]
      ext p
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hMw, inner_sum]
    simp only [Complex.re_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconj : inner ℂ w (b i) = star (inner ℂ (b i) w) := (inner_conj_symm w (b i)).symm
    rw [hconj]
    have hmul : inner ℂ (b i) w * (hM.eigenvalues₀ i : ℂ) * star (inner ℂ (b i) w) =
        ((hM.eigenvalues₀ i * ‖inner ℂ (b i) w‖ ^ 2 : ℝ) : ℂ) := by
      have hnsq : (inner ℂ (b i) w) * star (inner ℂ (b i) w) = ((‖inner ℂ (b i) w‖ ^ 2 : ℝ) : ℂ) := by
        change inner ℂ (b i) w * starRingEnd ℂ (inner ℂ (b i) w) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul]
      linear_combination (hM.eigenvalues₀ i : ℂ) * hnsq
    rw [hmul, Complex.ofReal_re]
  have hAu : ∀ i : Fin 6, A *ᵥ (u i).ofLp = (hA.eigenvalues₀ i : ℂ) • (u i).ofLp := by
    intro i
    have hui : u i = hA.eigenvectorBasis (e i) := by
      simp [u, OrthonormalBasis.reindex_apply]
    rw [hui]
    have h1 := hA.mulVec_eigenvectorBasis (e i)
    have h2 : hA.eigenvalues (e i) = hA.eigenvalues₀ i :=
      congrArg hA.eigenvalues₀ (Equiv.symm_apply_apply e i)
    simpa [h2] using h1
  have hBv : ∀ i : Fin 6, B *ᵥ (v i).ofLp = (hB.eigenvalues₀ i : ℂ) • (v i).ofLp := by
    intro i
    have hvi : v i = hB.eigenvectorBasis (e i) := by
      simp [v, OrthonormalBasis.reindex_apply]
    rw [hvi]
    have h1 := hB.mulVec_eigenvectorBasis (e i)
    have h2 : hB.eigenvalues (e i) = hB.eigenvalues₀ i :=
      congrArg hB.eigenvalues₀ (Equiv.symm_apply_apply e i)
    simpa [h2] using h1
  have hA_lb : hA.eigenvalues₀ k ≤ (inner ℂ w (WithLp.toLp 2 (A *ᵥ w.ofLp))).re := by
    rw [hquad A hA u hAu]
    have hsum1 : ∑ i : Fin 6, ‖inner ℂ (u i) w‖ ^ 2 = 1 := by
      have := u.sum_sq_norm_inner_right w
      rw [hw_norm] at this
      simpa using this
    calc hA.eigenvalues₀ k = ∑ i : Fin 6, hA.eigenvalues₀ k * ‖inner ℂ (u i) w‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ i : Fin 6, hA.eigenvalues₀ i * ‖inner ℂ (u i) w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hik : i ≤ k
          · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
          · rw [hu_orth i (lt_of_not_ge hik), norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have hB_ub : (inner ℂ w (WithLp.toLp 2 (B *ᵥ w.ofLp))).re ≤ hB.eigenvalues₀ k := by
    rw [hquad B hB v hBv]
    have hsum1 : ∑ i : Fin 6, ‖inner ℂ (v i) w‖ ^ 2 = 1 := by
      have := v.sum_sq_norm_inner_right w
      rw [hw_norm] at this
      simpa using this
    calc ∑ i : Fin 6, hB.eigenvalues₀ i * ‖inner ℂ (v i) w‖ ^ 2
        ≤ ∑ i : Fin 6, hB.eigenvalues₀ k * ‖inner ℂ (v i) w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hki : k ≤ i
          · exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hki) (sq_nonneg _)
          · rw [hv_orth i (lt_of_not_ge hki), norm_zero, sq, mul_zero, mul_zero, mul_zero]
      _ = hB.eigenvalues₀ k := by rw [← Finset.mul_sum, hsum1, mul_one]
  have hdiff_eq :
      (inner ℂ w (WithLp.toLp 2 (A *ᵥ w.ofLp))).re - (inner ℂ w (WithLp.toLp 2 (B *ᵥ w.ofLp))).re =
        (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re := by
    have hsub : WithLp.toLp 2 ((A - B) *ᵥ w.ofLp) =
        WithLp.toLp 2 (A *ᵥ w.ofLp) - WithLp.toLp 2 (B *ᵥ w.ofLp) := by
      ext p; simp [Matrix.sub_mulVec]
    rw [hsub, inner_sub_right, Complex.sub_re]
  have hbound : (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re ≤
      ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
    calc (inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))).re
        ≤ ‖inner ℂ w (WithLp.toLp 2 ((A - B) *ᵥ w.ofLp))‖ := Complex.re_le_norm _
      _ = ‖∑ p : Fin 6, star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := by
          congr 1
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Matrix.mulVec, mul_comm]
      _ ≤ ∑ p : Fin 6, ‖star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hwp : ‖w.ofLp p‖ ≤ 1 := by
            simpa [hw_norm] using PiLp.norm_apply_le w p
          calc ‖star (w.ofLp p) * ∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖
              = ‖w.ofLp p‖ * ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := by
                rw [norm_mul, norm_star]
            _ ≤ 1 * ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ :=
                mul_le_mul_of_nonneg_right hwp (norm_nonneg _)
            _ = ‖∑ q : Fin 6, (A p q - B p q) * w.ofLp q‖ := one_mul _
            _ ≤ ∑ q : Fin 6, ‖(A p q - B p q) * w.ofLp q‖ := norm_sum_le _ _
            _ ≤ ∑ q : Fin 6, ‖A p q - B p q‖ := by
                refine Finset.sum_le_sum fun q _ => ?_
                have hwq : ‖w.ofLp q‖ ≤ 1 := by
                  simpa [hw_norm] using PiLp.norm_apply_le w q
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) hwq
  linarith

private lemma weyl_abs_fin6 {A B : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin 6) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
  rw [abs_le]
  constructor
  · have h := weyl_upper_fin6 hB hA k
    have hsym : ∑ p : Fin 6, ∑ q : Fin 6, ‖B p q - A p q‖ =
        ∑ p : Fin 6, ∑ q : Fin 6, ‖A p q - B p q‖ := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => norm_sub_rev _ _
    linarith
  · exact weyl_upper_fin6 hA hB k

private lemma blochMat_entry_continuous (k₁ k₂ : ℝ) (p q : Fin 6) :
    Continuous (fun s : ℝ => blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q) := by
  have hk1 : Continuous (fun s : ℝ => (1 - s) * (-Real.pi / 3) + s * k₁) := by fun_prop
  have hk2 : Continuous (fun s : ℝ => s * k₂) := by fun_prop
  fin_cases p <;> fin_cases q <;>
    simp only [blochMat, diagEntry, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    fun_prop

private lemma band_path_continuous (k₁ k₂ : ℝ) (j : Fin 6)
    (hH : ∀ a b : ℝ, (blochMat a b).IsHermitian) :
    Continuous (fun s : ℝ => (hH ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ j) := by
  rw [Metric.continuous_iff]
  intro s0 ε hε
  have hentry : ∀ p q : Fin 6, ∃ δ > 0, ∀ s : ℝ, |s - s0| < δ →
      ‖blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q -
        blochMat ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂) p q‖ < ε / 36 := by
    intro p q
    have hc := Metric.continuous_iff.mp (blochMat_entry_continuous k₁ k₂ p q) s0 (ε / 36) (by positivity)
    simpa [Real.dist_eq, dist_eq_norm] using hc
  choose δ hδ_pos hδ using hentry
  let S : Finset (Fin 6 × Fin 6) := Finset.univ
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let δmin : ℝ := S.inf' hS fun pq => δ pq.1 pq.2
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro pq _; exact hδ_pos pq.1 pq.2
  refine ⟨δmin, hδmin_pos, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hle := weyl_abs_fin6
    (hH ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    (hH ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂)) j
  have hsum : ∑ p : Fin 6, ∑ q : Fin 6,
      ‖blochMat ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂) p q -
        blochMat ((1 - s0) * (-Real.pi / 3) + s0 * k₁) (s0 * k₂) p q‖ <
      ∑ _p : Fin 6, ∑ _q : Fin 6, (ε / 36) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => ?_
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => ?_
    have hδle : δmin ≤ δ p q := Finset.inf'_le (fun pq : Fin 6 × Fin 6 => δ pq.1 pq.2) (Finset.mem_univ (p, q))
    exact hδ p q s (lt_of_lt_of_le hs hδle)
  have hconst : ∑ _p : Fin 6, ∑ _q : Fin 6, (ε / 36) = ε := by
    simp; ring
  linarith

private lemma fermi_eigenvalue_bounds (hH0 : (blochMat (-Real.pi / 3) 0).IsHermitian) :
    hH0.eigenvalues₀ (0 : Fin 6).rev < -2 ∧
      -1 < hH0.eigenvalues₀ (1 : Fin 6).rev ∧
      hH0.eigenvalues₀ (1 : Fin 6).rev < -1 / 2 ∧
      (1 / 25 : ℝ) < hH0.eigenvalues₀ (3 : Fin 6).rev := by
  have hd := dVal_bounds
  let f2 : ℝ → ℝ := fun lam => dVal * lam - dVal - 2 * lam ^ 2 + 4
  let f4 : ℝ → ℝ := fun lam =>
    dVal ^ 2 * lam ^ 2 + dVal ^ 2 * lam - 2 * dVal ^ 2 - dVal * lam ^ 3
      - 5 * dVal * lam ^ 2 + 2 * dVal * lam + 4 * dVal - 2 * lam ^ 4 + 20 * lam ^ 2 - 8
  have hdet0 : ∀ lam : ℝ, ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) = f2 lam * f4 lam / 4 := by
    intro lam
    rw [det_bloch_real]
    have harg1 : (-Real.pi / 3 : ℝ) + Real.pi / 3 = 0 := by ring
    have harg2 : (6 : ℝ) * 0 = 0 := by ring
    rw [harg1, harg2, Real.cos_zero]
    dsimp only [Qx, f2, f4]; ring
  have hf2_cont : Continuous f2 := by fun_prop
  have hf4_cont : Continuous f4 := by fun_prop
  have hr1_ex : ∃ r1 ∈ Set.Ioo (-1 : ℝ) (-1 / 2), f2 r1 = 0 := by
    have h1 : f2 (-1) < 0 := by dsimp only [f2]; nlinarith
    have h2 : 0 < f2 (-1 / 2) := by dsimp only [f2]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2) hf2_cont.continuousOn ⟨h1, h2⟩
  have hr2_ex : ∃ r2 ∈ Set.Ioo (1 : ℝ) 2, f2 r2 = 0 := by
    have h1 : 0 < f2 1 := by dsimp only [f2]; nlinarith
    have h2 : f2 2 < 0 := by dsimp only [f2]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2) hf2_cont.continuousOn ⟨h2, h1⟩
  have hs0_ex : ∃ s0 ∈ Set.Ioo (-3 : ℝ) (-2), f4 s0 = 0 := by
    have h1 : f4 (-3) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 (-2) := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (-3 : ℝ) ≤ -2) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs1_ex : ∃ s1 ∈ Set.Ioo (-1 : ℝ) (-1 / 2), f4 s1 = 0 := by
    have h1 : 0 < f4 (-1) := by dsimp only [f4]; nlinarith
    have h2 : f4 (-1 / 2) < 0 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ -1 / 2) hf4_cont.continuousOn ⟨h2, h1⟩
  have hs2_ex : ∃ s2 ∈ Set.Ioo (1 / 25 : ℝ) 1, f4 s2 = 0 := by
    have h1 : f4 (1 / 25) < 0 := by dsimp only [f4]; nlinarith
    have h2 : 0 < f4 1 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo (by norm_num : (1 / 25 : ℝ) ≤ 1) hf4_cont.continuousOn ⟨h1, h2⟩
  have hs3_ex : ∃ s3 ∈ Set.Ioo (2 : ℝ) 3, f4 s3 = 0 := by
    have h1 : 0 < f4 2 := by dsimp only [f4]; nlinarith
    have h2 : f4 3 < 0 := by dsimp only [f4]; nlinarith
    exact intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3) hf4_cont.continuousOn ⟨h2, h1⟩
  rcases hr1_ex with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_eq⟩
  rcases hr2_ex with ⟨r2, ⟨hr2_lo, hr2_hi⟩, hr2_eq⟩
  rcases hs0_ex with ⟨s0, ⟨hs0_lo, hs0_hi⟩, hs0_eq⟩
  rcases hs1_ex with ⟨s1, ⟨hs1_lo, hs1_hi⟩, hs1_eq⟩
  rcases hs2_ex with ⟨s2, ⟨hs2_lo, hs2_hi⟩, hs2_eq⟩
  rcases hs3_ex with ⟨s3, ⟨hs3_lo, hs3_hi⟩, hs3_eq⟩
  open Polynomial in
  have hf2_fac : ∀ lam : ℝ, f2 lam = -2 * (lam - r1) * (lam - r2) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 2 + C dVal * X + C (4 - dVal) - C (-2) * (X - C r1) * (X - C r2)
    have hdeg : p.natDegree ≤ 1 := by
      have hp_eq : p = C (dVal - 2 * (r1 + r2)) * X + C (4 - dVal + 2 * r1 * r2) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_r1 : p.eval r1 = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hr1_eq; linarith
    have hp_r2 : p.eval r2 = 0 := by
      dsimp only [p]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      dsimp only [f2] at hr2_eq; linarith
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {r1, r2}
      have hS2 : S.card = 2 := Finset.card_pair (by linarith)
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl <;> assumption
      have h2le : 2 ≤ p.roots.card := by
        calc 2 = S.val.card := hS2.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f2]; linarith
  open Polynomial in
  have hf4_fac : ∀ lam : ℝ, f4 lam = -2 * (lam - s0) * (lam - s1) * (lam - s2) * (lam - s3) := by
    let p : Polynomial ℝ :=
      C (-2) * X ^ 4 + C (-dVal) * X ^ 3 + C (dVal ^ 2 - 5 * dVal + 20) * X ^ 2
        + C (dVal ^ 2 + 2 * dVal) * X + C (-2 * dVal ^ 2 + 4 * dVal - 8)
        - C (-2) * (X - C s0) * (X - C s1) * (X - C s2) * (X - C s3)
    have hdeg : p.natDegree ≤ 3 := by
      have hp_eq : p =
          C (-dVal - 2 * (s0 + s1 + s2 + s3)) * X ^ 3
          + C (dVal ^ 2 - 5 * dVal + 20 + 2 * (s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3)) * X ^ 2
          + C (dVal ^ 2 + 2 * dVal - 2 * (s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3)) * X
          + C (-2 * dVal ^ 2 + 4 * dVal - 8 + 2 * s0 * s1 * s2 * s3) := by
        dsimp only [p]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      rw [hp_eq]
      compute_degree!
    have hp_ev : ∀ a, f4 a = 0 → (a = s0 ∨ a = s1 ∨ a = s2 ∨ a = s3) → p.eval a = 0 := by
      intro a ha hmem
      dsimp only [p]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      have hzero : (a - s0) * (a - s1) * (a - s2) * (a - s3) = 0 := by
        rcases hmem with rfl | rfl | rfl | rfl <;> ring
      dsimp only [f4] at ha
      linear_combination ha + 2 * hzero
    have hp0 : p = 0 := by
      by_contra hne
      have hcard := Polynomial.card_roots' p
      let S : Finset ℝ := {s0, s1, s2, s3}
      have hS4 : S.card = 4 := by
        have h01 : s0 ≠ s1 := by linarith
        have h02 : s0 ≠ s2 := by linarith
        have h03 : s0 ≠ s3 := by linarith
        have h12 : s1 ≠ s2 := by linarith
        have h13 : s1 ≠ s3 := by linarith
        have h23 : s2 ≠ s3 := by linarith
        simp [S, h01, h02, h03, h12, h13, h23]
      have hle : S.val ≤ p.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro a ha
        rw [Polynomial.mem_roots hne]
        have ha' : a ∈ S := ha
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha' with rfl | rfl | rfl | rfl
        · exact hp_ev _ hs0_eq (Or.inl rfl)
        · exact hp_ev _ hs1_eq (Or.inr (Or.inl rfl))
        · exact hp_ev _ hs2_eq (Or.inr (Or.inr (Or.inl rfl)))
        · exact hp_ev _ hs3_eq (Or.inr (Or.inr (Or.inr rfl)))
      have h4le : 4 ≤ p.roots.card := by
        calc 4 = S.val.card := hS4.symm
          _ ≤ p.roots.card := Multiset.card_le_card hle
      omega
    intro lam
    have hev := congrArg (fun q : Polynomial ℝ => q.eval lam) hp0
    dsimp only [p] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    dsimp only [f4]; linarith
  let eL : List ℝ :=
    [hH0.eigenvalues₀ (0 : Fin 6).rev, hH0.eigenvalues₀ (1 : Fin 6).rev,
     hH0.eigenvalues₀ (2 : Fin 6).rev, hH0.eigenvalues₀ (3 : Fin 6).rev,
     hH0.eigenvalues₀ (4 : Fin 6).rev, hH0.eigenvalues₀ (5 : Fin 6).rev]
  let rL : List ℝ := [s0, min r1 s1, max r1 s1, s2, r2, s3]
  open Polynomial in
  have hpoly_eq : (eL.map fun a => X - C a).prod = (rL.map fun a => X - C a).prod := by
    apply Polynomial.funext
    intro lam
    simp only [eL, rL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_one]
    have hprod_eq : ∏ i : Fin 6, (hH0.eigenvalues₀ i - lam) =
        (lam - hH0.eigenvalues₀ (0 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (1 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (2 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (3 : Fin 6).rev) *
        ((lam - hH0.eigenvalues₀ (4 : Fin 6).rev) *
         (lam - hH0.eigenvalues₀ (5 : Fin 6).rev))))) := by
      rw [Fin.prod_univ_six]
      change (hH0.eigenvalues₀ 0 - lam) * (hH0.eigenvalues₀ 1 - lam) * (hH0.eigenvalues₀ 2 - lam) *
        (hH0.eigenvalues₀ 3 - lam) * (hH0.eigenvalues₀ 4 - lam) * (hH0.eigenvalues₀ 5 - lam) =
        (lam - hH0.eigenvalues₀ 5) * ((lam - hH0.eigenvalues₀ 4) * ((lam - hH0.eigenvalues₀ 3) *
        ((lam - hH0.eigenvalues₀ 2) * ((lam - hH0.eigenvalues₀ 1) * (lam - hH0.eigenvalues₀ 0)))))
      ring
    have hmin_max : (lam - min r1 s1) * (lam - max r1 s1) = (lam - r1) * (lam - s1) := by
      rcases le_total r1 s1 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    rw [← hprod_eq, hdet0 lam, hf2_fac lam, hf4_fac lam]
    linear_combination (lam - s0) * (lam - s2) * (lam - r2) * (lam - s3) * hmin_max.symm
  have hperm : eL.Perm rL := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((eL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (eL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (eL : Multiset ℝ)
    have h2 : ((rL.map fun a => Polynomial.X - Polynomial.C a).prod).roots = (rL : Multiset ℝ) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C (rL : Multiset ℝ)
    rw [← h1, ← h2, hpoly_eq]
  have he_sorted : eL.Pairwise (· ≤ ·) := by
    have h54 : hH0.eigenvalues₀ 5 ≤ hH0.eigenvalues₀ 4 := hH0.eigenvalues₀_antitone (by decide)
    have h43 : hH0.eigenvalues₀ 4 ≤ hH0.eigenvalues₀ 3 := hH0.eigenvalues₀_antitone (by decide)
    have h32 : hH0.eigenvalues₀ 3 ≤ hH0.eigenvalues₀ 2 := hH0.eigenvalues₀_antitone (by decide)
    have h21 : hH0.eigenvalues₀ 2 ≤ hH0.eigenvalues₀ 1 := hH0.eigenvalues₀_antitone (by decide)
    have h10 : hH0.eigenvalues₀ 1 ≤ hH0.eigenvalues₀ 0 := hH0.eigenvalues₀_antitone (by decide)
    change [hH0.eigenvalues₀ 5, hH0.eigenvalues₀ 4, hH0.eigenvalues₀ 3,
      hH0.eigenvalues₀ 2, hH0.eigenvalues₀ 1, hH0.eigenvalues₀ 0].Pairwise (· ≤ ·)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨h54, le_trans h54 h43, le_trans h54 (le_trans h43 h32),
      le_trans h54 (le_trans h43 (le_trans h32 h21)),
      le_trans h54 (le_trans h43 (le_trans h32 (le_trans h21 h10)))⟩,
      ⟨h43, le_trans h43 h32, le_trans h43 (le_trans h32 h21),
      le_trans h43 (le_trans h32 (le_trans h21 h10))⟩,
      ⟨h32, le_trans h32 h21, le_trans h32 (le_trans h21 h10)⟩,
      ⟨h21, le_trans h21 h10⟩, h10⟩
  have hr_sorted : rL.Pairwise (· ≤ ·) := by
    dsimp only [rL]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
    refine ⟨⟨le_min (by linarith) (by linarith), le_max_of_le_left (by linarith), by linarith, by linarith, by linarith⟩,
      ⟨min_le_max, min_le_of_left_le (by linarith), min_le_of_left_le (by linarith), min_le_of_left_le (by linarith)⟩,
      ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hlist_eq : eL = rL :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) he_sorted hr_sorted
  have he0 : hH0.eigenvalues₀ (0 : Fin 6).rev = s0 := by
    have h := congrArg (fun l => l[0]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he1 : hH0.eigenvalues₀ (1 : Fin 6).rev = min r1 s1 := by
    have h := congrArg (fun l => l[1]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  have he3 : hH0.eigenvalues₀ (3 : Fin 6).rev = s2 := by
    have h := congrArg (fun l => l[3]?) hlist_eq
    dsimp only [eL, rL] at h; injection h
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · rw [he1]; exact lt_min hr1_lo hs1_lo
  · rw [he1]; exact lt_of_le_of_lt (min_le_left _ _) hr1_hi

private lemma blochMat_isHermitian (a b : ℝ) : (blochMat a b).IsHermitian := by
  have realEntry (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  change Matrix.conjTranspose (blochMat a b) = blochMat a b
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [blochMat, Matrix.conjTranspose_apply, realEntry]

private lemma main_separation (k₁ k₂ : ℝ) (j : Fin 6) (hj1 : j ≠ 1) (hj2 : j ≠ 2) :
    (1 / 2 : ℝ) ≤
      |(blochMat_isHermitian k₁ k₂).eigenvalues₀ j.rev -
        (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (1 : Fin 6).rev| := by
  obtain ⟨h0_lt, hμ_lo, hμ_hi, h3_gt⟩ := fermi_eigenvalue_bounds (blochMat_isHermitian (-Real.pi / 3) 0)
  have hband0 : (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev < -2 := by
    by_contra hge
    have hge' : -2 ≤ (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev := not_lt.mp hge
    let g : ℝ → ℝ := fun s =>
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ (0 : Fin 6).rev
    have hg_cont : Continuous g := band_path_continuous k₁ k₂ (0 : Fin 6).rev blochMat_isHermitian
    have hg0 : g 0 = (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (0 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hg1 : g 1 = (blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hmem : (-2 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    have hneg := det_bloch_neg_m2 ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    have hzero : ∏ i : Fin 6,
        ((blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ i - (-2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6).rev) (by dsimp only [g] at hs; linarith)
    linarith
  have hband3 : (1 / 25 : ℝ) < (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev := by
    by_contra hle
    have hle' : (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev ≤ 1 / 25 := not_lt.mp hle
    let g : ℝ → ℝ := fun s =>
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ (3 : Fin 6).rev
    have hg_cont : Continuous g := band_path_continuous k₁ k₂ (3 : Fin 6).rev blochMat_isHermitian
    have hg0 : g 0 = (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (3 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hg1 : g 1 = (blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev := by
      dsimp only [g]; congr 2 <;> ring
    have hmem : (1 / 25 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
    have hneg := det_bloch_neg_p04 ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)
      (blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂))
    have hzero : ∏ i : Fin 6,
        ((blochMat_isHermitian ((1 - s) * (-Real.pi / 3) + s * k₁) (s * k₂)).eigenvalues₀ i - (1 / 25)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 6).rev) (by dsimp only [g] at hs; linarith)
    linarith
  have hband4 : (1 / 25 : ℝ) < (blochMat_isHermitian k₁ k₂).eigenvalues₀ (4 : Fin 6).rev :=
    lt_of_lt_of_le hband3 ((blochMat_isHermitian k₁ k₂).eigenvalues₀_antitone (by decide))
  have hband5 : (1 / 25 : ℝ) < (blochMat_isHermitian k₁ k₂).eigenvalues₀ (5 : Fin 6).rev :=
    lt_of_lt_of_le hband3 ((blochMat_isHermitian k₁ k₂).eigenvalues₀_antitone (by decide))
  fin_cases j
  · change 1 / 2 ≤ |(blochMat_isHermitian k₁ k₂).eigenvalues₀ (0 : Fin 6).rev - (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (1 : Fin 6).rev|
    rw [abs_of_neg (by linarith)]; linarith
  · exact absurd rfl hj1
  · exact absurd rfl hj2
  · change 1 / 2 ≤ |(blochMat_isHermitian k₁ k₂).eigenvalues₀ (3 : Fin 6).rev - (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (1 : Fin 6).rev|
    rw [abs_of_pos (by linarith)]; linarith
  · change 1 / 2 ≤ |(blochMat_isHermitian k₁ k₂).eigenvalues₀ (4 : Fin 6).rev - (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (1 : Fin 6).rev|
    rw [abs_of_pos (by linarith)]; linarith
  · change 1 / 2 ≤ |(blochMat_isHermitian k₁ k₂).eigenvalues₀ (5 : Fin 6).rev - (blochMat_isHermitian (-Real.pi / 3) 0).eigenvalues₀ (1 : Fin 6).rev|
    rw [abs_of_pos (by linarith)]; linarith

theorem wishpool_solution : wishpool_target_prop :=
  ⟨1 / 2, by norm_num, fun k₁ k₂ j hj1 hj2 => main_separation k₁ k₂ j hj1 hj2⟩
