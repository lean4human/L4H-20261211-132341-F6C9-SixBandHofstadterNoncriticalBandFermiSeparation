# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniform Fermi-level separation of the noncritical bands in the six-band Hofstadter model

## Original statement

    Consider the Hofstadter model with magnetic flux $\pi/3$. Write $m=d-d_{\mathrm{cr}}$ for the mass parameter, with 
    
    $$
    t=-13+3\sqrt{33},\qquad
    d_{\mathrm{cr}}=\frac{2}{3}\left(4-\frac{4\cdot 2^{2/3}}{t^{1/3}}+(2t)^{1/3}\right).
    $$
    
    At zero mass, put $k=(k_1,k_2)$ and set
    
    $$
    a_j(k_1)=-2\cos\left(k_1-\frac{(j-1)\pi}{3}\right)
    \qquad (j=1,\ldots,6).
    $$
    
    In the lattice basis of the paper, the Bloch Hamiltonian at zero mass is
    
    $$
    H(k;0)=
    \begin{pmatrix}
    a_1+d_{\mathrm{cr}}/2 & -1 & 0 & 0 & 0 & -e^{6ik_2}\\
    -1 & a_2 & -1 & 0 & 0 & 0\\
    0 & -1 & a_3-d_{\mathrm{cr}} & -1 & 0 & 0\\
    0 & 0 & -1 & a_4 & -1 & 0\\
    0 & 0 & 0 & -1 & a_5+d_{\mathrm{cr}}/2 & -1\\
    -e^{-6ik_2} & 0 & 0 & 0 & -1 & a_6
    \end{pmatrix}.
    $$
    
    where $a_j=a_j(k_1)$. Let $\lambda_1(k;0)\le\cdots\le\lambda_6(k;0)$ be its eigenvalues in increasing order, counted with multiplicity. The paper specifies the touching point and its common Fermi energy by
    
    $$
    k_F=(-\pi/3,0),\qquad
    \mu=\lambda_2(k_F;0)=\lambda_3(k_F;0).
    $$
    
    Prove analytically that a single positive lower bound separates all four noncritical bands from the Fermi energy throughout the Brillouin zone $\mathbb B$.
    
    $$
    \exists\,\Delta'>0\quad
    \forall\,k\in\mathbb B\quad
    \forall\,j\in\{1,4,5,6\},\qquad
    \lvert\lambda_j(k;0)-\mu\rvert\ge\Delta'.
    $$

## Source or original work

    Simone Fabbri, Giovanna Marcelli and Alessandro Giuliani (2026). The conductivity matrix at the topological phase transition. Section Three, subsection Two, pages fifteen to seventeen, including the numerical-evidence paragraph immediately before Equation Three dot Ten. Section Two, Assumption Two, item Two, Equation Two dot Eight.

## Definitions and assumptions

    Use the infinite-volume Brillouin zone $\mathbb B=(-\pi,\pi]\times(-\pi/6,\pi/6]$. The Bloch matrix is periodic in $k_1$ and $k_2$ with respective periods $2\pi$ and $\pi/3$, so the displayed bound is equivalent to the same bound for every $k\in\mathbb R^2$. The mass is fixed at $m=0$ and the lower bound is independent of both momentum and band index.
