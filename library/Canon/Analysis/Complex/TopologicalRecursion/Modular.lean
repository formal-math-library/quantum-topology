import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.SymplecticGroup

open Matrix

noncomputable section

namespace SymplecticGroup

variable {g : ℕ}

/-- `δ_{AA''}`: the coefficients of the new `A''`-cycles in the old `A`-cycles, the upper-left
block of the modular matrix, over `ℂ`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def deltaAA (M : symplecticGroup (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁.map (Int.cast)

/-- `δ_{AB''}`: the coefficients of the new `B''`-cycles in the old `A`-cycles, the upper-right
block of the modular matrix, over `ℂ`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def deltaAB (M : symplecticGroup (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂.map (Int.cast)

/-- `δ_{BA''}`: the coefficients of the new `A''`-cycles in the old `B`-cycles, the lower-left
block of the modular matrix, over `ℂ`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def deltaBA (M : symplecticGroup (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁.map (Int.cast)

/-- `δ_{BB''}`: the coefficients of the new `B''`-cycles in the old `B`-cycles, the lower-right
block of the modular matrix, over `ℂ`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def deltaBB (M : symplecticGroup (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂.map (Int.cast)

/-- The new cycle basis `(A'', B'') = M⁻¹ (A, B)` obtained from the cycles `e` (`e (inl i) = A_i`,
`e (inr i) = B_i`, in any abelian group `H`, e.g. `H₁(Σ, ℤ)`): `A'' = δ_{BB''}ᵗ A - δ_{AB''}ᵗ B`,
`B'' = -δ_{BA''}ᵗ A + δ_{AA''}ᵗ B`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def changeOfCycles (M : symplecticGroup (Fin g) ℤ) {H : Type*} [AddCommGroup H]
    (e : Fin g ⊕ Fin g → H) : Fin g ⊕ Fin g → H :=
  fun k => ∑ l, ((M⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) k l
    • e l

/-- The transformation matrix of the Abel map, `J = (δ_{BB''} - τ δ_{AB''})⁻¹`, so that the
forms normalised on the new `A''`-cycles are `du'' = J du`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def abelFactor (τ : Matrix (Fin g) (Fin g) ℂ) (M : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (deltaBB M - τ * deltaAB M)⁻¹

/-- The transformed holomorphic forms `du''_i = Σ_j J_{ij} du_j` (each form against a fixed
coordinate), the Abel map of the new basis.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def modularForms {X : Type*} (τ : Matrix (Fin g) (Fin g) ℂ) (M : symplecticGroup (Fin g) ℤ)
    (du : Fin g → X → ℂ) : Fin g → X → ℂ :=
  fun i p => ∑ j, abelFactor τ M i j * du j p

/-- The period matrix of the new basis, `τ'' = (δ_{BB''} - τ δ_{AB''})⁻¹ (-δ_{BA''} + τ δ_{AA''})`.
See more: eynard-orantin-topological-recursion, §6.2, unnumbered (Eq. 6-4)-(6-6).
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
def modularPeriodMatrix (τ : Matrix (Fin g) (Fin g) ℂ) (M : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g) (Fin g) ℂ :=
  abelFactor τ M * (-deltaBA M + τ * deltaAA M)

/-- The symmetric matrix `κ̂ = δ_{AB''} (δ_{BB''} - τ δ_{AB''})⁻¹ = δ_{AB''} J` induced by a
modular transformation; it equals `(δ_{BB''} δ_{AB''}⁻¹ - τ)⁻¹` when `δ_{AB''}` is invertible and
is `0` when `δ_{AB''} = 0` (the `A`-cycles span the same lattice as the `A''`-cycles).
See more: eynard-orantin-topological-recursion, Eq. (6-7).
Catalogue: qt-def-the-matrix-induced-by-a-modular-transformation. -/
def kappaHat (τ : Matrix (Fin g) (Fin g) ℂ) (M : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g) (Fin g) ℂ :=
  deltaAB M * abelFactor τ M

end SymplecticGroup
