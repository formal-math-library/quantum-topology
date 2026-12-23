/-
Sections adapted to a contact submanifold of a Euclidean space.
-/
import Canon.Lemmas.ContactOpenBook.Ambient

/-!
# Adapted sections

The output of the estimates and the input of the topology: a function `S` with regular positive
zeros on the manifold and a positive function `H` such that the Reeb field of `a / H` turns the
argument of `S` forward at a rate bounded below.

* `ContactOpenBook.Ambient.IsAdaptedSection A S H`: these conditions.
-/

open scoped ContDiff ComplexConjugate
open Set

noncomputable section

namespace ContactOpenBook.Ambient

variable {N : ℕ}

/-- The function `S` has a zero on the manifold, its zeros there are regular and positive on the
contact planes, and the Reeb field of `a / H` turns its argument forward: this is the value at
`(e₁, e₂, R)` of the frame formula `H dS(R) - dH(e₂) dS(e₁) + dH(e₁) dS(e₂)`. -/
structure IsAdaptedSection (A : Ambient N) (S : EuclideanSpace ℝ (Fin N) → ℂ)
    (H : EuclideanSpace ℝ (Fin N) → ℝ) : Prop where
  /-- The section is smooth. -/
  contDiff : ContDiff ℝ ∞ S
  /-- The function is smooth near the manifold. -/
  exists_contDiffOn : ∃ V, IsOpen V ∧ A.carrier ⊆ V ∧ V ⊆ A.dom ∧ ContDiffOn ℝ ∞ H V
  /-- The function is positive. -/
  pos : ∀ y ∈ A.carrier, 0 < H y
  /-- The section has a zero on the manifold. -/
  exists_zero : ∃ y ∈ A.carrier, S y = 0
  /-- The zeros are regular and positive. -/
  regular : ∀ y ∈ A.carrier, S y = 0 → 0 < A.pairing y (fderiv ℝ S y)
  /-- The argument turns forward. -/
  turns : ∃ c > 0, ∀ y ∈ A.carrier, ∀ e₁ e₂, A.IsFrame y e₁ e₂ →
    c * ‖S y‖ ^ 2 ≤ (conj (S y) * (H y • fderiv ℝ S y (A.reeb y) -
      fderiv ℝ H y e₂ • fderiv ℝ S y e₁ + fderiv ℝ H y e₁ • fderiv ℝ S y e₂)).im

end ContactOpenBook.Ambient
