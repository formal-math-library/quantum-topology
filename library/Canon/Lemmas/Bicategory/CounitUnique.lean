/-
The counit of an adjoint equivalence in a bicategory is determined by its unit.
-/
import Canon.Lemmas.Bicategory.DualityFull
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The counit of an adjoint equivalence is determined by its unit

An adjoint equivalence in a bicategory is made of 1-cells `f : a ⟶ b`, `g : b ⟶ a`, a unit
`η : 𝟙 a ≅ f ≫ g` and a counit `ε : g ≫ f ≅ 𝟙 b` that satisfy the triangle identity. The
triangle identity fixes `f ◁ ε`, and whiskering with `f` is injective on 2-cells, so `ε` is the
only isomorphism that satisfies the triangle identity with `η`.

* `Bicategory.counit_eq_of_leftZigzagIso_eq`: two counits for the same unit are equal.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The counit of an adjoint equivalence is determined by its unit: two isomorphisms that
satisfy the triangle identity with the same unit are equal. -/
theorem counit_eq_of_leftZigzagIso_eq (η : 𝟙 a ≅ f ≫ g) {ε ε' : g ≫ f ≅ 𝟙 b}
    (h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm)
    (h' : leftZigzagIso η ε' = λ_ f ≪≫ (ρ_ f).symm) : ε = ε' := by
  have e := congrArg Iso.hom (h.trans h'.symm)
  rw [leftZigzagIso_hom, leftZigzagIso_hom] at e
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, cancel_epi] at e
  exact Iso.ext (eq_of_whiskerLeft_eq ε e)

end CategoryTheory.Bicategory
