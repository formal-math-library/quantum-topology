import Canon.Lemmas.InfinityCat.Exchange

/-!
# Mates and right adjoints

The mate of an isomorphism is an isomorphism if the other two sides of the square are identities,
and two right adjoints of the same functor of quasicategories are naturally equivalent.

## Main results

* `ComplementaryLemmas.isIso_mateEquiv_of_eq_id`
* `ComplementaryLemmas.areNaturallyEquivalent_of_adjunction`
-/

universe w v u

open CategoryTheory

namespace ComplementaryLemmas

section Mate

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}

/-- The mate of an isomorphism is an isomorphism if the other two sides of the square are
identities. -/
theorem isIso_mateEquiv_of_eq_id (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₂ : Bicategory.Adjunction l₂ r₂) {g : a ⟶ a} {h : b ⟶ b} (hg : g = 𝟙 a) (hh : h = 𝟙 b)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso α] : IsIso (Bicategory.mateEquiv adj₁ adj₂ α) := by
  subst hg hh
  have e : Bicategory.mateEquiv adj₁ adj₂ α = (ρ_ r₁).hom ≫
      (Bicategory.conjugateIsoEquiv adj₁ adj₂ ((λ_ l₂).symm ≪≫ asIso α ≪≫ ρ_ l₁)).hom ≫
        (λ_ r₂).inv := by
    simp [Bicategory.conjugateIsoEquiv, Bicategory.conjugateEquiv_apply]
  rw [e]
  infer_instance

end Mate

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCat (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Right adjoints of the same functor of quasicategories are naturally equivalent. -/
theorem areNaturallyEquivalent_of_adjunction {C D : SSet.QCat.{u}} {l : C ⟶ D} {f g : D ⟶ C}
    (h : Bicategory.Adjunction l f) (h' : Bicategory.Adjunction l g) :
    InfinityCat.AreNaturallyEquivalent f.hom g.hom := by
  let i : f ≅ g := Bicategory.conjugateIsoEquiv h h' (Iso.refl l)
  exact InfinityCat.areNaturallyEquivalent_of_isIso i.hom (hm := i.isIso_hom)

end ComplementaryLemmas
