import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Objects that receive nothing from the summands of a direct sum

* `ComplementaryLemmas.isZero_id_of_directSum`: in a linear 2-category an object that is equivalent to a
  direct sum is zero if there are only zero 1-morphisms from the two summands to it.
-/

open CategoryTheory Bicategory Limits HigherFusion

namespace ComplementaryLemmas

/-- In a linear 2-category an object that is equivalent to a direct sum is zero if there are only
zero 1-morphisms from the two summands to it. -/
theorem isZero_id_of_directSum (k : Type*) [Field k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    {p q m : B} (S : BinaryDirectSum p q) (e : Bicategory.Equivalence S.pt m)
    (hp : ∀ f : p ⟶ m, IsZero f) (hq : ∀ f : q ⟶ m, IsZero f) : IsZero (𝟙 m) := by
  have hz : ∀ {x : B} (f : x ⟶ S.pt), IsZero (f ≫ e.hom) → IsZero f := fun f hf =>
    (isZero_comp_left k hf e.inv).of_iso
      ((ρ_ f).symm ≪≫ whiskerLeftIso f e.unit ≪≫ (α_ _ _ _).symm)
  have h₁ := isZero_comp_right k S.π₁ (hz S.ι₁ (hp _))
  have h₂ := isZero_comp_right k S.π₂ (hz S.ι₂ (hq _))
  have h₃ : IsZero S.bicone.pt := (IsZero.iff_id_eq_zero _).2
    (BinaryFan.IsLimit.hom_ext S.isBilimit.isLimit (h₁.eq_of_tgt _ _) (h₂.eq_of_tgt _ _))
  exact (isZero_comp_right k e.inv (isZero_comp_left k (h₃.of_iso S.biconeIso.symm) e.hom)).of_iso
    (e.counit.symm ≪≫ whiskerLeftIso _ (λ_ _).symm)

end ComplementaryLemmas
