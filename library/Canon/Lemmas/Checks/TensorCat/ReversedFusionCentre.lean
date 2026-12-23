import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittRelation.CenterMop
import Canon.TensorCat.FusionCenter

/-!
# The two conventions for the braiding of a Drinfeld centre

The Drinfeld centre of a monoidal category is braided by its half-braidings or by their inverses,
according to the source. For the property of being braided equivalent to the Drinfeld centre of
some fusion category the choice makes no difference: the centre of `A` with the inverse braiding is
the centre of `A` with its tensor product in the opposite order.

## Main results

* `Checks.ReversedFusionCentre.isFusionCenter_revBraided_drinfeldCenter`: the centre of a fusion
  category with the inverse braiding is the centre of a fusion category.
* `Checks.ReversedFusionCentre.isFusionCenter_iff_exists_revBraided`: `TensorCat.IsFusionCenter` in
  terms of the inverse braidings.
* `Checks.ReversedFusionCentre.isFusionCenter_revBraided_iff`: a braided category is the centre of a
  fusion category exactly when it is one with the inverse braiding.
-/

universe w v u

namespace Checks.ReversedFusionCentre

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k]

attribute [local instance] mopPreadditiveStructure mopLinearStructure in
/-- The Drinfeld centre of a fusion category `A` with the inverse braiding is braided equivalent to
the Drinfeld centre of `A` with the opposite tensor product, again a fusion category. -/
theorem isFusionCenter_revBraided_drinfeldCenter (A : Type (v + 1)) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A] :
    IsFusionCenter k (RevBraided (DrinfeldCenter A)) := by
  have := unmopFunctor_additive A
  have := unmopFunctor_linear A k
  have : (unmopFunctor A).Faithful := (MonoidalOpposite.unmopEquiv A).faithful_functor
  have : MonoidalPreadditive Aᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k Aᴹᵒᵖ := monoidalLinear_mop k
  have : (DrinfeldCenter.revToMop A).IsEquivalence :=
    inferInstanceAs (DrinfeldCenter.mopEquivalence A).functor.IsEquivalence
  have : (DrinfeldCenter.revToMop A).Additive := ⟨fun {X Y f g} => DrinfeldCenter.hom_ext
    ((unmopFunctor A).map_injective (by
      simp only [Functor.map_add]; exact (DrinfeldCenter.forget A).map_add))⟩
  have : (DrinfeldCenter.revToMop A).Linear k := ⟨fun {X Y} f r => DrinfeldCenter.hom_ext
    ((unmopFunctor A).map_injective (by
      simp only [Functor.map_smul]; exact (DrinfeldCenter.forget A).map_smul r f))⟩
  exact ⟨Aᴹᵒᵖ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsFusion.mop k A, DrinfeldCenter.revToMop A, inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance⟩

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

variable {k C} in
/-- If `C` is the Drinfeld centre of a fusion category, so is `C` with the inverse braiding. -/
theorem isFusionCenter_revBraided (h : IsFusionCenter k C) : IsFusionCenter k (RevBraided C) := by
  obtain ⟨A, _, _, _, _, _, _, hA, e⟩ := h
  obtain ⟨B, _, _, _, _, _, _, hB, e'⟩ := isFusionCenter_revBraided_drinfeldCenter k A
  have e₀ : IsBraidedEquivalent k (RevBraided C) (RevBraided (DrinfeldCenter A)) := e.reverse
  exact ⟨B, _, _, _, _, _, _, hB, e₀.trans e'⟩

/-- **The braiding of the centre may be reversed.** A braided category is braided equivalent to the
Drinfeld centre of a fusion category exactly when it is so with the inverse braiding. -/
theorem isFusionCenter_revBraided_iff : IsFusionCenter k (RevBraided C) ↔ IsFusionCenter k C :=
  ⟨isFusionCenter_revBraided (C := RevBraided C), isFusionCenter_revBraided⟩

/-- The property of being braided equivalent to the Drinfeld centre of a fusion category is the same
whether the centres are braided by their half-braidings or by the inverses of these. -/
theorem isFusionCenter_iff_exists_revBraided :
    IsFusionCenter k C ↔
      ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
        IsFusion k A ∧ IsBraidedEquivalent k C (RevBraided (DrinfeldCenter A)) := by
  rw [← isFusionCenter_revBraided_iff]
  constructor
  · rintro ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, hA, e⟩
    exact ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, hA, e.reverse⟩
  · rintro ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, hA, e⟩
    exact ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, hA, e.reverse⟩

end Checks.ReversedFusionCentre
