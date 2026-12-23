import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.Monoidal
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.SymmetricMonoidal

/-!
# The monoidal ∞-category of cofibrant objects

In a closed monoidal model category with cofibrant unit the cofibrant objects are closed under
tensor products, so they form a monoidal ∞-category, and a symmetric monoidal one if the tensor
product is symmetric.

## Main results

* `ComplementaryLemmas.OperatorNerve.isMonoidalInfinityCategory_cofibrantPlanarProj`
* `ComplementaryLemmas.OperatorNerve.isSymmetricMonoidalInfinityCategory_cofibrantProj`
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite HomotopicalAlgebra SSet

namespace ComplementaryLemmas.OperatorNerve

variable (M : Type u) [Category.{v} M] [MonoidalCategory M] [ModelCategory M]
  [MonoidalModelCategory M] [MonoidalClosed M] [IsCofibrant (𝟙_ M)]

/-- The cofibrant objects are closed under tensor products. -/
theorem isMonoidal_isCofibrant (h : ∀ Y : M, Nonempty (IsInitial ((⊥_ M) ⊗ Y))) :
    ObjectProperty.IsMonoidal fun X : M => IsCofibrant X where
  prop_unit := inferInstance
  prop_tensor X Y _ _ := by
    have hX : IsInitial (X ⊗ ⊥_ M) := initialIsInitial.isInitialObj (tensorLeft X)
    have hP : IsInitial (Arrow.mk (initial.to X) □ Arrow.mk (initial.to Y)).left :=
      IsInitial.ofUniqueHom
        (fun Z => pushout.desc (hX.to Z) ((h Y).some.to Z) ((h _).some.hom_ext _ _))
        fun Z m => pushout.hom_ext (hX.hom_ext _ _) ((h Y).some.hom_ext _ _)
    rw [isCofibrant_iff_of_isInitial _ hP]
    exact (MonoidalModelCategory.isLeftQuillenBifunctor_tensor (initial.to X) (initial.to Y)
      inferInstance inferInstance).1

/-- **The cofibrant objects of a monoidal model category** form a monoidal ∞-category. -/
theorem isMonoidalInfinityCategory_cofibrantPlanarProj [MonoidalClosed Mᴹᵒᵖ] :
    IsMonoidalInfinityCategory (cofibrantPlanarProj M) :=
  have : (mopFunctor M).IsEquivalence := (mopEquiv M).isEquivalence_functor
  have : (unmopFunctor M).IsEquivalence := (mopEquiv M).isEquivalence_inverse
  have := isMonoidal_isCofibrant M fun Y => ⟨((initialIsInitial.isInitialObj
    (mopFunctor M)).isInitialObj (tensorLeft (mop Y))).isInitialObj (unmopFunctor M)⟩
  Planar.isMonoidalInfinityCategory fun X : M => IsCofibrant X

/-- **The cofibrant objects of a symmetric monoidal model category** form a symmetric monoidal
∞-category. -/
theorem isSymmetricMonoidalInfinityCategory_cofibrantProj [SymmetricCategory M] :
    IsSymmetricMonoidalInfinityCategory (cofibrantProj M) :=
  have := isMonoidal_isCofibrant M fun Y =>
    ⟨(initialIsInitial.isInitialObj (tensorLeft Y)).ofIso (β_ Y (⊥_ M))⟩
  isSymmetricMonoidalInfinityCategory_families fun X : M => IsCofibrant X

end ComplementaryLemmas.OperatorNerve
