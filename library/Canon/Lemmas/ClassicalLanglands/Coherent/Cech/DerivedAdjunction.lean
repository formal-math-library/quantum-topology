import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.FlatPullback
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived direct image is right adjoint to inverse image along a flat morphism

For a flat quasi-compact quasi-separated morphism `f : X ⟶ Y` and a finite cover of `X` as for
the derived direct image, the derived direct image is right adjoint to the inverse image on
derived categories of quasi-coherent modules.

## Main results

* `Scheme.Modules.derivedPushforwardAdjunction`
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [Flat f]

instance : PreservesFiniteLimits (qcPullback f) := by
  have := preservesHomology_qcPullback f
  exact Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (qcPullback f) := by
  have := preservesHomology_qcPullback f
  exact Functor.preservesFiniteColimits_of_preservesHomology _

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

/-- **Derived adjunction**: for a cover, inverse image along a flat morphism is left adjoint to
the derived direct image. -/
def derivedPushforwardAdjunction (hU : ⨆ i, U i = ⊤) :
    (qcPullback f).mapDerivedCategory ⊣ derivedPushforward f U hUf :=
  let W (Z : Scheme.{u}) := HomologicalComplex.quasiIso (qcProp Z).FullSubcategory (.up ℤ)
  let α := (qcPullback f).mapDerivedCategoryFactors
  let β := derivedPushforwardUnit f U hUf
  have : (qcPullback f).mapDerivedCategory.IsLeftDerivedFunctor α.hom (W Y) :=
    Functor.isLeftDerivedFunctor_of_inverts (W Y) _ α
  have : (derivedPushforward f U hUf).IsRightDerivedFunctor β (W X) :=
    isRightDerivedFunctor_derivedPushforward f U hUf hU
  have : ((qcPullback f).mapDerivedCategory ⋙ derivedPushforward f U hUf).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom _) (W Y) :=
    Functor.isLeftDerivedFunctor_of_inverts (W Y) _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _)
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback f).mapDerivedCategory
  (qcPullbackPushforwardAdjunction f).mapComplexes.derived (W Y) (W X) α.hom β

end AlgebraicGeometry.Scheme.Modules
