import Canon.AlgebraicGeometry.Perverse.ConstructibleComplex
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.RightDerived
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Exceptional inverse images

The exceptional inverse image `f^!`, right adjoint to the derived direct image with proper
supports, is unique. It exists when the direct image with proper supports has an exact right
adjoint.

## Main results

* `ComplementaryLemmas.nonempty_exceptionalInverseImage_iso`: uniqueness.
* `ComplementaryLemmas.exceptionalInverseImageOfExact`: existence from an exact right adjoint.
-/

universe w u

open CategoryTheory Limits TopCat.Sheaf

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {f : X ⟶ Y}
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- Two derived direct images with proper supports along one map are isomorphic. -/
theorem nonempty_lowerShriek_iso (E E' : ExceptionalInverseImage R f) :
    Nonempty (E.lowerShriek ≅ E'.lowerShriek) :=
  have := E.isRightDerivedFunctor
  have := E'.isRightDerivedFunctor
  ⟨Functor.rightDerivedNatIso _ _ E.α E'.α (HomologicalComplex.quasiIso _ _) (Iso.refl _)⟩

/-- The exceptional inverse image along a map is unique. -/
theorem nonempty_exceptionalInverseImage_iso (E E' : ExceptionalInverseImage R f) :
    Nonempty (E.functor ≅ E'.functor) :=
  let ⟨e⟩ := nonempty_lowerShriek_iso E E'
  ⟨(E.adj.ofNatIsoLeft e).rightAdjointUniq E'.adj⟩

/-- If the direct image with proper supports is exact and has an exact right adjoint, the functor
induced by this right adjoint is the exceptional inverse image. -/
def exceptionalInverseImageOfExact {G : Y.Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf (ModuleCat.{u} R)}
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits (properPushforwardModule R f)] (adj : properPushforwardModule R f ⊣ G) :
    ExceptionalInverseImage R f :=
  have := adj.leftAdjoint_preservesColimits.{0, 0}
  { lowerShriek := (properPushforwardModule R f).mapDerivedCategory
    α := (properPushforwardModule R f).mapDerivedCategoryFactors.inv
    isRightDerivedFunctor := Functor.isRightDerivedFunctor_of_inverts _ _ _
    functor := G.mapDerivedCategory
    adj := adj.mapDerived }

end ComplementaryLemmas
