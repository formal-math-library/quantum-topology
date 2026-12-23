import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Holonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart

/-!
# Twists of D-modules compose

The twists by the exponentials of two functions compose to the twist by that of their sum, and the
exponential of a constant does not twist.

## Main definitions

* `ClassicalLanglands.expTwistAddIso`.
* `ClassicalLanglands.expTwistConstantIso`.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

/-- Restriction of scalars along the identity. -/
def restrictScalarsIdIso {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    SheafOfModules.restrictScalars.{u} (𝟙 R) ≅ 𝟭 _ :=
  Iso.refl _

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [NoetherianSpace X.left] (F G : Γ(X.left, ⊤))

theorem expAutomorphism_add : (expAutomorphism G).hom ≫ (expAutomorphism F).hom =
    (expAutomorphism (F + G)).hom :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => RingCat.hom_ext (RingHom.ext fun P =>
    (expConjugation_add F G P).symm)))

theorem expAutomorphism_algebraMap (c : k) :
    (expAutomorphism (algebraMap k Γ(X.left, ⊤) c)).hom = 𝟙 (differentialOperatorSheaf X) :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => RingCat.hom_ext (RingHom.ext fun P =>
    expConjugation_algebraMap c P)))

/-- Twists compose. -/
def expTwistAddIso : expTwist F ⋙ expTwist G ≅ expTwist (F + G) :=
  restrictScalarsCompIso (expAutomorphism G).hom (expAutomorphism F).hom ≪≫
    eqToIso (congrArg SheafOfModules.restrictScalars.{u} (expAutomorphism_add F G))

/-- The exponential of a constant does not twist. -/
def expTwistConstantIso (c : k) : expTwist (algebraMap k Γ(X.left, ⊤) c) ≅ 𝟭 _ :=
  eqToIso (congrArg SheafOfModules.restrictScalars.{u} (expAutomorphism_algebraMap c)) ≪≫
    restrictScalarsIdIso _

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Twists of complexes compose. -/
def derivedExpTwistAddIso :
    (expTwist F).mapDerivedCategory ⋙ (expTwist G).mapDerivedCategory ≅
      (expTwist (F + G)).mapDerivedCategory :=
  haveI : PreservesFiniteLimits (expTwist F ⋙ expTwist G) := comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (expTwist F ⋙ expTwist G) := comp_preservesFiniteColimits _ _
  (Functor.mapDerivedComp (expTwist F) (expTwist G)).symm ≪≫
    NatIso.mapDerived (F := expTwist F ⋙ expTwist G) (expTwistAddIso F G)

/-- The exponential of a constant does not twist complexes. -/
def derivedExpTwistConstantIso (c : k) :
    (expTwist (algebraMap k Γ(X.left, ⊤) c)).mapDerivedCategory ≅ 𝟭 _ :=
  mapDerivedCategoryIdIso (expTwist (algebraMap k Γ(X.left, ⊤) c))
    (expTwistConstantIso c).symm

end ClassicalLanglands

end
