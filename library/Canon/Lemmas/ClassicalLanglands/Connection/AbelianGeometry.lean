import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# Abelian varieties over an algebraically closed field

An abelian variety is smooth and integral; over an algebraically closed field it has only constant
functions and stays integral over a larger algebraically closed field.

## Main results

* `AlgebraicGeometry.IsAbelianVariety.smooth`, `AlgebraicGeometry.IsAbelianVariety.isIntegral`.
* `AlgebraicGeometry.IsAbelianVariety.bijective_appTop`.
* `AlgebraicGeometry.IsAbelianVariety.isIntegral_baseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry.IsAbelianVariety

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
  [IsAbelianVariety A]

/-- An abelian variety is smooth. -/
theorem smooth : Smooth A.hom :=
  have : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  smooth_of_grpObj A.hom

/-- An abelian variety is integral. -/
theorem isIntegral : IsIntegral A.left := by
  have := smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth A.hom)

variable [IsAlgClosed k]

/-- An abelian variety over an algebraically closed field has only constant functions. -/
theorem bijective_appTop : Function.Bijective A.hom.appTop :=
  have := isIntegral A
  bijective_appTop_of_universallyClosed A.hom

/-- An abelian variety stays integral over a larger algebraically closed field. -/
theorem isIntegral_baseChange {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] :
    IsIntegral (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left := by
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  have := smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have : ConnectedSpace T.left :=
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of K)))
  have hsm : Smooth (snd A T).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback A.hom T.hom)
      inferInstance
  have : Smooth (show (A ⊗ T).left ⟶ Spec (CommRingCat.of K) from (snd A T).left) := hsm
  have : IsLocallyNoetherian T.left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have := LocallyOfFiniteType.isLocallyNoetherian (snd A T).left
  have : ConnectedSpace (A ⊗ T).left := connectedSpace_pullback_of_isAlgClosed A.hom T.hom
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth
      (show (A ⊗ T).left ⟶ Spec (CommRingCat.of K) from (snd A T).left))

end AlgebraicGeometry.IsAbelianVariety

end
