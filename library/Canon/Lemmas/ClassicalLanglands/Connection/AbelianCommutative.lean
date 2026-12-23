import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Abelian varieties are commutative

An abelian variety over an algebraically closed field has an integral square, so its group law
is commutative by rigidity.

## Main results

* `AlgebraicGeometry.IsAbelianVariety.isCommMonObj`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.IsAbelianVariety

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
  [IsAbelianVariety A]

/-- An abelian variety over an algebraically closed field is commutative. -/
theorem isCommMonObj : IsCommMonObj A :=
  have := smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have : IsIntegral (A ⊗ A).left := isIntegral_pullback_of_smooth A.hom A.hom
  isCommMonObj_of_isProper_of_isIntegral_tensorObj_of_isAlgClosed A

end AlgebraicGeometry.IsAbelianVariety

end
