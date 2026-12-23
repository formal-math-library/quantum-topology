import Canon.Algebra.Module.GradedModule.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open MvPolynomial

namespace HT.Witnesses.Algebra.Module.GradedModule.Basic

/-- The degree grading of `ℤ[x]` (as `MvPolynomial (Fin 1) ℤ`, the variable of weight `1`): the
degree `n` part is the submodule of homogeneous polynomials of degree `n`. -/
noncomputable abbrev polyGrading (n : ℤ) : Submodule ℤ (MvPolynomial (Fin 1) ℤ) :=
  weightedHomogeneousSubmodule ℤ (fun _ : Fin 1 => (1 : ℤ)) n

instance polyGrading_gradedMonoid : SetLike.GradedMonoid polyGrading :=
  WeightedHomogeneousSubmodule.gradedMonoid

/-- The polynomial ring `ℤ[x]`, graded over `ℤ` by degree, as a graded ring: the product of a
homogeneous polynomial of degree `i` and one of degree `j` is homogeneous of degree `i + j`, and
it is associative.
Catalogue: ht-def-graded-ring. -/
@[instance_reducible]
noncomputable def zxRing : DirectSum.GNonUnitalRing (fun n : ℤ => polyGrading n) :=
  { (inferInstance : DirectSum.GNonUnitalNonAssocSemiring (fun n : ℤ => polyGrading n)) with
    mul_assoc := GradedMonoid.GMonoid.mul_assoc }

/-- The polynomial ring `ℤ[x]`, graded by degree, as a graded module over itself (the free graded
`ℤ[x]`-module of rank one): the action is the product of polynomials.
Catalogue: ht-def-graded-module-over-a-graded-ring. -/
@[instance_reducible]
noncomputable def zxMod :
    @DirectSum.GNonUnitalModule ℤ _ (fun n : ℤ => polyGrading n) (fun n : ℤ => polyGrading n)
      _ _ zxRing :=
  letI := zxRing
  { smul := fun {i j} (a : polyGrading i) (b : polyGrading j) =>
      GradedMonoid.GMul.mul (A := fun n : ℤ => polyGrading n) a b
    smul_add := fun a b c =>
      DirectSum.GNonUnitalNonAssocSemiring.mul_add (A := fun n : ℤ => polyGrading n) a b c
    smul_zero := fun a =>
      DirectSum.GNonUnitalNonAssocSemiring.mul_zero (A := fun n : ℤ => polyGrading n) a
    add_smul := fun a b c =>
      DirectSum.GNonUnitalNonAssocSemiring.add_mul (A := fun n : ℤ => polyGrading n) a b c
    zero_smul := fun {i _} b =>
      DirectSum.GNonUnitalNonAssocSemiring.zero_mul (A := fun n : ℤ => polyGrading n) (i := i) b
    mul_smul := fun a b c => DirectSum.GNonUnitalRing.mul_assoc (A := fun n : ℤ => polyGrading n)
      a b c }

/-- The graded ring `zxRing` is nondegenerate: `x · x = x²`, in degree `2`, is nonzero (so `x`,
in degree `1`, is nonzero too). -/
theorem zxRing_X_mul_X_ne_zero :
    letI := zxRing
    GradedMonoid.GMul.mul (A := fun n : ℤ => polyGrading n) (i := 1) (j := 1)
      ⟨X 0, isWeightedHomogeneous_X ℤ _ 0⟩ ⟨X 0, isWeightedHomogeneous_X ℤ _ 0⟩ ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  change (X 0 * X 0 : MvPolynomial (Fin 1) ℤ) = 0 at h'
  exact X_ne_zero 0 (mul_self_eq_zero.mp h')

end HT.Witnesses.Algebra.Module.GradedModule.Basic

