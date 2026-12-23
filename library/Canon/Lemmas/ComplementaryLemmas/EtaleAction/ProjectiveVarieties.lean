import Canon.AlgebraicGeometry.Variety.Geometric
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Projective varieties are proper
-/

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

noncomputable section

namespace ComplementaryLemmas.CountableVarieties

variable (K : Type u) [Field K] (N : ℕ)

/-- The grading of the polynomial ring by the degree. -/
abbrev gradedAlgebra : GradedAlgebra (homogeneousSubmodule (Fin (N + 1)) K) :=
  MvPolynomial.gradedAlgebra

attribute [local instance] gradedAlgebra

/-- The field `K`, the constants and the polynomial ring form a tower. -/
theorem isScalarTower_zero :
    IsScalarTower K (homogeneousSubmodule (Fin (N + 1)) K 0) (MvPolynomial (Fin (N + 1)) K) :=
  ⟨fun k a p => smul_mul_assoc k a.1 p⟩

/-- The polynomial ring is of finite type over the constants. -/
theorem finiteType_zero :
    Algebra.FiniteType (homogeneousSubmodule (Fin (N + 1)) K 0) (MvPolynomial (Fin (N + 1)) K) :=
  have := isScalarTower_zero K N
  Algebra.FiniteType.of_restrictScalars_finiteType K _ _

/-- The polynomials of degree `0` are the constants. -/
theorem algebraMap_zero_surjective :
    Function.Surjective (algebraMap K (homogeneousSubmodule (Fin (N + 1)) K 0)) := fun a =>
  ⟨coeff 0 a.1, Subtype.ext (totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 ((mem_homogeneousSubmodule 0 a.1).1 a.2).totalDegree_le)).symm⟩

/-- The structure morphism of `ℙ^N`. -/
def projectiveSpaceHom : Proj (homogeneousSubmodule (Fin (N + 1)) K) ⟶ Spec (.of K) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K _))

/-- Projective space is proper. -/
theorem isProper_projectiveSpaceHom : IsProper (projectiveSpaceHom K N) := by
  have := finiteType_zero K N
  have : IsIso (CommRingCat.ofHom (algebraMap K (homogeneousSubmodule (Fin (N + 1)) K 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun _ _ h => C_injective _ _ (congrArg Subtype.val h), algebraMap_zero_surjective K N⟩
  unfold projectiveSpaceHom
  infer_instance

variable {K} in
/-- A projective variety is proper. -/
theorem isProper_of_isProjectiveVariety {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K))
    [hg : g.IsProjectiveVariety] : IsProper g := by
  obtain ⟨N, i, hi, h⟩ := hg.exists_isClosedImmersion
  have := isProper_projectiveSpaceHom K N
  rw [← h]
  exact inferInstanceAs (IsProper (i ≫ projectiveSpaceHom K N))

end ComplementaryLemmas.CountableVarieties
