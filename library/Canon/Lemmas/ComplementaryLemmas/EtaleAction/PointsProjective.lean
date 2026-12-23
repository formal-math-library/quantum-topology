import Canon.AlgebraicGeometry.Variety.Geometric
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Finite algebras give projective varieties

The spectrum of a finite algebra over a field is a closed subscheme of a projective space: its
coordinates are `1` and generators of the algebra.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

noncomputable section

namespace ComplementaryLemmas.PointsProjective

variable (K : Type u) {E : Type u} [Field K] [CommRing E] [Algebra K E] {N : ℕ} (a : Fin N → E)

/-- The grading of the polynomial ring by the degree. -/
local instance gradedAlgebra : GradedAlgebra (homogeneousSubmodule (Fin (N + 1)) K) :=
  MvPolynomial.gradedAlgebra

/-- The variables have degree `1`. -/
theorem X_mem (i : Fin (N + 1)) : X i ∈ homogeneousSubmodule (Fin (N + 1)) K 1 :=
  isHomogeneous_X K i

/-- The first coordinate is a unit of `E`. -/
theorem isUnit_aeval_X :
    IsUnit ((aeval (R := K) (Fin.cons 1 a : Fin (N + 1) → E)).toRingHom (X 0)) := by
  simp

/-- The homomorphism from the coordinate ring of the chart `x₀ ≠ 0` of `ℙ^N` to `E` that takes
`xᵢ₊₁/x₀` to `aᵢ`. -/
def chartHom : Away (homogeneousSubmodule (Fin (N + 1)) K) (X 0) →+* E :=
  (IsLocalization.Away.lift (S := Localization.Away (X 0 : MvPolynomial (Fin (N + 1)) K)) (X 0)
    (isUnit_aeval_X K a)).comp (algebraMap _ _)

/-- The value of `chartHom` at `p/x₀ⁿ`. -/
theorem chartHom_mk (n : ℕ) (p : MvPolynomial (Fin (N + 1)) K)
    (hp : p ∈ homogeneousSubmodule (Fin (N + 1)) K (n • 1)) :
    chartHom K a (Away.mk _ (X_mem K 0) n p hp) = aeval (Fin.cons 1 a : Fin (N + 1) → E) p := by
  change IsLocalization.Away.lift (X 0) (isUnit_aeval_X K a) (Localization.mk p
    (⟨X 0 ^ n, n, rfl⟩ : Submonoid.powers (X 0 : MvPolynomial (Fin (N + 1)) K))) = _
  rw [Localization.mk_eq_mk'_apply]
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  simp

/-- If the `aᵢ` generate `E`, then `chartHom` is surjective. -/
theorem chartHom_surjective (ha : Function.Surjective (aeval (R := K) a)) :
    Function.Surjective (chartHom K a) := by
  intro e
  obtain ⟨p, rfl⟩ := ha e
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨_, (chartHom_mk K a 0 (C c) (isHomogeneous_C _ c)).trans (by simp)⟩
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨x, hx⟩ := hp
    refine ⟨x * Away.mk _ (X_mem K 0) 1 (X i.succ) (X_mem K i.succ), ?_⟩
    rw [map_mul, hx, chartHom_mk]
    simp

variable (E) in
/-- The spectrum of a finite algebra over a field is a projective variety. -/
theorem isProjectiveVariety [Module.Finite K E] :
    (Spec.map (CommRingCat.ofHom (algebraMap K E))).IsProjectiveVariety := by
  obtain ⟨N, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType K E)
  obtain ⟨a, rfl⟩ : ∃ a, aeval a = f := ⟨_, (aeval_unique f).symm⟩
  let i : Spec (.of E) ⟶ Proj (homogeneousSubmodule (Fin (N + 1)) K) :=
    Spec.map (CommRingCat.ofHom (chartHom K a)) ≫ Proj.awayι _ (X 0) (X_mem K 0) one_pos
  have hi : i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K _)) =
      Spec.map (CommRingCat.ofHom (algebraMap K E)) := by
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg _ (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    exact (chartHom_mk K a 0 (C c) (isHomogeneous_C _ c)).trans (by simp)
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K E))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartHom K a))) :=
    IsClosedImmersion.spec_of_surjective _ (chartHom_surjective K a hf)
  have hclosed : IsClosedImmersion i := by
    rw [← hi] at hfin
    exact (IsClosedImmersion.iff_isFinite_and_mono i).2 ⟨.of_comp i
      (Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K _))), inferInstance⟩
  exact { exists_isClosedImmersion := ⟨N, i, hclosed, hi⟩ }

end ComplementaryLemmas.PointsProjective
