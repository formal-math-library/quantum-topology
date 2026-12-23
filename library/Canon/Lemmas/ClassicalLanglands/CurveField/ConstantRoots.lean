/-
Endomorphisms of a vector bundle on a curve have constant eigenvalues.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.SelfDual
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Endomorphisms of a bundle on a curve

The characteristic polynomial of an endomorphism of a vector bundle on a curve has constant
coefficients, so the generic fibre is the sum of generalised eigenspaces with constant eigenvalues.

## Main results

* `CurveField.exists_map_eq_charpoly`: the characteristic polynomial is constant.
* `CurveField.iSup_maxGenEigenspace_eq_top`: the generalised eigenspaces span.
* `CurveField.exists_isIdempotentElem_aeval_mul`: the projection along the generalised kernel is a
  polynomial with constant coefficients.
-/

open AlgebraicSet Module Polynomial

namespace Module.End

/-- The generalised eigenspaces of an operator span if its characteristic polynomial splits. -/
theorem iSup_maxGenEigenspace_eq_top_of_splits {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : End K V} (h : T.charpoly.Splits) :
    ⨆ μ, T.maxGenEigenspace μ = ⊤ := by
  classical
  have key (s : Finset K) (n : K → ℕ) :
      LinearMap.ker (aeval T (∏ a ∈ s, (X - C a) ^ n a)) ≤ ⨆ μ, T.maxGenEigenspace μ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one]
      exact fun v hv => (show v = 0 from hv) ▸ zero_mem _
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T
        (IsCoprime.prod_right fun b hb => (isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 (ne_of_mem_of_not_mem hb ha).symm).isUnit).pow)]
      refine sup_le (fun v hv => le_iSup T.maxGenEigenspace a ?_) ih
      rw [mem_maxGenEigenspace]
      refine ⟨n a, ?_⟩
      simpa [Algebra.algebraMap_eq_smul_one] using hv
  have h1 := h.eq_prod_roots_of_monic T.charpoly_monic
  rw [Finset.prod_multiset_map_count] at h1
  have h2 := key T.charpoly.roots.toFinset fun a => T.charpoly.roots.count a
  rwa [← h1, LinearMap.aeval_self_charpoly, LinearMap.ker_zero, top_le_iff] at h2

end Module.End

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V} {T : End K V}

/-- A subspace stable under an operator is stable under its polynomials. -/
theorem aeval_apply_mem {M : Submodule k V} (hT : ∀ v ∈ M, T v ∈ M) (p : k[X]) {v : V}
    (hv : v ∈ M) : aeval T p v ∈ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial, End.mul_apply, algebraMap_end_apply, End.pow_apply]
    exact M.smul_mem c (Set.MapsTo.iterate (s := (M : Set V)) (f := T) hT n hv)

variable [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]

/-- **The characteristic polynomial of an endomorphism of a bundle is constant.** -/
theorem exists_map_eq_charpoly (hL : IsLatticeFamily L) (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) :
    ∃ p : k[X], p.map (algebraMap k K) = T.charpoly := by
  refine (lifts_iff_coeff_lifts _).2 fun n => ?_
  suffices h : T.charpoly.coeff n ∈ H0 (regular : Place k K → Submodule k K) by
    rw [H0_regular, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩
  refine mem_H0.2 fun x => ?_
  obtain ⟨b, hb⟩ := hL.exists_basis x
  have h1 (i j) : LinearMap.toMatrix b b T i j ∈ x.ring := by
    rw [LinearMap.toMatrix_apply]
    exact mem_basisLattice.1 (hb ▸ hT x _ (hb ▸ self_mem_basisLattice b x j)) i
  have h2 : (LinearMap.toMatrix b b T).charpoly = _ :=
    Matrix.charpoly_map (Matrix.of fun i j => (⟨_, h1 i j⟩ : x.ring)) x.ring.subtype
  rw [← LinearMap.charpoly_toMatrix T b, h2, coeff_map]
  exact Subtype.coe_prop _

/-- **The generalised eigenspaces of an endomorphism of a bundle span.** -/
theorem iSup_maxGenEigenspace_eq_top (hL : IsLatticeFamily L) (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) :
    ⨆ μ, T.maxGenEigenspace μ = ⊤ := by
  obtain ⟨p, hp⟩ := exists_map_eq_charpoly hL hT
  exact End.iSup_maxGenEigenspace_eq_top_of_splits (hp ▸ (IsAlgClosed.splits p).map _)

/-- The projection along the generalised kernel is a polynomial with constant coefficients. -/
theorem exists_isIdempotentElem_aeval_mul (hL : IsLatticeFamily L)
    (hT : ∀ x, ∀ v ∈ L x, T v ∈ L x) :
    ∃ r : k[X], IsIdempotentElem (aeval T r * T) ∧
      LinearMap.ker (aeval T r * T) = T.maxGenEigenspace 0 := by
  obtain ⟨p, hp⟩ := exists_map_eq_charpoly hL hT
  have hp0 : p ≠ 0 := fun h => T.charpoly_monic.ne_zero (by rw [← hp, h, Polynomial.map_zero])
  have hpT : aeval T p = 0 := by rw [← aeval_map_algebraMap K, hp, LinearMap.aeval_self_charpoly]
  obtain ⟨q, hq, hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [C_0, sub_zero] at hq hq'
  set e := rootMultiplicity 0 p
  have hc : IsCoprime (X : k[X]) q := irreducible_X.coprime_iff_not_dvd.2 hq'
  obtain ⟨a, b, hab⟩ := hc.pow_left (m := e + 1)
  have h1 : aeval T (a * X ^ e) * T = aeval T (a * X ^ (e + 1)) := by
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X]
  have h2 : IsIdempotentElem (aeval T (a * X ^ (e + 1))) := by
    have h3 : a * X ^ (e + 1) * (a * X ^ (e + 1)) = a * X ^ (e + 1) - a * b * X * p := by
      rw [hq]
      linear_combination (a * X ^ (e + 1)) * hab
    rw [IsIdempotentElem, ← map_mul, h3, map_sub, map_mul _ _ p, hpT, mul_zero, sub_zero]
  refine ⟨a * X ^ e, h1 ▸ h2, Submodule.ext fun v => ?_⟩
  rw [End.mem_maxGenEigenspace, zero_smul, sub_zero, h1, LinearMap.mem_ker]
  refine ⟨fun hv => ⟨e, ?_⟩, fun ⟨m, hm⟩ => ?_⟩
  · have h3 : (X : k[X]) ^ e = X ^ e * (a * X ^ (e + 1)) + b * p := by
      rw [hq]
      linear_combination -(X : k[X]) ^ e * hab
    rw [← aeval_X (R := k) T, ← map_pow, h3, map_add, map_mul, map_mul _ _ p, hpT, mul_zero,
      add_zero, End.mul_apply, hv, map_zero]
  · have h3 : (a * X ^ (e + 1)) ^ (m + 1) = a ^ (m + 1) * X ^ (e * (m + 1) + 1) * X ^ m := by ring
    rw [← h2.pow_succ_eq m, ← map_pow, h3, map_mul _ _ (X ^ m), map_pow _ X, aeval_X,
      End.mul_apply, hm, map_zero]

end CurveField
