import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension.RegularQuotient
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace Polynomial

end Polynomial

namespace Polynomial

/-- Specialisation `R[χ]/(χⁿ - 1) → S[χ]/(χⁿ - 1)` along a ring map `ψ : R →+* S` of the
coefficients. -/
noncomputable def regularQuotientSpecialiseSource {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (n : ℕ) :
    R[X] ⧸ Ideal.span {(X : R[X]) ^ n - 1} →+* S[X] ⧸ Ideal.span {(X : S[X]) ^ n - 1} :=
  Ideal.quotientMap _ (mapRingHom ψ) <| Ideal.span_le.2 <| Set.singleton_subset_iff.2 <|
    Ideal.mem_comap.2 <| by
      rw [map_sub, map_pow, map_one, coe_mapRingHom, map_X]
      exact Ideal.subset_span rfl

/-- Specialisation `R[χ]/(1 + ⋯ + χ^{n-1}) → S[χ]/(1 + ⋯ + χ^{n-1})` along a ring map
`ψ : R →+* S` of the coefficients. -/
noncomputable def regularQuotientSpecialise {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (n : ℕ) : RegularQuotient R n →+* RegularQuotient S n :=
  Ideal.quotientMap _ (mapRingHom ψ) <| Ideal.span_le.2 <| Set.singleton_subset_iff.2 <|
    Ideal.mem_comap.2 <| by
      rw [map_sum]
      simp only [map_pow, coe_mapRingHom, map_X]
      exact Ideal.subset_span rfl

end Polynomial

namespace Polynomial

/-- Over the integral coefficient ring `ℤ[X]` the target `ℤ[X][χ]/(1 + χ)` keeps `2` a non-unit:
the target over an integral ring is not the real one, whose `2` is a unit. The ring `ℤ[X]` is
Mathlib's polynomial ring, used as an integral coefficient ring only; the source prints no
presentation of its ring `R`. -/
theorem regularQuotient_int_polynomial_two_not_isUnit :
    ¬ IsUnit (2 : RegularQuotient ℤ[X] 2) := by
  intro h
  let φ : ℤ[X][X] →+* ℤ := (evalRingHom 0).comp (evalRingHom (-1))
  have hφ : Ideal.span {∑ i ∈ Finset.range 2, (X : ℤ[X][X]) ^ i} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [φ, Finset.sum_range_succ]
  have h2 := h.map (Ideal.Quotient.lift _ φ fun a ha => (RingHom.mem_ker).1 (hφ ha))
  rw [map_ofNat] at h2
  rw [Int.isUnit_iff] at h2
  omega

/-- For a nontrivial commutative ring `R` and `0 < n` the target `R[χ]/(1 + ⋯ + χ^{n-1})` is a
free `R`-module of rank `n - 1`, with basis `1, χ, …, χ^{n-2}`. -/
theorem regularQuotient_free_finrank (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) :
    Module.Free R (RegularQuotient R n) ∧ Module.finrank R (RegularQuotient R n) = n - 1 := by
  have hm : (∑ i ∈ Finset.range n, (X : R[X]) ^ i).Monic := monic_geom_sum_X hn.ne'
  refine ⟨hm.free_quotient, ?_⟩
  have hd : (∑ i ∈ Finset.range n, (X : R[X]) ^ i).natDegree = n - 1 := by
    have h1 := (monic_X_sub_C (1 : R)).natDegree_mul hm
    rw [C_1, mul_geom_sum, ← C_1, natDegree_X_pow_sub_C, natDegree_X_sub_C] at h1
    omega
  rw [← hd]
  exact (AdjoinRoot.powerBasis' hm).finrank

/-- Specialisation of the coefficient ring along any ring map `ψ : R →+* S` commutes with the
quotient maps `R[χ]/(χⁿ - 1) → R[χ]/(1 + ⋯ + χ^{n-1})`. -/
theorem regularQuotientMap_specialise {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (n : ℕ) :
    (regularQuotientMap S n).comp (regularQuotientSpecialiseSource ψ n) =
      (regularQuotientSpecialise ψ n).comp (regularQuotientMap R n) := by
  refine Ideal.Quotient.ringHom_ext ?_
  ext p <;> simp only [RingHom.comp_apply, regularQuotientSpecialiseSource,
    regularQuotientSpecialise, regularQuotientMap, Ideal.quotientMap_mk,
    Ideal.Quotient.factor_mk, coe_mapRingHom, map_X, map_C]

/-- Version over any commutative coefficient ring `R` (rather than `ℝ`) of the earlier statement:
in `R[χ]/(1 + χ + χ²)` the regular element `1 + χ + χ²` vanishes. -/
theorem regularQuotient_three_regular_generic (R : Type*) [CommRing R] :
    (Ideal.Quotient.mk _ (1 + X + X ^ 2) : RegularQuotient R 3) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| Ideal.subset_span <| by
    rw [Set.mem_singleton_iff]
    simp [Finset.sum_range_succ]

/-- Version over any commutative coefficient ring `R` (rather than `ℝ`) of the earlier statement:
`θ` exists for the restriction `R[χ]/(χ³ - 1) → R[χ]/(χ³ - 1)` (identity) with negligible ideal
`(1 + χ + χ²)`, which is not killed by the restriction but sent into the regular ideal. -/
theorem regularQuotientLift_id_generic (R : Type*) [CommRing R]
    (a : R[X] ⧸ Ideal.span {(X : R[X]) ^ 3 - 1}) :
    ∃ h, regularQuotientLift (Ideal.span {Ideal.Quotient.mk _ (1 + X + X ^ 2)}) R 3
      (RingHom.id _) h (Ideal.Quotient.mk _ a) = regularQuotientMap R 3 a := by
  refine ⟨fun b hb => ?_, Ideal.Quotient.lift_mk _ _ _⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [RingHom.id_apply, map_mul, regularQuotientMap, Ideal.Quotient.factor_mk,
    regularQuotient_three_regular_generic, mul_zero]

end Polynomial
