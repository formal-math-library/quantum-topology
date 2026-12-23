/-
Local rings of smooth algebras of relative dimension one at their maximal ideals.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Points of a smooth algebra of relative dimension one

Let `A` be an algebra over an algebraically closed field `k` which is standard smooth of relative
dimension one, and `R` its local ring at a maximal ideal. The residue field of `R` is `k`, the
module `Ω[R⁄k]` is free on one generator, and `R` is a discrete valuation ring.

## Main results

* `exists_sub_algebraMap_mem_maximalIdeal`: the residue field is the field of constants.
* `nonempty_unique_basis_kaehlerDifferential_localization`: `Ω[R⁄k]` has a basis of one element.
* `isDiscreteValuationRing_localization`: `R` is a discrete valuation ring.
-/

universe u v w

open IsLocalRing KaehlerDifferential

namespace ClassicalLanglands.CurveBridge

variable (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
  (R : Type w) [CommRing R] [Algebra A R] [Algebra k R] [IsScalarTower k A R]
  [IsLocalization.AtPrime R m]

include m

/-- Each element of the local ring at a maximal ideal of an algebra of finite type over an
algebraically closed field is a constant modulo the maximal ideal. -/
theorem exists_sub_algebraMap_mem_maximalIdeal [IsLocalRing R] (r : R) :
    ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2
  have hconst (a : A) :
      ∃ c : k, algebraMap A R a - algebraMap k R c ∈ maximalIdeal R := by
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk m a)
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply k A R, ← map_sub,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R m]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc]
    exact sub_self _
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl r
  obtain ⟨c, hc⟩ := hconst a
  obtain ⟨d, hd⟩ := hconst s
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, IsLocalization.AtPrime.to_map_mem_maximal_iff R m] at hd
    exact s.2 hd
  refine ⟨c * d⁻¹, ?_⟩
  have hu : IsUnit (algebraMap A R s) := IsLocalization.map_units R s
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, mul_sub, IsLocalization.mk'_spec',
    show algebraMap A R a - algebraMap A R s * algebraMap k R (c * d⁻¹) =
      (algebraMap A R a - algebraMap k R c) -
        (algebraMap A R s - algebraMap k R d) * algebraMap k R (c * d⁻¹) by
      rw [sub_mul, ← map_mul, mul_left_comm, mul_inv_cancel₀ hd0, mul_one]; ring]
  exact sub_mem hc (Ideal.mul_mem_right _ _ hd)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The differentials of the local ring of a standard smooth algebra of relative dimension one
have a basis of one element. -/
theorem nonempty_unique_basis_kaehlerDifferential_localization
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A] :
    Nonempty (Module.Basis Unit R Ω[R⁄k]) := by
  have : Nontrivial A := ⟨⟨0, 1, fun h ↦ (inferInstance : m.IsMaximal).ne_top
    ((Ideal.eq_top_iff_one m).mpr (h ▸ m.zero_mem))⟩⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := A)
  let b := Classical.choice (Module.Free.exists_basis (R := A) (M := Ω[A⁄k]))
  have hrank := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := A) 1
  rw [← b.2.mk_eq_rank'', Nat.cast_one, Cardinal.eq_one_iff_unique] at hrank
  have := hrank.1
  let _ : Unique b.1 := uniqueOfSubsingleton (Classical.choice hrank.2)
  exact ⟨((b.2.reindex (Equiv.equivPUnit _)).ofIsLocalizedModule R m.primeCompl
    (KaehlerDifferential.map k k A R))⟩

/-- The local ring at a maximal ideal of a standard smooth algebra of relative dimension one over
an algebraically closed field is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    [IsDomain R] : IsDiscreteValuationRing R := by
  have := IsLocalization.AtPrime.isLocalRing R m
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  obtain ⟨b⟩ := nonempty_unique_basis_kaehlerDifferential_localization k m R
  have hspan : Submodule.span R (Set.range (D k R)) = ⊤ := span_range_derivation k R
  choose c hc using exists_sub_algebraMap_mem_maximalIdeal k m R
  have huniq {r : R} {d : k} (hr : r - algebraMap k R d ∈ maximalIdeal R) : c r = d := by
    by_contra h
    refine (mem_maximalIdeal _).mp (show algebraMap k R (c r - d) ∈ maximalIdeal R from ?_)
      ((Ne.isUnit (sub_ne_zero.mpr h)).map (algebraMap k R))
    convert sub_mem hr (hc r) using 1
    rw [map_sub]
    ring
  have hcm {r : R} (hr : r ∈ maximalIdeal R) : c r = 0 := huniq (by simpa using hr)
  have hnf : ¬ IsField R := fun hR ↦ by
    rw [isField_iff_maximalIdeal_eq] at hR
    have h0 (r : R) : D k R r = 0 := by
      have h1 := hc r
      rw [hR, Ideal.mem_bot, sub_eq_zero] at h1
      rw [h1, Derivation.map_algebraMap]
    have h1 : b () = 0 := by
      have : b () ∈ Submodule.span R (Set.range (D k R)) := hspan ▸ Submodule.mem_top
      rw [show Set.range (D k R) = {0} from Set.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨Set.range_nonempty _, by rintro _ ⟨r, rfl⟩; exact h0 r⟩,
        Submodule.span_zero_singleton] at this
      exact this
    exact b.ne_zero () h1
  refine ((IsDiscreteValuationRing.TFAE R hnf).out 0 4).mpr ?_
  -- the derivation `r ↦ r - c r` into the cotangent space
  let δ : R →ₗ[k] CotangentSpace R :=
    { toFun r := (maximalIdeal R).toCotangent ⟨r - algebraMap k R (c r), hc r⟩
      map_add' r s := by
        have h : c (r + s) = c r + c s := huniq <| by
          convert add_mem (hc r) (hc s) using 1
          rw [map_add]
          ring
        rw [← map_add]
        congr 1
        ext
        simp only [h, map_add, Submodule.coe_add]
        ring
      map_smul' a r := by
        have h : c (a • r) = a * c r := huniq <| by
          convert (maximalIdeal R).mul_mem_left (algebraMap k R a) (hc r) using 1
          rw [map_mul, Algebra.smul_def]
          ring
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
        congr 1
        ext
        simp only [SetLike.val_smul_of_tower, h, map_mul]
        simp only [Algebra.smul_def]
        ring }
  let δ' : Derivation k R (CotangentSpace R) := Derivation.mk' δ fun r s ↦ by
    have h : c (r * s) = c r * c s := huniq <| by
      convert add_mem ((maximalIdeal R).mul_mem_left r (hc s))
        ((maximalIdeal R).mul_mem_left (algebraMap k R (c s)) (hc r)) using 1
      rw [map_mul]
      ring
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul, ← map_add]
    rw [Ideal.toCotangent_eq]
    have : r * s - algebraMap k R (c (r * s)) -
        (r * (s - algebraMap k R (c s)) + s * (r - algebraMap k R (c r))) =
        -((r - algebraMap k R (c r)) * (s - algebraMap k R (c s))) := by
      simp only [h, map_mul]
      ring
    simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul]
    rw [this, pow_two]
    exact neg_mem (Ideal.mul_mem_mul (hc r) (hc s))
  obtain ⟨p, hp⟩ := (maximalIdeal R).toCotangent_surjective
    (δ'.liftKaehlerDifferential (b ()))
  refine ⟨(p : R), le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr p.2)⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson _) fun x hx ↦ ?_
  obtain ⟨t, ht⟩ : ∃ t : R, t • b () = D k R x := ⟨b.repr (D k R x) (), by
    conv_rhs => rw [← b.sum_repr (D k R x)]
    simp⟩
  have h1 : (maximalIdeal R).toCotangent ⟨x, hx⟩ = (maximalIdeal R).toCotangent (t • p) := by
    rw [map_smul, hp, ← map_smul, ht, Derivation.liftKaehlerDifferential_comp_D]
    change _ = (maximalIdeal R).toCotangent ⟨x - algebraMap k R (c x), hc x⟩
    simp [hcm hx]
  rw [Ideal.toCotangent_eq, pow_two] at h1
  rw [← add_sub_cancel (t • (p : R)) x]
  refine Submodule.add_mem_sup ?_ ?_
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self _)) (Ideal.mem_span_singleton_self _)
  · simpa using h1

end ClassicalLanglands.CurveBridge
