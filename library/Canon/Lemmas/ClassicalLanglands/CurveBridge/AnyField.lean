import Canon.Lemmas.ComplementaryLemmas.SmoothSchemeDimension
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Smooth curves over any field

Let `A` be an algebra over a field which is standard smooth of relative dimension one.  Its local
rings are regular of dimension at most one, so they are principal ideal domains.  No point of `A` is
isolated, so those at maximal ideals are discrete valuation rings.  So a point of a smooth connected
curve over any field is closed or the generic point, a non-empty open subset misses only finitely
many points, and the functions on an affine open subset form a Dedekind domain.

## Main results

* `ClassicalLanglands.AnyField.isPrincipalIdealRing_stalk`: the local rings of a smooth curve.
* `ClassicalLanglands.AnyField.isDiscreteValuationRing_stalk`: those at closed points.
* `ClassicalLanglands.AnyField.eq_genericPoint_or_isClosed`: the points.
* `ClassicalLanglands.AnyField.finite_compl_of_nonempty`: the open subsets.
* `ClassicalLanglands.AnyField.isDedekindDomain_of_isAffineOpen`: the functions.
-/

universe u w

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing

namespace ClassicalLanglands.AnyField

open CurveBridge (constants exists_standardSmooth_chart isDomain_stalk)

section Algebra

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
  [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]

include k

/-- The local rings of a standard smooth algebra of relative dimension one over a field are
principal ideal rings. -/
theorem isPrincipalIdealRing_localization (p : Ideal A) [p.IsPrime] (R : Type w) [CommRing R]
    [Algebra A R] [IsLocalization.AtPrime R p] : IsPrincipalIdealRing R := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := A)
  have := PrimeSpectrum.nontrivial ⟨p, ‹_›⟩
  have hreg := Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨p, ‹_›⟩
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p)
  have hdim : ringKrullDim (Localization.AtPrime p) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top').trans
      (ComplementaryLemmas.SmoothSchemeDimension.ringKrullDim_eq k 1 (A := A)).le
  have : IsPrincipalIdealRing (Localization.AtPrime p) := by
    refine ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 0 5).2 ?_
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 hreg] at hdim
    exact_mod_cast hdim
  exact .of_surjective (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R)
    (AlgEquiv.surjective _)

/-- A standard smooth algebra of relative dimension one over a field has no isolated points: if the
local ring at a maximal ideal is a field, an element outside the ideal kills it, and the algebra
with this element inverted is a field, of dimension zero. -/
theorem not_isField_localization (m : Ideal A) [m.IsMaximal] :
    ¬ IsField (Localization.AtPrime m) := by
  classical
  intro hF
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := A)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨g, hg, hgm⟩ : ∃ g ∉ m, ∀ a ∈ m, g * a = 0 := by
    have h (a : A) (ha : a ∈ m) : ∃ s ∉ m, s * a = 0 := by
      have h₀ : algebraMap A (Localization.AtPrime m) a = 0 := by
        have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m a).2 ha
        rwa [isField_iff_maximalIdeal_eq.1 hF] at this
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ a).1 h₀
      exact ⟨s, s.2, hs⟩
    obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg A).1 ‹_› m
    choose! s hs hs' using h
    refine ⟨∏ a ∈ S, s a, fun h => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hs a (hS ▸ Ideal.subset_span ha) h'
    · rw [← hS] at ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        rw [← Finset.mul_prod_erase S s ha, mul_comm (s a), mul_assoc,
          hs' a (hS ▸ Ideal.subset_span ha), mul_zero]
      | zero => exact mul_zero _
      | add a b _ _ ha hb => rw [mul_add, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_eq_mul, mul_left_comm, ha, mul_zero]
  let B := Localization.Away g
  have hm {a : A} (ha : a ∈ m) : algebraMap A B a = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B a).2 ⟨⟨g, 1, pow_one g⟩, hgm a ha⟩
  have hB : IsField B := by
    refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {b} hb => ?_⟩
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B 1).1
        ((map_one _).trans h.symm)
      have hn' : g ^ n = 0 := (mul_one _).symm.trans hn
      exact hg (Ideal.IsPrime.mem_of_pow_mem ‹m.IsMaximal›.isPrime n (hn' ▸ m.zero_mem))
    · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) b
      have ha : a ∉ m := fun ha => hb (by
        rw [IsLocalization.mk'_eq_mul_mk'_one, hm ha, zero_mul])
      obtain ⟨y, i, hi, hy⟩ := ‹m.IsMaximal›.exists_inv ha
      refine ⟨algebraMap A B (s * y), ?_⟩
      rw [map_mul, ← mul_assoc, IsLocalization.mk'_spec, ← map_mul, mul_comm a,
        ← map_one (algebraMap A B), ← hy, map_add, hm hi, add_zero]
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := B) g
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k B :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k A B
  have := hB.nontrivial
  have h := ComplementaryLemmas.SmoothSchemeDimension.ringKrullDim_eq k 1 (A := B)
  rw [ringKrullDim_eq_zero_of_isField hB] at h
  exact zero_ne_one h

/-- The local ring at a maximal ideal of a standard smooth algebra of relative dimension one over
a field is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization (m : Ideal A) [m.IsMaximal] (R : Type w) [CommRing R]
    [Algebra A R] [IsLocalization.AtPrime R m] [IsDomain R] : IsDiscreteValuationRing R := by
  have := IsLocalization.AtPrime.isLocalRing R m
  have := isPrincipalIdealRing_localization k m R
  exact ⟨fun h => not_isField_localization k m
    ((IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) R).toMulEquiv.isField
      (isField_iff_maximalIdeal_eq.2 h))⟩

end Algebra

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

include f

/-- The local rings of a smooth curve are principal ideal rings. -/
theorem isPrincipalIdealRing_stalk (x : X) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
  obtain ⟨V, hV, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isPrincipalIdealRing_localization k (hV.primeIdealOf ⟨x, hx⟩).asIdeal _

/-- The local rings of a smooth curve at closed points are discrete valuation rings. -/
theorem isDiscreteValuationRing_stalk {x : X} [IsDomain (X.presheaf.stalk x)]
    (hcl : IsClosed ({x} : Set X)) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  obtain ⟨V, hV, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f V).toAlgebra
  have := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hcl
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isDiscreteValuationRing_localization k (hV.primeIdealOf ⟨x, hx⟩).asIdeal _

variable [AlgebraicGeometry.IsIntegral X] [QuasiCompact f]

/-- A point of a smooth connected curve is the generic point or is closed. -/
theorem eq_genericPoint_or_isClosed (x : X) :
    x = genericPoint X ∨ IsClosed ({x} : Set X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨z, hz, hzcl⟩ := (isClosed_closure (s := {x})).exists_closed_singleton
    ((Set.singleton_nonempty x).closure)
  have := isDiscreteValuationRing_stalk f hzcl
  have hxz : x ∈ Set.range (X.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr hz
  obtain ⟨q, rfl⟩ := hxz
  by_cases hq : q.asIdeal = ⊥
  · left
    have hspec : X.fromSpecStalk z q ⤳ genericPoint X := by
      have hη : genericPoint X ∈ Set.range (X.fromSpecStalk z) := by
        rw [Scheme.range_fromSpecStalk]
        exact genericPoint_specializes z
      obtain ⟨p, hp⟩ := hη
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes q p).mp (show q.asIdeal ≤ p.asIdeal by
        simp [hq])).map (X.fromSpecStalk z).continuous
    exact (hspec.antisymm (genericPoint_specializes _)).eq
  · right
    have hqc : q = IsLocalRing.closedPoint _ := PrimeSpectrum.ext
      (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal q.2 hq))
    rw [hqc, Scheme.fromSpecStalk_closedPoint]
    exact hzcl

/-- A non-empty open subset of a smooth connected curve misses only finitely many points. -/
theorem finite_compl_of_nonempty (U : X.Opens) (hU : (U : Set X).Nonempty) :
    (Set.univ \ (U : Set X)).Finite := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have hC : IsClosed (Set.univ \ (U : Set X)) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact U.isOpen.isClosed_compl
  obtain ⟨S, hSf, hS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  rw [hS.2.2]
  refine hSf.sUnion fun Z hZ ↦ ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hS.2.1 Z hZ) (hS.1 Z hZ)
  have hne : η ≠ genericPoint X := fun h ↦ by
    have : η ∈ Set.univ \ (U : Set X) := hS.2.2 ▸ Set.mem_sUnion_of_mem hη.mem hZ
    exact this.2 (h ▸ ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU))
  rw [← hη.def, ((eq_genericPoint_or_isClosed f η).resolve_left hne).closure_eq]
  exact Set.finite_singleton η

/-- The functions on a non-empty affine open subset of a smooth connected curve form a Dedekind
domain. -/
theorem isDedekindDomain_of_isAffineOpen {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsDedekindDomain Γ(X, U) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsDedekindDomainDvr Γ(X, U) := by
    refine { toIsNoetherian := inferInstance, is_dvr_at_nonzero_prime := fun P hP hprime => ?_ }
    let y : PrimeSpectrum Γ(X, U) := ⟨P, hprime⟩
    have hyU : hU.fromSpec y ∈ U := hU.range_fromSpec.le ⟨y, rfl⟩
    have hne : hU.fromSpec y ≠ genericPoint X := fun h => hP <| by
      have hg := hU.primeIdealOf_genericPoint
      rw [genericPoint_eq_bot_of_affine] at hg
      have h2 : hU.fromSpec y = hU.fromSpec (⊥ : PrimeSpectrum Γ(X, U)) := by
        rw [h, ← hg, hU.fromSpec_primeIdealOf]
      exact congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective h2)
    have hcl := (eq_genericPoint_or_isClosed f _).resolve_left hne
    have := isDomain_stalk f (hU.fromSpec y)
    have := isDiscreteValuationRing_stalk f hcl
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨_, hyU⟩ : U)
    have : IsLocalization P.primeCompl (X.presheaf.stalk (hU.fromSpec y)) :=
      hU.isLocalization_stalk' y hyU
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hU.fromSpec y))
        (Localization.AtPrime P)).toRingEquiv
  infer_instance

end ClassicalLanglands.AnyField
