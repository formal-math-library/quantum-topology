/-
The places of the field of rational functions in one variable over its constants.
-/
import Canon.Lemmas.AlgebraicSet.LineCurve
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# The places of `k(X)` over `k`

For a field `k`, the places of `RatFunc k` over `k` are the place at infinity and the places
`AlgebraicSet.placeOfPrime u` of the nonzero prime ideals `u` of `k[X]`. A rational function that
is regular at every place is constant, every rational function has only finitely many poles, the
places `AlgebraicSet.placeAt a` of the points `a : k` are pairwise distinct and distinct from the
place at infinity, and there are infinitely many places.
-/

open Polynomial IsDedekindDomain

namespace AlgebraicSet

variable {k : Type*} [Field k]

/-- A place is determined by its ring. -/
theorem Place.ext_ring {K : Type*} [Field K] [Algebra k K] {x y : Place k K}
    (h : x.ring = y.ring) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- No place has the whole field as its ring. -/
theorem Place.exists_notMem_ring {K : Type*} [Field K] [Algebra k K] (x : Place k K) :
    ∃ z : K, z ∉ x.ring := by
  have := x.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible x.ring
  refine ⟨(π : K)⁻¹, fun h => hπ.not_isUnit ?_⟩
  have hπ0 : (π : K) ≠ 0 := by simpa using hπ.ne_zero
  exact IsUnit.of_mul_eq_one ⟨(π : K)⁻¹, h⟩ (Subtype.ext (mul_inv_cancel₀ hπ0))

/-- The ring of a place is contained in the ring of no other place. -/
theorem Place.eq_of_ring_le {K : Type*} [Field K] [Algebra k K] {x y : Place k K}
    (h : x.ring ≤ y.ring) : x = y := by
  have := x.isDiscreteValuationRing
  refine Place.ext_ring (ValuationSubring.eq_of_le_of_ne_top x.ring h fun htop => ?_)
  obtain ⟨z, hz⟩ := y.exists_notMem_ring
  exact hz (htop ▸ ValuationSubring.mem_top z)

/-- The place of `k(X)` of a nonzero prime ideal `u` of `k[X]`: the rational functions whose
denominator is prime to `u`. -/
noncomputable def placeOfPrime (u : HeightOneSpectrum k[X]) : Place k (RatFunc k) where
  ring := (u.valuation (RatFunc k)).valuationSubring
  algebraMap_mem c := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    exact u.valuation_le_one _
  isDiscreteValuationRing :=
    inferInstanceAs (IsDiscreteValuationRing (u.valuation (RatFunc k)).valuationSubring)

/-- A rational function is regular at the place of `u` exactly when its `u`-adic valuation is
at most one. -/
theorem mem_placeOfPrime_ring_iff (u : HeightOneSpectrum k[X]) (f : RatFunc k) :
    f ∈ (placeOfPrime u).ring ↔ u.valuation (RatFunc k) f ≤ 1 :=
  Iff.rfl

/-- Every place of `k(X)` over `k` is the place at infinity or the place of a nonzero prime ideal
of `k[X]`. -/
theorem Place.eq_placeInfty_or_exists_eq_placeOfPrime (x : Place k (RatFunc k)) :
    x = placeInfty k ∨ ∃ u : HeightOneSpectrum k[X], x = placeOfPrime u := by
  have hC : ∀ c : k, RatFunc.C c ∈ x.ring := fun c => by
    rw [← RatFunc.algebraMap_eq_C]
    exact x.algebraMap_mem c
  rcases RatFunc.eq_ringAtInfty_or_exists_eq_valuationSubring x.ring hC with h | ⟨u, hu⟩
  · exact Or.inl (Place.ext_ring h)
  · exact Or.inr ⟨u, Place.ext_ring hu⟩

/-- A rational function that is regular at every place of `k(X)` over `k` is constant. -/
theorem exists_eq_algebraMap_of_forall_mem_ring (f : RatFunc k)
    (h : ∀ x : Place k (RatFunc k), f ∈ x.ring) :
    ∃ c : k, f = algebraMap k (RatFunc k) c := by
  obtain ⟨p, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) f
    fun u => h (placeOfPrime u)
  have hp : p.natDegree = 0 := (RatFunc.algebraMap_mem_ringAtInfty_iff p).1 (h (placeInfty k))
  refine ⟨p.coeff 0, ?_⟩
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
    ← Polynomial.eq_C_of_natDegree_eq_zero hp]

/-- A rational function has a pole at only finitely many places of `k(X)` over `k`. -/
theorem finite_setOf_notMem_ring (f : RatFunc k) :
    {x : Place k (RatFunc k) | f ∉ x.ring}.Finite := by
  refine ((HeightOneSpectrum.Support.finite k[X] f).image placeOfPrime).union
    (Set.finite_singleton (placeInfty k)) |>.subset ?_
  intro x hx
  rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
  · exact Or.inr rfl
  · refine Or.inl ⟨u, ?_, rfl⟩
    change 1 < u.valuation (RatFunc k) f
    exact not_le.1 hx

/-- The variable `X` is regular at every place of `k(X)` over `k` other than the place at
infinity. -/
theorem X_mem_ring_of_ne_placeInfty {x : Place k (RatFunc k)} (hx : x ≠ placeInfty k) :
    (RatFunc.X : RatFunc k) ∈ x.ring := by
  rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
  · exact absurd rfl hx
  · rw [← RatFunc.algebraMap_X]
    exact u.valuation_le_one _

/-- The variable `X` has a pole at the place at infinity. -/
theorem X_notMem_ring_placeInfty : (RatFunc.X : RatFunc k) ∉ (placeInfty k).ring :=
  RatFunc.X_notMem_ringAtInfty

/-- The place of a point of the line is not the place at infinity. -/
theorem placeAt_ne_placeInfty (a : k) : placeAt a ≠ placeInfty k := by
  intro h
  have hX : (RatFunc.X : RatFunc k) ∈ (placeAt a).ring := by
    rw [← RatFunc.algebraMap_X]
    exact RatFunc.algebraMap_mem_ringAt a _
  rw [h] at hX
  exact X_notMem_ring_placeInfty hX

/-- Distinct points of the line have distinct places. -/
theorem placeAt_injective : Function.Injective (placeAt : k → Place k (RatFunc k)) := by
  intro a b h
  by_contra hab
  have h1 : (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a))⁻¹ ∈
      (placeAt b).ring :=
    RatFunc.inv_X_sub_C_mem_ringAt hab
  rw [← h] at h1
  exact RatFunc.inv_X_sub_C_notMem_ringAt a h1

/-- The polynomial ring over a field has infinitely many nonzero prime ideals: a polynomial
`X * g₁ ⋯ gₙ + 1` has an irreducible factor that is prime to `g₁, …, gₙ`. -/
instance infinite_heightOneSpectrum_polynomial : Infinite (HeightOneSpectrum k[X]) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (HeightOneSpectrum k[X])
  choose g hg using fun u : HeightOneSpectrum k[X] =>
    (IsPrincipalIdealRing.principal u.asIdeal).principal
  have hg0 : ∀ u, g u ≠ 0 := fun u h => u.ne_bot (by rw [hg u, h]; simp)
  have hQ0 : (∏ u, g u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => hg0 u
  have hdeg : 0 < (X * (∏ u, g u) + 1).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_X_mul hQ0]
      omega
    · rw [natDegree_one, natDegree_X_mul hQ0]
      omega
  obtain ⟨q, hq, hqdvd⟩ := exists_irreducible_of_natDegree_pos hdeg
  let v : HeightOneSpectrum k[X] :=
    ⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime, by
      simpa using hq.ne_zero⟩
  have h1 : g v ∣ q := by
    have : q ∈ Ideal.span {g v} := by
      rw [Ideal.span, ← hg v]
      exact Ideal.mem_span_singleton_self q
    exact Ideal.mem_span_singleton.1 this
  have h2 : g v ∣ X * ∏ u, g u :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) X
  have h3 : g v ∣ 1 := (dvd_add_right h2).1 (h1.trans hqdvd)
  have htop : v.asIdeal = ⊤ := by
    rw [hg v]
    exact Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h3)
  exact v.isPrime.ne_top htop

/-- Distinct nonzero prime ideals of `k[X]` have distinct places. -/
theorem placeOfPrime_injective :
    Function.Injective (placeOfPrime : HeightOneSpectrum k[X] → Place k (RatFunc k)) := by
  intro u v h
  by_contra huv
  obtain ⟨a, hau, hav⟩ : ∃ a, a ∈ u.asIdeal ∧ a ∉ v.asIdeal := by
    by_contra hcon
    refine huv (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top fun a ha => ?_))
    by_contra hav
    exact hcon ⟨a, ha, hav⟩
  have h1 : (algebraMap k[X] (RatFunc k) a)⁻¹ ∈ (placeOfPrime v).ring := by
    rw [mem_placeOfPrime_ring_iff, map_inv₀, v.valuation_eq_one_iff_notMem.2 hav, inv_one]
  rw [← h, mem_placeOfPrime_ring_iff, map_inv₀] at h1
  have h2 : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) a) < 1 :=
    (u.valuation_lt_one_iff_mem a).2 hau
  have ha0 : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) a) ≠ 0 := by
    rw [ne_eq, map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))]
    rintro rfl
    exact hav (zero_mem _)
  exact absurd ((inv_le_one₀ (zero_lt_iff.2 ha0)).1 h1) (not_le.2 h2)

/-- The field `k(X)` has infinitely many places over `k`. -/
instance infinite_place_ratFunc : Infinite (Place k (RatFunc k)) :=
  Infinite.of_injective _ placeOfPrime_injective

end AlgebraicSet
