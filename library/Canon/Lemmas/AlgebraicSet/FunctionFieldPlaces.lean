/-
A function field in one variable has infinitely many places.
-/
import Canon.Lemmas.AlgebraicSet.RatFuncPlaces
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Places of a finite extension

A discrete valuation ring `A` of a field `F` is the trace on `F` of a discrete valuation ring of
every finite extension `K` of `F` (`AlgebraicSet.exists_valuationSubring_comap_eq`). Hence every
place of `F` over a subfield `k` is the trace of a place of `K`
(`AlgebraicSet.Place.exists_comap_eq`), and a field that is a finite extension of `k(T)` for an
element `T` transcendental over `k`, a function field in one variable over `k`, has infinitely
many places over `k` (`AlgebraicSet.infinite_place_of_transcendental`); so has a field that is
finitely generated and of transcendence degree one over `k`
(`AlgebraicSet.infinite_place_of_trdeg_eq_one`).
-/

open Polynomial IntermediateField

namespace AlgebraicSet

section Extension

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- If finitely many nonzero elements of a field add up to zero, two of them have the same
valuation. -/
theorem exists_ne_valuation_eq_of_sum_eq_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {ι : Type*} {s : Finset ι} {c : ι → K} (hc : ∀ i ∈ s, c i ≠ 0)
    (hs : s.Nonempty) (hsum : ∑ i ∈ s, c i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (c i) = v (c j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (c i)) hs
  by_contra hne
  have hlt : ∀ i ∈ s.erase j, v (c i) < v (c j) := fun i hi =>
    lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) fun h =>
      hne ⟨i, Finset.mem_of_mem_erase hi, j, hj, Finset.ne_of_mem_erase hi, h⟩
  have h0 : v (c j) ≠ 0 := (v.ne_zero_iff).2 (hc j hj)
  have h1 : v (∑ i ∈ s.erase j, c i) < v (c j) := v.map_sum_lt h0 hlt
  have h2 : ∑ i ∈ s.erase j, c i = -c j := by
    rw [eq_neg_iff_add_eq_zero, add_comm, Finset.add_sum_erase s c hj, hsum]
  rw [h2, v.map_neg] at h1
  exact lt_irrefl _ h1

/-- A discrete valuation ring `A` of a field `F` is the trace on `F` of a discrete valuation
ring of every finite extension `K` of `F`: a valuation ring `W` of `K` that dominates `A` has
`W ∩ F = A`, the values of `K` have a bounded power among the values of `F`, and so the value
group of `W` is cyclic. -/
theorem exists_valuationSubring_comap_eq [FiniteDimensional F K] (A : ValuationSubring F)
    [IsDiscreteValuationRing A] :
    ∃ W : ValuationSubring K, IsDiscreteValuationRing W ∧ W.comap (algebraMap F K) = A := by
  classical
  -- a valuation ring of `K` that dominates `A`
  obtain ⟨W, hW, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap F K).comp A.subtype)
  have hcomap : W.comap (algebraMap F K) = A := by
    ext x
    rw [ValuationSubring.mem_comap]
    constructor
    · intro hx
      by_contra hxA
      have hx0 : x ≠ 0 := fun h => hxA (h ▸ zero_mem _)
      have hinv : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
      have hunit : IsUnit
          (((algebraMap F K).comp A.subtype).codRestrict W.toSubring hW ⟨x⁻¹, hinv⟩) := by
        refine IsUnit.of_mul_eq_one ⟨algebraMap F K x, hx⟩ (Subtype.ext ?_)
        change algebraMap F K x⁻¹ * algebraMap F K x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      have hunit' : IsUnit (⟨x⁻¹, hinv⟩ : A) := hloc.map_nonunit _ hunit
      obtain ⟨b, hb⟩ := hunit'.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      exact hxA ((inv_mul_eq_one₀ hx0).1 hb' ▸ b.2)
    · intro hx
      exact hW ⟨x, hx⟩
  refine ⟨W, ?_, hcomap⟩
  set v := W.valuation with hv
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ0 : (π : F) ≠ 0 := by simpa using hπ.ne_zero
  set γ₀ := v (algebraMap F K π) with hγ₀
  have hγ0 : γ₀ ≠ 0 := (v.ne_zero_iff).2 ((_root_.map_ne_zero _).2 hπ0)
  have hγ1 : γ₀ < 1 := by
    have hmem : algebraMap F K π ∈ W := hW π
    rcases W.valuation_lt_one_or_eq_one ⟨_, hmem⟩ with h | h
    · exact h
    · exfalso
      have hu : IsUnit (⟨algebraMap F K π, hmem⟩ : W) := (W.valuation_eq_one_iff _).2 h
      exact hπ.not_isUnit (hloc.map_nonunit π hu)
  -- the values of the nonzero elements of `F` are powers of `γ₀`
  have hunitval : ∀ u : Aˣ, v (algebraMap F K (u : A)) = 1 := by
    intro u
    have hu : IsUnit (⟨algebraMap F K (u : A), hW u⟩ : W) :=
      u.isUnit.map (((algebraMap F K).comp A.subtype).codRestrict W.toSubring hW)
    exact (W.valuation_eq_one_iff _).1 hu
  have hA : ∀ a : A, a ≠ 0 → ∃ n : ℕ, v (algebraMap F K a) = γ₀ ^ n := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    refine ⟨n, ?_⟩
    have h1 : (((u : A) * π ^ n : A) : F) = ((u : A) : F) * (π : F) ^ n := by
      push_cast
      rfl
    rw [h1, map_mul, map_mul, map_pow, map_pow, hunitval, one_mul]
  have hF : ∀ x : F, x ≠ 0 → ∃ m : ℤ, v (algebraMap F K x) = γ₀ ^ m := by
    intro x hx
    rcases A.mem_or_inv_mem x with h | h
    · obtain ⟨n, hn⟩ := hA ⟨x, h⟩ (fun h0 => hx (congrArg Subtype.val h0))
      exact ⟨n, by rw [zpow_natCast]; exact hn⟩
    · obtain ⟨n, hn⟩ := hA ⟨x⁻¹, h⟩ (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
      refine ⟨-n, ?_⟩
      have h1 : v (algebraMap F K x⁻¹) = γ₀ ^ n := hn
      rw [map_inv₀, map_inv₀] at h1
      rw [zpow_neg, zpow_natCast, ← h1, inv_inv]
  -- a bounded power of every value of `K` is a power of `γ₀`
  have hMpos : 0 < (Module.finrank F K).factorial := Nat.factorial_pos _
  have hC : ∀ y : K, y ≠ 0 → ∃ m : ℤ, v y ^ (Module.finrank F K).factorial = γ₀ ^ m := by
    intro y hy
    have hint : IsIntegral F y := IsIntegral.of_finite F y
    have hp0 : minpoly F y ≠ 0 := minpoly.ne_zero hint
    have hsum : ∑ i ∈ (minpoly F y).support,
        algebraMap F K ((minpoly F y).coeff i) * y ^ i = 0 := by
      have h := minpoly.aeval F y
      rw [aeval_def, eval₂_eq_sum, sum_def] at h
      exact h
    have hterm : ∀ i ∈ (minpoly F y).support,
        algebraMap F K ((minpoly F y).coeff i) * y ^ i ≠ 0 := fun i hi =>
      mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 hi)) (pow_ne_zero _ hy)
    have hvy : v y ≠ 0 := (v.ne_zero_iff).2 hy
    have key : ∀ i j : ℕ, i ∈ (minpoly F y).support → j ∈ (minpoly F y).support → i < j →
        v (algebraMap F K ((minpoly F y).coeff i) * y ^ i) =
          v (algebraMap F K ((minpoly F y).coeff j) * y ^ j) →
        ∃ m : ℤ, v y ^ (Module.finrank F K).factorial = γ₀ ^ m := by
      intro i j hi hj hij hval
      obtain ⟨a, ha⟩ := hF _ (mem_support_iff.1 hi)
      obtain ⟨b, hb⟩ := hF _ (mem_support_iff.1 hj)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      rw [map_mul, map_mul, map_pow, map_pow, ha, hb, Nat.add_assoc, pow_add] at hval
      have hd : v y ^ (d + 1) = γ₀ ^ (a - b) := by
        rw [zpow_sub₀ hγ0, eq_div_iff (zpow_ne_zero _ hγ0)]
        have h2 : γ₀ ^ a * v y ^ i = v y ^ (d + 1) * γ₀ ^ b * v y ^ i :=
          hval.trans (by ac_rfl)
        exact (mul_right_cancel₀ (pow_ne_zero i hvy) h2).symm
      have hle : d + 1 ≤ Module.finrank F K := by
        have h1 := le_natDegree_of_mem_supp _ hj
        have h2 := minpoly.natDegree_le (A := F) y
        omega
      obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.succ_pos d) hle
      refine ⟨(a - b) * q, ?_⟩
      rw [hq, pow_mul, hd, zpow_mul, zpow_natCast]
    obtain ⟨i, hi, j, hj, hij, hval⟩ :=
      exists_ne_valuation_eq_of_sum_eq_zero v hterm (support_nonempty.2 hp0) hsum
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j hi hj h hval
    · exact key j i hj hi h hval.symm
  -- an element of the least positive exponent
  have hex : ∃ n : ℕ, 0 < n ∧
      ∃ y : K, y ≠ 0 ∧ v y ^ (Module.finrank F K).factorial = γ₀ ^ n :=
    ⟨_, hMpos, algebraMap F K π, (_root_.map_ne_zero _).2 hπ0, rfl⟩
  obtain ⟨hn₀, ϖ, hϖ0, hϖ⟩ := Nat.find_spec hex
  have hmin : ∀ n : ℕ, 0 < n →
      (∃ y : K, y ≠ 0 ∧ v y ^ (Module.finrank F K).factorial = γ₀ ^ n) → Nat.find hex ≤ n :=
    fun n hn h => Nat.find_min' hex ⟨hn, h⟩
  have hvϖ0 : v ϖ ≠ 0 := (v.ne_zero_iff).2 hϖ0
  have hvϖ1 : v ϖ < 1 := by
    by_contra h
    have h1 : 1 ≤ v ϖ ^ (Module.finrank F K).factorial := one_le_pow₀ (not_lt.1 h)
    rw [hϖ] at h1
    exact absurd (pow_lt_one₀ zero_le hγ1 hn₀.ne') (not_lt.2 h1)
  -- every value is a power of the value of `ϖ`
  have hD : ∀ y : K, y ≠ 0 → ∃ t : ℤ, v y = v ϖ ^ t := by
    intro y hy
    obtain ⟨m, hm⟩ := hC y hy
    have hn₀' : (0 : ℤ) < (Nat.find hex : ℤ) := by exact_mod_cast hn₀
    have hr0 : 0 ≤ m % (Nat.find hex : ℤ) := Int.emod_nonneg _ hn₀'.ne'
    have hrlt : m % (Nat.find hex : ℤ) < (Nat.find hex : ℤ) := Int.emod_lt_of_pos _ hn₀'
    have hmqr : m = (Nat.find hex : ℤ) * (m / (Nat.find hex : ℤ)) + m % (Nat.find hex : ℤ) :=
      (Int.mul_ediv_add_emod m _).symm
    have hz0 : y * ϖ ^ (-(m / (Nat.find hex : ℤ))) ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ hϖ0)
    have hz : v (y * ϖ ^ (-(m / (Nat.find hex : ℤ)))) ^ (Module.finrank F K).factorial =
        γ₀ ^ (m % (Nat.find hex : ℤ)) := by
      rw [map_mul, map_zpow₀, mul_pow, hm, ← zpow_natCast (v ϖ ^ (-(m / (Nat.find hex : ℤ)))),
        ← zpow_mul, mul_comm (-(m / (Nat.find hex : ℤ))), zpow_mul, zpow_natCast, hϖ,
        ← zpow_natCast γ₀ (Nat.find hex), ← zpow_mul, ← zpow_add₀ hγ0]
      congr 1
      rw [mul_neg]
      omega
    obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [hrn, zpow_natCast] at hz
    have hrn0 : rn = 0 := by
      by_contra h
      have h1 := hmin rn (Nat.pos_of_ne_zero h) ⟨_, hz0, hz⟩
      omega
    rw [hrn0, pow_zero] at hz
    have hv1 : v (y * ϖ ^ (-(m / (Nat.find hex : ℤ)))) = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le hMpos.ne').1 hz
    refine ⟨m / (Nat.find hex : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, zpow_neg] at hv1
    exact (mul_inv_eq_one₀ (zpow_ne_zero _ hvϖ0)).1 hv1
  have hϖW : ϖ ∈ W := (W.valuation_le_one_iff ϖ).1 hvϖ1.le
  have hnonneg : ∀ t : ℤ, v ϖ ^ t ≤ 1 → 0 ≤ t := by
    intro t ht
    by_contra hneg
    have h1 : v ϖ ^ (-t) < 1 := zpow_lt_one₀ (zero_lt_iff.2 hvϖ0) hvϖ1 (by omega)
    rw [zpow_neg] at h1
    exact absurd ht (not_le.2 ((inv_lt_one₀ (zpow_pos (zero_lt_iff.2 hvϖ0) t)).1 h1))
  have hfact : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization W := by
    refine ⟨⟨ϖ, hϖW⟩, ⟨fun hu => ?_, fun a b hab => ?_⟩, fun {x} hx => ?_⟩
    · exact hvϖ1.ne ((W.valuation_eq_one_iff _).1 hu)
    · have hab' : ϖ = (a : K) * (b : K) := congrArg Subtype.val hab
      have ha0 : (a : K) ≠ 0 := fun h => hϖ0 (by rw [hab', h, zero_mul])
      have hb0 : (b : K) ≠ 0 := fun h => hϖ0 (by rw [hab', h, mul_zero])
      obtain ⟨s, hs⟩ := hD a ha0
      obtain ⟨t, ht⟩ := hD b hb0
      have hs0 := hnonneg s (hs ▸ W.valuation_le_one a)
      have ht0 := hnonneg t (ht ▸ W.valuation_le_one b)
      have hst : v ϖ ^ (s + t) = v ϖ ^ (1 : ℤ) := by
        rw [zpow_add₀ hvϖ0, ← hs, ← ht, zpow_one, ← map_mul, ← hab']
      have hst1 : s + t = 1 := zpow_right_injective₀ (zero_lt_iff.2 hvϖ0) hvϖ1.ne hst
      rcases (show s = 0 ∨ t = 0 by omega) with h | h
      · left
        rw [W.valuation_eq_one_iff]
        exact hs.trans (by rw [h, zpow_zero])
      · right
        rw [W.valuation_eq_one_iff]
        exact ht.trans (by rw [h, zpow_zero])
    · have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨t, ht⟩ := hD x hx0
      have ht0 := hnonneg t (ht ▸ W.valuation_le_one x)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
      refine ⟨n, ?_⟩
      have hval : v ((x : K) / ϖ ^ n) = 1 := by
        rw [map_div₀, map_pow, ht, zpow_natCast, div_self (pow_ne_zero _ hvϖ0)]
      have hmem : (x : K) / ϖ ^ n ∈ W := (W.valuation_le_one_iff _).1 hval.le
      obtain ⟨u, hu⟩ := (W.valuation_eq_one_iff ⟨_, hmem⟩).2 hval
      refine ⟨u, Subtype.ext ?_⟩
      rw [hu]
      change ϖ ^ n * ((x : K) / ϖ ^ n) = x
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hϖ0)]
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization hfact

end Extension

section Place

variable {k : Type*} [Field k]

/-- Every place of a field `F` over `k` is the trace on `F` of a place of each finite extension
`K` of `F`. -/
theorem Place.exists_comap_eq {F K : Type*} [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (P : Place k F) :
    ∃ Q : Place k K, Q.ring.comap (algebraMap F K) = P.ring := by
  have := P.isDiscreteValuationRing
  obtain ⟨W, hW, hcomap⟩ := exists_valuationSubring_comap_eq (K := K) P.ring
  refine ⟨⟨W, fun c => ?_, hW⟩, hcomap⟩
  rw [IsScalarTower.algebraMap_apply k F K, ← ValuationSubring.mem_comap, hcomap]
  exact P.algebraMap_mem c

/-- The trace of a place of `K` over `k` on a field `F` that maps onto `K` is a place of `F`. -/
theorem Place.exists_ring_eq_comap_of_surjective {F K : Type*} [Field F] [Field K] [Algebra k F]
    [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    (hsurj : Function.Surjective (algebraMap F K)) (Q : Place k K) :
    ∃ P : Place k F, P.ring = Q.ring.comap (algebraMap F K) := by
  have := Q.isDiscreteValuationRing
  let ψ : Q.ring.comap (algebraMap F K) →+* Q.ring :=
    ((algebraMap F K).comp (Q.ring.comap (algebraMap F K)).subtype).codRestrict Q.ring.toSubring
      fun x => x.2
  have hψ : Function.Bijective ψ :=
    ⟨fun x y h => Subtype.ext ((algebraMap F K).injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨⟨x, by rw [ValuationSubring.mem_comap, hx]; exact y.2⟩, Subtype.ext hx⟩⟩
  refine ⟨⟨Q.ring.comap (algebraMap F K), fun c => ?_, ?_⟩, rfl⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply k F K]
    exact Q.algebraMap_mem c
  · exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (RingEquiv.ofBijective ψ hψ).symm

/-- A finite extension of a field with infinitely many places over `k` has infinitely many
places over `k`. -/
theorem infinite_place_of_finiteDimensional (F K : Type*) [Field F] [Field K] [Algebra k F]
    [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K]
    [Infinite (Place k F)] : Infinite (Place k K) := by
  choose Q hQ using fun P : Place k F => P.exists_comap_eq (K := K)
  exact Infinite.of_injective Q fun P P' h => Place.ext_ring (by rw [← hQ P, ← hQ P', h])

/-- A function field in one variable has infinitely many places: a field `K` that is a finite
extension of `k(T)`, for an element `T` of `K` transcendental over `k`, has infinitely many
places over `k`. -/
theorem infinite_place_of_transcendental {K : Type*} [Field K] [Algebra k K] (T : K)
    (hT : Transcendental k T) [FiniteDimensional k⟮T⟯ K] : Infinite (Place k K) := by
  let e : RatFunc k ≃ₐ[k] k⟮T⟯ := RatFunc.algEquivOfTranscendental T hT
  let _ : Algebra (RatFunc k) k⟮T⟯ := e.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) K := ((algebraMap k⟮T⟯ K).comp e.toRingHom).toAlgebra
  have : IsScalarTower (RatFunc k) k⟮T⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = algebraMap k⟮T⟯ K (e (algebraMap k (RatFunc k) c))
    rw [e.commutes]
    rfl
  have : Module.Finite (RatFunc k) k⟮T⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮T⟯) e.surjective
  have : Module.Finite (RatFunc k) K := Module.Finite.trans k⟮T⟯ K
  exact infinite_place_of_finiteDimensional (RatFunc k) K

/-- A function field in one variable has infinitely many places: a field `K` that is finitely
generated over `k`, as a field, and of transcendence degree one over `k` has infinitely many
places over `k`. -/
theorem infinite_place_of_trdeg_eq_one {K : Type*} [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) (htr : Algebra.trdeg k K = 1) :
    Infinite (Place k K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have hcard : Cardinal.mk s = 1 := hs.cardinalMk_eq_trdeg.trans htr
  obtain ⟨hsub, ⟨T⟩⟩ := Cardinal.eq_one_iff_unique.1 hcard
  have hrange : Set.range ((↑) : s → K) = {(T : K)} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t T]
      rfl
    · rintro rfl
      exact ⟨T, rfl⟩
  have hT : Transcendental k (T : K) := hs.1.transcendental T
  have halg : Algebra.IsAlgebraic k⟮(T : K)⟯ K := by
    have h := hs.isAlgebraic_field
    rwa [hrange] at h
  have : Algebra.EssFiniteType k K := fg_top_iff.1 hfg
  have : Algebra.EssFiniteType k⟮(T : K)⟯ K := Algebra.EssFiniteType.of_comp k k⟮(T : K)⟯ K
  have : FiniteDimensional k⟮(T : K)⟯ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact infinite_place_of_transcendental (T : K) hT

end Place

end AlgebraicSet
