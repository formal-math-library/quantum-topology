import Canon.Lemmas.ComplementaryLemmas.LocalGalois.ArtinSchreierBreak
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.ArtinSchreierStalk
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.TameExtension
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Trait
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.UpperQuotient
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The ramification of Laumon's characters `L_1(a(π₁))`

Let `k` be an algebraically closed field of characteristic `p`, `r` and `s` prime to `p`, `π₁` an
`r`-th root of `π` and `y` a root of `y^p - y = a(π₁)`, with a pole of order `s` on the right-hand
side. In a finite Galois extension of `k((π))` that contains `y` and `π₁`, the groups `G^v` with
`v > s/r` fix both, and `G^(s/r)` does not.
-/

open HahnSeries Module

open scoped PowerSeries

noncomputable section

namespace ComplementaryLemmas.LocalGalois

variable {k M : Type*} [Field k] [Field M] [Algebra (LaurentSeries k) M] [Algebra k⟦X⟧ M]
  [IsScalarTower k⟦X⟧ (LaurentSeries k) M] {r : ℕ+} (e : TameField k r →ₐ[LaurentSeries k] M)

variable (k r) in
/-- The coefficients of `f(π₁) = ∑_{i<r} f_i(π) π₁^i`. -/
theorem coeff_repr_tameBasis (f : TameField k r) (i : Fin r) (n : ℤ) :
    ((tameBasis k r).repr f i).coeff n =
      HahnSeries.coeff (f : LaurentSeries k) ((r : ℕ) * n + (i : ℕ)) := by
  rw [← coeff_tameCombination, tameCombination, Fintype.linearCombination_apply]
  simp only [← tameBasis_apply]
  rw [(tameBasis k r).sum_repr f]

variable (k r) in
/-- The ring `k⟦π₁⟧` in `k((π₁))`. -/
def tameSeries : k⟦X⟧ →+* TameField k r :=
  (toTame k r).toRingHom.comp (HahnSeries.ofPowerSeries ℤ k)

/-- The elements of `k⟦π₁⟧` are integral over `k⟦π⟧`. -/
theorem isIntegral_tameSeries (f : k⟦X⟧) : IsIntegral k⟦X⟧ (e (tameSeries k r f)) := by
  have hroot : IsIntegral k⟦X⟧ (e (tameRoot k r)) := by
    refine IsIntegral.of_pow r.pos ?_
    rw [← map_pow, tameRoot_pow_self, e.commutes, ← HahnSeries.ofPowerSeries_X]
    exact (IsScalarTower.algebraMap_apply k⟦X⟧ (LaurentSeries k) M PowerSeries.X).symm ▸
      isIntegral_algebraMap
  rw [← (tameBasis k r).sum_repr (tameSeries k r f), map_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [map_smul, tameBasis_apply, map_pow, Algebra.smul_def]
  refine IsIntegral.mul ?_ (hroot.pow _)
  obtain ⟨F, hF⟩ : ∃ F : k⟦X⟧, algebraMap k⟦X⟧ (LaurentSeries k) F =
      (tameBasis k r).repr (tameSeries k r f) i := by
    refine ⟨PowerSeries.mk fun n => ((tameBasis k r).repr (tameSeries k r f) i).coeff n, ?_⟩
    ext n
    refine (PowerSeries.coeff_coe _ n).trans ?_
    split_ifs with hn
    · rw [coeff_repr_tameBasis]
      refine ((PowerSeries.coeff_coe f _).trans (if_pos ?_)).symm
      have := i.2
      have hr : (0 : ℤ) < (r : ℕ) := by exact_mod_cast r.pos
      nlinarith
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]
  rw [← hF, ← IsScalarTower.algebraMap_apply]
  exact isIntegral_algebraMap

/-- The map from `k⟦π₁⟧` to the integral closure of `k⟦π⟧` in `M`. -/
def tameIntegral : k⟦X⟧ →+* integralClosure k⟦X⟧ M :=
  (e.toRingHom.comp (tameSeries k r)).codRestrict (integralClosure k⟦X⟧ M)
    (isIntegral_tameSeries e)

/-- `π₁^r = π` in the integral closure. -/
theorem tameIntegral_X_pow : tameIntegral e PowerSeries.X ^ (r : ℕ) =
    algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M) PowerSeries.X := by
  refine Subtype.ext ?_
  show e (tameSeries k r PowerSeries.X) ^ (r : ℕ) = algebraMap k⟦X⟧ M PowerSeries.X
  rw [← map_pow, show tameSeries k r PowerSeries.X = tameRoot k r from HahnSeries.ofPowerSeries_X,
    tameRoot_pow_self, e.commutes, IsScalarTower.algebraMap_apply k⟦X⟧ (LaurentSeries k) M,
    ← HahnSeries.ofPowerSeries_X]
  rfl

/-- Let `N` act on a field `M` of characteristic `p` and fix `b`. The stabiliser in `N` of a root
`y` of `y^p - y = b` is normal, and of index `p` if it is not `N`. -/
theorem exists_normal_index_eq {M N : Type*} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]
    [Group N] [MulSemiringAction N M] {b y : M} (hb : ∀ n : N, n • b = b) (hy : y ^ p - y = b)
    (hN : ∃ n : N, n • y ≠ y) : (MulAction.stabilizer N y).Normal ∧
      (MulAction.stabilizer N y).index = p := by
  have h1 : ∀ n : N, (n • y) ^ p - n • y = b := fun n => by
    rw [← smul_pow', ← smul_sub, hy, hb]
  choose i hi using fun n : N => ArtinSchreier.exists_eq_add_natCast ⟨y, hy⟩ ⟨n • y, h1 n⟩
  have hcast : ∀ i j : ℕ, (i : M) = j ↔ (i : ZMod p) = j := fun i j => by
    rw [CharP.natCast_eq_natCast M p, ZMod.natCast_eq_natCast_iff]
  have hi' : ∀ n : N, n • y = y + i n := hi
  have hnat : ∀ (n : N) (j : ℕ), n • (j : M) = j := fun n j =>
    map_natCast (MulSemiringAction.toRingHom N M n) j
  let f : N →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun n => Multiplicative.ofAdd (i n : ZMod p)) fun n m => by
      rw [← ofAdd_add, ← Nat.cast_add, ← (hcast _ _).1]
      have h2 := hi' (n * m)
      rw [mul_smul, hi', smul_add, hi', hnat, add_assoc] at h2
      rw [← add_left_cancel h2, Nat.cast_add]
  have hf : f.ker = MulAction.stabilizer N y := by
    ext n
    rw [MonoidHom.mem_ker, MulAction.mem_stabilizer_iff, hi', add_eq_left, ← Nat.cast_zero, hcast,
      Nat.cast_zero]
    exact ofAdd_eq_one
  rw [← hf]
  refine ⟨inferInstance, ?_⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by rw [hcard]; exact hp.out⟩
  obtain ⟨n, hn⟩ := hN
  rw [Subgroup.index_ker, f.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun h => hn ?_,
    Subgroup.card_top, hcard]
  rw [← MulAction.mem_stabilizer_iff, ← hf, (MonoidHom.range_eq_bot_iff.1 h), MonoidHom.ker_one]
  trivial

section AlgClosed

open IsLocalRing Ideal

variable [IsAlgClosed k] [FiniteDimensional (LaurentSeries k) M] [IsGalois (LaurentSeries k) M]

/-- Over an algebraically closed field every element of the integral closure is congruent to a
constant. -/
theorem exists_sub_mem_maximalIdeal [IsLocalRing (integralClosure k⟦X⟧ M)]
    (c : integralClosure k⟦X⟧ M) : ∃ a : k⟦X⟧,
      c - algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M) a ∈ maximalIdeal (integralClosure k⟦X⟧ M) := by
  have : IsAlgClosed (ResidueField k⟦X⟧) :=
    IsAlgClosed.of_ringEquiv _ _ (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  have := faithfulSMul_base k⟦X⟧ (LaurentSeries k) M
  have : Module.Finite k⟦X⟧ (integralClosure k⟦X⟧ M) :=
    IsIntegralClosure.finite k⟦X⟧ (LaurentSeries k) M _
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ResidueField k⟦X⟧)
    (K := ResidueField (integralClosure k⟦X⟧ M))).2 (residue _ c)
  obtain ⟨a, rfl⟩ := residue_surjective a
  refine ⟨a, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact ha.symm

/-- The order of `π₁` in the integral closure is the degree of `M` over `k((π₁))`. -/
theorem span_tameIntegral_X [IsDiscreteValuationRing (integralClosure k⟦X⟧ M)] :
    Ideal.span {tameIntegral e PowerSeries.X} =
      maximalIdeal (integralClosure k⟦X⟧ M) ^ Nat.card e.fieldRange.fixingSubgroup := by
  have := faithfulSMul_base k⟦X⟧ (LaurentSeries k) M
  have : Module.Finite k⟦X⟧ (integralClosure k⟦X⟧ M) :=
    IsIntegralClosure.finite k⟦X⟧ (LaurentSeries k) M _
  have := isGaloisGroup_integralClosure k⟦X⟧ (LaurentSeries k) M
  have : IsAlgClosed (ResidueField k⟦X⟧) :=
    IsAlgClosed.of_ringEquiv _ _ (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  have h1 := map_maximalIdeal_eq_pow (B := k⟦X⟧) (C := integralClosure k⟦X⟧ M)
    Gal(M/LaurentSeries k)
  have h0 : ramificationGroup Gal(M/LaurentSeries k)
      (maximalIdeal (integralClosure k⟦X⟧ M)) 0 = ⊤ :=
    ramificationGroup_zero_eq_top (A := k⟦X⟧) fun c => exists_sub_mem_maximalIdeal c
  rw [h0, Subgroup.card_top,
    PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton, ← tameIntegral_X_pow e,
    ← Ideal.span_singleton_pow, ← e.fieldRange.fixingSubgroup.card_mul_index,
    index_fixingSubgroup_fieldRange] at h1
  obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq_of_principal (integralClosure k⟦X⟧ M) inferInstance
    (Ideal.span {tameIntegral e PowerSeries.X}) fun h => by
      rw [h, ← Ideal.zero_eq_bot, zero_pow r.ne_zero, eq_comm] at h1
      exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _) h1
  rw [hm, ← pow_mul] at h1
  have h2 := (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field _)
    (maximalIdeal.isMaximal (integralClosure k⟦X⟧ M)).ne_top).injective h1
  rw [hm, Nat.eq_of_mul_eq_mul_right r.pos h2]

/-- If `a` has a pole of order `s` and `y^p - y = a(π₁)`, then `t = y⁻¹` is integral, and `t^p` and
`π₁^s` have the same order. -/
theorem exists_span_pow_eq [IsDiscreteValuationRing (integralClosure k⟦X⟧ M)] {p : ℕ}
    [Fact p.Prime] {a : LaurentSeries k} {s : ℕ} (hs : 0 < s) (ha : a.order = -(s : ℤ)) {y : M}
    (hy : y ^ p - y = e (toTame k r a)) : ∃ t : integralClosure k⟦X⟧ M, (t : M) * y = 1 ∧
      Ideal.span {t} ^ p = Ideal.span {tameIntegral e PowerSeries.X} ^ s := by
  have : IsFractionRing (integralClosure k⟦X⟧ M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension k⟦X⟧ (LaurentSeries k) M _
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = tameIntegral e PowerSeries.X := ⟨_, rfl⟩
  have hϖP : ϖ ∈ maximalIdeal (integralClosure k⟦X⟧ M) := by
    have h1 := span_tameIntegral_X e
    rw [← hϖ] at h1
    exact Ideal.pow_le_self Nat.card_pos.ne' (h1 ▸ Ideal.mem_span_singleton_self ϖ)
  -- `a = π^(-s) u` with a unit `u`
  have hu : IsUnit (tameIntegral e a.powerSeriesPart) := by
    refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    refine coeff_order_eq_zero.not.2 ?_
    rintro rfl
    rw [order_zero] at ha
    omega
  have hua : (tameIntegral e a.powerSeriesPart : M) = (ϖ : M) ^ s * (y ^ p - y) := by
    have h1 : tameSeries k r a.powerSeriesPart = tameRoot k r ^ s * toTame k r a := by
      rw [tameRoot_pow]
      refine (LaurentSeries.ofPowerSeries_powerSeriesPart a).trans ?_
      rw [ha, neg_neg]
      rfl
    have h2 : (ϖ : M) = e (tameRoot k r) := by
      rw [hϖ]
      exact congrArg e HahnSeries.ofPowerSeries_X
    rw [h2, hy, ← map_pow, ← map_mul, ← h1]
    rfl
  -- so `y` is not integral
  have hyC : ∀ c : integralClosure k⟦X⟧ M, (c : M) ≠ y := by
    rintro c rfl
    have h1 : tameIntegral e a.powerSeriesPart = ϖ ^ s * (c ^ p - c) := Subtype.ext hua
    exact hϖP (isUnit_of_dvd_unit ((dvd_pow_self ϖ hs.ne').trans (Dvd.intro _ h1.symm)) hu)
  have hy0 : y ≠ 0 := fun h => hyC 0 h.symm
  obtain ⟨t, ht⟩ : ∃ t : integralClosure k⟦X⟧ M, (t : M) = y⁻¹ := by
    rcases ValuationRing.isInteger_or_isInteger (integralClosure k⟦X⟧ M) y with ⟨c, hc⟩ | h
    · exact absurd hc (hyC c)
    · exact h
  refine ⟨t, by rw [ht, inv_mul_cancel₀ hy0], ?_⟩
  have htu : t ∈ maximalIdeal (integralClosure k⟦X⟧ M) := fun h => by
    obtain ⟨c, hc⟩ := h.exists_right_inv
    refine hyC c ?_
    have h1 := congrArg (fun b : integralClosure k⟦X⟧ M => (b : M)) hc
    exact (eq_inv_of_mul_eq_one_right h1).trans (by rw [ht, inv_inv])
  have h1 : ϖ ^ s * (1 - t ^ (p - 1)) = tameIntegral e a.powerSeriesPart * t ^ p := by
    refine Subtype.ext ?_
    show (ϖ : M) ^ s * (1 - (t : M) ^ (p - 1)) = tameIntegral e a.powerSeriesPart * (t : M) ^ p
    have h2 : y ^ p * y⁻¹ ^ p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
    have h3 : y * y⁻¹ ^ p = y⁻¹ ^ (p - 1) := by
      rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero, mul_comm, inv_mul_cancel_right₀ hy0]
    rw [hua, ht]
    linear_combination -(ϖ : M) ^ s * h2 + (ϖ : M) ^ s * h3
  have h2 : IsUnit (1 - t ^ (p - 1)) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
    (Ideal.pow_mem_of_mem _ htu _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    ← Ideal.span_singleton_mul_left_unit hu (t ^ p), ← h1, Ideal.span_singleton_mul_right_unit h2,
    hϖ]

/-- If `r` is prime to the characteristic, the wild inertia group fixes `k((π₁))`. -/
theorem ramificationGroup_one_le [IsDiscreteValuationRing (integralClosure k⟦X⟧ M)]
    (hr : ((r : ℕ) : k) ≠ 0) :
    ramificationGroup Gal(M/LaurentSeries k) (maximalIdeal (integralClosure k⟦X⟧ M)) 1 ≤
      e.fieldRange.fixingSubgroup := fun σ hσ => by
  have : NeZero ((r : ℕ) : k) := ⟨hr⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = tameIntegral e PowerSeries.X := ⟨_, rfl⟩
  have hϖP := span_tameIntegral_X e
  rw [← hϖ] at hϖP
  have hϖM : (ϖ : M) = e (tameRoot k r) := by
    rw [hϖ]
    exact congrArg e HahnSeries.ofPowerSeries_X
  -- `σ ϖ = ζ ϖ` with a root of unity `ζ ∈ k`
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (r : ℕ)
  let c : k →+* integralClosure k⟦X⟧ M :=
    (algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M)).comp PowerSeries.C
  obtain ⟨ζ, hζ⟩ : ∃ ζ : k, σ • ϖ = c ζ * ϖ := by
    have h0 : (ϖ : M) ≠ 0 := by
      rw [hϖM]
      exact (_root_.map_ne_zero e).2 (HahnSeries.single_ne_zero one_ne_zero)
    have hu : (σ ϖ / ϖ : M) ^ (r : ℕ) = 1 := by
      have h1 : (ϖ : M) ^ (r : ℕ) = algebraMap (LaurentSeries k) M (single 1 1) := by
        rw [hϖM, ← map_pow, tameRoot_pow_self, e.commutes]
      rw [div_pow, ← map_pow, h1, AlgEquiv.commutes, ← h1, div_self (pow_ne_zero _ h0)]
    have h2 : IsPrimitiveRoot (c ζ₀ : M) r := hζ₀.map_of_injective
      (f := (integralClosure k⟦X⟧ M).subtype.comp c) (RingHom.injective _)
    obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one hu
    refine ⟨ζ₀ ^ i, Subtype.ext ?_⟩
    show σ (ϖ : M) = (c (ζ₀ ^ i) : M) * ϖ
    rw [map_pow, SubmonoidClass.coe_pow, hi, div_mul_cancel₀ _ h0]
  have h1 := smul_sub_mem_pow _ (i := 1) (by exact_mod_cast hσ) _ ϖ
    (hϖP ▸ Ideal.mem_span_singleton_self ϖ)
  have hζ1 : ζ = 1 := by
    by_contra hne
    have h2 : IsUnit (c (ζ - 1)) := (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map c
    rw [hζ, ← sub_one_mul, ← map_one c, ← map_sub, Ideal.unit_mul_mem_iff_mem _ h2,
      ← Ideal.span_singleton_le_iff_mem, hϖP, maximalIdeal_pow_le_iff] at h1
    omega
  rw [hζ1, map_one, one_mul] at hζ
  have h2 : (σ.toAlgHom.comp e) (tameRoot k r) = e (tameRoot k r) := by
    rw [← hϖM]
    exact (congrArg σ hϖM.symm).trans (congrArg Subtype.val hζ)
  rintro ⟨_, b, rfl⟩
  exact DFunLike.congr_fun (algHom_ext_tameField h2) b

/-- Let `a` have a pole of order `s` and `y^p - y = a(π₁)`, with `r` and `s` prime to `p`. The
groups `Gal(M/k((π)))^v`, `v > s/r`, fix `π₁` and `y`, and an element of `Gal(M/k((π)))^(s/r)` fixes
`π₁` and moves `y`. -/
theorem upperRamificationGroup_laurent [IsDiscreteValuationRing (integralClosure k⟦X⟧ M)] {p : ℕ}
    [Fact p.Prime] [CharP k p] (hrp : (r : ℕ).Coprime p) {a : LaurentSeries k} {s : ℕ} (hs : 0 < s)
    (hsp : s.Coprime p) (ha : a.order = -(s : ℤ)) {y : M} (hy : y ^ p - y = e (toTame k r a)) :
    (∀ v : ℝ, (s : ℝ) / r < v → ∀ σ ∈ upperRamificationGroup Gal(M/LaurentSeries k)
      (maximalIdeal (integralClosure k⟦X⟧ M)) v, σ ∈ e.fieldRange.fixingSubgroup ∧ σ y = y) ∧
    ∃ σ ∈ upperRamificationGroup Gal(M/LaurentSeries k)
      (maximalIdeal (integralClosure k⟦X⟧ M)) (s / r),
      σ ∈ e.fieldRange.fixingSubgroup ∧ σ y ≠ y := by
  have := faithfulSMul_base k⟦X⟧ (LaurentSeries k) M
  have : Module.Finite k⟦X⟧ (integralClosure k⟦X⟧ M) :=
    IsIntegralClosure.finite k⟦X⟧ (LaurentSeries k) M _
  have : FaithfulSMul Gal(M/LaurentSeries k) (integralClosure k⟦X⟧ M) :=
    (isGaloisGroup_integralClosure k⟦X⟧ (LaurentSeries k) M).faithful
  have : IsAlgClosed (ResidueField k⟦X⟧) :=
    IsAlgClosed.of_ringEquiv _ _ (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  have : PerfectField (ResidueField (integralClosure k⟦X⟧ M)) :=
    Algebra.IsAlgebraic.perfectField (K := ResidueField k⟦X⟧)
  have : CharP (integralClosure k⟦X⟧ M) p := charP_of_injective_ringHom
    (f := (algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M)).comp PowerSeries.C) (RingHom.injective _) p
  have : CharP M p := charP_of_injective_ringHom
    (f := (integralClosure k⟦X⟧ M).subtype.comp
      ((algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M)).comp PowerSeries.C)) (RingHom.injective _) p
  obtain ⟨N, hN⟩ : ∃ N, N = e.fieldRange.fixingSubgroup := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := exists_adjoin_eq_top k⟦X⟧ (integralClosure k⟦X⟧ M)
  have hfix : ∀ (n : N) (b : TameField k r), n • e b = e b := fun n b => by
    have h1 : n.1 ∈ e.fieldRange.fixingSubgroup := hN ▸ n.2
    exact h1 ⟨e b, b, rfl⟩
  obtain ⟨σ₀, hσ₀, hσ₀y⟩ := exists_fixingSubgroup_apply_ne e hs hsp ha hy
  rw [← hN] at hσ₀
  obtain ⟨H, hH⟩ : ∃ H, H = MulAction.stabilizer N y := ⟨_, rfl⟩
  obtain ⟨hnormal, hindex⟩ :=
    exists_normal_index_eq (N := N) (fun n => hfix n _) hy ⟨⟨σ₀, hσ₀⟩, hσ₀y⟩
  rw [← hH] at hnormal hindex
  have hcard : Nat.card N = Nat.card H * p := by rw [← H.card_mul_index, hindex]
  have hϖ := span_tameIntegral_X e
  obtain ⟨t, hty, ht⟩ := exists_span_pow_eq e hs ha hy
  rw [← hN, hcard] at hϖ
  have htP : Ideal.span {t} = maximalIdeal (integralClosure k⟦X⟧ M) ^ (Nat.card H * s) := by
    obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq_of_principal (integralClosure k⟦X⟧ M) inferInstance
      (Ideal.span {t}) fun h => by
        rw [Ideal.span_singleton_eq_bot] at h
        rw [h, ZeroMemClass.coe_zero, zero_mul] at hty
        exact zero_ne_one hty
    rw [hm, hϖ, ← pow_mul, ← pow_mul, mul_right_comm] at ht
    have h2 := (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field _)
      (maximalIdeal.isMaximal (integralClosure k⟦X⟧ M)).ne_top).injective ht
    rw [hm, Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos h2]
  have hσt : ∀ σ : Gal(M/LaurentSeries k), σ • t = t ↔ σ y = y := fun σ => by
    rw [Subtype.ext_iff, eq_inv_of_mul_eq_one_right hty, map_inv₀, inv_inj]
    rfl
  have hA : ∀ c : integralClosure k⟦X⟧ M, ∃ a : k⟦X⟧,
      c - algebraMap k⟦X⟧ (integralClosure k⟦X⟧ M) a ∈ maximalIdeal (integralClosure k⟦X⟧ M) :=
    fun c => exists_sub_mem_maximalIdeal c
  have hfix' : ∀ n : N, n • tameIntegral e PowerSeries.X = tameIntegral e PowerSeries.X :=
    fun n => Subtype.ext (hfix n _)
  have htr : ∀ n : N, ∃ i : ℕ, n • t * (1 + i * t) = t := fun n => by
    have h1 : (n • y) ^ p - n • y = e (toTame k r a) := by rw [← smul_pow', ← smul_sub, hy, hfix]
    obtain ⟨i, hi⟩ := ArtinSchreier.exists_eq_add_natCast ⟨y, hy⟩ ⟨n • y, h1⟩
    refine ⟨i, Subtype.ext ?_⟩
    have h2 : n • (t : M) * (y + i) = 1 := by rw [← hi, ← smul_mul', hty, smul_one]
    show n • (t : M) * (1 + i * t) = t
    linear_combination (t : M) * h2 - n • (t : M) * hty
  have hHt : ∀ n, n ∈ H ↔ n • t = t := fun n => by
    rw [hH]
    exact (hσt n).symm
  have hHtop : H ≠ ⊤ := fun h =>
    (Fact.out : p.Prime).ne_one (by rw [← hindex, h, Subgroup.index_top])
  have hr : ((r : ℕ) : k) ≠ 0 := fun h => (Fact.out : p.Prime).one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes hrp ((CharP.cast_eq_zero_iff k p _).1 h) dvd_rfl)
  have h1 := ramificationGroup_one_le e hr
  rw [← hN] at h1
  have h2 := upperRamificationGroup_artinSchreier_of_le (A := k⟦X⟧) (C := integralClosure k⟦X⟧ M)
    (G := Gal(M/LaurentSeries k)) (p := p) hA hx h1 H hs hsp htP hϖ hfix' htr hHt hHtop
  simp only [ne_eq, hσt] at h2
  rw [← index_fixingSubgroup_fieldRange e, ← hN]
  exact h2

end AlgClosed

end ComplementaryLemmas.LocalGalois
