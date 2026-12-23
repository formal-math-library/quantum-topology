/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Family
import Canon.Lemmas.Cluster.Scattering.Mutation.Paths
import Canon.Lemmas.Cluster.Scattering.ThetaFamily
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The crossing of the hyperplane of a unit vector

In a cluster family the series on the hyperplane of `e k` is `(1 + X) ^ (d k / D)` at every generic
point. So its crossing multiplies each layer of degrees with the same coordinates off `k` by a
power of `1 + X`, and such a multiplication commutes with the reflection of a layer.

## Main statements

* `Cluster.reflect_binomial_layer`;
* `Cluster.IsClusterFamily.series_single`;
* `Cluster.IsClusterFamily.coeff_pathTransport_cross_single`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

/-- Convolution with `(1 + X) ^ H` commutes with reflection. -/
theorem reflect_binomial_layer {K : Type*} [CommRing K] (C H : ℕ) (a a' b b' : ℕ → K)
    (hb : ∀ i, b i = ∑ l ∈ Finset.range (i + 1), (H.choose l : K) * a (i - l))
    (hb' : ∀ i, b' i = ∑ l ∈ Finset.range (i + 1), (H.choose l : K) * a' (i - l))
    (ha : ∀ i, a i = if i ≤ C then a' (C - i) else 0)
    (ha' : ∀ i, a' i = if i ≤ C then a (C - i) else 0) (i : ℕ) :
    b i = if i ≤ C + H then b' (C + H - i) else 0 := by
  classical
  set Q : Polynomial K := (1 + Polynomial.X) ^ H with hQdef
  have hpoly : ∀ f : ℕ → K, (∀ i, C < i → f i = 0) → ∃ P : Polynomial K,
      P.natDegree ≤ C ∧ ∀ i, P.coeff i = f i := by
    intro f hf
    refine ⟨∑ i ∈ Finset.range (C + 1), Polynomial.monomial i (f i), ?_, fun i => ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (Polynomial.natDegree_monomial_le _).trans ?_
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs with h
      · rfl
      · exact (hf i (by omega)).symm
  obtain ⟨P, hPd, hP⟩ := hpoly a fun i hi => by rw [ha, if_neg (by omega)]
  obtain ⟨P', hP'd, hP'⟩ := hpoly a' fun i hi => by rw [ha', if_neg (by omega)]
  have hrefl : Polynomial.reflect C P' = P := by
    ext i
    rw [Polynomial.coeff_reflect, hP', hP, ha]
    by_cases h : i ≤ C
    · rw [Polynomial.revAt_le h, if_pos h]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), if_neg h, ha', if_neg h]
  have hQd : Q.natDegree ≤ H := by
    refine (Polynomial.natDegree_pow_le_of_le (m := 1) H ?_).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X_le])
  have hQ : Polynomial.reflect H Q = Q := by
    ext i
    rw [Polynomial.coeff_reflect, hQdef, Polynomial.coeff_one_add_X_pow,
      Polynomial.coeff_one_add_X_pow]
    by_cases h : i ≤ H
    · rw [Polynomial.revAt_le h, Nat.choose_symm h]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
  have hmul : ∀ (f : ℕ → K) (R : Polynomial K), (∀ i, R.coeff i = f i) → ∀ i,
      (Q * R).coeff i = ∑ l ∈ Finset.range (i + 1), (H.choose l : K) * f (i - l) := by
    intro f R hR i
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => Q.coeff x * R.coeff y) i]
    exact Finset.sum_congr rfl fun l _ => by rw [hQdef, Polynomial.coeff_one_add_X_pow, hR]
  rw [hb i, ← hmul a P hP i, hb' (C + H - i), ← hmul a' P' hP' (C + H - i)]
  split_ifs with h
  · rw [← hrefl]
    conv_lhs => rw [← hQ]
    rw [← Polynomial.reflect_mul _ _ hQd hP'd, Polynomial.coeff_reflect, Nat.add_comm H C,
      Polynomial.revAt_le h]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add hQd hPd)) (by omega)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

omit [DecidableEq ι] in
/-- The covector of a unit vector reads its coordinate. -/
theorem intPairing_wallNormal_single (k : ex) (z : ι → ℝ) :
    intPairing (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) z = z k := by
  classical
  have hw : ∀ i : ι, wallNormal (Finsupp.single k 1 : ex →₀ ℕ) i = if i = k then 1 else 0 := by
    intro i
    by_cases hi : i ∈ ex
    · lift i to ex using hi
      rw [wallNormal_coe]
      rcases eq_or_ne i k with rfl | hik
      · simp
      · rw [Finsupp.single_eq_of_ne hik, if_neg fun e => hik (Subtype.ext e)]
        rfl
    · rw [wallNormal_of_notMem _ hi, if_neg fun e => hi (by rw [e]; exact k.2)]
  simp [intPairing, dotProduct, hw]

omit [DecidableEq ι] in
/-- The height over a unit vector reads the coordinate. -/
theorem wallHeight_single (k : ex) (m : ι → ℤ) :
    wallHeight (Finsupp.single k 1 : ex →₀ ℕ) m = m k := by
  have h := intPairing_wallNormal_single k fun i => (m i : ℝ)
  rw [intPairing_intCast, dotProduct_comm] at h
  exact Int.cast_injective h

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate that does not vanish along a path keeps its sign. -/
theorem pos_of_forall_ne_zero {γ : ℝ → ι → ℝ} (hγ : Continuous γ) {e : ℝ} {i : ι}
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t i ≠ 0) (he : 0 < e * γ (1 / 2) i) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e * γ t i := by
  intro t ht
  by_contra hle
  have hcont : ContinuousOn (fun s => e * γ s i) (Set.uIcc (1 / 2) t) :=
    ((continuous_apply i).comp hγ).const_smul e |>.continuousOn
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcont
    (Set.mem_uIcc.2 (Or.inr ⟨not_lt.1 hle, he.le⟩))
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht hs
  exact hne s hsI ((mul_eq_zero.1 hs0).resolve_left (left_ne_zero_of_mul he.ne'))

omit [DecidableEq ι] in
/-- Next to a point of a closed side of a hyperplane there is a point on no rational hyperplane on
the open side, with the signs of the point on given covectors. -/
theorem exists_isGenericOn_zero_side {k : ex} {x : ι → ℝ} {e : ℝ} (hx : 0 ≤ e * x k) (he : e ≠ 0)
    (S : Finset (ι → ℤ)) :
    ∃ a : ι → ℝ, IsGenericOn 0 a ∧ 0 < e * a k ∧
      ∀ p ∈ S, intPairing p x ≠ 0 → 0 < intPairing p a * intPairing p x := by
  classical
  let U : Set (ι → ℝ) := ⋂ p ∈ S.filter fun p => intPairing p x ≠ 0,
    {z | 0 < intPairing p z * intPairing p x}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const ((continuous_intPairing p).mul continuous_const)
  have hxU : x ∈ U := Set.mem_iInter₂.2 fun p hp =>
    mul_self_pos.2 (Finset.mem_filter.1 hp).2
  have hV : IsOpen {z : ι → ℝ | 0 < e * z k} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply _))
  have hlim : Filter.Tendsto (fun s : ℝ => x + (s * e) • Pi.single (k : ι) (1 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have hcont : Continuous fun s : ℝ => x + (s * e) • Pi.single (k : ι) (1 : ℝ) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((hlim.eventually (hU.mem_nhds hxU)).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hw : x + (s * e) • Pi.single (k : ι) (1 : ℝ) ∈ U ∩ {z : ι → ℝ | 0 < e * z k} := by
    refine ⟨hs, ?_⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    nlinarith [mul_pos (Set.mem_Ioi.1 hs0) (mul_self_pos.2 he)]
  obtain ⟨a, ha, hag⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left _)
    ((hU.inter hV).mem_nhds hw)
  exact ⟨a, hag, ha.2, fun p hp hne =>
    Set.mem_iInter₂.1 ha.1 p (Finset.mem_filter.2 ⟨hp, hne⟩)⟩

omit [Fintype ι] in
/-- A sum over the antidiagonal of terms that vanish unless the second degree is a multiple of
`e k`. -/
theorem sum_antidiagonal_eq_sum_single {R : Type*} [AddCommMonoid R] (k : ex)
    (h : (ex →₀ ℕ) × (ex →₀ ℕ) → R) (ν : ex →₀ ℕ)
    (hh : ∀ p ∈ antidiagonal ν, offDegree k p.2 ≠ 0 → h p = 0) :
    ∑ p ∈ antidiagonal ν, h p = ∑ l ∈ Finset.range (ν k + 1),
      h (ν.update k (ν k - l), Finsupp.single k l) := by
  classical
  symm
  refine Finset.sum_of_injOn (fun l => (ν.update k (ν k - l), Finsupp.single k l))
    (fun l _ l' _ hl => Finsupp.single_injective k (congrArg Prod.snd hl)) (fun l hl => ?_)
    (fun p hp hpim => ?_) (fun l _ => rfl)
  · rw [Finset.mem_coe, Finset.mem_range] at hl
    rw [Finset.mem_coe, mem_antidiagonal]
    ext i
    rcases eq_or_ne i k with rfl | hi
    · simp
      omega
    · simp [Function.update_of_ne hi, Finsupp.single_eq_of_ne hi]
  · refine by_contra fun hne => ?_
    have h0 : offDegree k p.2 = 0 := by_contra fun h0 => hne (hh p hp h0)
    refine hpim ⟨p.2 k, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range, ← mem_antidiagonal.1 hp]
      simp
    · refine Prod.ext ?_ (offDegree_eq_zero_iff.1 h0).symm
      rw [← mem_antidiagonal.1 hp]
      ext i
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [Function.update_of_ne hi, show p.2 i = 0 by
          rw [offDegree_eq_zero_iff.1 h0, Finsupp.single_eq_of_ne hi]]

variable {K : Type*} [Field K] [CharZero K] {B : Matrix ι ex ℤ} {d : ι → ℕ+}
  {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

omit [CharZero K] in
/-- A transport has constant coefficient one. -/
theorem IsConsistentFamily.coeff_pathTransport_zero (hF : IsConsistentFamily B (1 : Kˣ) F)
    {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (pathTransport B 1 F a b m) = 1 :=
  (hF.coeff_pathTransport_of_sign ha hb (ν := 0)
    (fun _ hp hp0 => absurd (nonpos_iff_eq_zero.1 hp) hp0) m le_rfl).trans (if_pos rfl)

namespace IsClusterFamily

/-- On the hyperplane of `e k` the series is `(1 + X) ^ (d k / D)` at every generic point. -/
theorem series_single (hF : IsClusterFamily B d F) (k : ex) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) x) :
    F (Finsupp.single k 1) x = ratPower (1 + PowerSeries.X) ((d k : ℕ) / multiplierLcm d : ℚ) := by
  classical
  set u : ex →₀ ℕ := Finsupp.single k 1 with hu
  have hn : Finset.univ.gcd u = 1 := gcd_single_one k
  ext j
  obtain ⟨T₀, hT₀⟩ := hF.far u hn x j
  have hdir : intPairing (wallNormal u) (fun i => (wallExponent B u i : ℝ)) = 0 := by
    rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hF.skew,
      Int.cast_zero]
  obtain ⟨T, hT, hy⟩ := hx.exists_add_smul_ge hdir T₀
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, h0, h1, he₁, he₂, hz₁, hz₂, hd₁, hd₂⟩ :=
    exists_isGenericPath_pair (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx hy
  have key : ∀ γ : ℝ → ι → ℝ, IsGenericPath γ →
      (∀ t, intPairing (wallNormal u) (γ t) = 0 ↔ t = 1 / 2) →
      (∀ t, intPairing (wallNormal u) (deriv γ t) < 0) → γ 0 ≠ γ 1 →
      MvPowerSeries.coeff (j • u) (pathTransport B 1 F (γ 0) (γ 1) (Pi.single (k : ι) 1)) =
        PowerSeries.coeff j (F u (γ (1 / 2))) := by
    intro γ hγ hz hd hne
    obtain ⟨ts, Ns, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) (max 1 (j • u).degree)
    have hhalf : (1 / 2 : ℝ) ∈ ts ∧ ∃ b : ℕ, u = b • Ns (1 / 2) :=
      hts.2.2 _ ⟨by norm_num, by norm_num⟩ u (ne_zero_of_gcd_eq_one hn)
        ((by simp [hu] : u.degree ≤ 1).trans (le_max_left _ _)) ((hz _).2 rfl)
    obtain ⟨hmem, b, hb⟩ := hhalf
    have hN : Ns (1 / 2) = u :=
      (eq_of_zsmul_wallNormal (n := Ns (1 / 2)) (n' := u) (hts.2.1 _ hmem).2.1 hn (a := 1)
        (b := (b : ℤ)) one_ne_zero (by rw [one_smul, hb, wallNormal_nsmul])).symm
    have hfilter : ts.filter (fun t => decide (Ns t = u)) = [1 / 2] := by
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup ((hts.1.imp fun h => h.ne).filter _)
        (List.nodup_singleton _)).2 fun t => ?_)
      rw [List.mem_filter, List.mem_singleton, decide_eq_true_eq]
      exact ⟨fun ⟨ht, he⟩ => (hz t).1 (he ▸ (hts.2.1 t ht).2.2.2),
        fun he => he ▸ ⟨hmem, hN⟩⟩
    rw [hF.consistent.coeff_pathTransport_eq hγ hne hts (le_max_right _ _),
      ← coeff_eventProduct_filter (1 : Kˣ) (fun n => decide (n = u))
        (isEventSeq_crossingEvent hF.consistent.1 hts) (ν := j • u) (fun e he hle => ?_) _ le_rfl]
    · rw [List.filter_map, show ts.filter ((fun e : (ex →₀ ℕ) × PowerSeries K × SignType =>
        decide (e.1 = u)) ∘ crossingEvent F γ Ns) = [1 / 2] from hfilter, List.map_singleton,
        eventProduct, eventProduct, crossingComp_one_left]
      simp only [crossingEvent, hN, sign_neg (hd _)]
      rw [coeff_wallAutomorphism_one_nsmul (ne_zero_of_gcd_eq_one hn) (hF.consistent.1 _ _)
        (by decide), wallHeight_single, Pi.single_eq_same]
      simpa using congrArg (PowerSeries.coeff j) (ratPower_natCast (hF.consistent.1 u (γ (1/2))) 1)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      refine decide_eq_true (eq_single_of_offDegree_eq_zero (hts.2.1 t ht).2.1 ?_)
      change Ns t ≤ j • u at hle
      change offDegree k (Ns t) = 0
      have h := offDegree_add k (Ns t) (j • u - Ns t)
      rw [add_tsub_cancel_of_le hle, offDegree_nsmul, hu, offDegree, Finsupp.erase_single] at h
      simp at h
      omega
  have hne₁ : γ₁ 0 ≠ γ₁ 1 := by
    intro h
    have hanti : StrictAnti fun t => intPairing (wallNormal u) (γ₁ t) :=
      strictAnti_of_deriv_neg fun t => by
        rw [(hasDerivAt_intPairing_comp _ ((hγ₁.1.differentiable (by simp)) t)).deriv]
        exact hd₁ t
    exact (hanti zero_lt_one).ne' (congrArg (intPairing (wallNormal u)) h)
  have e1 := key γ₁ hγ₁ hz₁ hd₁ hne₁
  have e2 := key γ₂ hγ₂ hz₂ hd₂ (h0 ▸ h1 ▸ hne₁)
  rw [← h0, ← h1, e1, he₁, he₂, hT₀ T hT hy, farSeries_single] at e2
  rw [e2, rescaleExponent, normalMultiplier_single]

/-- Across a generic point of the hyperplane of `e k` the transport from the side `f` multiplies
by a power of `1 + X`. -/
theorem coeff_pathTransport_cross_single (hF : IsClusterFamily B d F) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) x) {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (hak : 0 < (f : ℝ) * a k)
    (hbk : (f : ℝ) * b k < 0) {ν : ex →₀ ℕ}
    (hsigns : ∀ p ≤ ν, intPairing (wallNormal p) x ≠ 0 →
      0 < intPairing (wallNormal p) a * intPairing (wallNormal p) x ∧
      0 < intPairing (wallNormal p) b * intPairing (wallNormal p) x)
    (m : ι → ℤ) {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    MvPowerSeries.coeff μ (pathTransport B 1 F a b m) =
      if offDegree k μ = 0 then PowerSeries.coeff (μ k)
        (ratPower (1 + PowerSeries.X : PowerSeries K)
          (((d k : ℕ) / multiplierLcm d : ℚ) * (f * m k : ℤ)))
      else 0 := by
  classical
  set u : ex →₀ ℕ := Finsupp.single k 1 with hu
  have hn : Finset.univ.gcd u = 1 := gcd_single_one k
  set σ : SignType := -SignType.sign f with hσdef
  have hσ : σ ≠ 0 := by rcases hf with rfl | rfl <;> simp [hσdef]
  have hσf : (σ : ℤ) = -f := by rcases hf with rfl | rfl <;> simp [hσdef]
  have hside : ∀ (w : ι → ℝ), 0 < (f : ℝ) * w k → ∀ p ≤ ν, p ≠ 0 →
      intPairing (wallNormal p) x = 0 →
      SignType.sign (intPairing (wallNormal p) w) = SignType.sign f := by
    intro w hw p hp hp0 hp'
    obtain ⟨g, rfl⟩ := hx.exists_eq_nsmul hn hp'
    have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hp0 (by simp [h]))
    rw [wallNormal_nsmul, intPairing_zsmul_left, intPairing_wallNormal_single, Int.cast_natCast]
    rcases hf with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hw
      rw [sign_pos (mul_pos hg hw), sign_pos one_pos]
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at hw
      rw [sign_neg (mul_neg_of_pos_of_neg hg hw), sign_neg (by norm_num : (-1 : ℤ) < 0)]
  rw [hF.consistent.coeff_pathTransport_cross hF.skew hn hx ha hb hσ (ν := ν)
    (fun p hp hp0 => ⟨fun h => (hsigns p hp h).1, fun h => by
      rw [hside a hak p hp hp0 h, hσdef, neg_neg]⟩)
    (fun p hp hp0 => ⟨fun h => (hsigns p hp h).2, fun h => by
      have h' := hside (-b) (by simp only [Pi.neg_apply]; linarith) p hp hp0 h
      rw [← neg_one_smul ℝ b, intPairing_smul_right, neg_one_mul, Left.sign_neg] at h'
      rw [hσdef, ← h', neg_neg]⟩) m hμ, hF.series_single k hx]
  have hcr : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries K) = 1 := by simp
  split_ifs with h0
  · obtain ⟨hμe, hk⟩ : μ = (μ k) • u ∧ True := ⟨by
      rw [hu, Finsupp.smul_single_one]; exact offDegree_eq_zero_iff.1 h0, trivial⟩
    conv_lhs => rw [hμe]
    rw [coeff_wallAutomorphism_one_nsmul (ne_zero_of_gcd_eq_one hn)
        (constantCoeff_ratPower hcr _) hσ, wallHeight_single, ratPower_ratPower hcr, hσf, neg_neg]
  · rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero]
    intro i e
    rw [e, offDegree_nsmul, hu, offDegree, Finsupp.erase_single] at h0
    simp at h0

end IsClusterFamily

end Cluster
