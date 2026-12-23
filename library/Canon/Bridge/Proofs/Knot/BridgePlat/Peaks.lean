import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Periodic functions with two separated peaks

A function of period one with simple critical points, two peaks above a level and two troughs
below it rises and falls in turn between four critical parameters a period. A small multiple of
another periodic function may be added to it without spoiling this.

## Main definitions

* `Canon.BridgePlat.IsTwoPeaked`: the property, with the critical parameters.

## Main results

* `Canon.BridgePlat.exists_isTwoPeaked`
* `Canon.BridgePlat.IsTwoPeaked.eventually_add_mul`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgePlat

/-- The function has the critical parameters `t`, four a period, rises after those with even
numbers, which are below the level `c`, and falls after the others, which are above it. -/
structure IsTwoPeaked (f : ℝ → ℝ) (t : ℤ → ℝ) (c : ℝ) : Prop where
  lt_succ : ∀ i, t i < t (i + 1)
  add_four : ∀ i, t (i + 4) = t i + 1
  rises : ∀ i, Even i → ∀ s ∈ Ioo (t i) (t (i + 1)), 0 < deriv f s
  falls : ∀ i, ¬ Even i → ∀ s ∈ Ioo (t i) (t (i + 1)), deriv f s < 0
  crit : ∀ i, deriv f (t i) = 0
  simple : ∀ i, deriv (deriv f) (t i) ≠ 0
  low : ∀ i, Even i → f (t i) < c
  high : ∀ i, ¬ Even i → c < f (t i)

/-- Four parameters repeated with period one. -/
def extendPeriod (a : Fin 4 → ℝ) (i : ℤ) : ℝ :=
  a ⟨(i % 4).toNat, by omega⟩ + (i / 4 : ℤ)

/-- The repeated parameters are four a period. -/
theorem extendPeriod_add_four (a : Fin 4 → ℝ) (i : ℤ) :
    extendPeriod a (i + 4) = extendPeriod a i + 1 := by
  have h₁ : (i + 4) % 4 = i % 4 := by omega
  have h₂ : (i + 4) / 4 = i / 4 + 1 := by omega
  simp only [extendPeriod, h₁, h₂]
  push_cast
  ring

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} (hper : Periodic f 1) : Periodic (deriv f) 1 := fun s => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g s) (funext hper)

/-- A property of an integer and a real that is kept by the shift by four and by one holds
everywhere once it holds for four numbers. -/
theorem forall_int_of_four {P : ℤ → Prop} (hs : ∀ i, P (i + 4) ↔ P i)
    (h : ∀ i : Fin 4, P (i : ℕ)) : ∀ i, P i := by
  have key : ∀ (k : ℤ) (i : ℤ), P (i + 4 * k) ↔ P i := fun k i => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih, ← hs (i + 4 * k)]; ring_nf
    | pred k ih => rw [← ih, ← hs (i + 4 * (-k - 1))]; ring_nf
  intro i
  have := (key (i / 4) (i % 4)).2 (by
    have := h ⟨(i % 4).toNat, by omega⟩
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg i (by norm_num : (4 : ℤ) ≠ 0))] using this)
  rwa [show i % 4 + 4 * (i / 4) = i by omega] at this

variable {f g : ℝ → ℝ}

/-- The four parameters of a period, with the signs of the derivative between them, make a
two-peaked function. -/
theorem isTwoPeaked_extendPeriod (hper : Periodic f 1) {a : Fin 4 → ℝ} {c : ℝ}
    (h01 : a 0 < a 1) (h12 : a 1 < a 2) (h23 : a 2 < a 3) (h34 : a 3 < a 0 + 1)
    (r₀ : ∀ s ∈ Ioo (a 0) (a 1), 0 < deriv f s) (f₁ : ∀ s ∈ Ioo (a 1) (a 2), deriv f s < 0)
    (r₂ : ∀ s ∈ Ioo (a 2) (a 3), 0 < deriv f s) (f₃ : ∀ s ∈ Ioo (a 3) (a 0 + 1), deriv f s < 0)
    (hcrit : ∀ i, deriv f (a i) = 0 ∧ deriv (deriv f) (a i) ≠ 0)
    (hlow : f (a 0) < c ∧ f (a 2) < c) (hhigh : c < f (a 1) ∧ c < f (a 3)) :
    IsTwoPeaked f (extendPeriod a) c := by
  set t := extendPeriod a
  have ht : ∀ i, t (i + 4) = t i + 1 := extendPeriod_add_four a
  have hd := periodic_deriv hper
  have hdd := periodic_deriv hd
  have h4 : t 4 = a 0 + 1 := by simp [t, extendPeriod]
  have h3 : t 3 = a 3 := by norm_num [t, extendPeriod]; rfl
  have h2 : t 2 = a 2 := by norm_num [t, extendPeriod]; rfl
  have h1 : t 1 = a 1 := by norm_num [t, extendPeriod]
  have h0 : t 0 = a 0 := by simp [t, extendPeriod]
  have hev : ∀ i : ℤ, (Even (i + 4) ↔ Even i) := fun i => by
    simp [parity_simps, show Even (4 : ℤ) by decide]
  have hint : ∀ i s, s ∈ Ioo (t (i + 4)) (t (i + 4 + 1)) ↔ s - 1 ∈ Ioo (t i) (t (i + 1)) :=
    fun i s => by
      rw [show i + 4 + 1 = i + 1 + 4 by ring, ht, ht]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsub : ∀ s, deriv f (s - 1) = deriv f s := fun s => hd.sub_eq s
  have hval : ∀ i, f (t (i + 4)) = f (t i) ∧ deriv f (t (i + 4)) = deriv f (t i) ∧
      deriv (deriv f) (t (i + 4)) = deriv (deriv f) (t i) := fun i => by
    rw [ht]
    exact ⟨hper _, hd _, hdd _⟩
  refine ⟨?_, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine forall_int_of_four (fun i => ?_) fun i => ?_
    · rw [show i + 4 + 1 = i + 1 + 4 by ring, ht, ht, add_lt_add_iff_right]
    · fin_cases i <;> norm_num [h0, h1, h2, h3, h4, h01, h12, h23, h34]
  · refine forall_int_of_four (fun i => ?_) fun i => ?_
    · simp only [hev, hint]
      exact imp_congr_right fun _ => ⟨fun h s hs => by
          simpa [hd s] using h (s + 1) (by simpa using hs),
        fun h s hs => hsub s ▸ h (s - 1) hs⟩
    · fin_cases i <;> intro he <;> norm_num [h0, h1, h2, h3, h4] <;>
        first
          | exact fun s h h' => r₀ s ⟨h, h'⟩
          | exact fun s h h' => r₂ s ⟨h, h'⟩
          | exact absurd he (by decide)
  · refine forall_int_of_four (fun i => ?_) fun i => ?_
    · simp only [hev, hint]
      exact imp_congr_right fun _ => ⟨fun h s hs => by
          simpa [hd s] using h (s + 1) (by simpa using hs),
        fun h s hs => hsub s ▸ h (s - 1) hs⟩
    · fin_cases i <;> intro he <;> norm_num [h0, h1, h2, h3, h4] <;>
        first
          | exact fun s h h' => f₁ s ⟨h, h'⟩
          | exact fun s h h' => f₃ s ⟨h, h'⟩
          | exact absurd (by decide) he
  · refine forall_int_of_four (fun i => by rw [(hval i).2.1]) fun i => ?_
    fin_cases i <;> norm_num [h0, h1, h2, h3, (hcrit _).1]
  · refine forall_int_of_four (fun i => by rw [(hval i).2.2]) fun i => ?_
    fin_cases i <;> norm_num [h0, h1, h2, h3, (hcrit _).2]
  · refine forall_int_of_four (fun i => by rw [hev, (hval i).1]) fun i => ?_
    fin_cases i <;> intro he <;>
      first
        | simpa [h0] using hlow.1
        | simpa [h2] using hlow.2
        | exact absurd he (by decide)
  · refine forall_int_of_four (fun i => by rw [hev, (hval i).1]) fun i => ?_
    fin_cases i <;> intro he <;>
      first
        | simpa [h1] using hhigh.1
        | simpa [h3] using hhigh.2
        | exact absurd (by decide) he

/-- After a peak the derivative is negative up to the next critical parameter. -/
theorem deriv_neg_of_isLocalMax (hf : ContDiff ℝ ∞ f) (hM : HasSimpleCriticalPoints f) {m n : ℝ}
    (hm : IsLocalMax f m) (hmn : m < n) (hz : ∀ x ∈ Ioo m n, deriv f x ≠ 0) :
    ∀ x ∈ Ioo m n, deriv f x < 0 := by
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  obtain ⟨h₁, h₂⟩ := (hM.isLocalMax_iff hf.continuous).1 hm
  obtain ⟨p, hpneg, hpmn⟩ := (((eventually_deriv_sign h₂ h₁).filter_mono
    (nhdsWithin_le_nhds (s := Ioi m))).and
      (Ioo_mem_nhdsGT hmn : ∀ᶠ p in 𝓝[>] m, p ∈ Ioo m n)).exists
  intro x hx
  by_contra hc
  rcases (hz x hx).lt_or_gt with h | h
  · exact hc h
  · have hp : deriv f p < 0 := hpneg.1 hpmn.1
    rcases le_total p x with hle | hle
    · obtain ⟨z, hz', hz0⟩ := intermediate_value_Icc hle hd.continuousOn ⟨hp.le, h.le⟩
      exact hz z ⟨hpmn.1.trans_le hz'.1, hz'.2.trans_lt hx.2⟩ hz0
    · obtain ⟨z, hz', hz0⟩ := intermediate_value_Icc' hle hd.continuousOn ⟨hp.le, h.le⟩
      exact hz z ⟨hx.1.trans_le hz'.1, hz'.2.trans_lt hpmn.2⟩ hz0

/-- After a trough the derivative is positive up to the next critical parameter. -/
theorem deriv_pos_of_isLocalMin (hf : ContDiff ℝ ∞ f) (hM : HasSimpleCriticalPoints f) {m n : ℝ}
    (hm : IsLocalMax (fun s => -f s) m) (hmn : m < n) (hz : ∀ x ∈ Ioo m n, deriv f x ≠ 0) :
    ∀ x ∈ Ioo m n, 0 < deriv f x := fun x hx => by
  have := deriv_neg_of_isLocalMax hf.neg hM.neg hm hmn
    (fun y hy h => hz y hy (by simpa [deriv.fun_neg] using h)) x hx
  simpa [deriv.fun_neg] using this

/-- A periodic function with simple critical points and two peaks, above a level that is above
its troughs, is two-peaked. -/
theorem exists_isTwoPeaked (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1)
    (hM : HasSimpleCriticalPoints f) (h2 : (peaks f).ncard = 2) {c : ℝ}
    (hhigh : ∀ s, IsLocalMax f s → c < f s)
    (hlow : ∀ s, IsLocalMax (fun u => -f u) s → f s < c) :
    ∃ t, IsTwoPeaked f t c := by
  obtain ⟨m, hm⟩ : ∃ m, IsLocalMax f m := by
    obtain ⟨x, ⟨m, hm, -⟩⟩ := nonempty_of_ncard_ne_zero (h2.trans_ne two_ne_zero)
    exact ⟨m, hm⟩
  have hfin : {s ∈ Ico m (m + 1) | IsLocalMax f s}.Finite :=
    (hM.finite_critical hf m (m + 1)).subset fun s hs =>
      ⟨Ico_subset_Icc_self hs.1, hs.2.deriv_eq_zero⟩
  have hcard : {s ∈ Ico m (m + 1) | IsLocalMax f s}.ncard = 2 := (ncard_peaks hper m).symm.trans h2
  have hmem : m ∈ {s ∈ Ico m (m + 1) | IsLocalMax f s} := ⟨⟨le_rfl, by linarith⟩, hm⟩
  have hm' : IsLocalMax f (m + 1) := by
    simpa using (isLocalMax_add_intCast_iff hper m 1).2 hm
  have hN : Periodic (fun u => -f u) 1 := fun u => by simp [hper u]
  have hnn : (fun u => - -f u) = f := funext fun u => neg_neg (f u)
  have hdz : ∀ {s}, IsLocalMax (fun u => -f u) s → deriv f s = 0 := fun {s} h => by
    simpa [deriv.fun_neg] using h.deriv_eq_zero
  have hnot : ∀ {s}, IsLocalMax (fun u => -f u) s → ¬ IsLocalMax f s := fun {s} h h' => by
    linarith [hlow s h, hhigh s h']
  have next_max : ∀ n, IsLocalMax (fun u => -f u) n → ∃ M ∈ Ioo n (n + 1), IsLocalMax f M ∧
      ∀ x ∈ Ioo n M, deriv f x ≠ 0 := fun n hn => by
    obtain ⟨M, hM', hmax, hz⟩ := hM.neg.exists_next_min hf.neg hN hn
    rw [hnn] at hmax
    exact ⟨M, hM', hmax, fun x hx h => hz x hx (by simp [deriv.fun_neg, h])⟩
  obtain ⟨n₁, hn₁I, hn₁, z₁⟩ := hM.exists_next_min hf hper hm
  obtain ⟨M₁, hM₁I, hM₁, z₂⟩ := next_max n₁ hn₁
  have hM₁lt : M₁ < m + 1 := by
    rcases lt_trichotomy M₁ (m + 1) with h | h | h
    · exact h
    · exfalso
      subst h
      have : {s ∈ Ico m (m + 1) | IsLocalMax f s} = {m} := by
        refine Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 hmem)
        rcases lt_trichotomy s n₁ with h | rfl | h
        · rcases hs.1.1.eq_or_lt with rfl | h'
          · rfl
          · exact absurd hs.2.deriv_eq_zero (z₁ s ⟨h', h⟩)
        · exact absurd hs.2 (hnot hn₁)
        · exact absurd hs.2.deriv_eq_zero (z₂ s ⟨h, hs.1.2⟩)
      rw [this, ncard_singleton] at hcard
      omega
    · exact absurd hm'.deriv_eq_zero (z₂ (m + 1) ⟨hn₁I.2, h⟩)
  obtain ⟨n₂, hn₂I, hn₂, z₃⟩ := hM.exists_next_min hf hper hM₁
  have hn₂lt : n₂ < m + 1 := by
    rcases lt_trichotomy n₂ (m + 1) with h | h | h
    · exact h
    · exact absurd hm' (h ▸ hnot hn₂)
    · exact absurd hm'.deriv_eq_zero (z₃ (m + 1) ⟨hM₁lt, h⟩)
  obtain ⟨M₂, hM₂I, hM₂, z₄⟩ := next_max n₂ hn₂
  have hM₂eq : M₂ = m + 1 := by
    rcases lt_trichotomy M₂ (m + 1) with h | h | h
    · exfalso
      have hsub : ({m, M₁, M₂} : Set ℝ) ⊆ {s ∈ Ico m (m + 1) | IsLocalMax f s} := by
        rintro s (rfl | rfl | rfl)
        exacts [hmem, ⟨⟨by linarith [hn₁I.1, hM₁I.1], hM₁lt⟩, hM₁⟩,
          ⟨⟨by linarith [hn₁I.1, hM₁I.1, hn₂I.1, hM₂I.1], h⟩, hM₂⟩]
      have h3 := ncard_le_ncard hsub hfin
      rw [hcard, ncard_eq_three.2 ⟨m, M₁, M₂, by linarith [hn₁I.1, hM₁I.1],
        by linarith [hn₁I.1, hM₁I.1, hn₂I.1, hM₂I.1], by linarith [hn₂I.1, hM₂I.1], rfl⟩] at h3
      omega
    · exact h
    · exact absurd hm'.deriv_eq_zero (z₄ (m + 1) ⟨hn₂lt, h⟩)
  subst hM₂eq
  have hsimple : ∀ {s}, deriv f s = 0 → deriv f s = 0 ∧ deriv (deriv f) s ≠ 0 :=
    fun {s} h => ⟨h, hM s h⟩
  have z₀ : ∀ x ∈ Ioo (m + 1) (n₁ + 1), deriv f x ≠ 0 := fun x hx h =>
    z₁ (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩ ((periodic_deriv hper).sub_eq x ▸ h)
  refine ⟨_, isTwoPeaked_extendPeriod hper (a := ![n₁, M₁, n₂, m + 1])
    hM₁I.1 hn₂I.1 hn₂lt (by simpa using hn₁I.1)
    (deriv_pos_of_isLocalMin hf hM hn₁ hM₁I.1 z₂) (deriv_neg_of_isLocalMax hf hM hM₁ hn₂I.1 z₃)
    (deriv_pos_of_isLocalMin hf hM hn₂ hn₂lt z₄)
    (deriv_neg_of_isLocalMax hf hM hm' (by simpa using hn₁I.1) z₀) (fun i => ?_)
    ⟨hlow _ hn₁, hlow _ hn₂⟩ ⟨hhigh _ hM₁, hhigh _ hm'⟩⟩
  fin_cases i
  exacts [hsimple (hdz hn₁), hsimple hM₁.deriv_eq_zero, hsimple (hdz hn₂),
    hsimple hm'.deriv_eq_zero]

/-- An increasing function that changes sign on an interval vanishes at one interior point. -/
theorem exists_turn {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ} (hab : a ≤ b)
    (hm : StrictMonoOn u (Icc a b)) (ha : u a < 0) (hb : 0 < u b) :
    ∃ z ∈ Ioo a b, u z = 0 ∧ (∀ s ∈ Ico a z, u s < 0) ∧ ∀ s ∈ Ioc z b, 0 < u s := by
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab hu.continuousOn ⟨ha, hb⟩
  exact ⟨z, hz, hz0,
    fun s hs => hz0 ▸ hm ⟨hs.1, (hs.2.trans hz.2).le⟩ (Ioo_subset_Icc_self hz) hs.2,
    fun s hs => hz0 ▸ hm (Ioo_subset_Icc_self hz) ⟨(hz.1.trans hs.1).le, hs.2⟩ hs.1⟩

/-- Positivity on a compact set is kept by a small multiple of a continuous function. -/
theorem eventually_forall_pos {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) {K : Set ℝ}
    (hK : IsCompact K) (h : ∀ s ∈ K, 0 < p s) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ K, 0 < p s + ε * q s :=
  hK.eventually_forall_of_forall_eventually fun s hs =>
    (((hp.comp continuous_snd).add
      (continuous_fst.mul (hq.comp continuous_snd))).continuousAt
      (x := (((0 : ℝ), s) : ℝ × ℝ))).eventually_const_lt (by simpa using h s hs)

/-- Negativity on a compact set is kept by a small multiple of a continuous function. -/
theorem eventually_forall_neg {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) {K : Set ℝ}
    (hK : IsCompact K) (h : ∀ s ∈ K, p s < 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ K, p s + ε * q s < 0 := by
  filter_upwards [eventually_forall_pos hp.neg hq.neg hK fun s hs => neg_pos.2 (h s hs)]
    with ε hε s hs
  have := hε s hs
  simp only [Pi.neg_apply] at this
  linarith

/-- A property holding near a point holds on its short closed intervals. -/
theorem eventually_forall_Icc {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ s in 𝓝 x, P s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (x - δ) (x + δ), P s := by
  obtain ⟨ρ, hρ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ s hs
  exact hP (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hδ.2])

/-- At the lower critical parameters the second derivative is positive. -/
theorem IsTwoPeaked.deriv_deriv_pos {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) {i : ℤ}
    (hi : Even i) : 0 < deriv (deriv f) (t i) := by
  refine (h.simple i).lt_or_gt.resolve_left fun hn => ?_
  obtain ⟨p, hp, hpI⟩ := (((eventually_deriv_sign hn (h.crit i)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (t i)))).and (Ioo_mem_nhdsGT (h.lt_succ i) :
      ∀ᶠ p in 𝓝[>] t i, p ∈ Ioo (t i) (t (i + 1)))).exists
  exact (h.rises i hi p hpI).not_gt (hp.1 hpI.1)

/-- At the upper critical parameters the second derivative is negative. -/
theorem IsTwoPeaked.deriv_deriv_neg {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) {i : ℤ}
    (hi : ¬ Even i) : deriv (deriv f) (t i) < 0 := by
  refine (h.simple i).lt_or_gt.resolve_right fun hn => ?_
  have e : deriv (fun s => -f s) = fun s => -deriv f s := funext fun _ => deriv.fun_neg
  have hn' : deriv (deriv fun s => -f s) (t i) < 0 := by simpa [e, deriv.fun_neg] using hn
  obtain ⟨p, hp, hpI⟩ := (((eventually_deriv_sign hn' (by simp [e, h.crit i])).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (t i)))).and (Ioo_mem_nhdsGT (h.lt_succ i) :
      ∀ᶠ p in 𝓝[>] t i, p ∈ Ioo (t i) (t (i + 1)))).exists
  have := hp.1 hpI.1
  rw [e] at this
  linarith [h.falls i hi p hpI]

/-- A small multiple of a smooth periodic function may be added to a two-peaked one. -/
theorem IsTwoPeaked.eventually_add_mul {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfp : Periodic f 1) (hgp : Periodic g 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ t', IsTwoPeaked (fun s => f s + ε * g s) t' c := by
  obtain ⟨hfd, hf'⟩ := contDiff_infty_iff_deriv.1 hf
  obtain ⟨hgd, hg'⟩ := contDiff_infty_iff_deriv.1 hg
  obtain ⟨hf'd, hf''⟩ := contDiff_infty_iff_deriv.1 hf'
  obtain ⟨hg'd, hg''⟩ := contDiff_infty_iff_deriv.1 hg'
  have h4 : t 4 = t 0 + 1 := h.add_four 0
  have l01 : t 0 < t 1 := h.lt_succ 0
  have l12 : t 1 < t 2 := h.lt_succ 1
  have l23 : t 2 < t 3 := h.lt_succ 2
  have l34 : t 3 < t 0 + 1 := h4 ▸ h.lt_succ 3
  have lowδ : ∀ i, Even i → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (t i - δ) (t i + δ),
      0 < deriv (deriv f) s ∧ f s < c := fun i hi => eventually_forall_Icc
    ((hf''.continuous.continuousAt.eventually_const_lt (h.deriv_deriv_pos hi)).and
      (hf.continuous.continuousAt.eventually_lt_const (h.low i hi)))
  have highδ : ∀ i, ¬ Even i → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (t i - δ) (t i + δ),
      deriv (deriv f) s < 0 ∧ c < f s := fun i hi => eventually_forall_Icc
    ((hf''.continuous.continuousAt.eventually_lt_const (h.deriv_deriv_neg hi)).and
      (hf.continuous.continuousAt.eventually_const_lt (h.high i hi)))
  have gapδ : ∀ {x y : ℝ}, x < y → ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ < y - δ := fun {x y} hxy => by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (y - x) / 2 by linarith)] with δ hδ
    linarith [hδ.2]
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, hδ, q0, q1, q2, q3, g0, g1, g2, g3⟩ := (pos.and <| (lowδ 0 (by decide)).and <|
    (highδ 1 (by decide)).and <| (lowδ 2 (by decide)).and <| (highδ 3 (by decide)).and <|
    (gapδ l01).and <| (gapδ l12).and <| (gapδ l23).and <| gapδ l34).exists
  have m0 := eventually_forall_pos hf'.continuous hg'.continuous
    (isCompact_Icc (a := t 0 + δ) (b := t 1 - δ)) fun s hs =>
      h.rises 0 (by decide) s ⟨by linarith [hs.1], by norm_num; linarith [hs.2]⟩
  have m1 := eventually_forall_neg hf'.continuous hg'.continuous
    (isCompact_Icc (a := t 1 + δ) (b := t 2 - δ)) fun s hs =>
      h.falls 1 (by decide) s ⟨by linarith [hs.1], by norm_num; linarith [hs.2]⟩
  have m2 := eventually_forall_pos hf'.continuous hg'.continuous
    (isCompact_Icc (a := t 2 + δ) (b := t 3 - δ)) fun s hs =>
      h.rises 2 (by decide) s ⟨by linarith [hs.1], by norm_num; linarith [hs.2]⟩
  have m3 := eventually_forall_neg hf'.continuous hg'.continuous
    (isCompact_Icc (a := t 3 + δ) (b := t 0 + 1 - δ)) fun s hs =>
      h.falls 3 (by decide) s ⟨by linarith [hs.1], by norm_num [h4]; linarith [hs.2]⟩
  have k0 := eventually_forall_pos hf''.continuous hg''.continuous
    (isCompact_Icc (a := t 0 - δ) (b := t 0 + δ)) fun s hs => (q0 s hs).1
  have k1 := eventually_forall_neg hf''.continuous hg''.continuous
    (isCompact_Icc (a := t 1 - δ) (b := t 1 + δ)) fun s hs => (q1 s hs).1
  have k2 := eventually_forall_pos hf''.continuous hg''.continuous
    (isCompact_Icc (a := t 2 - δ) (b := t 2 + δ)) fun s hs => (q2 s hs).1
  have k3 := eventually_forall_neg hf''.continuous hg''.continuous
    (isCompact_Icc (a := t 3 - δ) (b := t 3 + δ)) fun s hs => (q3 s hs).1
  have v0 := eventually_forall_neg (p := fun s => f s - c) (hf.continuous.sub continuous_const)
    hg.continuous
    (isCompact_Icc (a := t 0 - δ) (b := t 0 + δ)) fun s hs => sub_neg.2 (q0 s hs).2
  have v1 := eventually_forall_pos (p := fun s => f s - c) (hf.continuous.sub continuous_const)
    hg.continuous
    (isCompact_Icc (a := t 1 - δ) (b := t 1 + δ)) fun s hs => sub_pos.2 (q1 s hs).2
  have v2 := eventually_forall_neg (p := fun s => f s - c) (hf.continuous.sub continuous_const)
    hg.continuous
    (isCompact_Icc (a := t 2 - δ) (b := t 2 + δ)) fun s hs => sub_neg.2 (q2 s hs).2
  have v3 := eventually_forall_pos (p := fun s => f s - c) (hf.continuous.sub continuous_const)
    hg.continuous
    (isCompact_Icc (a := t 3 - δ) (b := t 3 + δ)) fun s hs => sub_pos.2 (q3 s hs).2
  filter_upwards [m0, m1, m2, m3, k0, k1, k2, k3, v0, v1, v2, v3] with
    ε m0 m1 m2 m3 k0 k1 k2 k3 v0 v1 v2 v3
  set F := fun s => f s + ε * g s with hF
  set u := fun s => deriv f s + ε * deriv g s with hu
  have hu' : deriv F = u := funext fun s => by
    rw [hF, hu, deriv_fun_add (hfd s) ((hgd s).const_mul ε), deriv_const_mul ε (hgd s)]
  have hu'' : ∀ s, deriv u s = deriv (deriv f) s + ε * deriv (deriv g) s := fun s => by
    rw [hu, deriv_fun_add (hf'd s) ((hg'd s).const_mul ε), deriv_const_mul ε (hg'd s)]
  have huc : Continuous u := hf'.continuous.add (continuous_const.mul hg'.continuous)
  have hFp : Periodic F 1 := fun s => by simp [hF, hfp s, hgp s]
  have hup : Periodic u 1 := hu' ▸ periodic_deriv hFp
  have mono : ∀ {x}, (∀ s ∈ Icc (x - δ) (x + δ), 0 < deriv (deriv f) s + ε * deriv (deriv g) s) →
      StrictMonoOn u (Icc (x - δ) (x + δ)) := fun {x} hx =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) huc.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      exact hu'' s ▸ hx s (Ioo_subset_Icc_self hs)
  have anti : ∀ {x}, (∀ s ∈ Icc (x - δ) (x + δ), deriv (deriv f) s + ε * deriv (deriv g) s < 0) →
      StrictMonoOn (fun s => -u s) (Icc (x - δ) (x + δ)) := fun {x} hx =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) huc.neg.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      rw [deriv.fun_neg, hu'']
      exact neg_pos.2 (hx s (Ioo_subset_Icc_self hs))
  have e0 : u (t 0 - δ) < 0 := by
    rw [← hup (t 0 - δ)]
    exact m3 _ ⟨by linarith, by linarith⟩
  obtain ⟨a0, ha0, z0, l0, r0⟩ := exists_turn huc (by linarith) (mono k0) e0
    (m0 _ ⟨le_rfl, g0.le⟩)
  obtain ⟨a1, ha1, z1, l1, r1⟩ := exists_turn huc.neg (by linarith) (anti k1)
    (neg_lt_zero.2 (m0 _ ⟨g0.le, le_rfl⟩)) (neg_pos.2 (m1 _ ⟨le_rfl, g1.le⟩))
  obtain ⟨a2, ha2, z2, l2, r2⟩ := exists_turn huc (by linarith) (mono k2)
    (m1 _ ⟨g1.le, le_rfl⟩) (m2 _ ⟨le_rfl, g2.le⟩)
  obtain ⟨a3, ha3, z3, l3, r3⟩ := exists_turn huc.neg (by linarith) (anti k3)
    (neg_lt_zero.2 (m2 _ ⟨g2.le, le_rfl⟩)) (neg_pos.2 (m3 _ ⟨le_rfl, g3.le⟩))
  obtain ⟨ha0l, ha0r⟩ := ha0
  obtain ⟨ha1l, ha1r⟩ := ha1
  obtain ⟨ha2l, ha2r⟩ := ha2
  obtain ⟨ha3l, ha3r⟩ := ha3
  refine ⟨_, isTwoPeaked_extendPeriod hFp (a := ![a0, a1, a2, a3])
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun i => ?_)
    ⟨?_, ?_⟩ ⟨?_, ?_⟩⟩
  · simp only [Matrix.cons_val] at hs
    rw [hu']
    rcases le_or_gt s (t 0 + δ) with h₁ | h₁
    · exact r0 s ⟨hs.1, h₁⟩
    rcases le_or_gt (t 1 - δ) s with h₂ | h₂
    · simpa using l1 s ⟨h₂, hs.2⟩
    exact m0 s ⟨h₁.le, h₂.le⟩
  · simp only [Matrix.cons_val] at hs
    rw [hu']
    rcases le_or_gt s (t 1 + δ) with h₁ | h₁
    · simpa using r1 s ⟨hs.1, h₁⟩
    rcases le_or_gt (t 2 - δ) s with h₂ | h₂
    · exact l2 s ⟨h₂, hs.2⟩
    exact m1 s ⟨h₁.le, h₂.le⟩
  · simp only [Matrix.cons_val] at hs
    rw [hu']
    rcases le_or_gt s (t 2 + δ) with h₁ | h₁
    · exact r2 s ⟨hs.1, h₁⟩
    rcases le_or_gt (t 3 - δ) s with h₂ | h₂
    · simpa using l3 s ⟨h₂, hs.2⟩
    exact m2 s ⟨h₁.le, h₂.le⟩
  · simp only [Matrix.cons_val] at hs
    rw [hu']
    rcases le_or_gt s (t 3 + δ) with h₁ | h₁
    · simpa using r3 s ⟨hs.1, h₁⟩
    rcases le_or_gt (t 0 + 1 - δ) s with h₂ | h₂
    · rw [← hup.sub_eq s]
      exact l0 _ ⟨by linarith, by linarith [hs.2]⟩
    exact m3 s ⟨h₁.le, h₂.le⟩
  · rw [hu', hu'']
    fin_cases i
    · exact ⟨z0, (k0 _ ⟨ha0l.le, ha0r.le⟩).ne'⟩
    · exact ⟨neg_eq_zero.1 z1, (k1 _ ⟨ha1l.le, ha1r.le⟩).ne⟩
    · exact ⟨z2, (k2 _ ⟨ha2l.le, ha2r.le⟩).ne'⟩
    · exact ⟨neg_eq_zero.1 z3, (k3 _ ⟨ha3l.le, ha3r.le⟩).ne⟩
  · simp only [Matrix.cons_val, hF]
    linarith [v0 a0 ⟨ha0l.le, ha0r.le⟩]
  · simp only [Matrix.cons_val, hF]
    linarith [v2 a2 ⟨ha2l.le, ha2r.le⟩]
  · simp only [Matrix.cons_val, hF]
    linarith [v1 a1 ⟨ha1l.le, ha1r.le⟩]
  · simp only [Matrix.cons_val, hF]
    linarith [v3 a3 ⟨ha3l.le, ha3r.le⟩]

/-- The critical parameters increase with their numbers. -/
theorem IsTwoPeaked.strictMono {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) : StrictMono t :=
  strictMono_int_of_lt_succ h.lt_succ

/-- The critical parameters repeat with the periods. -/
theorem IsTwoPeaked.add_four_mul {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) (i k : ℤ) :
    t (i + 4 * k) = t i + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + 4 * ((k : ℤ) + 1) = i + 4 * k + 4 by ring, h.add_four, ih]; push_cast; ring
  | pred k ih =>
    have := h.add_four (i + 4 * (-k - 1))
    rw [show i + 4 * (-(k : ℤ) - 1) + 4 = i + 4 * (-k) by ring, ih] at this
    push_cast at this ⊢; linarith

/-- Every parameter lies on one of the monotone pieces. -/
theorem IsTwoPeaked.exists_mem_Ico {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) (s : ℝ) :
    ∃ i, s ∈ Ico (t i) (t (i + 1)) := by
  set k := ⌊s - t 0⌋
  have h0 : t (0 + 4 * k) ≤ s := by
    rw [h.add_four_mul]; linarith [Int.floor_le (s - t 0)]
  have h4 : s < t (4 + 4 * k) := by
    rw [show (4 : ℤ) + 4 * k = 0 + 4 * (k + 1) by ring, h.add_four_mul]
    push_cast; linarith [Int.lt_floor_add_one (s - t 0)]
  by_contra hn
  simp only [not_exists, mem_Ico, not_and, not_lt] at hn
  have e := hn _ (hn _ (hn _ (hn _ h0)))
  rw [show 0 + 4 * k + 1 + 1 + 1 + 1 = 4 + 4 * k by ring] at e
  linarith

/-- The critical parameters are all the zeros of the derivative. -/
theorem IsTwoPeaked.exists_eq_of_deriv_eq_zero {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c)
    {s : ℝ} (hs : deriv f s = 0) : ∃ i, s = t i := by
  obtain ⟨i, hi, hi'⟩ := h.exists_mem_Ico s
  refine ⟨i, (hi.eq_or_lt.resolve_right fun hlt => ?_).symm⟩
  by_cases he : Even i
  · exact (h.rises i he s ⟨hlt, hi'⟩).ne' hs
  · exact (h.falls i he s ⟨hlt, hi'⟩).ne hs

/-- All critical parameters of a two-peaked function are simple. -/
theorem IsTwoPeaked.hasSimpleCriticalPoints {t : ℤ → ℝ} {c : ℝ} (h : IsTwoPeaked f t c) :
    HasSimpleCriticalPoints f := fun s hs => by
  obtain ⟨i, rfl⟩ := h.exists_eq_of_deriv_eq_zero hs
  exact h.simple i

end Canon.BridgePlat

end
