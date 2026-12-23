/-
Discs that closed curves in the punctured plane bound, and the change of a logarithm along a curve.
-/
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.Tietze

/-!
# Curves in the punctured plane

A closed curve in the plane without the origin bounds a disc there exactly when a continuous
logarithm along it returns to its value.  The change of a logarithm along a curve is read off the
meetings of the curve with a half-line from the origin.

## Main definitions and results

* `Checks.AnnularDiagrams.BoundsDisc`: a closed curve bounds a disc in the complement of the origin.
* `Checks.AnnularDiagrams.boundsDisc_iff`: this is so exactly when a logarithm returns.
* `Checks.AnnularDiagrams.boundsDisc_iff_of_segment`: curves near to each other bound discs
  together.
* `Checks.AnnularDiagrams.log_sub_log_eq_sum`: the change of a logarithm along a curve.
-/

open Set Filter Topology

noncomputable section

namespace Checks.AnnularDiagrams

/-- The closed curve `γ` of period `T` bounds a disc in the complement of the origin: it extends
to a continuous map of the closed unit disc into this complement. -/
def BoundsDisc {E : Type*} [TopologicalSpace E] [Zero E] (γ : ℝ → E) (T : ℝ) : Prop :=
  ∃ f : ℂ → E, ContinuousOn f (Metric.closedBall 0 1) ∧ (∀ z ∈ Metric.closedBall 0 1, f z ≠ 0) ∧
    ∀ t : ℝ, f (Complex.exp ((t / T : ℝ) * (2 * Real.pi * Complex.I))) = γ t

/-- A nowhere vanishing continuous function on a simply connected space has a continuous
logarithm. -/
theorem exists_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → ℂ} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ a, Complex.exp (L a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩
    (a₀ := a₀) (Complex.exp_log (h0 a₀)) h0
  exact ⟨L, L.continuous, congrFun hL⟩

/-- Two continuous logarithms of one function on a connected space differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {L M : A → ℂ}
    (hL : Continuous L) (hM : Continuous M) (h : ∀ a, Complex.exp (L a) = Complex.exp (M a))
    (a b : A) : L a - M a = L b - M b :=
  Complex.eq_of_continuous_of_forall_exists_int_mul (hL.fun_sub hM) (fun a =>
    Complex.exp_eq_one_iff.1 (by rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)])) a b

/-- The radial projection onto the closed unit disc is continuous and is the identity there. -/
theorem continuous_div_max_norm : Continuous fun z : ℂ => z / (max 1 ‖z‖ : ℝ) :=
  continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun _ => Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'

/-- **A closed curve in the punctured plane bounds a disc** exactly when a continuous logarithm
along it returns to its value after a period. -/
theorem boundsDisc_iff {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hγ : Function.Periodic γ T) {L : ℝ → ℂ}
    (hL : Continuous L) (hexp : ∀ t, Complex.exp (L t) = γ t) : BoundsDisc γ T ↔ L T = L 0 := by
  have hnorm : ∀ t : ℝ, ‖Complex.exp ((t / T : ℝ) * (2 * Real.pi * Complex.I))‖ = 1 := fun t => by
    rw [show ((t / T : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      ((t / T * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  constructor
  · rintro ⟨f, hf, h0, hfγ⟩
    have hmem : ∀ z : ℂ, z / (max 1 ‖z‖ : ℝ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
      have h1 : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1,
        div_le_one h1]
      exact le_max_right _ _
    obtain ⟨G, hG, hGexp⟩ := exists_log (hf.comp_continuous continuous_div_max_norm hmem)
      fun z => h0 _ (hmem z)
    have h1 := sub_eq_sub_of_exp_eq hL (M := fun t =>
      G (Complex.exp ((t / T : ℝ) * (2 * Real.pi * Complex.I)))) (hG.comp (by fun_prop))
      (fun t => by
        rw [hexp, hGexp, Function.comp_apply, hnorm, max_self, Complex.ofReal_one, div_one,
          hfγ]) T 0
    simpa [div_self hT.ne', Complex.exp_two_pi_mul_I] using h1
  · intro h
    have hper : Function.Periodic L T := fun t => by
      have h1 := sub_eq_sub_of_exp_eq (L := fun t => L (t + T)) (hL.comp (by fun_prop)) hL
        (fun t => by rw [hexp, hexp, hγ]) t 0
      rwa [zero_add, h, sub_self, sub_eq_zero] at h1
    have hemb : IsClosedEmbedding fun z : Circle => (z : ℂ) :=
      Continuous.isClosedEmbedding (X := Circle) continuous_subtype_val Circle.coe_injective
    obtain ⟨G, hG⟩ := ContinuousMap.exists_extension hemb
      ((⟨hper.lift, continuous_quot_lift _ hL⟩ : C(AddCircle T, ℂ)).comp
        ⟨(AddCircle.homeomorphCircle hT.ne').symm, Homeomorph.continuous _⟩)
    refine ⟨fun z => Complex.exp (G z), (Complex.continuous_exp.comp G.continuous).continuousOn,
      fun z _ => Complex.exp_ne_zero _, fun t => (congrArg Complex.exp ?_).trans (hexp t)⟩
    have h1 := DFunLike.congr_fun hG (AddCircle.homeomorphCircle hT.ne' (t : AddCircle T))
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at h1
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp] at h1
    refine Eq.trans ?_ h1
    congr 2
    push_cast
    ring

/-- Two closed curves bound discs together if the segments between their points miss the origin. -/
theorem boundsDisc_iff_of_segment {γ δ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hγ : Continuous γ)
    (hδ : Continuous δ) (hγT : Function.Periodic γ T) (hδT : Function.Periodic δ T)
    (h : ∀ t, (0 : ℂ) ∉ segment ℝ (γ t) (δ t)) : BoundsDisc γ T ↔ BoundsDisc δ T := by
  have hγ0 : ∀ t, γ t ≠ 0 := fun t h0 => h t (h0 ▸ left_mem_segment ℝ _ _)
  have hδ0 : ∀ t, δ t ≠ 0 := fun t h0 => h t (h0 ▸ right_mem_segment ℝ _ _)
  have hslit : ∀ t, δ t / γ t ∈ Complex.slitPlane := fun t => by
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
    set c := -(δ t / γ t).re with hc
    have hc0 : 0 < 1 + c := by linarith [hn.1]
    have hδc : δ t = -(c : ℂ) * γ t := by
      rw [← div_eq_iff (hγ0 t)]
      exact Complex.ext (by simp [hc]) (by simpa using hn.2)
    refine h t ⟨c / (1 + c), 1 / (1 + c), div_nonneg (by linarith [hn.1]) hc0.le,
      (one_div_pos.2 hc0).le, by field_simp; ring, ?_⟩
    rw [hδc, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  obtain ⟨L, hL, hLexp⟩ := exists_log hγ hγ0
  have hq : Continuous fun t => δ t / γ t := hδ.div hγ hγ0
  rw [boundsDisc_iff hT hγT hL hLexp, boundsDisc_iff hT hδT
    (L := fun t => L t + Complex.log (δ t / γ t)) (hL.add (hq.clog hslit)) fun t => by
      rw [Complex.exp_add, hLexp, Complex.exp_log (div_ne_zero (hδ0 t) (hγ0 t)),
        mul_div_cancel₀ _ (hγ0 t)]]
  have h1 : γ T = γ 0 := by simpa using hγT 0
  have h2 : δ T = δ 0 := by simpa using hδT 0
  rw [h1, h2, add_left_inj]

/-- Off the half-line of the positive numbers a logarithm `l` of `z` is the principal logarithm of
`-z` with a half turn and a number of whole turns, which is read off the imaginary part of `l`. -/
theorem eq_log_neg_add {l : ℂ} (h : ¬ (0 < (Complex.exp l).re ∧ (Complex.exp l).im = 0)) :
    l = Complex.log (-Complex.exp l) + Real.pi * Complex.I +
        ⌊l.im / (2 * Real.pi)⌋ * (2 * Real.pi * Complex.I) ∧
      (⌊l.im / (2 * Real.pi)⌋ : ℝ) < l.im / (2 * Real.pi) := by
  have hne : -Complex.exp l ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero l)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp l =
    Complex.exp (Complex.log (-Complex.exp l) + Real.pi * Complex.I) by
      rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]; ring)
  have hpi := Real.pi_pos
  have harg : Complex.arg (-Complex.exp l) < Real.pi := by
    refine (Complex.arg_le_pi _).lt_of_ne fun he => h ?_
    rw [Complex.arg_eq_pi_iff] at he
    simpa using he
  have him : l.im = Complex.arg (-Complex.exp l) + Real.pi + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.log_im] using this
  have hdiv : l.im / (2 * Real.pi) =
      (Complex.arg (-Complex.exp l) + Real.pi) / (2 * Real.pi) + n := by
    rw [him]
    field_simp
  have h0 : 0 < (Complex.arg (-Complex.exp l) + Real.pi) / (2 * Real.pi) :=
    div_pos (by linarith [Complex.neg_pi_lt_arg (-Complex.exp l)]) (by linarith)
  have h1 : (Complex.arg (-Complex.exp l) + Real.pi) / (2 * Real.pi) < 1 :=
    (div_lt_one (by linarith)).2 (by linarith)
  have hfl : ⌊l.im / (2 * Real.pi)⌋ = n := by
    rw [Int.floor_eq_iff, hdiv]
    constructor <;> linarith
  rw [hfl]
  exact ⟨hn, by rw [hdiv]; linarith⟩

/-- The number of meetings up to the time `s` that a meeting at the time `t` of sign `ε` counts
for, so that the number of whole turns along a curve minus this number does not change there. -/
def passed (t : ℝ) (ε : ℤ) (s : ℝ) : ℤ :=
  if ε = 1 then (if t ≤ s then 1 else 0) else if t < s then -1 else 0

/-- **The number of whole turns at a meeting with the half-line** of the positive numbers changes
by the sign of the meeting. -/
theorem eventually_floor_sub_passed {γ L : ℝ → ℂ} (hL : Continuous L)
    (hexp : ∀ t, Complex.exp (L t) = γ t) {t : ℝ} {v : ℂ} {ε : ℤ} (hv : HasDerivAt γ v t)
    (hre : 0 < (γ t).re) (him : (γ t).im = 0) (hε : ε = 1 ∨ ε = -1) (hpos : 0 < ε * v.im) :
    ∀ᶠ s in 𝓝 t, ⌊(L s).im / (2 * Real.pi)⌋ - passed t ε s =
      ⌊(L t).im / (2 * Real.pi)⌋ - passed t ε t := by
  have hpi := Real.pi_pos
  -- the imaginary part of the logarithm at the meeting
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (L t).im = n * (2 * Real.pi) := by
    have h1 : Complex.exp (L t) = Complex.exp ((Real.log (γ t).re : ℝ) : ℂ) := by
      rw [hexp, ← Complex.ofReal_exp, Real.exp_log hre]
      exact Complex.ext rfl him
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by simpa using congrArg Complex.im hn⟩
  -- the curve passes the half-line
  have hder : HasDerivAt (fun s => (ε : ℝ) * (γ s).im) (ε * v.im) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hv).const_mul (ε : ℝ)
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [hder.deriv]; exact hpos)
    (by simp [him])
  have hnear : ∀ᶠ s in 𝓝 t, |(L s).im - n * (2 * Real.pi)| < Real.pi :=
    ((Complex.continuous_im.comp hL).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [hn, hpi])
  have hft : ⌊(L t).im / (2 * Real.pi)⌋ = n := by
    rw [hn, mul_div_assoc, div_self (by positivity), mul_one, Int.floor_intCast]
  filter_upwards [hsign, hnear] with s h1 h2
  rw [abs_lt] at h2
  have him' : (γ s).im = Real.exp (L s).re * Real.sin ((L s).im - n * (2 * Real.pi)) := by
    rw [← hexp, Complex.exp_im, Real.sin_sub_int_mul_two_pi]
  -- the number of whole turns is read off the side of the half-line
  have hup : 0 < (γ s).im → ⌊(L s).im / (2 * Real.pi)⌋ = n := fun h => by
    have h3 : 0 ≤ (L s).im - n * (2 * Real.pi) := by
      by_contra hneg
      have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hneg) h2.1
      rw [him'] at h
      exact absurd h (mul_neg_of_pos_of_neg (Real.exp_pos _) this).not_gt
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have hdown : (γ s).im < 0 → ⌊(L s).im / (2 * Real.pi)⌋ = n - 1 := fun h => by
    have h3 : (L s).im - n * (2 * Real.pi) < 0 := by
      by_contra hpos'
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hpos') h2.2.le
      rw [him'] at h
      exact absurd h (mul_nonneg (Real.exp_pos _).le this).not_gt
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    push_cast
    constructor <;> linarith
  rcases lt_trichotomy s t with hs | rfl | hs
  · rw [sign_neg (sub_neg.2 hs), sign_eq_neg_one_iff] at h1
    rcases hε with rfl | rfl
    · rw [hft, hdown (by simpa using h1)]
      simp [passed, hs.not_ge]
    · rw [hft, hup (by simpa using h1)]
      simp [passed, hs.not_gt]
  · rfl
  · rw [sign_pos (sub_pos.2 hs), sign_eq_one_iff] at h1
    rcases hε with rfl | rfl
    · rw [hft, hup (by simpa using h1)]
      simp [passed, hs.le]
    · rw [hft, hdown (by simpa using h1)]
      simp [passed, hs]

/-- **The change of a logarithm along a curve** whose ends are off the half-line of the positive
numbers is that of the principal logarithm of the opposite points and `2πi` times the number of the
meetings with the half-line, counted with signs.  The curve is at the time `τ m` at the `m`-th
meeting, and has the sign `ε m` there. -/
theorem log_sub_log_eq_sum {γ L : ℝ → ℂ} (hL : Continuous L) (hexp : ∀ t, Complex.exp (L t) = γ t)
    {a b : ℝ} (hab : a ≤ b) {ι : Type*} (S : Finset ι) {τ : ι → ℝ} {ε : ι → ℤ}
    (hinj : Set.InjOn τ S) (hτ : ∀ m ∈ S, τ m ∈ Ioo a b)
    (hall : ∀ t ∈ Icc a b, 0 < (γ t).re → (γ t).im = 0 → ∃ m ∈ S, τ m = t)
    (hmeet : ∀ m ∈ S, 0 < (γ (τ m)).re ∧ (γ (τ m)).im = 0 ∧ (ε m = 1 ∨ ε m = -1) ∧
      ∃ v, HasDerivAt γ v (τ m) ∧ 0 < ε m * v.im) :
    L b - L a = Complex.log (-γ b) - Complex.log (-γ a) +
      (∑ m ∈ S, ε m : ℤ) * (2 * Real.pi * Complex.I) := by
  classical
  set N : ℝ → ℤ := fun s => ⌊(L s).im / (2 * Real.pi)⌋ - ∑ m ∈ S, passed (τ m) (ε m) s with hN
  have hpass : ∀ m s, s ≠ τ m → ∀ᶠ s' in 𝓝 s, passed (τ m) (ε m) s' = passed (τ m) (ε m) s := by
    intro m s hs
    rcases lt_or_gt_of_ne hs with h | h
    · filter_upwards [gt_mem_nhds h] with s' hs'
      simp [passed, h.not_ge, h.not_gt, (show s' < τ m from hs').not_ge,
        (show s' < τ m from hs').not_gt]
    · filter_upwards [lt_mem_nhds h] with s' hs'
      simp [passed, h.le, h, (show τ m < s' from hs').le, show τ m < s' from hs']
  have hoff : ∀ s, ¬ (0 < (γ s).re ∧ (γ s).im = 0) →
      ¬ (0 < (Complex.exp (L s)).re ∧ (Complex.exp (L s)).im = 0) := fun s h => by rwa [hexp]
  have hcont : ContinuousOn N (Icc a b) := by
    intro s hs
    suffices h : ∀ᶠ s' in 𝓝 s, N s' = N s from
      (continuousAt_const.congr (h.mono fun _ h => h.symm)).continuousWithinAt
    by_cases hray : 0 < (γ s).re ∧ (γ s).im = 0
    · obtain ⟨m, hm, rfl⟩ := hall s hs hray.1 hray.2
      obtain ⟨hre, him, hε, v, hv, hpos⟩ := hmeet m hm
      have h1 := (Finset.eventually_all (S.erase m)).2 fun m' hm' => hpass m' (τ m) fun h =>
        Finset.ne_of_mem_erase hm' (hinj (Finset.mem_of_mem_erase hm') hm h.symm)
      filter_upwards [h1, eventually_floor_sub_passed hL hexp hv hre him hε hpos] with s' h2 h3
      simp only [hN]
      rw [← Finset.add_sum_erase S _ hm, ← Finset.add_sum_erase S _ hm, Finset.sum_congr rfl h2]
      linarith
    · have h1 := (Finset.eventually_all S).2 fun m hm => hpass m s fun h =>
        hray (h ▸ ⟨(hmeet m hm).1, (hmeet m hm).2.1⟩)
      have h2 : Continuous fun s => (L s).im / (2 * Real.pi) :=
        (Complex.continuous_im.comp hL).div_const _
      filter_upwards [h1, h2.continuousAt.eventually (lt_mem_nhds (eq_log_neg_add (hoff s hray)).2),
        h2.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one _))] with s' h3 h4 h5
      simp only [hN]
      rw [Finset.sum_congr rfl h3, Int.floor_eq_iff.2 ⟨le_of_lt h4, h5⟩]
  have hconst := isPreconnected_Icc.constant hcont (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have ha : ∑ m ∈ S, passed (τ m) (ε m) a = 0 := Finset.sum_eq_zero fun m hm => by
    simp [passed, (hτ m hm).1.not_ge, (hτ m hm).1.not_gt]
  have hb : ∑ m ∈ S, passed (τ m) (ε m) b = ∑ m ∈ S, ε m := Finset.sum_congr rfl fun m hm => by
    rcases (hmeet m hm).2.2.1 with h | h <;> simp [passed, h, (hτ m hm).2.le, (hτ m hm).2]
  have hend : ∀ t, (t = a ∨ t = b) → ¬ (0 < (γ t).re ∧ (γ t).im = 0) := by
    rintro t ht ⟨h1, h2⟩
    obtain ⟨m, hm, rfl⟩ := hall t (by rcases ht with rfl | rfl <;> simp [hab]) h1 h2
    have := hτ m hm
    rcases ht with h | h
    exacts [this.1.ne' h, this.2.ne h]
  simp only [hN, ha, hb, sub_zero] at hconst
  have h1 := (eq_log_neg_add (hoff a (hend a (.inl rfl)))).1
  have h2 := (eq_log_neg_add (hoff b (hend b (.inr rfl)))).1
  rw [hexp, hconst, Int.cast_sub] at h1
  rw [hexp] at h2
  linear_combination h2 - h1

end Checks.AnnularDiagrams
