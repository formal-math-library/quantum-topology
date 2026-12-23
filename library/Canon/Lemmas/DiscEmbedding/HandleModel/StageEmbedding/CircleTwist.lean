import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Twisting an annulus onto a given map of its inner circle

An injective map of the circle to itself which keeps the cyclic order of three points is of degree
one, and so is the inner end of a norm preserving embedding of the plane less the origin which is
the identity away from the inner circle.

## Main results

* `DiscEmbedding.StageEmbedding.exists_circleTwist`: the embedding.
-/

open Set Metric Complex Filter
open Function
open scoped Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

theorem continuous_circlePoint : Continuous circlePoint := by unfold circlePoint; fun_prop

/-- A map of the circle has a lift to turns. -/
theorem exists_turnLift {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1))
    (hm : MapsTo g (sphere 0 1) (sphere 0 1)) :
    ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ ∀ t, circlePoint (ℓ t) = g (circlePoint t) := by
  have hs : ∀ t, circlePoint t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  let f : C(ℝ, Circle) :=
    ⟨fun t => ⟨g (circlePoint t), mem_sphere_zero_iff_norm.2
      (mem_sphere_zero_iff_norm.1 (hm (hs t)))⟩,
      Continuous.subtype_mk (hg.comp_continuous continuous_circlePoint hs) _⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 θ hθ
  refine ⟨fun t => F t / (2 * Real.pi), F.continuous.div_const _, fun t => ?_⟩
  have h : ((Circle.exp (F t) : Circle) : ℂ) = g (circlePoint t) :=
    congrArg Subtype.val (congrFun hF t)
  rw [Circle.coe_exp] at h
  rw [circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), h]

/-- A lift of an injective map of the circle which keeps the order of three points increases by
one over each turn. -/
theorem strictMono_turnLift {g : ℂ → ℂ} (hi : InjOn g (sphere 0 1)) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hlift : ∀ t, circlePoint (ℓ t) = g (circlePoint t))
    {t₀ t₁ t₂ a₀ a₁ a₂ : ℝ} (ht : t₀ < t₁) (ht' : t₁ < t₂) (ht'' : t₂ < t₀ + 1) (ha : a₀ < a₁)
    (ha' : a₁ < a₂) (ha'' : a₂ < a₀ + 1) (h₀ : g (circlePoint t₀) = circlePoint a₀)
    (h₁ : g (circlePoint t₁) = circlePoint a₁) (h₂ : g (circlePoint t₂) = circlePoint a₂) :
    StrictMono ℓ ∧ ∀ t, ℓ (t + 1) = ℓ t + 1 := by
  have hs : ∀ t, circlePoint t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  have hmod : ∀ a b, (∃ n : ℤ, ℓ b - ℓ a = n) → ∃ n : ℤ, b - a = n := fun a b h =>
    circlePoint_eq_circlePoint_iff.1 (hi (hs a) (hs b) (by
      rw [← hlift, ← hlift]; exact circlePoint_eq_circlePoint_iff.2 h))
  -- within a turn no two values differ by a whole number
  have heq : ∀ a ∈ Ico t₀ (t₀ + 1), ∀ b ∈ Ico t₀ (t₀ + 1), (∃ n : ℤ, ℓ b - ℓ a = n) → a = b := by
    intro a ha b hb h
    obtain ⟨m, hm⟩ := hmod a b h
    have h1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [ha.1, hb.2])
    have h2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hb.1, ha.2])
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero] at hm
    linarith
  have hlt : ∀ x ∈ Ico t₀ (t₀ + 1), |ℓ x - ℓ t₀| < 1 := by
    intro x hx
    by_contra! h
    have ht₀ : t₀ ∈ Ico t₀ (t₀ + 1) := ⟨le_rfl, by linarith⟩
    have key : ∀ n : ℤ, ℓ t₀ + n ∈ ℓ '' Icc t₀ x → n = 0 := by
      rintro n ⟨y, hy, he⟩
      obtain rfl := heq t₀ ht₀ y ⟨hy.1, hy.2.trans_lt hx.2⟩ ⟨n, by linarith⟩
      exact_mod_cast (show (n : ℝ) = 0 by linarith)
    rcases le_abs.1 h with h | h
    · exact one_ne_zero (key 1 (intermediate_value_Icc hx.1 hℓ.continuousOn
        ⟨by push_cast; linarith, by push_cast; linarith⟩))
    · exact absurd (key (-1) (intermediate_value_Icc' hx.1 hℓ.continuousOn
        ⟨by push_cast; linarith, by push_cast; linarith⟩)) (by norm_num)
  have hm0 : ∀ t a : ℝ, g (circlePoint t) = circlePoint a → ∃ m : ℤ, ℓ t = a + m := fun t a h => by
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1 (h.symm.trans (hlift t).symm)
    exact ⟨m, by linarith⟩
  obtain ⟨m₀, e₀⟩ := hm0 t₀ a₀ h₀
  obtain ⟨m₁, e₁⟩ := hm0 t₁ a₁ h₁
  obtain ⟨m₂, e₂⟩ := hm0 t₂ a₂ h₂
  -- on the first two steps, hence on the turn, it increases
  have hmono : StrictMonoOn ℓ (Ico t₀ (t₀ + 1)) := by
    intro x hx y hy hxy
    set b := max y t₂
    have hb : b < t₀ + 1 := max_lt hy.2 ht''
    rcases hℓ.continuousOn.strictMonoOn_of_injOn_Icc' (a := t₀) (b := b)
        (le_max_of_le_right (by linarith)) (fun u hu v hv he => heq u ⟨hu.1, hu.2.trans_lt hb⟩ v
          ⟨hv.1, hv.2.trans_lt hb⟩ ⟨0, by simp [he]⟩) with hinc | hdec
    · exact hinc ⟨hx.1, hxy.le.trans (le_max_left _ _)⟩ ⟨hy.1, le_max_left _ _⟩ hxy
    · have e : ∀ t, t ∈ Icc t₀ t₂ → t ∈ Icc t₀ b := fun t h => ⟨h.1, h.2.trans (le_max_right _ _)⟩
      have d₁ := hdec (e t₀ ⟨le_rfl, by linarith⟩) (e t₁ ⟨ht.le, ht'.le⟩) ht
      have d₂ := hdec (e t₁ ⟨ht.le, ht'.le⟩) (e t₂ ⟨by linarith, le_rfl⟩) ht'
      have h3 := abs_lt.1 (hlt t₂ ⟨by linarith, ht''⟩)
      have f₁ : m₁ < m₀ := by exact_mod_cast (show (m₁ : ℝ) < m₀ by linarith)
      have f₂ : m₂ < m₁ := by exact_mod_cast (show (m₂ : ℝ) < m₁ by linarith)
      have f₃ : (m₂ : ℝ) + 2 ≤ m₀ := by exact_mod_cast (show m₂ + 2 ≤ m₀ by omega)
      linarith
  obtain ⟨d, hd⟩ := circlePoint_eq_circlePoint_iff.1 (show circlePoint (ℓ t₀) =
      circlePoint (ℓ (t₀ + 1)) by
    rw [hlift, hlift, circlePoint_eq_circlePoint_iff.2 (⟨1, by push_cast; ring⟩ :
      ∃ n : ℤ, t₀ + 1 - t₀ = n)])
  -- the rise over the turn
  have hlim : Tendsto ℓ (𝓝[<] (t₀ + 1)) (𝓝 (ℓ (t₀ + 1))) :=
    hℓ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd1 : d = 1 := by
    have hup : ℓ (t₀ + 1) ≤ ℓ t₀ + 1 := le_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (show t₀ < t₀ + 1 by linarith)] with x hx
      linarith [(abs_lt.1 (hlt x ⟨hx.1.le, hx.2⟩)).2])
    have hlo : ℓ t₂ ≤ ℓ (t₀ + 1) := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT ht''] with x hx
      exact (hmono ⟨by linarith, ht''⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1).le)
    have h2 := hmono ⟨le_rfl, by linarith⟩ ⟨show t₀ ≤ t₂ by linarith, ht''⟩ (ht.trans ht')
    have u1 : d ≤ 1 := by exact_mod_cast (show (d : ℝ) ≤ 1 by linarith)
    have u2 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
    omega
  subst hd1
  rw [Int.cast_one] at hd
  -- over a turn the lift moves by a constant whole number
  have hz : ∀ t, ∃ n : ℤ, ℓ (t + 1) - ℓ t = n := fun t => circlePoint_eq_circlePoint_iff.1 (by
    rw [hlift, hlift, circlePoint_eq_circlePoint_iff.2 (⟨1, by push_cast; ring⟩ :
      ∃ n : ℤ, t + 1 - t = n)])
  choose k hk using hz
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
    (((hℓ.comp (continuous_id.add continuous_const)).sub hℓ).congr fun t => hk t)
  have hadd : ∀ t, ℓ (t + 1) = ℓ t + 1 := fun t => by
    have h := hk t
    rw [PreconnectedSpace.constant inferInstance hkc (x := t) (y := t₀), ← hk t₀] at h
    linarith
  refine ⟨fun a b hab => ?_, hadd⟩
  have hper : Periodic (fun t => ℓ t - t) 1 := fun t => by simp [hadd]
  have hint : ∀ (t : ℝ) (m : ℤ), ℓ (t + m) = ℓ t + m := fun t m => by
    have := hper.int_mul m t
    simp only [mul_one] at this
    linarith
  have hfr : ∀ t, t - (⌊t - t₀⌋ : ℤ) ∈ Ico t₀ (t₀ + 1) := fun t => by
    constructor <;> linarith [Int.floor_le (t - t₀), Int.lt_floor_add_one (t - t₀)]
  have hval : ∀ t, ℓ t = ℓ (t - (⌊t - t₀⌋ : ℤ)) + (⌊t - t₀⌋ : ℤ) := fun t => by
    rw [← hint, sub_add_cancel]
  rw [hval a, hval b]
  rcases (Int.floor_mono (show a - t₀ ≤ b - t₀ by linarith)).eq_or_lt with he | hn
  · rw [he]
    linarith [hmono (he ▸ hfr a) (hfr b) (show a - (⌊b - t₀⌋ : ℤ) < b - (⌊b - t₀⌋ : ℤ) by linarith)]
  · have h1 : ((⌊a - t₀⌋ : ℤ) : ℝ) + 1 ≤ (⌊b - t₀⌋ : ℤ) := by exact_mod_cast hn
    have h2 := (abs_lt.1 (hlt _ (hfr a))).2
    have h3 := hmono.monotoneOn ⟨le_rfl, by linarith⟩ (hfr b) (hfr b).1
    linarith

/-- A periodic function of the turns, read on the plane less the origin. -/
theorem continuousOn_periodic_turns {P : ℝ → ℝ} (hP : Continuous P) (hper : Periodic P 1) :
    ContinuousOn (fun x => P (arg x / (2 * Real.pi))) {0}ᶜ := by
  refine (isOpen_compl_singleton.continuousOn_iff).2 fun x hx => ?_
  by_cases hslit : x ∈ slitPlane
  · exact (hP.continuousAt).comp ((continuousAt_arg hslit).div_const _)
  have hneg : -x ∈ slitPlane := by
    rw [mem_slitPlane_iff_not_le_zero] at hslit ⊢
    simp only [not_not] at hslit
    intro h
    refine hx (Complex.ext ?_ ?_) <;>
      simp [Complex.le_def] at h hslit ⊢ <;> linarith [h.1, hslit.1]
  have hev : (fun y => P (arg y / (2 * Real.pi))) =ᶠ[𝓝 x]
      fun y => P (arg (-y) / (2 * Real.pi) + 1 / 2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy' : y ≠ 0 := hy
    have h1 : circlePoint (arg (-y) / (2 * Real.pi) + 1 / 2) =
        circlePoint (arg y / (2 * Real.pi)) := by
      have e1 := norm_mul_exp_arg_mul_I y
      have e2 := norm_mul_exp_arg_mul_I (-y)
      rw [norm_neg] at e2
      have e3 : circlePoint (arg (-y) / (2 * Real.pi) + 1 / 2) = -exp (arg (-y) * I) := by
        rw [circlePoint, show (2 * Real.pi * (arg (-y) / (2 * Real.pi) + 1 / 2) : ℝ) =
          arg (-y) + Real.pi by field_simp, ofReal_add, add_mul, exp_add, exp_pi_mul_I]
        ring
      rw [e3, circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      exact mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy'))
        (by rw [mul_neg, e2, e1, neg_neg])
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1 h1
    rw [show arg y / (2 * Real.pi) = arg (-y) / (2 * Real.pi) + 1 / 2 + m by linarith]
    simpa using hper.int_mul m (arg (-y) / (2 * Real.pi) + 1 / 2)
  refine ContinuousAt.congr ?_ hev.symm
  exact hP.continuousAt.comp ((((continuousAt_arg hneg).comp continuous_neg.continuousAt).div_const
    _).add continuousAt_const)

/-- **Twisting onto a map of the circle.** An injective map of the circle which keeps the order of
three points extends to a norm preserving embedding of the plane less the origin which is the
identity from radius `3 / 2` on. -/
theorem exists_circleTwist {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1))
    (hi : InjOn g (sphere 0 1)) (hm : MapsTo g (sphere 0 1) (sphere 0 1))
    {t₀ t₁ t₂ a₀ a₁ a₂ : ℝ} (ht : t₀ < t₁) (ht' : t₁ < t₂) (ht'' : t₂ < t₀ + 1) (ha : a₀ < a₁)
    (ha' : a₁ < a₂) (ha'' : a₂ < a₀ + 1) (h₀ : g (circlePoint t₀) = circlePoint a₀)
    (h₁ : g (circlePoint t₁) = circlePoint a₁) (h₂ : g (circlePoint t₂) = circlePoint a₂) :
    ∃ G : ℂ → ℂ, ContinuousOn G {0}ᶜ ∧ InjOn G {0}ᶜ ∧ (∀ x, ‖G x‖ = ‖x‖) ∧
      (∀ x, 3 / 2 ≤ ‖x‖ → G x = x) ∧ (∀ x ∈ sphere (0 : ℂ) 1, G x = g x) ∧
      Surjective G := by
  obtain ⟨ℓ, hℓ, hlift⟩ := exists_turnLift hg hm
  obtain ⟨hmono, hadd⟩ := strictMono_turnLift hi hℓ hlift ht ht' ht'' ha ha' ha'' h₀ h₁ h₂
  let P : ℝ → ℝ := fun t => ℓ t - t
  have hper : Periodic P 1 := fun t => by simp [P, hadd]
  let w : ℂ → ℝ := fun x => max 0 (min 1 (3 - 2 * ‖x‖))
  let G : ℂ → ℂ := fun x => x * circlePoint (w x * P (arg x / (2 * Real.pi)))
  have hpolar : ∀ x : ℂ, (‖x‖ : ℂ) * circlePoint (arg x / (2 * Real.pi)) = x := fun x => by
    rw [circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    exact norm_mul_exp_arg_mul_I x
  have hG : ∀ x : ℂ, G x = (‖x‖ : ℂ) * circlePoint
      ((1 - w x) * (arg x / (2 * Real.pi)) + w x * ℓ (arg x / (2 * Real.pi))) := fun x => by
    conv_lhs => rw [show G x = x * circlePoint (w x * P (arg x / (2 * Real.pi))) from rfl]
    nth_rw 1 [← hpolar x]
    rw [mul_assoc, ← circlePoint_add]
    simp only [P]
    congr 2
    ring
  have hshift : ∀ (t : ℝ) (n : ℤ), ℓ (t + n) = ℓ t + n := fun t n => by
    have := hper.int_mul n t
    simp only [P, mul_one] at this
    linarith
  refine ⟨G, ?_, ?_, fun x => by simp [G, norm_circlePoint], fun x hx => ?_, fun x hx => ?_,
    fun y => ?_⟩
  · refine continuousOn_id.mul (continuous_circlePoint.comp_continuousOn ?_)
    exact (continuous_const.max (continuous_const.min (continuous_const.sub
      (continuous_const.mul continuous_norm)))).continuousOn.mul
      (continuousOn_periodic_turns (hℓ.sub continuous_id) hper)
  · intro x hx y hy he
    have hn : ‖x‖ = ‖y‖ := by simpa [G, norm_circlePoint] using congrArg norm he
    have hw : w x = w y := by simp only [w, hn]
    rw [hG, hG, hn, ← hw] at he
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)) he)
    set f : ℝ → ℝ := fun t => (1 - w x) * t + w x * ℓ t with hf
    have hw01 : w x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hfm : StrictMono f := fun a b hab => by
      have := hmono hab
      show (1 - w x) * a + w x * ℓ a < (1 - w x) * b + w x * ℓ b
      rcases hw01.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [hw01.2]
    have hfint : f (arg y / (2 * Real.pi)) = f (arg x / (2 * Real.pi) + m) := by
      have h1 : ℓ (arg x / (2 * Real.pi) + m) = ℓ (arg x / (2 * Real.pi)) + m := by
        have := hper.int_mul m (arg x / (2 * Real.pi))
        simp only [P, mul_one] at this
        linarith
      simp only [hf, h1]
      linarith
    have ht := hfm.injective hfint
    rw [← hpolar x, ← hpolar y, hn,
      circlePoint_eq_circlePoint_iff.2 ⟨m, show arg y / (2 * Real.pi) - arg x / (2 * Real.pi) = m by
        linarith⟩]
  · simp [G, w, max_eq_left (min_le_of_right_le (show 3 - 2 * ‖x‖ ≤ 0 by linarith)), circlePoint]
  · have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hx' := hpolar x
    rw [h1, ofReal_one, one_mul] at hx'
    rw [hG, h1, ofReal_one, one_mul, show w x = 1 by norm_num [w, h1], sub_self, zero_mul,
      zero_add, one_mul, hlift, hx']
  · -- on each circle a turn is onto
    set f : ℝ → ℝ := fun t => (1 - w y) * t + w y * ℓ t with hf
    have hint : ∀ (t : ℝ) (n : ℤ), f (t + n) = f t + n := fun t n => by
      simp only [hf, hshift]; ring
    set θ := arg y / (2 * Real.pi)
    set n : ℤ := ⌊θ - f 0⌋
    have h1 : θ ∈ Icc (f n) (f (n + 1)) := by
      have e1 := hint 0 n
      have e2 := hint 0 (n + 1)
      rw [zero_add] at e1 e2
      push_cast at e2
      rw [e1, e2]
      constructor <;> linarith [Int.floor_le (θ - f 0), Int.lt_floor_add_one (θ - f 0)]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (n : ℝ) ≤ n + 1 by linarith)
      (f := f) (by fun_prop) h1
    refine ⟨(‖y‖ : ℂ) * circlePoint t, ?_⟩
    have hn : ‖(‖y‖ : ℂ) * circlePoint t‖ = ‖y‖ := by simp [norm_circlePoint]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [G]
    have hw : w ((‖y‖ : ℂ) * circlePoint t) = w y := by simp only [w, hn]
    obtain ⟨m, hm⟩ := circlePoint_eq_circlePoint_iff.1
      (show circlePoint t = circlePoint (arg ((‖y‖ : ℂ) * circlePoint t) / (2 * Real.pi)) from
        mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)) (by
          have := hpolar ((‖y‖ : ℂ) * circlePoint t)
          rw [hn] at this
          exact this.symm))
    rw [hG, hn, hw, show arg ((‖y‖ : ℂ) * circlePoint t) / (2 * Real.pi) = t + m by linarith,
      hshift, show (1 - w y) * (t + m) + w y * (ℓ t + m) = θ + m by
        rw [← ht, hf]; ring,
      show circlePoint (θ + m) = circlePoint θ from
        circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩]
    exact hpolar y

end DiscEmbedding.StageEmbedding
