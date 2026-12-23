/-
Graphs which stay near three sides of the rectangle.
-/
import Canon.Lemmas.Skein.Wall.RectTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Graphs near the lower side of the rectangle

Let `θ` be a smooth map of the rectangle `[0, 1] × [-1, 1]` into itself which keeps each end and
the lower side and has injective derivative.  Between any two end points there is a graph whose
image under `θ` is again a graph over the first variable: it stays near the ends and the lower
side, where `θ` pushes the first variable forwards, and it comes down from an end like a small
power of the distance from that end, so slowly that the crosswise derivative of `θ`, which
vanishes on the ends, does not turn it back.

## Main results

* `Skein.MarkedBridge.exists_ramp`
* `Skein.MarkedBridge.exists_graph_strictMono`
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology NNReal

namespace Skein.MarkedBridge

/-- A bump which leaves the value `1` at `0` by a small power of the distance from `0`. -/
private def endDrop (a η t : ℝ) : ℝ := Real.exp (-(η * Real.log (1 + (t / a) ^ 2)))

private theorem endDrop_zero (a η : ℝ) : endDrop a η 0 = 1 := by simp [endDrop]

private theorem endDrop_pos (a η t : ℝ) : 0 < endDrop a η t := Real.exp_pos _

private theorem endDrop_le_one (a : ℝ) {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : endDrop a η t ≤ 1 :=
  Real.exp_le_one_iff.2
    (neg_nonpos.2 (mul_nonneg hη (Real.log_nonneg (by nlinarith [sq_nonneg (t / a)]))))

private theorem hasDerivAt_endDrop (a η t : ℝ) :
    HasDerivAt (endDrop a η)
      (-(η * (2 * (t / a) * (1 / a) / (1 + (t / a) ^ 2))) * endDrop a η t) t := by
  have h1 : HasDerivAt (fun x => 1 + (x / a) ^ 2) (2 * (t / a) * (1 / a)) t := by
    simpa using (((hasDerivAt_id t).div_const a).pow 2).const_add 1
  have h2 := (((h1.log (by positivity)).const_mul η).neg).exp
  exact h2.congr_deriv (by simp only [endDrop, Pi.neg_apply]; ring)

private theorem contDiff_endDrop (a η : ℝ) : ContDiff ℝ ∞ (endDrop a η) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.log (1 + (x / a) ^ 2) :=
    (contDiff_const.add ((contDiff_id.div_const a).pow 2)).log fun x => by positivity
  exact (contDiff_const.mul h).neg.exp

private theorem abs_mul_deriv_endDrop_le (a : ℝ) {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    |t * deriv (endDrop a η) t| ≤ 2 * η := by
  rw [(hasDerivAt_endDrop a η t).deriv]
  set x := t / a with hx
  have hq : |x ^ 2 / (1 + x ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
  rw [show t * (-(η * (2 * x * (1 / a) / (1 + x ^ 2))) * endDrop a η t) =
    -(2 * η * (x ^ 2 / (1 + x ^ 2)) * endDrop a η t) by rw [hx]; ring, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * η), abs_of_pos (endDrop_pos a η t)]
  calc 2 * η * |x ^ 2 / (1 + x ^ 2)| * endDrop a η t ≤ 2 * η * 1 * 1 := by
        gcongr
        · exact (endDrop_pos a η t).le
        · exact endDrop_le_one a hη t
    _ = 2 * η := by ring

private theorem exists_endDrop_le {η δ e : ℝ} (hη : 0 < η) (hδ : 0 < δ) (he : 0 < e) :
    ∃ a > 0, ∀ t, δ ≤ t → endDrop a η t ≤ e := by
  refine ⟨δ / Real.exp (|Real.log e| / η), by positivity, fun t ht => ?_⟩
  set X := Real.exp (|Real.log e| / η) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hXt : X ≤ t / (δ / X) := by
    rw [div_div_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [Real.exp_pos (|Real.log e| / η)]
  have h1 : X ≤ 1 + (t / (δ / X)) ^ 2 := by nlinarith
  have h2 : |Real.log e| / η ≤ Real.log (1 + (t / (δ / X)) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact h1
  rw [div_le_iff₀ hη] at h2
  calc endDrop (δ / X) η t ≤ Real.exp (-|Real.log e|) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ ≤ Real.exp (Real.log e) := Real.exp_le_exp.2 (neg_abs_le _)
    _ = e := Real.exp_log he

/-- A graph between given end values which is near `-1` away from the ends and whose slope is
small against the distance to the ends. -/
theorem exists_ramp {s₀ s₁ δ η : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1) (hs₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = s₀ ∧ g 1 = s₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Icc δ (1 - δ), g t + 1 ≤ δ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |deriv g t| * (t * (1 - t)) ≤ η := by
  set e := min δ η / 24
  have he : 0 < e := by positivity
  have hη' : 0 < η / 24 := by positivity
  obtain ⟨a, -, ha'⟩ := exists_endDrop_le hη' (lt_min hδ he) he
  have ha : ∀ t, δ ≤ t → endDrop a (η / 24) t ≤ e := fun t ht =>
    ha' t ((min_le_left _ _).trans ht)
  set d := endDrop a (η / 24) with hd
  have hd0 : ∀ t, 0 ≤ d t := fun t => (endDrop_pos a _ t).le
  have hd1 : ∀ t, d t ≤ 1 := fun t => endDrop_le_one a hη'.le t
  have hdd : ∀ t, |t * deriv d t| ≤ η / 12 := fun t =>
    (abs_mul_deriv_endDrop_le a hη'.le t).trans_eq (by ring)
  have htd : ∀ t ∈ Icc (0 : ℝ) 1, t * d t ≤ η / 24 := fun t ht => by
    have hee : e ≤ η / 24 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    rcases le_total t (min δ e) with h | h
    · exact (mul_le_of_le_one_right ht.1 (hd1 t)).trans ((h.trans (min_le_right _ _)).trans hee)
    · exact (mul_le_of_le_one_left (hd0 t) ht.2).trans ((ha' t h).trans hee)
  have hdc : ContDiff ℝ ∞ d := contDiff_endDrop a _
  refine ⟨fun t => -1 + (s₀ + 1) * ((1 - t) * d t) + (s₁ + 1) * (t * d (1 - t)),
    ((contDiff_const.add (contDiff_const.mul ((contDiff_const.sub contDiff_id).mul hdc))).add
      (contDiff_const.mul (contDiff_id.mul (hdc.comp (contDiff_const.sub contDiff_id))))),
    by simp [hd, endDrop_zero], by simp [hd, endDrop_zero], fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h0 : 0 ≤ (1 - t) * d t := mul_nonneg (sub_nonneg.2 ht.2) (hd0 t)
    have h1 : 0 ≤ t * d (1 - t) := mul_nonneg ht.1 (hd0 _)
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 ht.2) (hd1 t)
    have h3 := mul_le_of_le_one_right ht.1 (hd1 (1 - t))
    constructor
    · nlinarith [mul_nonneg (by linarith [hs₀.1] : 0 ≤ s₀ + 1) h0,
        mul_nonneg (by linarith [hs₁.1] : 0 ≤ s₁ + 1) h1]
    · nlinarith [mul_le_mul (by linarith [hs₀.2] : s₀ + 1 ≤ 2) h2 h0 (by norm_num),
        mul_le_mul (by linarith [hs₁.2] : s₁ + 1 ≤ 2) h3 h1 (by norm_num)]
  · have ht0 : 0 ≤ t := hδ.le.trans ht.1
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have h2 := (mul_le_of_le_one_left (hd0 t) (by linarith : 1 - t ≤ 1)).trans (ha t ht.1)
    have h3 := (mul_le_of_le_one_left (hd0 (1 - t)) ht1).trans (ha _ (by linarith [ht.2]))
    have hee : e ≤ δ / 24 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    nlinarith [mul_le_mul (by linarith [hs₀.2] : s₀ + 1 ≤ 2) h2
      (mul_nonneg (sub_nonneg.2 ht1) (hd0 t)) (by norm_num),
      mul_le_mul (by linarith [hs₁.2] : s₁ + 1 ≤ 2) h3 (mul_nonneg ht0 (hd0 _)) (by norm_num)]
  · have hf : HasDerivAt d (deriv d t) t := (hdc.differentiable (by simp) t).hasDerivAt
    have hg : HasDerivAt (fun x => d (1 - x)) (-deriv d (1 - t)) t :=
      (((hdc.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub 1))).congr_deriv (by ring)
    have hD := (((((hasDerivAt_id t).const_sub 1).mul hf).const_mul (s₀ + 1)).const_add (-1)).add
      (((hasDerivAt_id t).mul hg).const_mul (s₁ + 1))
    rw [show deriv (fun t => -1 + (s₀ + 1) * ((1 - t) * d t) + (s₁ + 1) * (t * d (1 - t))) t =
      (s₀ + 1) * (-1 * d t + (1 - t) * deriv d t) +
        (s₁ + 1) * (1 * d (1 - t) + t * -deriv d (1 - t)) from hD.deriv]
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 := abs_le.1 (hdd t)
    have e2 := abs_le.1 (hdd (1 - t))
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v D : ℝ, 0 ≤ v → u * v ≤ η / 24 → -(η / 12) ≤ u * D →
        u * D ≤ η / 12 → |(-1 * v + (1 - u) * D) * (u * (1 - u))| ≤ η / 6 := by
      intro u hu v D hv huv h1 h2
      have k0 : 0 ≤ u * v := mul_nonneg hu.1 hv
      have k1 : 0 ≤ (1 - u) := sub_nonneg.2 hu.2
      have k2 : (1 - u) ≤ 1 := by linarith [hu.1]
      have k3 : (1 - u) * (1 - u) ≤ 1 := mul_le_one₀ k2 k1 k2
      have k4 : (u * v) * (1 - u) ≤ η / 24 := (mul_le_of_le_one_right k0 k2).trans huv
      have k5 : 0 ≤ (u * v) * (1 - u) := mul_nonneg k0 k1
      have k6 := mul_nonneg k1 k1
      rw [abs_le]
      constructor <;> nlinarith
    have a1 := key t ht (d t) (deriv d t) (hd0 t) (htd t ht) e1.1 e1.2
    have a2 := key (1 - t) ht' (d (1 - t)) (deriv d (1 - t)) (hd0 _) (htd _ ht') e2.1 e2.2
    rw [← abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)), ← abs_mul, add_mul, mul_assoc,
      mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (s₀ + 1), abs_mul (s₁ + 1), abs_of_nonneg (by linarith [hs₀.1] : 0 ≤ s₀ + 1),
      abs_of_nonneg (by linarith [hs₁.1] : 0 ≤ s₁ + 1)]
    have a2' : |(1 * d (1 - t) + t * -deriv d (1 - t)) * (t * (1 - t))| ≤ η / 6 := by
      rw [show (1 * d (1 - t) + t * -deriv d (1 - t)) * (t * (1 - t)) =
        -((-1 * d (1 - t) + (1 - (1 - t)) * deriv d (1 - t)) * ((1 - t) * (1 - (1 - t)))) by ring,
        abs_neg]
      exact a2
    nlinarith [mul_le_mul (by linarith [hs₀.2] : s₀ + 1 ≤ 2) a1 (abs_nonneg _) (by norm_num),
      mul_le_mul (by linarith [hs₁.2] : s₁ + 1 ≤ 2) a2' (abs_nonneg _) (by norm_num)]

/-- A function on the rectangle which is constant on an end has no derivative along it. -/
private theorem fderivWithin_end_eq_zero {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f bandRect)
    {t c s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, f (t, x) = c) :
    fderivWithin ℝ f bandRect (t, s) (0, 1) = 0 := by
  have h1 : HasDerivWithinAt (fun x => f (t, x))
      (fderivWithin ℝ f bandRect (t, s) (0, 1)) (Icc (-1) 1) s :=
    (hf _ ⟨ht, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _)) fun x hx => ⟨ht, hx⟩
  have h2 : HasDerivWithinAt (fun x => f (t, x)) 0 (Icc (-1) 1) s :=
    (hasDerivWithinAt_const s _ c).congr h (h s hs)
  have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) s hs
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

/-- A function on the rectangle which is constant on the lower side has no derivative along
it. -/
private theorem fderivWithin_side_eq_zero {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f bandRect)
    {c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ x ∈ Icc (0 : ℝ) 1, f (x, -1) = c) :
    fderivWithin ℝ f bandRect (t, -1) (1, 0) = 0 := by
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, ((x, -1) : ℝ × ℝ) ∈ bandRect := fun x hx =>
    ⟨hx, by norm_num, by norm_num⟩
  have h1 : HasDerivWithinAt (fun x => f (x, -1))
      (fderivWithin ℝ f bandRect (t, -1) (1, 0)) (Icc 0 1) t :=
    (hf _ (hm t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ (-1))) hm
  have h2 : HasDerivWithinAt (fun x => f (x, -1)) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ c).congr h (h t ht)
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

/-- **A graph with a graph as image.**  If `θ` keeps each end and the lower side of the
rectangle and has injective derivative, some graph between any two end points is sent to a curve
along which the first variable increases. -/
theorem exists_graph_strictMono {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiffOn ℝ ∞ θ bandRect)
    (hmaps : ∀ p ∈ bandRect, θ p ∈ bandRect)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (θ (0, s)).1 = 0) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, (θ (1, s)).1 = 1)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, (θ (t, -1)).2 = -1)
    (hinj : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ θ bandRect p))
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1) (hs₁ : s₁ ∈ Icc (-1 : ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = s₀ ∧ g 1 = s₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (-1 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (fun x => (θ (x, g x)).1) (Icc 0 1) t := by
  have hu : UniqueDiffOn ℝ bandRect := uniqueDiffOn_bandRect
  set θ₁ := fun p => (θ p).1
  set θ₂ := fun p => (θ p).2
  have hθ₁ : ContDiffOn ℝ ∞ θ₁ bandRect := contDiff_fst.comp_contDiffOn hθ
  have hθ₂ : ContDiffOn ℝ ∞ θ₂ bandRect := contDiff_snd.comp_contDiffOn hθ
  have hd₁ := hθ₁.differentiableOn (by simp)
  have hd₂ := hθ₂.differentiableOn (by simp)
  set f₁ := fun p => fderivWithin ℝ θ₁ bandRect p (1, 0)
  set f₂ := fun p => fderivWithin ℝ θ₁ bandRect p (0, 1)
  have hf : ∀ v : ℝ × ℝ, ContDiffOn ℝ 1 (fun p => fderivWithin ℝ θ₁ bandRect p v) bandRect :=
    fun v => (hθ₁.fderivWithin hu (WithTop.coe_le_coe.2 le_top)).clm_apply contDiffOn_const
  have hsplit : ∀ p ∈ bandRect, ∀ v, fderivWithin ℝ θ bandRect p v =
      (fderivWithin ℝ θ₁ bandRect p v, fderivWithin ℝ θ₂ bandRect p v) := fun p hp v => by
    rw [show θ = fun q => (θ₁ q, θ₂ q) from rfl,
      (hd₁ p hp).fderivWithin_prodMk (hd₂ p hp) (hu p hp)]
    rfl
  have hne : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, v ≠ 0 → fderivWithin ℝ θ₂ bandRect p v = 0 →
      fderivWithin ℝ θ₁ bandRect p v ≠ 0 := fun p hp v hv h2 h1' => hv <| hinj p hp <| by
    rw [map_zero, hsplit p hp, h1', h2]
    rfl
  have hend : ∀ t, (t = 0 ∨ t = 1) → ∀ s ∈ Icc (-1 : ℝ) 1, f₂ (t, s) = 0 ∧ 0 < f₁ (t, s) := by
    intro t ht s hs
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hp : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨ht01, hs⟩
    have h2 : f₂ (t, s) = 0 := by
      rcases ht with rfl | rfl
      · exact fderivWithin_end_eq_zero hd₁ ht01 hs h0
      · exact fderivWithin_end_eq_zero hd₁ ht01 hs h1
    have hnn : 0 ≤ f₁ (t, s) := by
      rcases ht with rfl | rfl
      · have hmin : IsMinOn θ₁ bandRect (0, s) := fun q hq =>
          (h0 s hs).trans_le (hmaps q hq).1.1
        exact hmin.localize.hasFDerivWithinAt_nonneg (hd₁ _ hp).hasFDerivWithinAt
          (mem_posTangentConeAt_of_segment_subset (convex_bandRect.segment_subset hp
            ⟨by simp, by simpa using hs⟩))
      · have hmax : IsMaxOn θ₁ bandRect (1, s) := fun q hq =>
          (hmaps q hq).1.2.trans_eq (h1 s hs).symm
        have h := hmax.localize.hasFDerivWithinAt_nonpos (hd₁ _ hp).hasFDerivWithinAt
          (mem_posTangentConeAt_of_segment_subset (y := ((-1 : ℝ), (0 : ℝ)))
            (convex_bandRect.segment_subset hp ⟨by simp, by simpa using hs⟩))
        rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg] at h
        exact neg_nonpos.1 h
    refine ⟨h2, hnn.lt_of_ne fun h => ?_⟩
    -- both first components vanish: the two images are proportional
    have hA := hsplit (t, s) hp (1, 0)
    have hB := hsplit (t, s) hp (0, 1)
    set a := fderivWithin ℝ θ₂ bandRect (t, s) (1, 0)
    set b := fderivWithin ℝ θ₂ bandRect (t, s) (0, 1)
    have hb : b ≠ 0 := fun hb => hne _ hp (0, 1) (by simp) hb h2
    have hzero : fderivWithin ℝ θ bandRect (t, s) (b • ((1 : ℝ), (0 : ℝ)) - a • ((0 : ℝ), (1 : ℝ)))
        = fderivWithin ℝ θ bandRect (t, s) 0 := by
      rw [map_sub, map_smul, map_smul, map_zero, hA, hB,
        show fderivWithin ℝ θ₁ bandRect (t, s) (1, 0) = 0 from h.symm,
        show fderivWithin ℝ θ₁ bandRect (t, s) (0, 1) = 0 from h2]
      simp [mul_comm]
    exact hb (by simpa using congrArg Prod.fst (hinj _ hp hzero))
  have hbelow : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f₁ (t, -1) := by
    intro t ht
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, ((x, -1) : ℝ × ℝ) ∈ bandRect := fun x hx =>
      ⟨hx, by norm_num, by norm_num⟩
    have hcont : ContinuousOn (fun x => f₁ (x, -1)) (Icc (0 : ℝ) 1) :=
      (hf _).continuousOn.comp (by fun_prop) hm
    by_contra! hle
    have h00 : (0 : ℝ) < f₁ (0, -1) := (hend 0 (Or.inl rfl) (-1) ⟨le_rfl, by norm_num⟩).2
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' ht.1
      (hcont.mono (Icc_subset_Icc_right ht.2)) ⟨hle, h00.le⟩
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
    exact hne _ (hm x hx') (1, 0) (by simp) (fderivWithin_side_eq_zero hd₂ hx' hbot) hx0
  -- room near the three sides
  have hcpt : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  set V : Set (ℝ × ℝ) := bandRect ∩ {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = -1}
  have hVc : IsCompact V := hcpt.inter_right
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))
  have hVne : V.Nonempty := ⟨(0, -1), ⟨by simp, by simp⟩, Or.inl rfl⟩
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hVc.exists_isMinOn hVne ((hf (1, 0)).continuousOn.mono inter_subset_left)
  have hpos : 0 < f₁ p₀ := by
    obtain ⟨t, s⟩ := p₀
    obtain ⟨⟨ht, hs⟩, h⟩ := hp₀
    rcases h with (rfl : t = 0) | (rfl : t = 1) | (rfl : s = -1)
    · exact (hend 0 (Or.inl rfl) s hs).2
    · exact (hend 1 (Or.inr rfl) s hs).2
    · exact hbelow t ht
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous (hf (1, 0)).continuousOn) (f₁ p₀ / 2) (by linarith)
  have hnear : ∀ p ∈ bandRect, ∀ q ∈ V, dist p q < r → f₁ p₀ / 2 < f₁ p := by
    intro p hp q hq hpq
    have h := hr' p hp q hq.1 hpq
    rw [Real.dist_eq] at h
    have h2 : f₁ p₀ ≤ f₁ q := hmin hq
    have h3 : -(f₁ p₀ / 2) < f₁ p - f₁ q := (abs_lt.1 h).1
    linarith
  obtain ⟨K, hK⟩ := (hf (0, 1)).exists_lipschitzOnWith one_ne_zero convex_bandRect hcpt
  have hsmall : ∀ p ∈ bandRect, |f₂ p| ≤ 2 * K * (p.1 * (1 - p.1)) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have key : ∀ e, (e = 0 ∨ e = 1) → |f₂ (t, s)| ≤ K * |t - e| := fun e he => by
      have he01 : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
      have h := hK.dist_le_mul (t, s) ⟨ht, hs⟩ (e, s) ⟨he01, hs⟩
      have he0 : fderivWithin ℝ θ₁ bandRect (e, s) (0, 1) = 0 := (hend e he s hs).1
      rw [he0, Real.dist_eq, sub_zero, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        Real.dist_eq] at h
      exact h
    show |f₂ (t, s)| ≤ 2 * K * (t * (1 - t))
    rcases le_total t (1 / 2) with h | h
    · have := key 0 (Or.inl rfl)
      rw [sub_zero, abs_of_nonneg ht.1] at this
      nlinarith [mul_nonneg (mul_nonneg K.coe_nonneg ht.1) (by linarith : 0 ≤ 1 - 2 * t)]
    · have := key 1 (Or.inr rfl)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
      nlinarith [mul_nonneg (mul_nonneg K.coe_nonneg (sub_nonneg.2 ht.2))
        (by linarith : 0 ≤ 2 * t - 1)]
  obtain ⟨g, hg, hg0, hg1, hgR, hglow, hgd⟩ := exists_ramp hs₀ hs₁ (half_pos hr)
    (show 0 < f₁ p₀ / (2 * (2 * (K : ℝ) + 1)) by positivity)
  refine ⟨g, hg, hg0, hg1, hgR, fun t ht => ?_⟩
  have hp : ((t, g t) : ℝ × ℝ) ∈ bandRect := ⟨ht, hgR t ht⟩
  have hD : HasDerivWithinAt (fun x => (θ (x, g x)).1)
      (fderivWithin ℝ θ₁ bandRect (t, g t) (1, deriv g t)) (Icc 0 1) t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (l := θ₁) (f := fun x => (x, g x)) t
      (hd₁ _ hp).hasFDerivWithinAt
      ((hasDerivWithinAt_id t _).prodMk
        (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt) fun x hx => ⟨hx, hgR x hx⟩
  rw [hD.derivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht),
    show ((1 : ℝ), deriv g t) = ((1 : ℝ), (0 : ℝ)) + deriv g t • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, smul_eq_mul]
  show 0 < f₁ (t, g t) + deriv g t * f₂ (t, g t)
  have hbig : f₁ p₀ / 2 < f₁ (t, g t) := by
    rcases lt_or_ge t (r / 2) with h | h
    · refine hnear _ hp (0, g t) ⟨⟨by simp, hgR t ht⟩, Or.inl rfl⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
        abs_of_nonneg ht.1]
      linarith
    rcases lt_or_ge (1 - r / 2) t with h' | h'
    · refine hnear _ hp (1, g t) ⟨⟨by simp, hgR t ht⟩, Or.inr (Or.inl rfl)⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      linarith
    · refine hnear _ hp (t, -1) ⟨⟨ht, by simp⟩, Or.inr (Or.inr rfl)⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_neg_eq_add,
        abs_of_nonneg (by linarith [(hgR t ht).1])]
      linarith [hglow t ⟨h, h'⟩]
  have hbound : |deriv g t * f₂ (t, g t)| ≤ f₁ p₀ / 2 := by
    rw [abs_mul]
    calc |deriv g t| * |f₂ (t, g t)| ≤ |deriv g t| * (2 * K * (t * (1 - t))) :=
          mul_le_mul_of_nonneg_left (hsmall _ hp) (abs_nonneg _)
      _ = 2 * K * (|deriv g t| * (t * (1 - t))) := by ring
      _ ≤ 2 * K * (f₁ p₀ / (2 * (2 * (K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hgd t ht) (by positivity)
      _ ≤ f₁ p₀ / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [K.coe_nonneg]
  linarith [(abs_le.1 hbound).1]

end Skein.MarkedBridge
