import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A monotone bridge between two increasing germs

Two smooth functions `F` (on the left of `0`) and `G` (on the right of `0`) that both increase at
speed at least `μ` through the common value `y₀` at `0` are joined by a smooth function that
agrees with `F` up to `-δ`, with `G` from `δ` on, and increases at speed at least `μ` in between.
This is the one-variable input for gluing two arcs of flat tangles at a common end.
-/

open Set

namespace FlatTangle.Bridge

/-- A smooth step: `0` up to `p`, `1` from `q` on. -/
noncomputable def step (p q u : ℝ) : ℝ := Real.smoothTransition ((u - p) / (q - p))

/-- For `p < q`, the step `step p q` vanishes at every `u ≤ p`. -/
theorem step_of_le {p q u : ℝ} (hpq : p < q) (h : u ≤ p) : step p q u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 hpq.le))

/-- For `p < q`, the step `step p q` takes the value `1` at every `u ≥ q`. -/
theorem step_of_ge {p q u : ℝ} (hpq : p < q) (h : q ≤ u) : step p q u = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hpq)).2 (by linarith))

/-- The step `step p q` takes nonnegative values. -/
theorem step_nonneg (p q u : ℝ) : 0 ≤ step p q u := Real.smoothTransition.nonneg _

/-- The step `step p q` takes values at most `1`. -/
theorem step_le_one (p q u : ℝ) : step p q u ≤ 1 := Real.smoothTransition.le_one _

/-- For `p < q`, the step `step p q` is monotone. -/
theorem monotone_step {p q : ℝ} (hpq : p < q) : Monotone (step p q) := fun u v huv =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hpq.le))

/-- The step `step p q` is smooth. -/
theorem contDiff_step (p q : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (step p q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- For `p < q`, the derivative of the step `step p q` is nonnegative. -/
theorem deriv_step_nonneg {p q : ℝ} (hpq : p < q) (u : ℝ) : 0 ≤ deriv (step p q) u :=
  (monotone_step hpq).deriv_nonneg

/-- For `p < q`, the derivative of the step `step p q` vanishes at every `u < p`. -/
theorem deriv_step_of_lt {p q u : ℝ} (hpq : p < q) (h : u < p) : deriv (step p q) u = 0 := by
  have h0 : step p q =ᶠ[nhds u] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with v hv
    exact step_of_le hpq (le_of_lt hv)
  rw [h0.deriv_eq, deriv_const]

/-- For `p < q`, the derivative of the step `step p q` vanishes at every `u > q`. -/
theorem deriv_step_of_gt {p q u : ℝ} (hpq : p < q) (h : q < u) : deriv (step p q) u = 0 := by
  have h0 : step p q =ᶠ[nhds u] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with v hv
    exact step_of_ge hpq (le_of_lt hv)
  rw [h0.deriv_eq, deriv_const]

/-- The bridge from `F` to `G` through the line `y₀ + μ u`. -/
noncomputable def bridge (F G : ℝ → ℝ) (y₀ μ δ u : ℝ) : ℝ :=
  F u + step (-δ) (-δ / 2) u * (y₀ + μ * u - F u) + step (δ / 2) δ u * (G u - (y₀ + μ * u))

variable {F G : ℝ → ℝ} {y₀ μ δ : ℝ}

/-- For `0 < δ`, the bridge from `F` to `G` agrees with `F` at every `u ≤ -δ`. -/
theorem bridge_of_le (hδ : 0 < δ) {u : ℝ} (h : u ≤ -δ) : bridge F G y₀ μ δ u = F u := by
  rw [bridge, step_of_le (by linarith) h, step_of_le (by linarith) (by linarith)]
  ring

/-- For `0 < δ`, the bridge from `F` to `G` agrees with `G` at every `u ≥ δ`. -/
theorem bridge_of_ge (hδ : 0 < δ) {u : ℝ} (h : δ ≤ u) : bridge F G y₀ μ δ u = G u := by
  rw [bridge, step_of_ge (by linarith) (by linarith), step_of_ge (by linarith) h]
  ring

/-- For `0 < δ`, the bridge from `F` to `G` through the line `y₀ + μ u` takes the value `y₀` at the
point `0`. -/
theorem bridge_zero (hδ : 0 < δ) : bridge F G y₀ μ δ 0 = y₀ := by
  rw [bridge, step_of_ge (by linarith) (by linarith), step_of_le (by linarith) (by linarith)]
  ring

/-- The bridge between two smooth functions is smooth. -/
theorem contDiff_bridge (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (bridge F G y₀ μ δ) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => y₀ + μ * u :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  exact (hF.add ((contDiff_step _ _).mul (hl.sub hF))).add ((contDiff_step _ _).mul (hG.sub hl))

/-- The bridge increases at speed at least `μ` between `-δ` and `δ`. -/
theorem le_deriv_bridge (hδ : 0 < δ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hF' : ∀ u ∈ Icc (-δ) 0, μ ≤ deriv F u) (hG' : ∀ u ∈ Icc 0 δ, μ ≤ deriv G u)
    (hFl : ∀ u ∈ Icc (-δ) 0, F u ≤ y₀ + μ * u) (hGl : ∀ u ∈ Icc 0 δ, y₀ + μ * u ≤ G u)
    {u : ℝ} (hu : u ∈ Icc (-δ) δ) : μ ≤ deriv (bridge F G y₀ μ δ) u := by
  have h1 : (-δ : ℝ) < -δ / 2 := by linarith
  have h2 : δ / 2 < δ := by linarith
  have hs1 : HasDerivAt (step (-δ) (-δ / 2)) (deriv (step (-δ) (-δ / 2)) u) u :=
    ((contDiff_step _ _).differentiable (by simp)).differentiableAt.hasDerivAt
  have hs2 : HasDerivAt (step (δ / 2) δ) (deriv (step (δ / 2) δ) u) u :=
    ((contDiff_step _ _).differentiable (by simp)).differentiableAt.hasDerivAt
  have hFd : HasDerivAt F (deriv F u) u := hF.differentiableAt.hasDerivAt
  have hGd : HasDerivAt G (deriv G u) u := hG.differentiableAt.hasDerivAt
  have hl : HasDerivAt (fun u : ℝ => y₀ + μ * u) μ u := by
    simpa using ((hasDerivAt_id u).const_mul μ).const_add y₀
  have hb : HasDerivAt (bridge F G y₀ μ δ)
      (deriv F u + (deriv (step (-δ) (-δ / 2)) u * (y₀ + μ * u - F u) +
          step (-δ) (-δ / 2) u * (μ - deriv F u)) +
        (deriv (step (δ / 2) δ) u * (G u - (y₀ + μ * u)) +
          step (δ / 2) δ u * (deriv G u - μ))) u :=
    (hFd.add (hs1.mul (hl.sub hFd))).add (hs2.mul (hGd.sub hl))
  rw [hb.deriv]
  have hd1 := deriv_step_nonneg h1 u
  have hd2 := deriv_step_nonneg h2 u
  have hn1 := step_nonneg (-δ) (-δ / 2) u
  have hn2 := step_nonneg (δ / 2) δ u
  have ho1 := step_le_one (-δ) (-δ / 2) u
  have ho2 := step_le_one (δ / 2) δ u
  rcases le_total u 0 with h0 | h0
  · have e2 : step (δ / 2) δ u = 0 := step_of_le h2 (by linarith)
    have e2' : deriv (step (δ / 2) δ) u = 0 := deriv_step_of_lt h2 (by linarith)
    have a1 := hF' u ⟨hu.1, h0⟩
    have a2 := hFl u ⟨hu.1, h0⟩
    rw [e2, e2']
    nlinarith [mul_nonneg hd1 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 ho1) (sub_nonneg.2 a1)]
  · have e1 : step (-δ) (-δ / 2) u = 1 := step_of_ge h1 (by linarith)
    have e1' : deriv (step (-δ) (-δ / 2)) u = 0 := deriv_step_of_gt h1 (by linarith)
    have a1 := hG' u ⟨h0, hu.2⟩
    have a2 := hGl u ⟨h0, hu.2⟩
    rw [e1, e1']
    nlinarith [mul_nonneg hd2 (sub_nonneg.2 a2), mul_nonneg hn2 (sub_nonneg.2 a1)]


/-! ### The bridge between two arcs that leave a point vertically, downwards and upwards -/

/-- The bridge curve: `A` run backwards up to `-δ`, `B` from `δ` on. -/
noncomputable def bridgeCurve (A B : ℝ → ℝ × ℝ) (x₀ y₀ μ δ u : ℝ) : ℝ × ℝ :=
  (bridge (fun u => (A (-u)).1) (fun u => (B u).1) x₀ 0 δ u,
    bridge (fun u => (A (-u)).2) (fun u => (B u).2) y₀ μ δ u)

variable {A B : ℝ → ℝ × ℝ} {x₀ : ℝ}

/-- The bridge curve between two smooth curves is smooth. -/
theorem contDiff_bridgeCurve (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) :
    ContDiff ℝ (⊤ : ℕ∞) (bridgeCurve A B x₀ y₀ μ δ) := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => A (-u) := hA.comp contDiff_neg
  exact (contDiff_bridge (contDiff_fst.comp hn) (contDiff_fst.comp hB)).prodMk
    (contDiff_bridge (contDiff_snd.comp hn) (contDiff_snd.comp hB))

/-- For `0 < δ`, the bridge curve from `A` to `B` at a parameter `u ≤ -δ` is the point `A (-u)`. -/
theorem bridgeCurve_of_le (hδ : 0 < δ) {u : ℝ} (h : u ≤ -δ) :
    bridgeCurve A B x₀ y₀ μ δ u = A (-u) := by
  unfold bridgeCurve
  rw [bridge_of_le hδ h, bridge_of_le hδ h]

/-- For `0 < δ`, the bridge curve from `A` to `B` agrees with `B` at every `u ≥ δ`. -/
theorem bridgeCurve_of_ge (hδ : 0 < δ) {u : ℝ} (h : δ ≤ u) :
    bridgeCurve A B x₀ y₀ μ δ u = B u := by
  unfold bridgeCurve
  rw [bridge_of_ge hδ h, bridge_of_ge hδ h]

/-- For `0 < δ`, the bridge curve from `A` to `B` passes through the point `(x₀, y₀)` at `0`. -/
theorem bridgeCurve_zero (hδ : 0 < δ) : bridgeCurve A B x₀ y₀ μ δ 0 = (x₀, y₀) := by
  unfold bridgeCurve
  rw [bridge_zero hδ, bridge_zero hδ]

/-- Between `-δ` and `δ` the bridge curve is vertical. -/
theorem bridgeCurve_fst (hδ : 0 < δ) (hA1 : ∀ s ∈ Icc 0 δ, (A s).1 = x₀)
    (hB1 : ∀ s ∈ Icc 0 δ, (B s).1 = x₀) {u : ℝ} (hu : u ∈ Icc (-δ) δ) :
    (bridgeCurve A B x₀ y₀ μ δ u).1 = x₀ := by
  show bridge (fun u => (A (-u)).1) (fun u => (B u).1) x₀ 0 δ u = x₀
  rw [bridge]
  rcases le_total u (-δ / 2) with h | h
  · rw [step_of_le (by linarith) (show u ≤ δ / 2 by linarith),
      hA1 (-u) ⟨by linarith, by linarith [hu.1]⟩]
    ring
  · rw [step_of_ge (by linarith) h]
    rcases le_total u (δ / 2) with h' | h'
    · rw [step_of_le (by linarith) h']
      ring
    · rw [hB1 u ⟨by linarith, hu.2⟩]
      ring

section Speed

variable (hδ : 0 < δ) (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
  (hA0 : (A 0).2 = y₀) (hB0 : (B 0).2 = y₀)
  (hAd : ∀ s ∈ Icc 0 δ, deriv (fun s => (A s).2) s ≤ -μ)
  (hBd : ∀ s ∈ Icc 0 δ, μ ≤ deriv (fun s => (B s).2) s)

include hδ hA hB hA0 hB0 hAd hBd

/-- Between `-δ` and `δ` the bridge curve rises at speed at least `μ`. -/
theorem le_deriv_bridgeCurve_snd {u : ℝ} (hu : u ∈ Icc (-δ) δ) :
    μ ≤ deriv (fun u => (bridgeCurve A B x₀ y₀ μ δ u).2) u := by
  have hAy : ContDiff ℝ (⊤ : ℕ∞) fun s => (A s).2 := contDiff_snd.comp hA
  have hBy : ContDiff ℝ (⊤ : ℕ∞) fun s => (B s).2 := contDiff_snd.comp hB
  have hAyd : Differentiable ℝ fun s => (A s).2 := hAy.differentiable (by simp)
  have hByd : Differentiable ℝ fun s => (B s).2 := hBy.differentiable (by simp)
  refine le_deriv_bridge (F := fun u => (A (-u)).2) (G := fun u => (B u).2) hδ
    (hAyd.comp differentiable_neg) hByd ?_ hBd ?_ ?_ hu
  · intro v hv
    have e : deriv (fun u => (A (-u)).2) v = -deriv (fun s => (A s).2) (-v) :=
      deriv_comp_neg (fun s => (A s).2) v
    rw [e]
    linarith [hAd (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩]
  · intro v hv
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) δ)
      hAyd.continuous.continuousOn hAyd.differentiableOn
      (fun x hx => hAd x (interior_subset hx)) 0 ⟨le_rfl, hδ.le⟩ (-v)
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by linarith [hv.2])
    simp only [hA0] at h
    linarith
  · intro v hv
    have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) δ)
      hByd.continuous.continuousOn hByd.differentiableOn
      (fun x hx => hBd x (interior_subset hx)) 0 ⟨le_rfl, hδ.le⟩ v hv hv.1
    simp only [hB0] at h
    linarith

/-- Between `-δ` and `δ` the height of the bridge curve increases strictly. -/
theorem strictMonoOn_bridgeCurve_snd (hμ : 0 < μ) :
    StrictMonoOn (fun u => (bridgeCurve A B x₀ y₀ μ δ u).2) (Icc (-δ) δ) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_snd.comp (contDiff_bridgeCurve hA hB)).continuous.continuousOn
    fun _ hu => lt_of_lt_of_le hμ
      (le_deriv_bridgeCurve_snd hδ hA hB hA0 hB0 hAd hBd (interior_subset hu))

/-- The left half of the bridge is the vertical end of `A`. -/
theorem image_bridgeCurve_left (hμ : 0 < μ) (hA1 : ∀ s ∈ Icc 0 δ, (A s).1 = x₀)
    (hB1 : ∀ s ∈ Icc 0 δ, (B s).1 = x₀) :
    bridgeCurve A B x₀ y₀ μ δ '' Icc (-δ) 0 = A '' Icc 0 δ := by
  have hmono := strictMonoOn_bridgeCurve_snd (x₀ := x₀) hδ hA hB hA0 hB0 hAd hBd hμ
  have hAy : Continuous fun s => (A s).2 := (contDiff_snd.comp hA).continuous
  have hΨy : Continuous fun u => (bridgeCurve A B x₀ y₀ μ δ u).2 :=
    (contDiff_snd.comp (contDiff_bridgeCurve hA hB)).continuous
  have hanti : AntitoneOn (fun s => (A s).2) (Icc 0 δ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hAy.continuousOn
      ((contDiff_snd.comp hA).differentiable (by simp)).differentiableOn
      fun x hx => by linarith [hAd x (interior_subset hx)]
  have key : ∀ p : ℝ × ℝ, p ∈ A '' Icc 0 δ ↔ p.1 = x₀ ∧ p.2 ∈ Icc (A δ).2 y₀ := by
    intro p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hA1 s hs, hanti hs ⟨hδ.le, le_rfl⟩ hs.2, ?_⟩
      rw [← hA0]
      exact hanti ⟨le_rfl, hδ.le⟩ hs hs.1
    · rintro ⟨h1, h2⟩
      rw [← hA0] at h2
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hδ.le hAy.continuousOn h2
      exact ⟨s, hs, Prod.ext ((hA1 s hs).trans h1.symm) hs'⟩
  ext p
  rw [key]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (-δ) δ := ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨bridgeCurve_fst hδ hA1 hB1 hu', ?_, ?_⟩
    · have h := hmono.monotoneOn ⟨le_rfl, by linarith⟩ hu' hu.1
      simp only [bridgeCurve_of_le hδ le_rfl, neg_neg] at h
      exact h
    · have h := hmono.monotoneOn hu' ⟨by linarith, hδ.le⟩ hu.2
      simp only [bridgeCurve_zero hδ] at h
      exact h
  · rintro ⟨h1, h2⟩
    have hl : (bridgeCurve A B x₀ y₀ μ δ (-δ)).2 = (A δ).2 := by
      rw [bridgeCurve_of_le hδ le_rfl, neg_neg]
    have hr : (bridgeCurve A B x₀ y₀ μ δ 0).2 = y₀ := by rw [bridgeCurve_zero hδ]
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (show (-δ : ℝ) ≤ 0 by linarith)
      hΨy.continuousOn (show p.2 ∈ Icc (bridgeCurve A B x₀ y₀ μ δ (-δ)).2
        (bridgeCurve A B x₀ y₀ μ δ 0).2 from ⟨hl.le.trans h2.1, h2.2.trans hr.ge⟩)
    exact ⟨u, hu, Prod.ext
      ((bridgeCurve_fst hδ hA1 hB1 ⟨hu.1, by linarith [hu.2]⟩).trans h1.symm) hu'⟩

/-- The right half of the bridge is the vertical end of `B`. -/
theorem image_bridgeCurve_right (hμ : 0 < μ) (hA1 : ∀ s ∈ Icc 0 δ, (A s).1 = x₀)
    (hB1 : ∀ s ∈ Icc 0 δ, (B s).1 = x₀) :
    bridgeCurve A B x₀ y₀ μ δ '' Icc 0 δ = B '' Icc 0 δ := by
  have hmono := strictMonoOn_bridgeCurve_snd (x₀ := x₀) hδ hA hB hA0 hB0 hAd hBd hμ
  have hBy : Continuous fun s => (B s).2 := (contDiff_snd.comp hB).continuous
  have hΨy : Continuous fun u => (bridgeCurve A B x₀ y₀ μ δ u).2 :=
    (contDiff_snd.comp (contDiff_bridgeCurve hA hB)).continuous
  have hmonoB : MonotoneOn (fun s => (B s).2) (Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hBy.continuousOn
      ((contDiff_snd.comp hB).differentiable (by simp)).differentiableOn
      fun x hx => by linarith [hBd x (interior_subset hx)]
  have key : ∀ p : ℝ × ℝ, p ∈ B '' Icc 0 δ ↔ p.1 = x₀ ∧ p.2 ∈ Icc y₀ (B δ).2 := by
    intro p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hB1 s hs, ?_, hmonoB hs ⟨hδ.le, le_rfl⟩ hs.2⟩
      rw [← hB0]
      exact hmonoB ⟨le_rfl, hδ.le⟩ hs hs.1
    · rintro ⟨h1, h2⟩
      rw [← hB0] at h2
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hδ.le hBy.continuousOn h2
      exact ⟨s, hs, Prod.ext ((hB1 s hs).trans h1.symm) hs'⟩
  ext p
  rw [key]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (-δ) δ := ⟨by linarith [hu.1], hu.2⟩
    refine ⟨bridgeCurve_fst hδ hA1 hB1 hu', ?_, ?_⟩
    · have h := hmono.monotoneOn ⟨by linarith, hδ.le⟩ hu' hu.1
      simp only [bridgeCurve_zero hδ] at h
      exact h
    · have h := hmono.monotoneOn hu' ⟨by linarith, le_rfl⟩ hu.2
      simp only [bridgeCurve_of_ge hδ le_rfl] at h
      exact h
  · rintro ⟨h1, h2⟩
    have hl : (bridgeCurve A B x₀ y₀ μ δ 0).2 = y₀ := by rw [bridgeCurve_zero hδ]
    have hr : (bridgeCurve A B x₀ y₀ μ δ δ).2 = (B δ).2 := by
      rw [bridgeCurve_of_ge hδ le_rfl]
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hδ.le hΨy.continuousOn
      (show p.2 ∈ Icc (bridgeCurve A B x₀ y₀ μ δ 0).2 (bridgeCurve A B x₀ y₀ μ δ δ).2 from
        ⟨hl.le.trans h2.1, h2.2.trans hr.ge⟩)
    exact ⟨u, hu, Prod.ext
      ((bridgeCurve_fst hδ hA1 hB1 ⟨by linarith [hu.1], hu.2⟩).trans h1.symm) hu'⟩

end Speed

/-! ### The bridge in symmetric form -/

/-- A smooth function whose derivative does not vanish on `[0, ε]` moves there in one direction,
at speed at least some `μ > 0`. -/
theorem exists_speed {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s ∈ Icc 0 ε, deriv g s ≠ 0) :
    ∃ μ > 0, (∀ s ∈ Icc 0 ε, μ ≤ deriv g s) ∨ (∀ s ∈ Icc 0 ε, deriv g s ≤ -μ) := by
  have hc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  rcases lt_or_gt_of_ne (h 0 h0) with hneg | hpos
  · have hall : ∀ s ∈ Icc 0 ε, deriv g s < 0 := by
      intro s hs
      by_contra hcon
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hs.1 hc.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv g 0) (deriv g s) from ⟨hneg.le, not_lt.1 hcon⟩)
      exact h t ⟨ht.1, ht.2.trans hs.2⟩ ht'
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc.continuousOn
    exact ⟨-deriv g s₀, by linarith [hall s₀ hs₀], Or.inr fun s hs => by
      linarith [isMaxOn_iff.1 hmax s hs]⟩
  · have hall : ∀ s ∈ Icc 0 ε, 0 < deriv g s := by
      intro s hs
      by_contra hcon
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hs.1 hc.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv g s) (deriv g 0) from ⟨not_lt.1 hcon, hpos.le⟩)
      exact h t ⟨ht.1, ht.2.trans hs.2⟩ ht'
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hc.continuousOn
    exact ⟨deriv g s₀, hall s₀ hs₀, Or.inl fun s hs => isMinOn_iff.1 hmin s hs⟩

/-- A differentiable function that is constant on `[a, b]` has derivative `0` at every point of
`[a, b]`, the end points included. -/
theorem deriv_eq_zero_of_forall_eq {f : ℝ → ℝ} {a b c s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hab : a < b) (hs : s ∈ Icc a b) (hc : ∀ t ∈ Icc a b, f t = c) : deriv f s = 0 := by
  have h1 : HasDerivWithinAt f (deriv f s) (Icc a b) s := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Icc a b) s :=
    (hasDerivWithinAt_const s (Icc a b) c).congr (fun t ht => hc t ht) (hc s hs)
  exact (uniqueDiffOn_Icc hab s hs).eq_deriv _ h1 h2

/-- Two smooth curves `A` and `B` leave the point `J` along the vertical line through `J`, at
nonzero speed for parameters in `[0, ε]`, and do not meet again there.  Then they leave in
opposite directions, and a smooth curve `Ψ` runs through `A` backwards up to `-ε`, through `B`
from `ε` on, and in between moves at nonzero speed, without repeating a point, over the two
ends `A '' [0, ε]` and `B '' [0, ε]`. -/
theorem exists_bridge {A B : ℝ → ℝ × ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) {J : ℝ × ℝ} (hA0 : A 0 = J) (hB0 : B 0 = J) {ε : ℝ}
    (hε : 0 < ε) (hA1 : ∀ s ∈ Icc 0 ε, (A s).1 = J.1) (hB1 : ∀ s ∈ Icc 0 ε, (B s).1 = J.1)
    (hA' : ∀ s ∈ Icc 0 ε, deriv (fun s => (A s).2) s ≠ 0)
    (hB' : ∀ s ∈ Icc 0 ε, deriv (fun s => (B s).2) s ≠ 0)
    (hAB : ∀ s ∈ Ioc 0 ε, ∀ s' ∈ Ioc 0 ε, A s ≠ B s') :
    ∃ Ψ : ℝ → ℝ × ℝ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ (∀ u, u ≤ -ε → Ψ u = A (-u)) ∧
      (∀ u, ε ≤ u → Ψ u = B u) ∧ (∀ u ∈ Icc (-ε) ε, deriv (fun u => (Ψ u).2) u ≠ 0) ∧
      InjOn Ψ (Icc (-ε) ε) ∧ Ψ '' Icc (-ε) 0 = A '' Icc 0 ε ∧ Ψ '' Icc 0 ε = B '' Icc 0 ε := by
  have hAy : ContDiff ℝ (⊤ : ℕ∞) fun s => (A s).2 := contDiff_snd.comp hA
  have hBy : ContDiff ℝ (⊤ : ℕ∞) fun s => (B s).2 := contDiff_snd.comp hB
  have hA02 : (A 0).2 = J.2 := by rw [hA0]
  have hB02 : (B 0).2 = J.2 := by rw [hB0]
  have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hε' : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  have hεc : ε ∈ Ioc 0 ε := ⟨hε, le_rfl⟩
  obtain ⟨μA, hμA, hAs⟩ := exists_speed hAy hε hA'
  obtain ⟨μB, hμB, hBs⟩ := exists_speed hBy hε hB'
  have hμ : 0 < min μA μB := lt_min hμA hμB
  -- a curve that rises meets a curve that rises, and likewise for falling curves
  have up : ∀ {C D : ℝ → ℝ × ℝ}, ContDiff ℝ (⊤ : ℕ∞) C → ContDiff ℝ (⊤ : ℕ∞) D →
      (C 0).2 = J.2 → (D 0).2 = J.2 → (∀ s ∈ Icc 0 ε, (C s).1 = J.1) →
      (∀ s ∈ Icc 0 ε, (D s).1 = J.1) → ∀ ν > 0, (∀ s ∈ Icc 0 ε, ν ≤ deriv (fun s => (C s).2) s) →
      (C ε).2 ≤ (D ε).2 → ∃ s' ∈ Ioc 0 ε, C ε = D s' := by
    intro C D hC hD hC0 hD0 hC1 hD1 ν hν hCs hle
    have hCc : Continuous fun s => (C s).2 := (contDiff_snd.comp hC).continuous
    have hDc : Continuous fun s => (D s).2 := (contDiff_snd.comp hD).continuous
    have hmono : StrictMonoOn (fun s => (C s).2) (Icc 0 ε) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hCc.continuousOn
        fun x hx => lt_of_lt_of_le hν (hCs x (interior_subset hx))
    have hlt : J.2 < (C ε).2 := by
      have := hmono h0 hε' hε
      simpa [hC0] using this
    obtain ⟨s', hs', hs'e⟩ := intermediate_value_Icc hε.le hDc.continuousOn
      (show (C ε).2 ∈ Icc (D 0).2 (D ε).2 from ⟨by rw [hD0]; exact hlt.le, hle⟩)
    refine ⟨s', ⟨lt_of_le_of_ne hs'.1 fun h => ?_, hs'.2⟩,
      Prod.ext ((hC1 ε hε').trans (hD1 s' hs').symm) hs'e.symm⟩
    rw [← h] at hs'e
    simp only [hD0] at hs'e
    exact hlt.ne hs'e
  have down : ∀ {C D : ℝ → ℝ × ℝ}, ContDiff ℝ (⊤ : ℕ∞) C → ContDiff ℝ (⊤ : ℕ∞) D →
      (C 0).2 = J.2 → (D 0).2 = J.2 → (∀ s ∈ Icc 0 ε, (C s).1 = J.1) →
      (∀ s ∈ Icc 0 ε, (D s).1 = J.1) → ∀ ν > 0,
      (∀ s ∈ Icc 0 ε, deriv (fun s => (C s).2) s ≤ -ν) →
      (D ε).2 ≤ (C ε).2 → ∃ s' ∈ Ioc 0 ε, C ε = D s' := by
    intro C D hC hD hC0 hD0 hC1 hD1 ν hν hCs hle
    have hCc : Continuous fun s => (C s).2 := (contDiff_snd.comp hC).continuous
    have hDc : Continuous fun s => (D s).2 := (contDiff_snd.comp hD).continuous
    have hanti : StrictAntiOn (fun s => (C s).2) (Icc 0 ε) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hCc.continuousOn
        fun x hx => by linarith [hCs x (interior_subset hx)]
    have hlt : (C ε).2 < J.2 := by
      have := hanti h0 hε' hε
      simpa [hC0] using this
    obtain ⟨s', hs', hs'e⟩ := intermediate_value_Icc' hε.le hDc.continuousOn
      (show (C ε).2 ∈ Icc (D ε).2 (D 0).2 from ⟨hle, by rw [hD0]; exact hlt.le⟩)
    refine ⟨s', ⟨lt_of_le_of_ne hs'.1 fun h => ?_, hs'.2⟩,
      Prod.ext ((hC1 ε hε').trans (hD1 s' hs').symm) hs'e.symm⟩
    rw [← h] at hs'e
    simp only [hD0] at hs'e
    exact hlt.ne' hs'e
  rcases hAs with hAu | hAd <;> rcases hBs with hBu | hBd
  · -- both rise: impossible
    exfalso
    rcases le_total (A ε).2 (B ε).2 with hle | hle
    · obtain ⟨s', hs', he⟩ := up hA hB hA02 hB02 hA1 hB1 μA hμA hAu hle
      exact hAB ε hεc s' hs' he
    · obtain ⟨s', hs', he⟩ := up hB hA hB02 hA02 hB1 hA1 μB hμB hBu hle
      exact hAB s' hs' ε hεc he.symm
  · -- `A` rises and `B` falls: the bridge from `B` to `A`, run backwards
    have hBd' : ∀ s ∈ Icc 0 ε, deriv (fun s => (B s).2) s ≤ -min μA μB := fun s hs =>
      (hBd s hs).trans (neg_le_neg (min_le_right _ _))
    have hAu' : ∀ s ∈ Icc 0 ε, min μA μB ≤ deriv (fun s => (A s).2) s := fun s hs =>
      (min_le_left _ _).trans (hAu s hs)
    have hΨ₀ : ContDiff ℝ (⊤ : ℕ∞) (bridgeCurve B A J.1 J.2 (min μA μB) ε) :=
      contDiff_bridgeCurve hB hA
    refine ⟨fun u => bridgeCurve B A J.1 J.2 (min μA μB) ε (-u), hΨ₀.comp contDiff_neg,
      fun u hu => bridgeCurve_of_ge hε (by linarith), fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_⟩
    · show bridgeCurve B A J.1 J.2 (min μA μB) ε (-u) = B u
      rw [bridgeCurve_of_le hε (by linarith), neg_neg]
    · have e : deriv (fun u => (bridgeCurve B A J.1 J.2 (min μA μB) ε (-u)).2) u =
          -deriv (fun u => (bridgeCurve B A J.1 J.2 (min μA μB) ε u).2) (-u) :=
        deriv_comp_neg (fun u => (bridgeCurve B A J.1 J.2 (min μA μB) ε u).2) u
      rw [e]
      have := le_deriv_bridgeCurve_snd (x₀ := J.1) hε hB hA hB02 hA02 hBd' hAu'
        (show -u ∈ Icc (-ε) ε from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      linarith
    · intro u hu u' hu' he
      have hinj := (strictMonoOn_bridgeCurve_snd (x₀ := J.1) hε hB hA hB02 hA02 hBd' hAu'
        hμ).injOn
      have := hinj (show -u ∈ Icc (-ε) ε from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        (show -u' ∈ Icc (-ε) ε from ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)
        (congrArg Prod.snd he)
      linarith
    · have e : Icc (-ε) 0 = Neg.neg '' Icc 0 ε := by rw [image_neg_Icc, neg_zero]
      rw [← image_bridgeCurve_right hε hB hA hB02 hA02 hBd' hAu' hμ hB1 hA1, e, image_image]
      simp
    · have e : Icc 0 ε = Neg.neg '' Icc (-ε) 0 := by rw [image_neg_Icc, neg_zero, neg_neg]
      rw [← image_bridgeCurve_left hε hB hA hB02 hA02 hBd' hAu' hμ hB1 hA1, e, image_image]
      simp
  · -- `A` falls and `B` rises: the bridge from `A` to `B`
    have hAd' : ∀ s ∈ Icc 0 ε, deriv (fun s => (A s).2) s ≤ -min μA μB := fun s hs =>
      (hAd s hs).trans (neg_le_neg (min_le_left _ _))
    have hBu' : ∀ s ∈ Icc 0 ε, min μA μB ≤ deriv (fun s => (B s).2) s := fun s hs =>
      (min_le_right _ _).trans (hBu s hs)
    refine ⟨bridgeCurve A B J.1 J.2 (min μA μB) ε, contDiff_bridgeCurve hA hB,
      fun u hu => bridgeCurve_of_le hε hu, fun u hu => bridgeCurve_of_ge hε hu, fun u hu => ?_,
      ?_, image_bridgeCurve_left hε hA hB hA02 hB02 hAd' hBu' hμ hA1 hB1,
      image_bridgeCurve_right hε hA hB hA02 hB02 hAd' hBu' hμ hA1 hB1⟩
    · have := le_deriv_bridgeCurve_snd (x₀ := J.1) hε hA hB hA02 hB02 hAd' hBu' hu
      linarith
    · intro u hu u' hu' he
      exact (strictMonoOn_bridgeCurve_snd (x₀ := J.1) hε hA hB hA02 hB02 hAd' hBu' hμ).injOn
        hu hu' (congrArg Prod.snd he)
  · -- both fall: impossible
    exfalso
    rcases le_total (A ε).2 (B ε).2 with hle | hle
    · obtain ⟨s', hs', he⟩ := down hB hA hB02 hA02 hB1 hA1 μB hμB hBd hle
      exact hAB s' hs' ε hεc he.symm
    · obtain ⟨s', hs', he⟩ := down hA hB hA02 hB02 hA1 hB1 μA hμA hAd hle
      exact hAB ε hεc s' hs' he

end FlatTangle.Bridge
