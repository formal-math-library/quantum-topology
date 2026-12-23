/-
Discs near a segment of the real axis.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Thin neighbourhoods of a segment in a disc

A disc whose domain holds a segment of the real axis is looked at near this segment: what holds
at every point of the segment holds on a thin rectangle, the segment extends to a smooth curve
without double points, and a circle which near one of its points is a vertical line has vertical
velocity there.  The rectangle is reached by an increasing map of the line that fixes `-1`, `0`
and `1` and pushes `± 1 / 2` towards the origin.

## Main definitions

* `FloerAnalysis.BP.segmentMap η`: the map of the line.

## Main results

* `FloerAnalysis.BP.IsDisc.exists_segmentCurve`: the curve.
* `FloerAnalysis.BP.IsDisc.exists_tube`: the rectangle.
* `FloerAnalysis.BP.IsDisc.signedArea_ne_zero_of_vertical`: vertical velocities.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ → S} {O : Set ℂ}

/-- The velocity of the image of the real axis. -/
theorem IsDisc.curveVelocity_axis (h : IsDisc Φ O) {x : ℝ} (hx : (x : ℂ) ∈ O) :
    curveVelocity (fun t : ℝ => Φ t) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x : ℂ) : ℂ →L[ℝ] ℂ) (1 : ℂ) :=
  curveVelocity_comp (g := fun t : ℝ => (t : ℂ)) (h.mdifferentiableAt hx)
    (by simpa using (hasDerivAt_id x).ofReal_comp)

/-- **The segment as a curve.**  A segment of the axis inside the domain of a disc is part of a
smooth injective curve with non-zero velocity. -/
theorem IsDisc.exists_segmentCurve (h : IsDisc Φ O) {a : ℝ} (ha : 0 < a)
    (hmem : ∀ x ∈ Icc (-a) a, (x : ℂ) ∈ O) :
    ∃ σ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ σ ∧ Injective σ ∧
      (∀ x, curveVelocity σ x ≠ 0) ∧ ∀ x ∈ Icc (-a) a, σ x = Φ x ∧
        curveVelocity σ x = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x : ℂ) : ℂ →L[ℝ] ℂ) (1 : ℂ) := by
  -- a little beyond the segment the axis stays in the domain
  obtain ⟨b, hab, hb⟩ : ∃ b, a < b ∧ ∀ x ∈ Icc (-b) b, (x : ℂ) ∈ O := by
    have hopen : IsOpen ((fun x : ℝ => (x : ℂ)) ⁻¹' O) :=
      h.isOpen.preimage Complex.continuous_ofReal
    obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hopen fun x hx => hmem x hx
    refine ⟨a + δ, by linarith, fun x hx => hsub ?_⟩
    refine Metric.mem_cthickening_of_dist_le x (max (-a) (min x a)) δ _
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_or_gt x a with h1 | h1 <;> rcases le_or_gt (-a) x with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]; constructor <;> linarith
    · rw [min_eq_left h1, max_eq_left h2.le]; constructor <;> linarith [hx.1]
    · rw [min_eq_right h1.le, max_eq_right (by linarith)]; constructor <;> linarith [hx.2]
    · linarith
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, a < m ∧ m < b := ⟨(a + b) / 2, by linarith, by linarith⟩
  obtain ⟨s, hs, hs', hsid, hsb⟩ := SmoothReparam.exists_clamp (ha.trans hm₁) hm₂
  have hsO : ∀ x, (s x : ℂ) ∈ O := fun x => hb _ (abs_le.1 (hsb x).le)
  have hsd : ∀ x, HasDerivAt (fun x => (s x : ℂ)) ((deriv s x : ℝ) : ℂ) x := fun x =>
    (hs.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hvel : ∀ x, curveVelocity (Φ ∘ fun x => (s x : ℂ)) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (s x : ℂ) : ℂ →L[ℝ] ℂ) ((deriv s x : ℝ) : ℂ) := fun x =>
    curveVelocity_comp (h.mdifferentiableAt (hsO x)) (hsd x)
  refine ⟨Φ ∘ fun x => (s x : ℂ), h.contMDiffOn.comp_contMDiff
    (Complex.ofRealCLM.contDiff.comp hs).contMDiff hsO, fun x y e =>
      (strictMono_of_deriv_pos hs').injective (Complex.ofReal_injective
        (h.injOn (hsO x) (hsO y) e)), fun x e => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hvel] at e
    exact (hs' x).ne' (Complex.ofReal_eq_zero.1
      ((bijective_of_det_ne_zero (h.det_pos _ (hsO x)).ne').1 (e.trans (map_zero _).symm)))
  · show Φ (s x) = Φ x
    rw [hsid x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  · refine (curveVelocity_congr (g := fun t : ℝ => Φ t) ?_).trans (h.curveVelocity_axis (hmem x hx))
    filter_upwards [Ioo_mem_nhds (show -m < x by linarith [hx.1]) (show x < m by linarith [hx.2])]
      with t ht
    show Φ (s t) = Φ t
    rw [hsid t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]

/-- **The thin rectangle.**  What holds near each point of a segment, as far as `C` is concerned,
holds on a thin rectangle about it. -/
theorem IsDisc.exists_tube (h : IsDisc Φ O) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ Icc a b, (x : ℂ) ∈ O) {C : Set S} {p : ℂ → Prop}
    (hp : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝 (x : ℂ), Φ z ∈ C → p z) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc (a - δ) (b + δ) → |z.im| ≤ δ → z ∈ O ∧ (Φ z ∈ C → p z) := by
  have hseg : (fun x : ℝ => (x : ℂ)) '' Icc a b ⊆ interior (O ∩ {z | Φ z ∈ C → p z} : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (inter_mem (h.isOpen.mem_nhds (hmem x hx)) (hp x hx))
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open isOpen_interior
      hseg
  refine ⟨δ / 2, by positivity, fun z hre him => ?_⟩
  refine (interior_subset (s := (O ∩ {z | Φ z ∈ C → p z} : Set ℂ)) (hsub ?_) : z ∈ O ∩ _)
  set x : ℝ := max a (min z.re b)
  refine Metric.mem_cthickening_of_dist_le z x δ _
    ⟨x, ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, rfl⟩ ?_
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hx : |z.re - x| ≤ δ / 2 := by
    rw [abs_le]
    rcases le_or_gt z.re b with h1 | h1 <;> rcases le_or_gt a z.re with h2 | h2
    · simp only [x, min_eq_left h1, max_eq_right h2]; constructor <;> linarith
    · simp only [x, min_eq_left h1, max_eq_left h2.le]; constructor <;> linarith [hre.1]
    · simp only [x, min_eq_right h1.le, max_eq_right hab]; constructor <;> linarith [hre.2]
    · linarith
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  linarith

/-- A circle which near one of its points is the vertical line through it crosses transversely
every curve in the disc whose velocity there is not vertical. -/
theorem IsDisc.signedArea_ne_zero_of_vertical [RiemannSurface S]
    (h : IsDisc Φ O) {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {s : Circle} {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hx : g x ∈ O) (hcs : c s = Φ (g x))
    (hev : ∀ᶠ y in 𝓝 (g x), Φ y ∈ range c → y.re = (g x).re) (hg : HasDerivAt g g' x)
    (hg' : g'.re ≠ 0) :
    signedArea (HeegaardFloer.velocity c s) (curveVelocity (Φ ∘ g) x) ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨q, hq, hqw, hiff⟩ := h.exists_lift hc.contMDiff
  have hθ : c (Circle.exp θ) ∈ Φ '' O := ⟨g x, hx, hcs.symm⟩
  have hq0 : q θ = g x := hqw θ _ hx hcs
  have hqd : HasDerivAt q (deriv q θ) θ := ((hq θ hθ).differentiableAt (by simp)).hasDerivAt
  have hre : (deriv q θ).re = 0 := by
    have hopen : IsOpen ((fun t : ℝ => c (Circle.exp t)) ⁻¹' (Φ '' O)) :=
      (h.isOpen_image h.isOpen subset_rfl).preimage
        (TorusChart.circle_facts hc).2.1.continuous
    have h1 : ∀ᶠ t in 𝓝 θ, (q t).re = (g x).re := by
      filter_upwards [hopen.mem_nhds hθ, (hq θ hθ).continuousAt.eventually (hq0.symm ▸ hev)]
        with t ht h2
      obtain ⟨w, hw, hwt⟩ := ht
      obtain rfl := hqw t w hw hwt.symm
      rw [← hq0]
      exact h2 ⟨_, hwt.symm⟩
    have h2 : HasDerivAt (fun t => (q t).re) (deriv q θ).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hqd
    exact h2.unique ((hasDerivAt_const θ (g x).re).congr_of_eventuallyEq h1)
  have him : (deriv q θ).im ≠ 0 := fun h0 => by
    -- else every curve through the point would fail to cross the circle
    obtain ⟨v, hv⟩ := (bijective_of_det_ne_zero (h.det_pos _ hx).ne').2
      (Complex.I * HeegaardFloer.velocity c (Circle.exp θ))
    have hl : HasDerivAt (fun t : ℝ => g x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (g x)
    refine (hiff θ hθ hl (by simp [hq0])).1 ?_ (by
      rw [show deriv q θ = 0 from Complex.ext hre h0]; simp [signedArea])
    rw [curveVelocity_comp (g := fun t : ℝ => g x + t * v) (by simpa using h.mdifferentiableAt hx)
      hl]
    rw [show g x + ((0 : ℝ) : ℂ) * v = g x by simp]
    refine (signedArea_eq_im _ _).trans_ne ?_
    erw [hv]
    have : 0 < Complex.normSq (HeegaardFloer.velocity c (Circle.exp θ)) :=
      Complex.normSq_pos.2 ((TorusChart.circle_facts hc).2.2 _)
    simp only [Complex.normSq_apply] at this
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    intro e
    linarith
  refine (hiff θ hθ hg hq0.symm).2 ?_
  rw [signedArea, hre, zero_mul, zero_sub]
  exact neg_ne_zero.2 (mul_ne_zero him hg')

/-- The rise from `0` to `1` on `[1 / 2, 3 / 4]`, continued oddly. -/
def segmentStep (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * x - 2) - Real.smoothTransition (-4 * x - 2)

/-- An increasing map of the line that fixes `-1`, `0`, `1`, is flat about the origin and flat
beyond `± 3 / 4`, the slope there being `η / (1 + η)`. -/
def segmentMap (η : ℝ) (x : ℝ) : ℝ :=
  (η * x + segmentStep x) / (1 + η)

theorem contDiff_segmentStep : ContDiff ℝ ∞ segmentStep :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem monotone_segmentStep : Monotone segmentStep := fun x y hxy =>
  sub_le_sub (Real.smoothTransition.monotone (by linarith))
    (Real.smoothTransition.monotone (by linarith))

theorem segmentStep_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : segmentStep x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [segmentStep, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem segmentStep_of_ge {x : ℝ} (hx : 3 / 4 ≤ x) : segmentStep x = 1 := by
  rw [segmentStep, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem segmentStep_of_le {x : ℝ} (hx : x ≤ -(3 / 4)) : segmentStep x = -1 := by
  rw [segmentStep, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), zero_sub]

theorem contDiff_segmentMap (η : ℝ) : ContDiff ℝ ∞ (segmentMap η) :=
  (((contDiff_const (c := η)).mul contDiff_id).add contDiff_segmentStep).div_const _

theorem deriv_segmentMap_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < deriv (segmentMap η) x := by
  have hd : HasDerivAt (segmentMap η) ((η * 1 + deriv segmentStep x) / (1 + η)) x :=
    (((hasDerivAt_id x).const_mul η).add
      ((contDiff_segmentStep.differentiable (by simp) x).hasDerivAt)).div_const _
  rw [hd.deriv]
  have := monotone_segmentStep.deriv_nonneg (x := x)
  positivity

theorem strictMono_segmentMap {η : ℝ} (hη : 0 < η) : StrictMono (segmentMap η) :=
  strictMono_of_deriv_pos (deriv_segmentMap_pos hη)

theorem segmentMap_of_abs_le {η x : ℝ} (hx : |x| ≤ 1 / 2) :
    segmentMap η x = η * x / (1 + η) := by
  rw [segmentMap, segmentStep_of_abs_le hx, add_zero]

theorem segmentMap_zero (η : ℝ) : segmentMap η 0 = 0 := by
  rw [segmentMap_of_abs_le (by norm_num)]; simp

theorem segmentMap_one {η : ℝ} (hη : 0 < η) : segmentMap η 1 = 1 := by
  rw [segmentMap, segmentStep_of_ge (by norm_num), mul_one, add_comm η 1,
    div_self (by positivity)]

theorem segmentMap_neg_one {η : ℝ} (hη : 0 < η) : segmentMap η (-1) = -1 := by
  rw [segmentMap, segmentStep_of_le (by norm_num), div_eq_iff (by positivity)]
  ring

/-- From `-2` to `2` the map stays within `η` of `[-1, 1]`. -/
theorem abs_segmentMap_le {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ 2) :
    |segmentMap η x| ≤ 1 + η := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have e : ∀ y, y = 2 ∨ y = -2 → |segmentMap η y| ≤ 1 + η := by
    rintro y (rfl | rfl)
    · rw [segmentMap, segmentStep_of_ge (by norm_num), abs_of_nonneg (by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith
    · rw [segmentMap, segmentStep_of_le (by norm_num), abs_div, abs_of_pos (by positivity :
        0 < 1 + η), abs_of_nonpos (by linarith), div_le_iff₀ (by positivity)]
      nlinarith
  exact abs_le.2
    ⟨(abs_le.1 (e _ (Or.inr rfl))).1.trans ((strictMono_segmentMap hη).monotone h1),
      ((strictMono_segmentMap hη).monotone h2).trans (abs_le.1 (e _ (Or.inl rfl))).2⟩

end FloerAnalysis.BP

end
