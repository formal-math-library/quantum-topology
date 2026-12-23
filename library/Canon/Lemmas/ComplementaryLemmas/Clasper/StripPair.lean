/-
A half-twist of a band reverses the product of crossing signs.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.TwistedModel
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# A half-twist reverses the product of crossing signs

Let two surfaces `S` and `S'` in `ℝ × ℂ` agree outside a window, in which `S` is a straight strip and
`S'` is a half-twisted strip, and let the middle segment of the strip cut `S` in two.  Two points of
`S` on different sides of the cut that vertical lines cross from the same side of `S` are crossed
from different sides of `S'`, and conversely.

## Main results

* `ComplementaryLemmas.Clasper.StripPair κ S S'`: the two surfaces with the coordinates `κ` on the window.
* `ComplementaryLemmas.Clasper.StripPair.mul_pos_iff_not`: **the half-twist reverses the product of the two
  crossing signs**.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Manifold ContDiff Topology

/-- The surface `S'` comes from the surface `S` by a half-twist of a strip in the window with the
coordinates `κ`. -/
structure StripPair (κ : ℝ × ℂ → ℝ × ℂ) (S S' : Set (ℝ × ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ κ twistWindow
  injOn : InjOn κ twistWindow
  bijective : ∀ q ∈ twistWindow, Function.Bijective (fderiv ℝ κ q)
  inter : κ '' twistWindow ∩ S = κ '' straightStrip
  inter' : κ '' twistWindow ∩ S' = κ '' twistedStrip
  diff : S' \ κ '' twistWindow = S \ κ '' twistWindow

/-- If each of two statements compares another statement with one of two opposite ones, then they
agree exactly if these other statements do not. -/
theorem iff_iff_not_of_iff {a b a' b' d e : Prop} (ha : a ↔ (a' ↔ d)) (hb : b ↔ (b' ↔ e))
    (h : d ↔ ¬ e) : (a ↔ b) ↔ ¬ (a' ↔ b') := by
  rw [ha, hb, h]
  by_cases h1 : a' <;> by_cases h2 : b' <;> by_cases h3 : e <;> simp [h1, h2, h3]

/-- The window is open. -/
theorem isOpen_twistWindow : IsOpen twistWindow :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- The part of the straight strip in which the half-twist takes place. -/
def middleStrip : Set (ℝ × ℂ) := {q | q ∈ straightStrip ∧ |q.1| ≤ 1 / 2}

/-- The middle part of the straight strip is compact. -/
theorem isCompact_middleStrip : IsCompact middleStrip := by
  have e : middleStrip = Icc (-(1 / 2)) (1 / 2) ×ˢ (((↑) : ℝ → ℂ) '' Icc (-(1 / 2)) (1 / 2)) := by
    ext q
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4⟩
      exact ⟨abs_le.1 h4, q.2.re, abs_le.1 h3, Complex.ext rfl h2.symm⟩
    · rintro ⟨h1, r, hr, hrq⟩
      have h1' : |q.1| ≤ 1 / 2 := abs_le.2 h1
      refine ⟨⟨by linarith, ?_, ?_⟩, h1'⟩
      · rw [← hrq, Complex.ofReal_im]
      · rw [← hrq, Complex.ofReal_re]
        exact abs_le.2 hr
  rw [e]
  exact isCompact_Icc.prod (isCompact_Icc.image Complex.continuous_ofReal)

/-- Outside its middle part the straight strip lies in the half-twisted strip. -/
theorem mem_twistedStrip {q : ℝ × ℂ} (hq : q ∈ straightStrip) (hq' : q ∉ middleStrip) :
    q ∈ twistedStrip := by
  have e : q.2 = ((q.2.re : ℝ) : ℂ) := Complex.ext rfl hq.2.1
  have h : 1 / 2 < |q.1| := not_le.1 fun h => hq' ⟨hq, h⟩
  rcases lt_abs.1 h with h | h
  · refine ⟨hq.1, -q.2.re, by rw [abs_neg]; exact hq.2.2, ?_⟩
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Complex.exp_pi_mul_I,
      Complex.ofReal_neg, neg_mul_neg, mul_one, ← e]
  · refine ⟨hq.1, q.2.re, hq.2.2, ?_⟩
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, ← e]

namespace StripPair

variable {κ : ℝ × ℂ → ℝ × ℂ} {S S' : Set (ℝ × ℂ)} {R R' : Set ℂ} {Φ Φ' : ℂ → ℝ × ℂ}
  {Ψ Ψ' : ℝ × ℂ → ℂ}

/-- The image of the window is open. -/
theorem isOpen_image (h : StripPair κ S S') : IsOpen (κ '' twistWindow) :=
  (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_twistWindow h.contDiffOn h.injOn
    h.bijective).1

/-- A smooth piece of the plane in the window, with injective differentials, is mapped by the
coordinates to a smooth piece of the plane with injective differentials, seen in a planar model. -/
theorem immersion (h : StripPair κ S S') {T : Set (ℝ × ℂ)} (P : IsPlanarModel T R Φ Ψ)
    {f : ℂ → ℝ × ℂ} (hf : ContDiff ℝ ∞ f) (hfW : ∀ w ∈ stripDomain, f w ∈ twistWindow)
    (hfT : ∀ w ∈ stripDomain, κ (f w) ∈ T) (hfi : ∀ w, Function.Injective (fderiv ℝ f w)) :
    ContDiffOn ℝ ∞ (fun w => Ψ (κ (f w))) stripDomain ∧ ∀ w ∈ stripDomain,
      Ψ (κ (f w)) ∈ interior R ∧ (fderiv ℝ (fun w => Ψ (κ (f w))) w).det ≠ 0 := by
  refine P.immersion isOpen_stripDomain (h.contDiffOn.comp hf.contDiffOn hfW) hfT fun w hw => ?_
  have h1 : HasFDerivAt κ (fderiv ℝ κ (f w)) (f w) :=
    ((h.contDiffOn.contDiffAt (isOpen_twistWindow.mem_nhds (hfW w hw))).differentiableAt
      (by simp)).hasFDerivAt
  have h2 := h1.comp w (hf.differentiable (by simp) w).hasFDerivAt
  have h3 : fderiv ℝ (κ ∘ f) w = (fderiv ℝ κ (f w)).comp (fderiv ℝ f w) := h2.fderiv
  show Function.Injective (fderiv ℝ (κ ∘ f) w)
  rw [h3, ContinuousLinearMap.coe_comp]
  exact (h.bijective _ (hfW w hw)).1.comp (hfi w)

/-- The straight strip lies in the first surface. -/
theorem apply_mem (h : StripPair κ S S') {q : ℝ × ℂ} (hq : q ∈ straightStrip) : κ q ∈ S := by
  have := mem_image_of_mem κ hq
  rw [← h.inter] at this
  exact this.2

/-- The half-twisted strip lies in the second surface. -/
theorem apply_mem' (h : StripPair κ S S') {q : ℝ × ℂ} (hq : q ∈ twistedStrip) : κ q ∈ S' := by
  have := mem_image_of_mem κ hq
  rw [← h.inter'] at this
  exact this.2

/-- Outside the middle part of the strip, the first surface lies in the second one. -/
theorem mem_of_mem (h : StripPair κ S S') {y : ℝ × ℂ} (hy : y ∈ S) (hy' : y ∉ κ '' middleStrip) :
    y ∈ S' := by
  by_cases hW : y ∈ κ '' twistWindow
  · have h1 : y ∈ κ '' twistWindow ∩ S := ⟨hW, hy⟩
    rw [h.inter] at h1
    obtain ⟨q, hq, rfl⟩ := h1
    exact h.apply_mem' (mem_twistedStrip hq fun hq' => hy' (mem_image_of_mem κ hq'))
  · have h1 : y ∈ S \ κ '' twistWindow := ⟨hy, hW⟩
    rw [← h.diff] at h1
    exact h1.1

/-- The part of a planar model of the first surface that does not belong to the middle part of the
strip. -/
def outer (κ : ℝ × ℂ → ℝ × ℂ) (R : Set ℂ) (Φ : ℂ → ℝ × ℂ) : Set ℂ :=
  interior R ∩ Φ ⁻¹' (κ '' middleStrip)ᶜ

/-- This part of the planar model is open. -/
theorem isOpen_outer (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ) : IsOpen (outer κ R Φ) := by
  refine (P.contDiffOn.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior ?_
  refine (isCompact_middleStrip.image_of_continuousOn (h.contDiffOn.continuousOn.mono ?_)).isClosed.isOpen_compl
  exact fun q hq => straightStrip_subset_twistWindow hq.1

/-- Every part of the first surface that is left when the middle part of the strip is taken away
reaches the strip: one of its two ends. -/
theorem exists_mem_component (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ outer κ R Φ) : ∃ w ∈ stripDomain, 1 / 2 < |w.re| ∧
      Ψ (κ (stripPoint w)) ∈ connectedComponentIn (outer κ R Φ) z₀ := by
  have hCo : IsOpen (connectedComponentIn (outer κ R Φ) z₀) := (h.isOpen_outer P).connectedComponentIn
  have hsub := connectedComponentIn_subset (outer κ R Φ) z₀
  by_contra hno
  push Not at hno
  have hCW : ∀ z ∈ connectedComponentIn (outer κ R Φ) z₀, Φ z ∉ κ '' twistWindow := by
    intro z hz hzW
    have hzR := interior_subset (hsub hz).1
    have h1 : Φ z ∈ κ '' twistWindow ∩ S := ⟨hzW, (P.mem z hzR).1⟩
    rw [h.inter] at h1
    obtain ⟨q, hq, hqz⟩ := h1
    have hq2 : 1 / 2 < |q.1| := not_le.1 fun h' => (hsub hz).2 ⟨q, ⟨hq, h'⟩, hqz⟩
    have e : q.2 = ((q.2.re : ℝ) : ℂ) := Complex.ext rfl hq.2.1
    -- the points of the strip beside `q`
    have hmem : ∀ u ∈ Ico (0 : ℝ) 1, (⟨q.1, u * q.2.re⟩ : ℂ) ∈ stripDomain := by
      intro u hu
      refine ⟨hq.1, ?_⟩
      show |u * q.2.re| < 1 / 2
      rw [abs_mul, abs_of_nonneg hu.1]
      rcases (abs_nonneg q.2.re).eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [hu.2, hq.2.2]
    have hc : Filter.Tendsto (fun u : ℝ => stripPoint ⟨q.1, u * q.2.re⟩) (𝓝[<] 1) (𝓝 q) := by
      have h2 : Continuous fun u : ℝ => stripPoint ⟨q.1, u * q.2.re⟩ := by
        refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_)
        exact continuous_id.mul continuous_const
      have h3 := (h2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      have h4 : stripPoint ⟨q.1, 1 * q.2.re⟩ = q := Prod.ext rfl (by
        show ((1 * q.2.re : ℝ) : ℂ) = q.2
        rw [one_mul, ← e])
      rwa [h4] at h3
    have hκ : Filter.Tendsto (fun u : ℝ => κ (stripPoint ⟨q.1, u * q.2.re⟩)) (𝓝[<] 1)
        (𝓝[S] (κ q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((h.contDiffOn.continuousOn.continuousAt
        (isOpen_twistWindow.mem_nhds (straightStrip_subset_twistWindow hq))).tendsto.comp hc), ?_⟩
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with u hu
      exact h.apply_mem (stripPoint_mem (hmem u hu))
    have hΨ := (P.contDiffOn_inv.continuousOn (κ q) (h.apply_mem hq)).tendsto.comp hκ
    have hzq : Ψ (κ q) = z := by rw [hqz, (P.mem z hzR).2]
    rw [hzq] at hΨ
    obtain ⟨u, hu, hu'⟩ := ((hΨ.eventually (hCo.mem_nhds hz)).and
      (Ico_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact hno _ (hmem u hu') hq2 hu
  have hcl : interior R ⊆ connectedComponentIn (outer κ R Φ) z₀ := by
    refine P.isPreconnected.subset_of_closure_inter_subset hCo
      ⟨z₀, hz₀.1, mem_connectedComponentIn hz₀⟩ ?_
    rintro p ⟨hp, hpR⟩
    have hpW : Φ p ∉ κ '' twistWindow := fun hpW => by
      have h1 : Φ ⁻¹' (κ '' twistWindow) ∈ 𝓝 p :=
        (P.contDiffOn.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 hpR)).preimage_mem_nhds
          (h.isOpen_image.mem_nhds hpW)
      obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hp _ h1
      exact hCW z hzC hz
    have hpV : p ∈ outer κ R Φ := ⟨hpR, fun hpm => hpW
      (image_mono (fun q hq => straightStrip_subset_twistWindow hq.1) hpm)⟩
    have h1 : IsPreconnected (insert p (connectedComponentIn (outer κ R Φ) z₀)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hp subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz₀))
      (insert_subset hpV hsub) (mem_insert _ _)
  have h0 : (0 : ℂ) ∈ stripDomain := ⟨by norm_num, by norm_num⟩
  have h1 := (h.immersion P contDiff_stripPoint
    (fun w hw => straightStrip_subset_twistWindow (stripPoint_mem hw))
    (fun w hw => h.apply_mem (stripPoint_mem hw)) injective_fderiv_stripPoint).2 0 h0
  refine (hsub (hcl h1.1)).2 ⟨stripPoint 0, ⟨stripPoint_mem h0, by simp [stripPoint]⟩, ?_⟩
  exact ((P.mem_inv _ (h.apply_mem (stripPoint_mem h0))).2).symm

/-- **The change of planar models.**  Outside the middle part of the strip a planar model of the first
surface is mapped to one of the second by a smooth map with nonvanishing Jacobian determinant, which
compares the sides from which vertical lines cross the two. -/
theorem transition (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ)
    (P' : IsPlanarModel S' R' Φ' Ψ') :
    ContDiffOn ℝ ∞ (fun z => Ψ' (Φ z)) (outer κ R Φ) ∧ ∀ z ∈ outer κ R Φ,
      (fderiv ℝ (fun z => Ψ' (Φ z)) z).det ≠ 0 ∧ planarJacobian Φ z =
        planarJacobian Φ' (Ψ' (Φ z)) * (fderiv ℝ (fun z => Ψ' (Φ z)) z).det := by
  have hmem : ∀ z ∈ outer κ R Φ, Φ z ∈ S' := fun z hz =>
    h.mem_of_mem (P.mem z (interior_subset hz.1)).1 hz.2
  have ho := h.isOpen_outer P
  obtain ⟨h1, h2⟩ := P'.immersion ho (P.contDiffOn.mono fun z hz => interior_subset hz.1) hmem
    fun z hz => P.injective_fderiv hz.1
  refine ⟨h1, fun z hz => ⟨(h2 z hz).2, ?_⟩⟩
  have h3 : HasFDerivAt (fun z => Ψ' (Φ z)) (fderiv ℝ (fun z => Ψ' (Φ z)) z) z :=
    ((h1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun w => (Φ' w).2) (fderiv ℝ (fun w => (Φ' w).2) (Ψ' (Φ z))) (Ψ' (Φ z)) :=
    (((contDiff_snd.comp_contDiffOn P'.contDiffOn).contDiffAt
      (mem_interior_iff_mem_nhds.1 (h2 z hz).1)).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt (fun w => (Φ w).2) ((fderiv ℝ (fun w => (Φ' w).2) (Ψ' (Φ z))).comp
      (fderiv ℝ (fun z => Ψ' (Φ z)) z)) z := by
    refine (h4.comp z h3).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hz] with w hw
    show (Φ w).2 = (Φ' (Ψ' (Φ w))).2
    rw [(P'.mem_inv _ (hmem w hw)).2]
  rw [planarJacobian_eq h5]
  exact LinearMap.det_comp _ _

/-- The sides of the two surfaces are compared in the same way at all points of the first end of the
strip, and in the opposite way at all points of its second end. -/
theorem exists_sign (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ)
    (P' : IsPlanarModel S' R' Φ' Ψ') : ∃ s : Prop, ∀ w ∈ stripDomain,
      (w.re < -(1 / 2) → (0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint w)))).det ↔ s)) ∧
      (1 / 2 < w.re → (0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint w)))).det ↔ ¬ s)) := by
  obtain ⟨hA, hA'⟩ := h.immersion P contDiff_stripPoint
    (fun w hw => straightStrip_subset_twistWindow (stripPoint_mem hw))
    (fun w hw => h.apply_mem (stripPoint_mem hw)) injective_fderiv_stripPoint
  obtain ⟨hB, hB'⟩ := h.immersion P' contDiff_twistedPoint
    (fun w hw => twistedStrip_subset_twistWindow (twistedPoint_mem hw))
    (fun w hw => h.apply_mem' (twistedPoint_mem hw)) injective_fderiv_twistedPoint
  obtain ⟨ht, ht'⟩ := h.transition P P'
  have h0 : (0 : ℂ) ∈ stripDomain := ⟨by norm_num, by norm_num⟩
  have hpre : IsPreconnected stripDomain := convex_stripDomain.isPreconnected
  have hout : ∀ w ∈ stripDomain, 1 / 2 < |w.re| → Ψ (κ (stripPoint w)) ∈ outer κ R Φ := by
    intro w hw hw'
    refine ⟨(hA' w hw).1, ?_⟩
    rintro ⟨q, hq, hqw⟩
    rw [(P.mem_inv _ (h.apply_mem (stripPoint_mem hw))).2] at hqw
    have := h.injOn (straightStrip_subset_twistWindow hq.1)
      (straightStrip_subset_twistWindow (stripPoint_mem hw)) hqw
    rw [this] at hq
    exact absurd hq.2 (not_le.2 hw')
  -- the chain rule for the two parametrisations of an end of the strip
  have key : ∀ (c : ℂ →L[ℝ] ℂ) (v : ℂ), c v ∈ stripDomain → 1 / 2 < |(c v).re| →
      (∀ᶠ u in 𝓝 v, Ψ' (κ (twistedPoint u)) = Ψ' (κ (stripPoint (c u))) ∧ c u ∈ stripDomain) →
      (fderiv ℝ (fun w => Ψ' (κ (twistedPoint w))) v).det =
        (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint (c v))))).det *
          ((fderiv ℝ (fun w => Ψ (κ (stripPoint w))) (c v)).det * c.det) := by
    intro c v hv hv' he
    have h1 : HasFDerivAt (fun w => Ψ (κ (stripPoint w)))
        (fderiv ℝ (fun w => Ψ (κ (stripPoint w))) (c v)) (c v) :=
      ((hA.contDiffAt (isOpen_stripDomain.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => Ψ' (Φ z))
        (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint (c v))))) (Ψ (κ (stripPoint (c v)))) :=
      ((ht.contDiffAt ((h.isOpen_outer P).mem_nhds (hout _ hv hv'))).differentiableAt
        (by simp)).hasFDerivAt
    have h3 := h2.comp v (h1.comp v c.hasFDerivAt)
    have h4 : HasFDerivAt (fun w => Ψ' (κ (twistedPoint w)))
        ((fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint (c v))))).comp
          ((fderiv ℝ (fun w => Ψ (κ (stripPoint w))) (c v)).comp c)) v := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [he] with u hu
      show Ψ' (κ (twistedPoint u)) = Ψ' (Φ (Ψ (κ (stripPoint (c u)))))
      rw [(P.mem_inv _ (h.apply_mem (stripPoint_mem hu.2))).2, hu.1]
    rw [h4.fderiv]
    exact (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))
  refine ⟨0 < (fderiv ℝ (fun w => Ψ (κ (stripPoint w))) 0).det ↔
    0 < (fderiv ℝ (fun w => Ψ' (κ (twistedPoint w))) 0).det, fun w hw => ⟨fun hw1 => ?_, fun hw1 => ?_⟩⟩
  · have hw2 : 1 / 2 < |w.re| := lt_abs.2 (Or.inr (by linarith))
    have e := key (ContinuousLinearMap.id ℝ ℂ) w hw hw2 (by
      filter_upwards [isOpen_stripDomain.mem_nhds hw,
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw1] with u hu hu'
      rw [twistedPoint_of_le (le_of_lt hu')]
      exact ⟨rfl, hu⟩)
    have e1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
    rw [e1, mul_one] at e
    change _ = (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint w)))).det *
      (fderiv ℝ (fun w => Ψ (κ (stripPoint w))) w).det at e
    have i1 := mul_pos_iff_iff (ht' _ (hout w hw hw2)).1 (hA' w hw).2
    rw [← e, det_fderiv_pos_iff isOpen_stripDomain hpre hB (fun z hz => (hB' z hz).2) hw h0,
      det_fderiv_pos_iff isOpen_stripDomain hpre hA (fun z hz => (hA' z hz).2) hw h0] at i1
    tauto
  · have hw2 : 1 / 2 < |w.re| := lt_abs.2 (Or.inl hw1)
    have hcw : (starRingEnd ℂ) w ∈ stripDomain := ⟨by rw [Complex.conj_re]; exact hw.1, by
      rw [Complex.conj_im, abs_neg]; exact hw.2⟩
    have hcc : Complex.conjCLE ((starRingEnd ℂ) w) = w := Complex.conj_conj w
    have e := key (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((starRingEnd ℂ) w) (by
        show Complex.conjCLE ((starRingEnd ℂ) w) ∈ stripDomain
        rwa [hcc]) (by
        show 1 / 2 < |(Complex.conjCLE ((starRingEnd ℂ) w)).re|
        rwa [hcc]) (by
      filter_upwards [isOpen_stripDomain.mem_nhds hcw,
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 1 / 2 < ((starRingEnd ℂ) w).re by rwa [Complex.conj_re])] with u hu hu'
      rw [twistedPoint_of_ge (le_of_lt hu')]
      exact ⟨rfl, by
        show |((starRingEnd ℂ) u).re| < 1
        rw [Complex.conj_re]; exact hu.1, by
        show |((starRingEnd ℂ) u).im| < 1 / 2
        rw [Complex.conj_im, abs_neg]; exact hu.2⟩)
    have e1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
    change _ = (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint (Complex.conjCLE ((starRingEnd ℂ) w)))))).det *
      ((fderiv ℝ (fun w => Ψ (κ (stripPoint w))) (Complex.conjCLE ((starRingEnd ℂ) w))).det * _) at e
    rw [e1, hcc, mul_neg_one, mul_neg] at e
    have i1 := mul_pos_iff_iff (ht' _ (hout w hw hw2)).1 (hA' w hw).2
    have i2 : 0 < (fderiv ℝ (fun w => Ψ' (κ (twistedPoint w))) ((starRingEnd ℂ) w)).det ↔
        ¬ 0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint w)))).det *
          (fderiv ℝ (fun w => Ψ (κ (stripPoint w))) w).det := by
      rw [e, neg_pos, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h
        (mul_ne_zero (ht' _ (hout w hw hw2)).1 (hA' w hw).2)⟩
    rw [i1, det_fderiv_pos_iff isOpen_stripDomain hpre hB (fun z hz => (hB' z hz).2) hcw h0,
      det_fderiv_pos_iff isOpen_stripDomain hpre hA (fun z hz => (hA' z hz).2) hw h0] at i2
    tauto

/-- A point of the first surface outside the window is connected, on its side of the middle segment,
to one of the two ends of the strip, and the sides of the two surfaces are compared at the point as at
this end. -/
theorem exists_end (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ)
    (P' : IsPlanarModel S' R' Φ' Ψ') {x : ℝ × ℂ} (hx : x ∈ S) (hxW : x ∉ κ '' twistWindow)
    (hxR : Ψ x ∈ interior R) : ∃ w ∈ stripDomain, 1 / 2 < |w.re| ∧
      κ (stripPoint w) ∈ connectedComponentIn (S \ κ '' {p ∈ straightStrip | p.1 = 0}) x ∧
      (0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ x)).det ↔
        0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ (κ (stripPoint w)))).det) := by
  have hxo : Ψ x ∈ outer κ R Φ := by
    refine ⟨hxR, ?_⟩
    rintro ⟨q, hq, hqx⟩
    rw [(P.mem_inv x hx).2] at hqx
    exact hxW ⟨q, straightStrip_subset_twistWindow hq.1, hqx⟩
  obtain ⟨w, hw, hw2, hwC⟩ := h.exists_mem_component P hxo
  have hsub := connectedComponentIn_subset (outer κ R Φ) (Ψ x)
  obtain ⟨ht, ht'⟩ := h.transition P P'
  refine ⟨w, hw, hw2, ?_, ?_⟩
  · have h1 : IsPreconnected (Φ '' connectedComponentIn (outer κ R Φ) (Ψ x)) :=
      isPreconnected_connectedComponentIn.image _
        (P.contDiffOn.continuousOn.mono fun z hz => interior_subset (hsub hz).1)
    refine h1.subset_connectedComponentIn ⟨Ψ x, mem_connectedComponentIn hxo, (P.mem_inv x hx).2⟩ ?_
      ⟨_, hwC, (P.mem_inv _ (h.apply_mem (stripPoint_mem hw))).2⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(P.mem z (interior_subset (hsub hz).1)).1, ?_⟩
    rintro ⟨q, hq, hqz⟩
    refine (hsub hz).2 ⟨q, ⟨hq.1, ?_⟩, hqz⟩
    rw [hq.2]
    norm_num
  · exact det_fderiv_pos_iff (h.isOpen_outer P).connectedComponentIn
      isPreconnected_connectedComponentIn (ht.mono hsub) (fun z hz => (ht' z (hsub hz)).1)
      (mem_connectedComponentIn hxo) hwC

/-- **A half-twist reverses the product of two crossing signs.**  Let two points of the first surface
outside the window, at which vertical lines cross it, lie on different sides of the middle segment of
the strip.  They are crossed from the same side of the first surface exactly if they are crossed from
different sides of the second one. -/
theorem mul_pos_iff_not (h : StripPair κ S S') (P : IsPlanarModel S R Φ Ψ)
    (P' : IsPlanarModel S' R' Φ' Ψ') {x y : ℝ × ℂ} (hx : x ∈ S) (hxW : x ∉ κ '' twistWindow)
    (hxR : Ψ x ∈ interior R) (hx0 : planarJacobian Φ (Ψ x) ≠ 0) (hy : y ∈ S)
    (hyW : y ∉ κ '' twistWindow) (hyR : Ψ y ∈ interior R) (hy0 : planarJacobian Φ (Ψ y) ≠ 0)
    (hne : connectedComponentIn (S \ κ '' {p ∈ straightStrip | p.1 = 0}) x ≠
      connectedComponentIn (S \ κ '' {p ∈ straightStrip | p.1 = 0}) y) :
    0 < planarJacobian Φ (Ψ x) * planarJacobian Φ (Ψ y) ↔
      ¬ 0 < planarJacobian Φ' (Ψ' x) * planarJacobian Φ' (Ψ' y) := by
  obtain ⟨v, hv, hv2, hvC, hvs⟩ := h.exists_end P P' hx hxW hxR
  obtain ⟨w, hw, hw2, hwC, hws⟩ := h.exists_end P P' hy hyW hyR
  obtain ⟨s, hs⟩ := h.exists_sign P P'
  -- the two points are connected to different ends of the strip
  have hends : ∀ O : Set ℂ, Convex ℝ O → (∀ z ∈ O, z.re ≠ 0) → v ∈ O → w ∈ O → False := by
    intro O hO hO0 hvO hwO
    have h1 : IsPreconnected ((fun z => κ (stripPoint z)) '' (stripDomain ∩ O)) :=
      (convex_stripDomain.inter hO).isPreconnected.image _ (h.contDiffOn.continuousOn.comp
        contDiff_stripPoint.continuous.continuousOn
        fun z hz => straightStrip_subset_twistWindow (stripPoint_mem hz.1))
    have h2 : (fun z => κ (stripPoint z)) '' (stripDomain ∩ O) ⊆
        S \ κ '' {p ∈ straightStrip | p.1 = 0} := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨h.apply_mem (stripPoint_mem hz.1), ?_⟩
      rintro ⟨q, hq, hqz⟩
      have := h.injOn (straightStrip_subset_twistWindow hq.1)
        (straightStrip_subset_twistWindow (stripPoint_mem hz.1)) hqz
      rw [this] at hq
      exact hO0 z hz.2 hq.2
    have h3 := h1.subset_connectedComponentIn ⟨v, ⟨hv, hvO⟩, rfl⟩ h2 ⟨w, ⟨hw, hwO⟩, rfl⟩
    exact hne ((connectedComponentIn_eq hvC).trans ((connectedComponentIn_eq h3).trans
      (connectedComponentIn_eq hwC).symm))
  have hsign : 0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ x)).det ↔
      ¬ 0 < (fderiv ℝ (fun z => Ψ' (Φ z)) (Ψ y)).det := by
    rw [hvs, hws]
    rcases lt_abs.1 hv2 with hv3 | hv3 <;> rcases lt_abs.1 hw2 with hw3 | hw3
    · exact (hends _ (convex_halfSpace_re_gt 0) (fun z hz => ne_of_gt hz) (by
        show 0 < v.re
        linarith) (by
        show 0 < w.re
        linarith)).elim
    · rw [(hs v hv).2 hv3, (hs w hw).1 (by linarith)]
    · rw [(hs v hv).1 (by linarith), (hs w hw).2 hw3, not_not]
    · exact (hends _ (convex_halfSpace_re_lt 0) (fun z hz => ne_of_lt hz) (by
        show v.re < 0
        linarith) (by
        show w.re < 0
        linarith)).elim
  have hout : ∀ x ∈ S, x ∉ κ '' twistWindow → Ψ x ∈ interior R → Ψ x ∈ outer κ R Φ := by
    intro x hx hxW hxR
    refine ⟨hxR, ?_⟩
    rintro ⟨q, hq, hqx⟩
    rw [(P.mem_inv x hx).2] at hqx
    exact hxW ⟨q, straightStrip_subset_twistWindow hq.1, hqx⟩
  obtain ⟨dx, ex⟩ := (h.transition P P').2 _ (hout x hx hxW hxR)
  obtain ⟨dy, ey⟩ := (h.transition P P').2 _ (hout y hy hyW hyR)
  rw [(P.mem_inv x hx).2] at ex
  rw [(P.mem_inv y hy).2] at ey
  have jx : planarJacobian Φ' (Ψ' x) ≠ 0 := fun h0 => hx0 (by rw [ex, h0, zero_mul])
  have jy : planarJacobian Φ' (Ψ' y) ≠ 0 := fun h0 => hy0 (by rw [ey, h0, zero_mul])
  have i1 := mul_pos_iff_iff jx dx
  have i2 := mul_pos_iff_iff jy dy
  rw [← ex] at i1
  rw [← ey] at i2
  rw [mul_pos_iff_iff hx0 hy0, mul_pos_iff_iff jx jy]
  exact iff_iff_not_of_iff i1 i2 hsign

end StripPair

end ComplementaryLemmas.Clasper
