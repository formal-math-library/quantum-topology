/-
A disc filled into a boundary circle, and arcs closed up through it.
-/
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Topology.RadialExtension

/-!
# Filling in a disc

## Main results

* `BorderedFloer.exists_isOpenEmbedding_extension`: a disc is parametrised anew, so that a given
  parametrisation of the outside continues.
* `BorderedFloer.closeUp`: an arc outside the disc closed up by a segment in it.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **A disc is parametrised anew.**  A parametrisation of the outside of the unit disc of the plane
that continues a disc `D` of a surface along the circle, in some parametrisation, is the outside of
a plane with the same disc. -/
theorem exists_isOpenEmbedding_extension (hX : ∀ x : X, Surface.IsPlanarAt x) {D G : ℂ → X}
    (hD : IsOpenEmbedding D) (hGc : ContinuousOn G {z | 1 ≤ ‖z‖}) (hGi : InjOn G {z | 1 ≤ ‖z‖})
    (hGs : G '' sphere 0 1 = D '' sphere 0 1) (hGo : ∀ z, 1 ≤ ‖z‖ → G z ∉ D '' ball 0 1) :
    ∃ E : ℂ → X, IsOpenEmbedding E ∧ E '' ball 0 1 = D '' ball 0 1 ∧ ∀ z, 1 ≤ ‖z‖ → E z = G z := by
  have hs : sphere (0 : ℂ) 1 ⊆ {z | 1 ≤ ‖z‖} := fun z hz => (mem_sphere_zero_iff_norm.1 hz).ge
  -- the parametrisation of the circle
  have hG' : IsEmbedding fun z : sphere (0 : ℂ) 1 => G z :=
    (((hGc.mono hs).domRestrict).isClosedEmbedding fun z w h =>
      Subtype.ext (hGi (hs z.2) (hs w.2) h)).isEmbedding
  have hD' : IsEmbedding fun z : sphere (0 : ℂ) 1 => D z := hD.isEmbedding.comp .subtypeVal
  have hr : range (fun z : sphere (0 : ℂ) 1 => G z) = range fun z : sphere (0 : ℂ) 1 => D z := by
    simpa only [image_eq_range] using hGs
  let f : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (hG'.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hD'.toHomeomorph.symm
  have hf : ∀ z : sphere (0 : ℂ) 1, D (f z) = G z := fun z =>
    congrArg Subtype.val (hD'.toHomeomorph.apply_symm_apply _)
  let R := Homeomorph.radialExtension f
  have hR : ∀ z, ‖R z‖ = ‖z‖ := Homeomorph.norm_radialExtension f
  have hRs : ∀ z ∈ sphere (0 : ℂ) 1, D (R z) = G z := fun z hz => by
    rw [Homeomorph.radialExtension_of_mem_sphere f ⟨z, hz⟩]
    exact hf ⟨z, hz⟩
  classical
  let E : ℂ → X := fun z => if ‖z‖ ≤ 1 then D (R z) else G z
  have hE1 : ∀ z, ‖z‖ ≤ 1 → E z = D (R z) := fun z hz => if_pos hz
  have hE2 : ∀ z, 1 ≤ ‖z‖ → E z = G z := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · rw [hE1 z h.ge, hRs z (mem_sphere_zero_iff_norm.2 h.symm)]
    · exact if_neg h.not_ge
  have hEc : Continuous E := continuous_if_le continuous_norm continuous_const
    (hD.continuous.comp R.continuous).continuousOn hGc
    fun z hz => hRs z (mem_sphere_zero_iff_norm.2 hz)
  have hmix : ∀ z w, ‖z‖ ≤ 1 → 1 < ‖w‖ → E z ≠ E w := fun z w hz hw h => by
    rw [hE1 z hz, hE2 w hw.le] at h
    rcases hz.lt_or_eq with h1 | h1
    · exact hGo w hw.le ⟨_, mem_ball_zero_iff.2 ((hR z).trans_lt h1), h⟩
    · rw [hRs z (mem_sphere_zero_iff_norm.2 h1)] at h
      exact hw.ne (h1.symm.trans (congrArg norm (hGi h1.ge hw.le h)))
  have hEi : Function.Injective E := fun z w h => by
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hE1 z hz, hE1 w hw] at h
      exact R.injective (hD.injective h)
    · exact absurd h (hmix z w hz hw)
    · exact absurd h.symm (hmix w z hw hz)
    · rw [hE2 z hz.le, hE2 w hw.le] at h
      exact hGi hz.le hw.le h
  refine ⟨E, Surface.isOpenEmbedding_of_injective_of_isPlanarAt hX hEc hEi, ?_, hE2⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact ⟨R z, mem_ball_zero_iff.2 ((hR z).trans_lt hz), (hE1 z hz.le).symm⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have h : ‖R.symm z‖ < 1 := by rwa [← hR, R.apply_symm_apply]
    exact ⟨R.symm z, mem_ball_zero_iff.2 h, by rw [hE1 _ h.le, R.apply_symm_apply]⟩

/-- The closed curve that runs through `P` on the right half of the circle and through `Q` on the
left half, both upwards. -/
def closeUp (P Q : ℝ → X) (w : Circle) : X :=
  open Classical in if 0 ≤ (w : ℂ).re then P (w : ℂ).im else Q (w : ℂ).im

/-- **Two arcs with the same ends** and no other common point form a simple closed curve. -/
theorem isEmbedding_closeUp {P Q : ℝ → X} (hP : ContinuousOn P (Icc (-1) 1))
    (hQ : ContinuousOn Q (Icc (-1) 1)) (hPi : InjOn P (Icc (-1) 1)) (hQi : InjOn Q (Icc (-1) 1))
    (h1 : P 1 = Q 1) (h2 : P (-1) = Q (-1))
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, P x = Q y → x = 1 ∨ x = -1) :
    IsEmbedding (closeUp P Q) ∧ range (closeUp P Q) = P '' Icc (-1) 1 ∪ Q '' Icc (-1) 1 := by
  have him : ∀ w : Circle, (w : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun w =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (Circle.norm_coe w).le)
  have hsq : ∀ w : Circle, (w : ℂ).re ^ 2 = 1 - (w : ℂ).im ^ 2 := fun w => by
    have := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hpos : ∀ w : Circle, 0 ≤ (w : ℂ).re → closeUp P Q w = P (w : ℂ).im := fun w hw => if_pos hw
  have hneg : ∀ w : Circle, (w : ℂ).re ≤ 0 → closeUp P Q w = Q (w : ℂ).im := fun w hw => by
    rcases hw.lt_or_eq with hw | hw
    · exact if_neg hw.not_ge
    · rw [hpos w hw.ge]
      have h3 : (w : ℂ).im = 1 ∨ (w : ℂ).im = -1 := by
        rw [← mul_self_eq_one_iff]
        nlinarith [hsq w]
      rcases h3 with h3 | h3 <;> rw [h3]
      exacts [h1, h2]
  have hext : ∀ w w' : Circle, (w : ℂ).im = (w' : ℂ).im → 0 ≤ (w : ℂ).re * (w' : ℂ).re → w = w' :=
    fun w w' hi hr => by
    have h3 := hsq w
    rw [hi, ← hsq w'] at h3
    refine Circle.ext (Complex.ext ?_ hi)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact h4
    · rw [h4] at hr ⊢
      nlinarith
  have hc : Continuous (closeUp P Q) := continuous_if_le continuous_const (by fun_prop)
    (hP.comp (f := fun w : Circle => (w : ℂ).im) (by fun_prop) fun w _ => him w)
    (hQ.comp (f := fun w : Circle => (w : ℂ).im) (by fun_prop) fun w _ => him w)
    fun w hw => (hpos w hw.le).symm.trans (hneg w hw.ge)
  have hmix : ∀ w w' : Circle, 0 ≤ (w : ℂ).re → (w' : ℂ).re ≤ 0 → closeUp P Q w = closeUp P Q w' →
      w = w' := fun w w' hw hw' he => by
    rw [hpos w hw, hneg w' hw'] at he
    have h0 : (w : ℂ).re = 0 := by
      have h3 := hsq w
      rcases h _ (him w) _ (him w') he with h4 | h4 <;> rw [h4] at h3 <;> nlinarith
    rw [← hpos w hw, hneg w h0.le] at he
    exact hext w w' (hQi (him w) (him w') he) (by rw [h0, zero_mul])
  refine ⟨(hc.isClosedEmbedding fun w w' he => ?_).isEmbedding, ?_⟩
  · rcases le_total 0 (w : ℂ).re with hw | hw <;> rcases le_total 0 (w' : ℂ).re with hw' | hw'
    · rw [hpos w hw, hpos w' hw'] at he
      exact hext w w' (hPi (him w) (him w') he) (mul_nonneg hw hw')
    · exact hmix w w' hw hw' he
    · exact (hmix w' w hw' hw he.symm).symm
    · rw [hneg w hw, hneg w' hw'] at he
      exact hext w w' (hQi (him w) (him w') he) (mul_nonneg_of_nonpos_of_nonpos hw hw')
  · have hex : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ s : ℝ, s ^ 2 = 1 - x ^ 2 → ∃ w : Circle, (w : ℂ) = ⟨s, x⟩ :=
      fun x _ s hs => ⟨⟨⟨s, x⟩, mem_sphere_zero_iff_norm.2 (by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only
        nlinarith)⟩, rfl⟩
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      rcases le_total 0 (w : ℂ).re with hw | hw
      · exact Or.inl ⟨_, him w, (hpos w hw).symm⟩
      · exact Or.inr ⟨_, him w, (hneg w hw).symm⟩
    · have hs : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
      rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨w, hw⟩ := hex x hx _ (Real.sq_sqrt (hs x hx))
        exact ⟨w, by rw [hpos w (hw ▸ Real.sqrt_nonneg _), hw]⟩
      · obtain ⟨w, hw⟩ := hex x hx (-√(1 - x ^ 2)) (by rw [neg_sq, Real.sq_sqrt (hs x hx)])
        exact ⟨w, by rw [hneg w (hw ▸ neg_nonpos.2 (Real.sqrt_nonneg _)), hw]⟩

end BorderedFloer
