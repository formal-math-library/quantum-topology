/-
The circles of the plane model in the surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCircles
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.FloerAnalysis.ISO.SideIndicator

/-!
# Round circles of a disc as curves of the surface

Under a disc a round circle with real centre is a smoothly embedded circle.  Two of them cross
transversally as soon as their diameters have no end in common, and in two points when the
diameters interlace.  The indicator of the inside is an indicator of a side of the circle on
every open part of the disc.

## Main results

* `FloerAnalysis.HS.isSmoothEmbedding_comp_roundCurve`: the circle is smoothly embedded.
* `FloerAnalysis.HS.transverse_comp_roundCurve`: transversality.
* `FloerAnalysis.HS.exists_comp_roundCurve_meet`: two crossings.
* `FloerAnalysis.HS.isSideIndicator_insideIndicator`: the indicator of the inside.
-/

noncomputable section

open Set Function Filter Metric Complex Topology
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ψ : ℂ → S} {O : Set ℂ}

/-- A disc composed with a similarity of the plane of positive real ratio is a disc. -/
theorem isDisc_comp_affine (h : BP.IsDisc ψ O) (k : ℂ) {l : ℝ} (hl : 0 < l) :
    BP.IsDisc (fun z => ψ (k + (l : ℂ) * z)) ((fun z => k + (l : ℂ) * z) ⁻¹' O) := by
  have hA : ContDiff ℝ ∞ fun z : ℂ => k + (l : ℂ) * z :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨h.isOpen.preimage hA.continuous,
    h.contMDiffOn.comp hA.contMDiff.contMDiffOn fun z hz => hz, fun z hz w hw he => ?_,
    fun z hz => ?_⟩
  · exact mul_left_cancel₀ (ofReal_ne_zero.2 hl.ne') (add_left_cancel (h.injOn hz hw he))
  · have hd : HasFDerivAt (fun z : ℂ => k + (l : ℂ) * z) (l • ContinuousLinearMap.id ℝ ℂ) z := by
      have h0 := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul l).const_add k
      simpa [Complex.real_smul] using h0
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ fun z => k + (l : ℂ) * z) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (k + (l : ℂ) * z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => k + (l : ℂ) * z) z) :=
      mfderiv_comp z (h.mdifferentiableAt hz) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at h1
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ fun z => k + (l : ℂ) * z) z : ℂ →L[ℝ] ℂ).det
    rw [h1]
    show 0 < ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (k + (l : ℂ) * z) : ℂ →L[ℝ] ℂ).comp
      (l • ContinuousLinearMap.id ℝ ℂ)).det
    refine lt_of_lt_of_eq (mul_pos (h.det_pos _ hz) ?_) (BP.det_comp _ _).symm
    simp [ContinuousLinearMap.det, LinearMap.det_smul, Complex.finrank_real_complex, hl]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A round circle in a disc is a smoothly embedded circle of the surface. -/
theorem isSmoothEmbedding_comp_roundCurve [T2Space S] (h : BP.IsDisc ψ O) {a b : ℝ} (hab : a < b)
    (hsub : range (roundCurve a b) ⊆ O) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ψ ∘ roundCurve a b) := by
  have hr : 0 < (b - a) / 2 := by linarith
  have he := (isDisc_comp_affine h ((a + b) / 2 : ℝ) hr).isSmoothEmbedding_discCircle (c := 0)
    fun z hz => by
      have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      exact hsub ⟨⟨z, mem_sphere_zero_iff_norm.2 hz'⟩, rfl⟩
  convert he using 1
  funext u
  simp [BP.discCircle, roundCurve]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The velocity of a round circle in a disc. -/
theorem velocity_comp_roundCurve (h : BP.IsDisc ψ O) {a b : ℝ} {u : Circle}
    (hu : roundCurve a b u ∈ O) :
    HeegaardFloer.velocity (ψ ∘ roundCurve a b) u =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (roundCurve a b u) : ℂ →L[ℝ] ℂ)
        ((((b - a) / 2 : ℝ) : ℂ) * ((u : ℂ) * Complex.I)) := by
  have hγ : HasDerivAt (fun θ : ℝ => roundCurve a b (u * Circle.exp θ))
      ((((b - a) / 2 : ℝ) : ℂ) * ((u : ℂ) * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    have h2 := ((h1.const_mul (u : ℂ)).const_mul (((b - a) / 2 : ℝ) : ℂ)).const_add
      (((a + b) / 2 : ℝ) : ℂ)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp [roundCurve, Circle.coe_exp]
  have hd := (h.mdifferentiableAt hu).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    range_id, extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, comp_id,
    id_comp] at hd
  have hd' := (hd.hasFDerivAt Filter.univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  exact hd'.deriv

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **Transversality.**  Two round circles in a disc whose diameters have no end in common cross
transversally. -/
theorem transverse_comp_roundCurve (h : BP.IsDisc ψ O) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsub : range (roundCurve a b) ⊆ O) (hsub' : range (roundCurve c d) ⊆ O) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {u v : Circle}
    (huv : ψ (roundCurve a b u) = ψ (roundCurve c d v)) :
    (conj (HeegaardFloer.velocity (ψ ∘ roundCurve a b) u) *
      HeegaardFloer.velocity (ψ ∘ roundCurve c d) v).im ≠ 0 := by
  have hu : roundCurve a b u ∈ O := hsub ⟨u, rfl⟩
  have hv : roundCurve c d v ∈ O := hsub' ⟨v, rfl⟩
  have he : roundCurve a b u = roundCurve c d v := h.injOn hu hv huv
  rw [velocity_comp_roundCurve h hu, velocity_comp_roundCurve h hv, ← he]
  refine fun hzero => mul_ne_zero (h.det_pos _ hu).ne' (fun h0 => ?_)
    ((BP.im_conj_map_mul_map (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (roundCurve a b u) : ℂ →L[ℝ] ℂ)
      ((((b - a) / 2 : ℝ) : ℂ) * ((u : ℂ) * Complex.I))
      ((((d - c) / 2 : ℝ) : ℂ) * ((v : ℂ) * Complex.I))).symm.trans hzero)
  have e : conj ((((b - a) / 2 : ℝ) : ℂ) * ((u : ℂ) * Complex.I)) *
      ((((d - c) / 2 : ℝ) : ℂ) * ((v : ℂ) * Complex.I)) =
        (((b - a) / 2 * ((d - c) / 2) : ℝ) : ℂ) * (conj (u : ℂ) * v) := by
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination -(((b - a) / 2 : ℂ) * ((d - c) / 2) * conj (u : ℂ) * v) * Complex.I_mul_I
  rw [e, Complex.im_ofReal_mul, mul_eq_zero,
    or_iff_right (ne_of_gt (mul_pos (by linarith) (by linarith)))] at h0
  set w := conj (u : ℂ) * (v : ℂ) with hw
  have hnw : w.re * w.re = 1 := by
    have h1 : Complex.normSq w = 1 := by simp [hw, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    rw [Complex.normSq_apply, h0] at h1
    linarith
  have hvu : (v : ℂ) = (w.re : ℝ) * (u : ℂ) := by
    have h1 : (u : ℂ) * conj (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
    rw [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl (by simp [h0]), hw]
    linear_combination -(v : ℂ) * h1
  have hlin : (((a + b) / 2 - (c + d) / 2 : ℝ) : ℂ) =
      (((d - c) / 2 * w.re - (b - a) / 2 : ℝ) : ℂ) * (u : ℂ) := by
    simp only [roundCurve] at he
    rw [hvu] at he
    push_cast at he ⊢
    linear_combination he
  set t := (d - c) / 2 * w.re - (b - a) / 2 with ht
  have hre := congrArg Complex.re hlin
  have him := congrArg Complex.im hlin
  rw [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  rw [Complex.im_ofReal_mul, Complex.ofReal_im] at him
  have hun : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rcases mul_self_eq_one_iff.1 hnw with hs | hs <;> rw [hs] at ht <;>
    rcases mul_eq_zero.1 him.symm with h1 | h1
  · rw [h1] at hre ht; exact hac (by linarith)
  · rw [h1, mul_zero, add_zero] at hun
    rcases mul_self_eq_one_iff.1 hun with h2 | h2 <;> rw [h2] at hre
    · exact hbd (by linarith)
    · exact hac (by linarith)
  · rw [h1] at hre ht; linarith
  · rw [h1, mul_zero, add_zero] at hun
    rcases mul_self_eq_one_iff.1 hun with h2 | h2 <;> rw [h2] at hre
    · exact hbc (by linarith)
    · exact had (by linarith)

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace S] in
/-- **Two crossings.**  Round circles with interlaced diameters in the domain of an injective map
meet there in exactly two points. -/
theorem exists_comp_roundCurve_meet (hinj : InjOn ψ O) {a b c d : ℝ} (h1 : a < c) (h2 : c < b)
    (h3 : b < d) (hsub : range (roundCurve a b) ⊆ O) (hsub' : range (roundCurve c d) ⊆ O) :
    ∃ x y : ℝ, 0 < y ∧ (⟨x, y⟩ : ℂ) ∈ O ∧ (⟨x, -y⟩ : ℂ) ∈ O ∧
      range (ψ ∘ roundCurve a b) ∩ range (ψ ∘ roundCurve c d) = {ψ ⟨x, y⟩, ψ ⟨x, -y⟩} := by
  obtain ⟨x, y, hy, hmeet⟩ := exists_roundForm_meet h1 h2 h3
  have hr : ∀ z : ℂ, z ∈ range (roundCurve a b) ∧ z ∈ range (roundCurve c d) ↔
      z = ⟨x, y⟩ ∨ z = ⟨x, -y⟩ := by
    intro z
    rw [range_roundCurve (h1.trans h2), range_roundCurve (h2.trans h3)]
    exact hmeet z
  refine ⟨x, y, hy, hsub ((hr _).2 (Or.inl rfl)).1, hsub ((hr _).2 (Or.inr rfl)).1, ?_⟩
  rw [range_comp, range_comp, ← hinj.image_inter hsub hsub']
  rw [show range (roundCurve a b) ∩ range (roundCurve c d) = {⟨x, y⟩, ⟨x, -y⟩} from
    Set.ext fun z => hr z, image_pair]

/-- The indicator of the image of the inside of the circle with diameter `[a, b]`. -/
def insideIndicator (ψ : ℂ → S) (O : Set ℂ) (a b : ℝ) : S → ℤ :=
  (ψ '' {z ∈ O | roundForm a b z < 0}).indicator 1

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace S] in
/-- The indicator of the inside at a point of the disc. -/
theorem insideIndicator_apply (hinj : InjOn ψ O) {a b : ℝ} {z : ℂ} (hz : z ∈ O) :
    insideIndicator ψ O a b (ψ z) = if roundForm a b z < 0 then 1 else 0 := by
  rw [insideIndicator]
  split_ifs with h
  · have hmem : z ∈ {z ∈ O | roundForm a b z < 0} := ⟨hz, h⟩
    rw [indicator_of_mem (mem_image_of_mem ψ hmem), Pi.one_apply]
  · refine indicator_of_notMem ?_ _
    rintro ⟨w, ⟨hw, hw'⟩, he⟩
    exact h (hinj hw hz he ▸ hw')

/-- **The inside of a circle is a side.**  On an open part of a disc the indicator of the inside
of a round circle is an indicator of a side of its image. -/
theorem isSideIndicator_insideIndicator (h : BP.IsDisc ψ O) {T : Set ℂ} (hT : IsOpen T)
    (hTO : T ⊆ O) {a b : ℝ} (hab : a < b) :
    Isotopy.IsSideIndicator (ψ '' T) (ψ '' (roundCircle a b ∩ O)) (insideIndicator ψ O a b) := by
  have hform : Continuous (roundForm a b) := by unfold roundForm; fun_prop
  have hval : ∀ {z}, z ∈ T → insideIndicator ψ O a b (ψ z) =
      if roundForm a b z < 0 then 1 else 0 := fun hz => insideIndicator_apply h.injOn (hTO hz)
  have hne : ∀ {z}, z ∈ T → ψ z ∉ ψ '' (roundCircle a b ∩ O) → roundForm a b z ≠ 0 :=
    fun {z} hz hn h0 => hn (mem_image_of_mem ψ ⟨h0, hTO hz⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hzC⟩
    have hev : ∀ᶠ w in 𝓝 z, w ∈ T ∧ (roundForm a b w < 0 ↔ roundForm a b z < 0) := by
      refine (hT.eventually_mem hz).and ?_
      rcases (hne hz hzC).lt_or_gt with h' | h'
      · exact ((hform.tendsto z).eventually (eventually_lt_nhds h')).mono fun w hw =>
          iff_of_true hw h'
      · exact ((hform.tendsto z).eventually (eventually_gt_nhds h')).mono fun w hw =>
          iff_of_false hw.not_gt h'.not_gt
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.eventually_nhds_iff.1 hev
    refine (continuousWithinAt_const (b := insideIndicator ψ O a b (ψ z))).congr_of_eventuallyEq
      ?_ rfl
    filter_upwards [nhdsWithin_le_nhds ((h.isOpen_image hWo fun w hw => hTO (hW w hw).1).mem_nhds
      (mem_image_of_mem ψ hzW))]
    rintro _ ⟨w, hw, rfl⟩
    rw [hval (hW w hw).1, hval hz, if_congr (hW w hw).2 rfl rfl]
  · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    rw [hval hz]
    split_ifs <;> simp
  all_goals
    rintro _ ⟨⟨p, ⟨hp, hpO⟩, rfl⟩, w, hw, hwp⟩
    obtain rfl : w = p := h.injOn (hTO hw) hpO hwp
    set k : ℂ := (((a + b) / 2 : ℝ) : ℂ)
    have hform' : ∀ t : ℝ, roundForm a b (k + (t : ℂ) * (w - k)) =
        (t ^ 2 - 1) * ((b - a) / 2) ^ 2 := fun t => by
      have hp' : ‖w - k‖ ^ 2 = ((b - a) / 2) ^ 2 := by
        have := (roundForm_eq_norm a b w).symm.trans hp
        linarith
      rw [roundForm_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, hp']
      ring
    have hcont : Continuous fun t : ℝ => k + (t : ℂ) * (w - k) := by fun_prop
    have htend : Tendsto (fun t : ℝ => ψ (k + (t : ℂ) * (w - k))) (𝓝 1) (𝓝 (ψ w)) :=
      (h.contMDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds hpO)).tendsto.comp
        (hcont.tendsto' 1 w (by simp))
    have hev : ∀ᶠ t : ℝ in 𝓝 1, k + (t : ℂ) * (w - k) ∈ T :=
      (hcont.tendsto' 1 w (by simp)).eventually_mem (hT.mem_nhds hw)
    have hr : 0 < ((b - a) / 2) ^ 2 := by
      have : 0 < (b - a) / 2 := by linarith
      positivity
    have hmem : ∀ t : ℝ, k + (t : ℂ) * (w - k) ∈ T → t ^ 2 ≠ 1 →
        ψ (k + (t : ℂ) * (w - k)) ∈ ψ '' T \ ψ '' (roundCircle a b ∩ O) := by
      intro t ht ht1
      refine ⟨mem_image_of_mem ψ ht, fun ⟨v, hv, he⟩ => ?_⟩
      have h0 : roundForm a b (k + (t : ℂ) * (w - k)) = 0 := h.injOn hv.2 (hTO ht) he ▸ hv.1
      rw [hform'] at h0
      exact ht1 (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hr.ne'))
  · refine mem_closure_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht htT ht0
    have hlt : t ^ 2 < 1 := by nlinarith [show t < 1 from ht, show 0 < t from ht0]
    refine ⟨hmem t htT hlt.ne, ?_⟩
    rw [hval htT, if_pos (by rw [hform']; nlinarith)]
  · refine mem_closure_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with t ht htT
    have hgt : 1 < t ^ 2 := by nlinarith [show 1 < t from ht]
    refine ⟨hmem t htT hgt.ne', ?_⟩
    rw [hval htT, if_neg (by rw [hform']; nlinarith)]

end FloerAnalysis.HS
