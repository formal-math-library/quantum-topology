/-
Tubes along framed curves that join boxes in space.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTubes

/-!
# Tubes between boxes

Two charts of the unit cube are joined by a chart of a longer cube, whose axis follows a given
framed curve.  Near the two ends the charts are continued, in the middle the coordinates are those
of the framed curve, and between them one takes means: on the axis a mean still follows the curve
and keeps the orientation.  The coordinates so obtained are an embedding near the two boxes and the
axis, and the cube is made narrow between the boxes.

## Main definitions

* `DefectTQFT.TubeChart.IsFrameAt c n Φ z`: the map `Φ` follows the framed curve at the time `z`.
* `DefectTQFT.TubeChart.narrow w f`: the cube with the width `w z` at the height `z`.

## Main results

* `DefectTQFT.exists_tubeChart`: the chart of the longer cube.
-/

open RibbonGraphB Set Filter SkeinStructure.GraphBasis
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TubeChart

variable {Φ Ψ g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ} {O s U : Set (ℝ × ℝ × ℝ)}

/-- The map `Φ` is smooth near `p`, and its differential there is bijective and keeps the
orientation. -/
structure IsRegularAt (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : Prop where
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ Φ q
  pos : 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1))

namespace IsRegularAt

theorem contDiffAt (h : IsRegularAt Φ p) : ContDiffAt ℝ ∞ Φ p :=
  h.smooth.self_of_nhds

theorem differentiableAt (h : IsRegularAt Φ p) : DifferentiableAt ℝ Φ p :=
  h.contDiffAt.differentiableAt (by simp)

theorem congr (h : IsRegularAt Φ p) (e : Ψ =ᶠ[𝓝 p] Φ) : IsRegularAt Ψ p := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.smooth, e.eventually_nhds] with q hq hq'
    exact hq.congr_of_eventuallyEq hq'
  · rw [e.fderiv_eq]
    exact h.pos

/-- A chart is regular. -/
theorem of_isChartInto (h : IsChartInto O s U Φ) (hp : p ∈ U) : IsRegularAt Φ p :=
  ⟨eventually_of_mem (h.1.mem_nhds hp) fun _ hq => h.2.2.1.contDiffAt (h.1.mem_nhds hq),
    h.2.2.2.2.2 p hp⟩

theorem comp (h : IsRegularAt Φ (g p)) (hg : IsRegularAt g p) : IsRegularAt (Φ ∘ g) p := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hg.smooth, hg.contDiffAt.continuousAt.eventually h.smooth] with q hq hq'
    exact hq'.comp q hq
  · rw [fderiv_comp p h.differentiableAt hg.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos h.pos hg.pos

theorem eventually (h : IsRegularAt Φ p) : ∀ᶠ q in 𝓝 p, IsRegularAt Φ q := by
  have hc : ContinuousAt (fderiv ℝ Φ) p :=
    (h.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
  have hd : ContinuousAt (fun q => det3 (fderiv ℝ Φ q (1, 0, 0)) (fderiv ℝ Φ q (0, 1, 0))
      (fderiv ℝ Φ q (0, 0, 1))) p := by
    have h1 := hc.clm_apply (continuousAt_const (y := ((1, 0, 0) : ℝ × ℝ × ℝ)))
    have h2 := hc.clm_apply (continuousAt_const (y := ((0, 1, 0) : ℝ × ℝ × ℝ)))
    have h3 := hc.clm_apply (continuousAt_const (y := ((0, 0, 1) : ℝ × ℝ × ℝ)))
    unfold det3
    fun_prop
  filter_upwards [h.smooth.eventually_nhds, hd.eventually (lt_mem_nhds h.pos)] with q hq hq'
  exact ⟨hq, hq'⟩

theorem exists_injOn (h : IsRegularAt Φ p) : ∃ u ∈ 𝓝 p, InjOn Φ u := by
  have hi := injective_of_det3_pos _ h.pos
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ p)
    (LinearMap.ker_eq_bot.2 hi) (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hi))
  have hs : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p :=
    h.contDiffAt.hasStrictFDerivAt (by simp)
  exact ⟨_, (hs.toOpenPartialHomeomorph Φ).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph Φ).injOn⟩

end IsRegularAt

/-- A map that is regular and injective on a compact set is a chart near it. -/
theorem exists_isChartInto (hO : IsOpen O) (hs : IsCompact s) (hi : InjOn Φ s) (hm : MapsTo Φ s O)
    (h : ∀ p ∈ s, IsRegularAt Φ p) : ∃ U, IsChartInto O s U Φ := by
  obtain ⟨t, ht, hst, hit⟩ := hi.exists_isOpen_superset hs
    (fun p hp => (h p hp).contDiffAt.continuousAt) fun p hp => (h p hp).exists_injOn
  let V : Set (ℝ × ℝ × ℝ) := {q | IsRegularAt Φ q ∧ Φ q ∈ O}
  have hV : interior V ⊆ V := interior_subset
  refine ⟨interior V ∩ t, isOpen_interior.inter ht, fun p hp => ⟨mem_interior_iff_mem_nhds.2 ?_,
    hst hp⟩, fun q hq => (hV hq.1).1.contDiffAt.contDiffWithinAt, hit.mono inter_subset_right,
    fun q hq => (hV hq.1).2, fun q hq => (hV hq.1).1.pos⟩
  exact (h p hp).eventually.and
    ((h p hp).contDiffAt.continuousAt.eventually (hO.mem_nhds (hm hp)))

/-! ### Frames along a curve -/

/-- The points of the vertical axis of the unit cube. -/
def axisPoint (z : ℝ) : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, z)

/-- The axis is a straight line. -/
theorem hasDerivAt_axisPoint (z : ℝ) : HasDerivAt axisPoint (0, 0, 1) z :=
  (hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk (hasDerivAt_id z))

/-- The map `Φ` of space follows the curve `c` with the framing `n` near the point `c z`: it carries
the axis to `c` and the first direction to the framing, up to positive multiples and the velocity of
`c`. -/
structure IsFrameAt (c n : ℝ → ℝ × ℝ × ℝ) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (z : ℝ) : Prop extends
    IsRegularAt Φ (axisPoint z) where
  axis : ∀ᶠ t in 𝓝 z, Φ (axisPoint t) = c t
  framing : ∃ b > (0 : ℝ), ∃ e : ℝ, fderiv ℝ Φ (axisPoint z) (1, 0, 0) = b • n z + e • deriv c z

variable {c n : ℝ → ℝ × ℝ × ℝ} {z : ℝ}

namespace IsFrameAt

/-- The vertical direction is carried to the velocity. -/
theorem fderiv_vertical (h : IsFrameAt c n Φ z) :
    fderiv ℝ Φ (axisPoint z) (0, 0, 1) = deriv c z := by
  have h₂ := h.differentiableAt.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_axisPoint z)
  exact ((h₂.congr_of_eventuallyEq (h.axis.mono fun t ht => ht.symm)).deriv).symm

/-- Frames are carried over to maps that agree near the point. -/
theorem congr (h : IsFrameAt c n Φ z) (e : Ψ =ᶠ[𝓝 (axisPoint z)] Φ) : IsFrameAt c n Ψ z := by
  refine ⟨h.toIsRegularAt.congr e, ?_, ?_⟩
  · filter_upwards [h.axis, (hasDerivAt_axisPoint z).continuousAt.eventually e] with t ht ht'
    exact ht'.trans ht
  · rw [e.fderiv_eq]
    exact h.framing

/-- A mean of two frames is a frame. -/
theorem mean (h : IsFrameAt c n Φ z) (h' : IsFrameAt c n Ψ z) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hz : w z ∈ Icc 0 1) : IsFrameAt c n (fun p => Φ p + w p.2.2 • (Ψ p - Φ p)) z := by
  have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => w p.2.2 := hw.comp (by fun_prop)
  have e₀ : Ψ (axisPoint z) - Φ (axisPoint z) = 0 := by
    rw [h.axis.self_of_nhds, h'.axis.self_of_nhds, sub_self]
  have hd := (h.differentiableAt.hasFDerivAt.fun_add
    (((hw'.differentiable (by simp) (axisPoint z)).hasFDerivAt).fun_smul
      (h'.differentiableAt.hasFDerivAt.fun_sub h.differentiableAt.hasFDerivAt))).fderiv
  have e (v) : fderiv ℝ (fun p => Φ p + w p.2.2 • (Ψ p - Φ p)) (axisPoint z) v =
      (1 - w z) • fderiv ℝ Φ (axisPoint z) v + w z • fderiv ℝ Ψ (axisPoint z) v := by
    rw [hd, e₀]
    simp [axisPoint, smul_sub, sub_smul]
    abel
  obtain ⟨b, hb, d, hb'⟩ := h.framing
  obtain ⟨b', hb₁, d', hb₁'⟩ := h'.framing
  have hmean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1 - w z) * x + w z * y := by
    rcases hz.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      simpa using hx
    · have := mul_pos h₀ hy
      have := mul_nonneg (sub_nonneg.2 hz.2) hx.le
      linarith
  have hp := h.pos
  have hp' := h'.pos
  have hdet (x y v : ℝ × ℝ × ℝ) (r s : ℝ) : det3 (r • x + s • v) y v = r * det3 x y v := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h.fderiv_vertical, hb', hdet, mul_pos_iff_of_pos_left hb] at hp
  rw [h'.fderiv_vertical, hb₁', hdet, mul_pos_iff_of_pos_left hb₁] at hp'
  refine ⟨⟨?_, ?_⟩, ?_, (1 - w z) * b + w z * b', hmean hb hb₁, (1 - w z) * d + w z * d', ?_⟩
  · filter_upwards [h.smooth, h'.smooth] with q hq hq'
    exact hq.add (hw'.contDiffAt.smul (hq'.sub hq))
  · rw [e, e, e, h.fderiv_vertical, h'.fderiv_vertical, hb', hb₁']
    rw [show (1 - w z) • (b • n z + d • deriv c z) + w z • (b' • n z + d' • deriv c z) =
      ((1 - w z) * b + w z * b') • n z + ((1 - w z) * d + w z * d') • deriv c z by module,
      show (1 - w z) • deriv c z + w z • deriv c z = deriv c z by module, hdet]
    refine mul_pos (hmean hb hb₁) ((hmean hp hp').trans_eq ?_)
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · filter_upwards [h.axis, h'.axis] with t ht ht'
    simp [ht, ht']
  · rw [e, hb', hb₁']
    module

end IsFrameAt

/-- The narrow column round a framed curve is a frame. -/
theorem isFrameAt_framedColumn (hc : ContDiff ℝ ∞ c) (hn : ContDiff ℝ ∞ n)
    (h : LinearIndependent ℝ ![deriv c z, n z]) : IsFrameAt c n (framedColumn c n 1 id) z := by
  have hs := contDiff_strandTube hc hn
  have hl : ContDiff ℝ ∞ (columnScale 1 id) := contDiff_columnScale contDiff_id
  have e (v) : fderiv ℝ (framedColumn c n 1 id) (axisPoint z) v =
      fderiv ℝ (strandTube c n) (0, 0, z) v := by
    rw [framedColumn, fderiv_comp _ (hs.differentiable (by simp) _) (hl.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_columnScale contDiff_id, axisPoint,
      columnScale_middle]
    simp
  refine ⟨⟨Eventually.of_forall fun q => (hs.comp hl).contDiffAt, ?_⟩,
    Eventually.of_forall fun t => ?_, 1, one_pos, 0, ?_⟩
  · simp only [e]
    exact det3_strandTube_axis_pos hc hn h
  · rw [framedColumn, Function.comp_apply, axisPoint, columnScale_middle, strandTube_axis]
    rfl
  · rw [e, fderiv_strandTube_axis hc hn]
    simp

/-- The unit cube with the width `w z` at the height `z`, which becomes `f z`. -/
def narrow (w f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + w p.2.2 * (p.1 - 1 / 2), 1 / 2 + w p.2.2 * (p.2.1 - 1 / 2), f p.2.2)

section Narrow

variable {w f : ℝ → ℝ}

theorem contDiff_narrow (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (narrow w f) := by
  unfold narrow
  fun_prop

theorem fderiv_narrow (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (narrow w f) p v = (w p.2.2 * v.1 + deriv w p.2.2 * v.2.2 * (p.1 - 1 / 2),
      w p.2.2 * v.2.1 + deriv w p.2.2 * v.2.2 * (p.2.1 - 1 / 2), deriv f p.2.2 * v.2.2) := by
  have h3 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : HasFDerivAt (fun p : ℝ × ℝ × ℝ => g p.2.2)
      (deriv g p.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((hg.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h : HasFDerivAt (narrow w f) _ p :=
    (((h3 hw).mul (hasFDerivAt_fst.sub_const _)).const_add _).prodMk
      ((((h3 hw).mul ((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub_const _)).const_add _).prodMk
        (h3 hf))
  rw [h.fderiv]
  simp
  constructor <;> ring

theorem isRegularAt_narrow (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (h : 0 < w p.2.2)
    (h' : 0 < deriv f p.2.2) : IsRegularAt (narrow w f) p := by
  refine ⟨Eventually.of_forall fun q => (contDiff_narrow hw hf).contDiffAt, ?_⟩
  simp only [fderiv_narrow hw hf, det3]
  ring_nf
  positivity

theorem injective_narrow (hw : ∀ z, w z ≠ 0) (hf : Function.Injective f) :
    Function.Injective (narrow w f) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [narrow, Prod.mk.injEq] at h
  obtain rfl := hf h.2.2
  simpa [hw] using h

/-- A stretch in the vertical direction does not change the differential in the first one. -/
theorem fderiv_comp_narrow {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hA : DifferentiableAt ℝ A (narrow 1 f p)) :
    fderiv ℝ (A ∘ narrow 1 f) p (1, 0, 0) = fderiv ℝ A (narrow 1 f p) (1, 0, 0) := by
  have h₁ : ContDiff ℝ ∞ (narrow 1 f) := contDiff_narrow contDiff_const hf
  rw [fderiv_comp _ hA (h₁.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    fderiv_narrow (w := 1) contDiff_const hf]
  simp

theorem narrow_axisPoint (w f : ℝ → ℝ) (t : ℝ) : narrow w f (axisPoint t) = axisPoint (f t) := by
  simp [narrow, axisPoint]

end Narrow

/-- A chart, stretched in the vertical direction, is a frame where it follows the curve. -/
theorem IsFrameAt.of_isChartInto {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsChartInto O s U A) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : 0 < deriv f z) (hz : axisPoint (f z) ∈ U)
    (hc : ∀ᶠ t in 𝓝 z, c t = A (axisPoint (f t)))
    (hn : ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ A (axisPoint (f z)) (1, 0, 0) = b • n z + e • deriv c z) :
    IsFrameAt c n (A ∘ narrow 1 f) z := by
  have h₁ : IsRegularAt A (narrow 1 f (axisPoint z)) := by
    rw [narrow_axisPoint]
    exact .of_isChartInto h hz
  refine ⟨h₁.comp (isRegularAt_narrow contDiff_const hf one_pos hf'), hc.mono fun t ht => ?_, ?_⟩
  · rw [Function.comp_apply, narrow_axisPoint, ht]
  · rwa [fderiv_comp_narrow hf h₁.differentiableAt, narrow_axisPoint]

/-- Two frames along parts of a curve that overlap are joined to one. -/
theorem exists_joined_frame {a u v b : ℝ} (huv : u < v)
    (h : ∀ z ∈ Icc a v, IsFrameAt c n Φ z) (h' : ∀ z ∈ Icc u b, IsFrameAt c n Ψ z) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, (∀ p, p.2.2 ≤ u → Θ p = Φ p) ∧ (∀ p, v ≤ p.2.2 → Θ p = Ψ p) ∧
      ∀ z ∈ Icc a b, IsFrameAt c n Θ z := by
  let w (z : ℝ) : ℝ := Real.smoothTransition ((z - u) / (v - u))
  have hw : ContDiff ℝ ∞ w := by
    refine Real.smoothTransition.contDiff.comp ?_
    fun_prop
  have hu (p : ℝ × ℝ × ℝ) (hp : p.2.2 ≤ u) : Φ p + w p.2.2 • (Ψ p - Φ p) = Φ p := by
    have : w p.2.2 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hp) (sub_pos.2 huv).le)
    simp [this]
  have hv (p : ℝ × ℝ × ℝ) (hp : v ≤ p.2.2) : Φ p + w p.2.2 • (Ψ p - Φ p) = Ψ p := by
    have : w p.2.2 = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 huv)).2 (by linarith))
    simp [this]
  refine ⟨fun p => Φ p + w p.2.2 • (Ψ p - Φ p), hu, hv, fun z hz => ?_⟩
  have hh : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  rcases lt_or_ge z u with h₁ | h₁
  · exact (h z ⟨hz.1, (h₁.trans huv).le⟩).congr (eventually_of_mem
      ((isOpen_Iio.preimage hh).mem_nhds h₁) fun p hp => hu p (le_of_lt hp))
  rcases lt_or_ge v z with h₂ | h₂
  · exact (h' z ⟨h₁, hz.2⟩).congr (eventually_of_mem
      ((isOpen_Ioi.preimage hh).mem_nhds h₂) fun p hp => hv p (le_of_lt hp))
  · exact (h z ⟨hz.1, h₂⟩).mean (h' z ⟨h₁, hz.2⟩) hw
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The lower half and the upper quarter of the unit cube, joined by the axis. -/
def spindle : Set (ℝ × ℝ × ℝ) :=
  Icc 0 (1, 1, 1 / 2) ∪ axisPoint '' Icc (1 / 2) (3 / 4) ∪ Icc (0, 0, 3 / 4) 1

theorem continuous_axisPoint : Continuous axisPoint :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_axisPoint z).continuousAt

theorem isCompact_spindle : IsCompact spindle :=
  (isCompact_Icc.union (isCompact_Icc.image continuous_axisPoint)).union isCompact_Icc

/-- The unit cube can be made narrow at the heights between `1 / 2` and `3 / 4`, so that it lies in
a given neighbourhood of the spindle. -/
theorem exists_narrow_mem {N M : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hM : IsOpen M)
    (hNs : spindle ⊆ N) (hMs : ∀ z ∈ Ioo (1 / 2 : ℝ) (3 / 4), axisPoint z ∈ M) {κ : ℝ}
    (hκ : 0 < κ) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ z, 0 < w z) ∧
      (∀ z ∉ Ioo (1 / 2 : ℝ) (3 / 4), w z = 1) ∧ ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, narrow w id p ∈ N ∧
        (p.2.2 ∈ Ioo (1 / 2) (3 / 4) → narrow w id p ∈ M ∨ (narrow w id p).1 ∈ Ioo 0 1 ∧
          (narrow w id p).2.1 ∈ Ioo 0 1 ∧ (p.2.2 < 1 / 2 + κ ∨ 3 / 4 - κ < p.2.2)) := by
  obtain ⟨δ₀, hδ₀, hδN⟩ := isCompact_spindle.exists_cthickening_subset_open hN hNs
  obtain ⟨δ, hδ, hδ₁, hδκ, hδ₂⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ κ ∧ δ ≤ 1 / 16 :=
    ⟨min δ₀ (min κ (1 / 16)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε₀, hε₀, hεM⟩ := ((isCompact_Icc (a := 1 / 2 + δ) (b := 3 / 4 - δ)).image
    continuous_axisPoint).exists_cthickening_subset_open (hN.inter hM) (by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ Ioo (1 / 2 : ℝ) (3 / 4) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨hNs (.inl (.inr ⟨z, Ioo_subset_Icc_self hz', rfl⟩)), hMs z hz'⟩)
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ 1 / 2 :=
    ⟨min ε₀ (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  let T (z : ℝ) : ℝ :=
    Real.smoothTransition ((z - 1 / 2) / δ) * Real.smoothTransition ((3 / 4 - z) / δ)
  have hT₀ (z : ℝ) : 0 ≤ T z :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hT₁ (z : ℝ) : T z ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hT : ContDiff ℝ ∞ T := by
    refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_) <;>
      fun_prop
  have hTp {z : ℝ} (hz : z ∈ Ioo (1 / 2) (3 / 4)) : 0 < T z :=
    mul_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hz.1) hδ))
      (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hz.2) hδ))
  have hTn {z : ℝ} (hz : z ∉ Ioo (1 / 2) (3 / 4)) : T z = 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hδ.le)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hδ.le))
  have hTo {z : ℝ} (hz : z ∈ Icc (1 / 2 + δ) (3 / 4 - δ)) : T z = 1 := by
    have h₁ : 1 ≤ (z - 1 / 2) / δ := (one_le_div hδ).2 (by linarith [hz.1])
    have h₂ : 1 ≤ (3 / 4 - z) / δ := (one_le_div hδ).2 (by linarith [hz.2])
    simp only [T, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂,
      mul_one]
  refine ⟨fun z => 1 - (1 - ε) * T z, contDiff_const.sub (contDiff_const.mul hT), fun z => ?_,
    fun z hz => by simp [hTn hz], ?_⟩
  · nlinarith [hT₀ z, hT₁ z]
  rintro ⟨x, y, z⟩ ⟨⟨hx₀, hy₀, hz₀⟩, hx₁, hy₁, hz₁⟩
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at hx₀ hy₀ hz₀ hx₁ hy₁ hz₁
  by_cases hz : z ∈ Ioo (1 / 2) (3 / 4)
  swap
  · have e : narrow (fun z => 1 - (1 - ε) * T z) id (x, y, z) = (x, y, z) := by
      simp [narrow, hTn hz]
    rw [e]
    refine ⟨hNs ?_, fun h => absurd h hz⟩
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · exact .inl (.inl ⟨⟨hx₀, hy₀, hz₀⟩, hx₁, hy₁, hz⟩)
    · exact .inr ⟨⟨hx₀, hy₀, hz⟩, hx₁, hy₁, hz₁⟩
  by_cases hz' : z ∈ Icc (1 / 2 + δ) (3 / 4 - δ)
  · have : narrow (fun z => 1 - (1 - ε) * T z) id (x, y, z) ∈ N ∩ M := by
      refine hεM (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨z, hz', rfl⟩ ?_)
      have h {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : |ε * (x - 1 / 2)| ≤ ε₀ := by
        rw [abs_mul, abs_of_pos hε]
        have : |x - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le ?_ (max_le ?_ ?_)
      · simpa [narrow, axisPoint, hTo hz', Real.dist_eq] using h hx₀ hx₁
      · simpa [narrow, axisPoint, hTo hz', Real.dist_eq] using h hy₀ hy₁
      · simpa [narrow, axisPoint] using hε₀.le
    exact ⟨this.1, fun _ => .inl this.2⟩
  · have h₀ : 0 < 1 - (1 - ε) * T z := by nlinarith [hT₀ z, hT₁ z]
    have h₁ : 1 - (1 - ε) * T z < 1 := by nlinarith [hTp hz]
    have h {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
        1 / 2 + (1 - (1 - ε) * T z) * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> nlinarith
    rw [mem_Icc, not_and_or, not_le, not_le] at hz'
    refine ⟨hδN ?_, fun _ => .inr ⟨h hx₀ hx₁, h hy₀ hy₁,
      hz'.imp (fun h => by dsimp only; linarith) fun h => by dsimp only; linarith⟩⟩
    rcases hz' with hz' | hz'
    · refine Metric.mem_cthickening_of_dist_le _ (1 / 2 + (1 - (1 - ε) * T z) * (x - 1 / 2),
        1 / 2 + (1 - (1 - ε) * T z) * (y - 1 / 2), 1 / 2) _ _ (.inl (.inl ?_)) ?_
      · exact ⟨⟨(h hx₀ hx₁).1.le, (h hy₀ hy₁).1.le, by norm_num⟩, (h hx₀ hx₁).2.le,
          (h hy₀ hy₁).2.le, le_rfl⟩
      · simp only [narrow, Prod.dist_eq, dist_self, id, Real.dist_eq]
        refine max_le hδ₀.le (max_le hδ₀.le (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [hz.1]
    · refine Metric.mem_cthickening_of_dist_le _ (1 / 2 + (1 - (1 - ε) * T z) * (x - 1 / 2),
        1 / 2 + (1 - (1 - ε) * T z) * (y - 1 / 2), 3 / 4) _ _ (.inr ?_) ?_
      · exact ⟨⟨(h hx₀ hx₁).1.le, (h hy₀ hy₁).1.le, le_rfl⟩, (h hx₀ hx₁).2.le,
          (h hy₀ hy₁).2.le, by norm_num⟩
      · simp only [narrow, Prod.dist_eq, dist_self, id, Real.dist_eq]
        refine max_le hδ₀.le (max_le hδ₀.le (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [hz.2]

/-- The charts `A` and `B` are joined along the curve between them. -/
theorem exists_tubeFrame {UA UB : Set (ℝ × ℝ × ℝ)} {A B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ}
    (hη : 0 < η) (hA : IsChartInto O (Icc 0 1) UA A) (hB : IsChartInto O (Icc 0 1) UB B)
    (hc : ContDiff ℝ ∞ c) (hn : ContDiff ℝ ∞ n)
    (hi : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 4), LinearIndependent ℝ ![deriv c z, n z])
    (hcA : ∀ z ∈ Icc 0 (1 / 2 + η), c z = A (axisPoint (2 * z)) ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ A (axisPoint (2 * z)) (1, 0, 0) = b • n z + e • deriv c z)
    (hcB : ∀ z ∈ Icc (3 / 4 - η) 1, c z = B (axisPoint (4 * z - 3)) ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ B (axisPoint (4 * z - 3)) (1, 0, 0) = b • n z + e • deriv c z) :
    ∃ Φ, ∃ κ > (0 : ℝ), κ ≤ η / 4 ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 1 / 2 + κ → Φ p = A (narrow 1 (2 * ·) p)) ∧
      (∀ p : ℝ × ℝ × ℝ, 3 / 4 - κ ≤ p.2.2 → Φ p = B (narrow 1 (4 * · - 3) p)) ∧
      ∀ z ∈ Icc (1 / 2) (3 / 4), IsFrameAt c n Φ z := by
  obtain ⟨κ, hκ, hκη, hκ₁, hκA, hκB⟩ : ∃ κ > (0 : ℝ), κ ≤ η / 4 ∧ κ ≤ 1 / 16 ∧
      (∀ z ∈ Icc (1 / 2) (1 / 2 + 2 * κ), axisPoint (2 * z) ∈ UA) ∧
      ∀ z ∈ Icc (3 / 4 - 2 * κ) (3 / 4), axisPoint (4 * z - 3) ∈ UB := by
    have h₁ : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), axisPoint (2 * z) ∈ UA :=
      (hA.1.preimage (continuous_axisPoint.comp (continuous_const.mul continuous_id))).mem_nhds
        (hA.2.1 (by norm_num [axisPoint, Prod.le_def]))
    have h₂ : ∀ᶠ z in 𝓝 (3 / 4 : ℝ), axisPoint (4 * z - 3) ∈ UB :=
      (hB.1.preimage (continuous_axisPoint.comp ((continuous_const.mul continuous_id).sub
        continuous_const))).mem_nhds (hB.2.1 (by norm_num [axisPoint, Prod.le_def]))
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h₁
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h₂
    refine ⟨min (min (η / 4) (1 / 16)) (min (r₁ / 2) (r₂ / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      fun z hz => h₁ ?_, fun z hz => h₂ ?_⟩
    · have : min (min (η / 4) (1 / 16)) (min (r₁ / 2) (r₂ / 2)) ≤ r₁ / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    · have : min (min (η / 4) (1 / 16)) (min (r₁ / 2) (r₂ / 2)) ≤ r₂ / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1, hz.2]
  have hfA (z : ℝ) (hz : z ∈ Icc (1 / 2) (1 / 2 + 2 * κ)) :
      IsFrameAt c n (A ∘ narrow 1 (2 * ·)) z := by
    have hz' : Icc 0 (1 / 2 + η) ∈ 𝓝 z :=
      Icc_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
    refine .of_isChartInto hA (by fun_prop) ?_ (hκA z hz)
      (eventually_of_mem hz' fun t ht => (hcA t ht).1)
      (hcA z (mem_of_mem_nhds hz')).2
    simp
  have hfB (z : ℝ) (hz : z ∈ Icc (3 / 4 - 2 * κ) (3 / 4)) :
      IsFrameAt c n (B ∘ narrow 1 (4 * · - 3)) z := by
    have hz' : Icc (3 / 4 - η) 1 ∈ 𝓝 z :=
      Icc_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
    refine .of_isChartInto hB (by fun_prop) ?_ (hκB z hz)
      (eventually_of_mem hz' fun t ht => (hcB t ht).1)
      (hcB z (mem_of_mem_nhds hz')).2
    simp
  obtain ⟨Φ₁, h₁, -, h₁'⟩ := exists_joined_frame (a := 1 / 2) (u := 1 / 2 + κ) (v := 1 / 2 + 2 * κ)
    (b := 3 / 4) (by linarith) hfA fun z hz =>
      isFrameAt_framedColumn hc hn (hi z ⟨by linarith [hz.1], hz.2⟩)
  obtain ⟨Φ₂, h₂, h₃, h₂'⟩ := exists_joined_frame (a := 1 / 2) (u := 3 / 4 - 2 * κ)
    (v := 3 / 4 - κ) (b := 3 / 4) (by linarith) (fun z hz => h₁' z ⟨hz.1, by linarith [hz.2]⟩) hfB
  exact ⟨Φ₂, κ, hκ, hκη, fun p hp => (h₂ p (by linarith)).trans (h₁ p hp), h₃, h₂'⟩

end TubeChart

open TubeChart

/-- **A tube between two boxes.**  The charts `A` and `B` are continued along a framed curve from
the top of the first to the bottom of the second to one chart of the unit cube, whose lower half is
`A` and whose upper quarter is `B`.  Between them it lies in a given neighbourhood of the curve. -/
theorem exists_tubeChart {O V UA UB : Set (ℝ × ℝ × ℝ)} {A B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {c n : ℝ → ℝ × ℝ × ℝ} {η : ℝ} (hη : 0 < η) (hO : IsOpen O) (hA : IsChartInto O (Icc 0 1) UA A)
    (hB : IsChartInto O (Icc 0 1) UB B) (hc : ContDiff ℝ ∞ c) (hn : ContDiff ℝ ∞ n)
    (hi : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 4), LinearIndependent ℝ ![deriv c z, n z])
    (hinj : InjOn c (Ioo (1 / 2) (3 / 4)))
    (hcA : ∀ z ∈ Icc 0 (1 / 2 + η), c z = A (1 / 2, 1 / 2, 2 * z) ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ A (1 / 2, 1 / 2, 2 * z) (1, 0, 0) = b • n z + e • deriv c z)
    (hcB : ∀ z ∈ Icc (3 / 4 - η) 1, c z = B (1 / 2, 1 / 2, 4 * z - 3) ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ B (1 / 2, 1 / 2, 4 * z - 3) (1, 0, 0) = b • n z + e • deriv c z)
    (hV : IsOpen V) (hVO : V ⊆ O) (hcV : ∀ z ∈ Ioo (1 / 2 : ℝ) (3 / 4), c z ∈ V)
    (hAV : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo 1 (1 + η), A (x, y, z) ∈ V)
    (hBV : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (-η) 0, B (x, y, z) ∈ V)
    (hAB : Disjoint (A '' Icc 0 1) (B '' Icc 0 1)) (hVA : Disjoint V (A '' Icc 0 1))
    (hVB : Disjoint V (B '' Icc 0 1)) :
    ∃ K U, IsChartInto O (Icc 0 1) U K ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, K (squeeze false p) = A p ∧
        K (squeeze true (squeeze true p)) = B p) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2.2 ∈ Ioo (1 / 2) (3 / 4) → K p ∈ V) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, K (1 / 2, 1 / 2, z) = c z ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
        fderiv ℝ K (1 / 2, 1 / 2, z) (1, 0, 0) = b • n z + e • deriv c z := by
  obtain ⟨Φ, κ, hκ, hκη, hΦA, hΦB, hΦ⟩ := exists_tubeFrame hη hA hB hc hn hi hcA hcB
  have hh : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have hlow {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1 / 2) : Φ =ᶠ[𝓝 p] A ∘ narrow 1 (2 * ·) :=
    eventually_of_mem ((isOpen_Iio.preimage hh).mem_nhds (show p.2.2 < 1 / 2 + κ by linarith))
      fun q hq => hΦA q (le_of_lt hq)
  have hup {p : ℝ × ℝ × ℝ} (hp : 3 / 4 ≤ p.2.2) : Φ =ᶠ[𝓝 p] B ∘ narrow 1 (4 * · - 3) :=
    eventually_of_mem ((isOpen_Ioi.preimage hh).mem_nhds (show 3 / 4 - κ < p.2.2 by linarith))
      fun q hq => hΦB q (le_of_lt hq)
  have hA' {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 (1, 1, 1 / 2)) : narrow 1 (2 * ·) p ∈ Icc 0 1 := by
    obtain ⟨x, y, z⟩ := p
    simp only [narrow, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
      Prod.snd_one, Pi.one_apply] at hp ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have hB' {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0, 0, 3 / 4) 1) : narrow 1 (4 * · - 3) p ∈ Icc 0 1 := by
    obtain ⟨x, y, z⟩ := p
    simp only [narrow, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
      Prod.snd_one, Pi.one_apply] at hp ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have hreg : ∀ p ∈ spindle, IsRegularAt Φ p := by
    rintro p ((hp | ⟨z, hz, rfl⟩) | hp)
    · exact ((IsRegularAt.of_isChartInto hA (hA.2.1 (hA' hp))).comp
        (isRegularAt_narrow contDiff_const (by fun_prop) one_pos (by simp))).congr (hlow hp.2.2.2)
    · exact (hΦ z hz).toIsRegularAt
    · exact ((IsRegularAt.of_isChartInto hB (hB.2.1 (hB' hp))).comp
        (isRegularAt_narrow contDiff_const (by fun_prop) one_pos (by simp))).congr (hup hp.1.2.2)
  have hlA {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 (1, 1, 1 / 2)) : Φ p = A (narrow 1 (2 * ·) p) :=
    (hlow (Prod.le_def.1 (Prod.le_def.1 hp.2).2).2).self_of_nhds
  have huB {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0, 0, 3 / 4) 1) : Φ p = B (narrow 1 (4 * · - 3) p) :=
    (hup (Prod.le_def.1 (Prod.le_def.1 hp.1).2).2).self_of_nhds
  have hmid {z : ℝ} (hz : z ∈ Icc (1 / 2) (3 / 4)) : Φ (axisPoint z) = c z :=
    (hΦ z hz).axis.self_of_nhds
  have hcases : ∀ p ∈ spindle, p ∈ Icc 0 (1, 1, 1 / 2) ∨ p ∈ Icc (0, 0, 3 / 4) 1 ∨
      ∃ z ∈ Ioo (1 / 2) (3 / 4), p = axisPoint z := by
    rintro p ((hp | ⟨z, hz, rfl⟩) | hp)
    · exact .inl hp
    · rcases hz.1.eq_or_lt with h | h
      · exact .inl (by norm_num [axisPoint, Prod.le_def, ← h])
      rcases hz.2.eq_or_lt with h' | h'
      · exact .inr (.inl (by norm_num [axisPoint, Prod.le_def, h']))
      · exact .inr (.inr ⟨z, ⟨h, h'⟩, rfl⟩)
    · exact .inr (.inl hp)
  have hinjS : InjOn Φ spindle := by
    intro p hp q hq e
    rcases hcases p hp with hp | hp | ⟨z, hz, rfl⟩ <;>
      rcases hcases q hq with hq | hq | ⟨z', hz', rfl⟩
    · rw [hlA hp, hlA hq] at e
      exact injective_narrow (by simp) (fun x y h => by simpa using h)
        (hA.2.2.2.1 (hA.2.1 (hA' hp)) (hA.2.1 (hA' hq)) e)
    · rw [hlA hp, huB hq] at e
      exact (hAB.ne_of_mem ⟨_, hA' hp, rfl⟩ ⟨_, hB' hq, rfl⟩ e).elim
    · rw [hlA hp, hmid (Ioo_subset_Icc_self hz')] at e
      exact (hVA.ne_of_mem (hcV _ hz') ⟨_, hA' hp, rfl⟩ e.symm).elim
    · rw [huB hp, hlA hq] at e
      exact (hAB.ne_of_mem ⟨_, hA' hq, rfl⟩ ⟨_, hB' hp, rfl⟩ e.symm).elim
    · rw [huB hp, huB hq] at e
      exact injective_narrow (by simp) (fun x y h => by simpa using h)
        (hB.2.2.2.1 (hB.2.1 (hB' hp)) (hB.2.1 (hB' hq)) e)
    · rw [huB hp, hmid (Ioo_subset_Icc_self hz')] at e
      exact (hVB.ne_of_mem (hcV _ hz') ⟨_, hB' hp, rfl⟩ e.symm).elim
    · rw [hlA hq, hmid (Ioo_subset_Icc_self hz)] at e
      exact (hVA.ne_of_mem (hcV _ hz) ⟨_, hA' hq, rfl⟩ e).elim
    · rw [huB hq, hmid (Ioo_subset_Icc_self hz)] at e
      exact (hVB.ne_of_mem (hcV _ hz) ⟨_, hB' hq, rfl⟩ e).elim
    · rw [hmid (Ioo_subset_Icc_self hz), hmid (Ioo_subset_Icc_self hz')] at e
      rw [hinj hz hz' e]
  have hmS : MapsTo Φ spindle O := by
    intro p hp
    rcases hcases p hp with hp | hp | ⟨z, hz, rfl⟩
    · rw [hlA hp]
      exact hA.2.2.2.2.1 (hA.2.1 (hA' hp))
    · rw [huB hp]
      exact hB.2.2.2.2.1 (hB.2.1 (hB' hp))
    · rw [hmid (Ioo_subset_Icc_self hz)]
      exact hVO (hcV z hz)
  obtain ⟨N, hN⟩ := exists_isChartInto hO isCompact_spindle hinjS hmS hreg
  obtain ⟨w, hw, hw₀, hw₁, hwN⟩ := exists_narrow_mem hN.1 (isOpen_interior (s := Φ ⁻¹' V)) hN.2.1
    (fun z hz => mem_interior_iff_mem_nhds.2
      ((hΦ z (Ioo_subset_Icc_self hz)).contDiffAt.continuousAt
        (hV.mem_nhds (by rw [hmid (Ioo_subset_Icc_self hz)]; exact hcV z hz)))) hκ
  have hwr (p : ℝ × ℝ × ℝ) : IsRegularAt (narrow w id) p :=
    isRegularAt_narrow hw contDiff_id (hw₀ _) (by simp)
  have hwc := contDiff_narrow hw contDiff_id
  have hwid {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∉ Ioo (1 / 2) (3 / 4)) : narrow w id p = p := by
    simp [narrow, hw₁ _ hp]
  refine ⟨Φ ∘ narrow w id, narrow w id ⁻¹' N, ⟨hN.1.preimage hwc.continuous,
    fun p hp => (hwN p hp).1, hN.2.2.1.comp hwc.contDiffOn fun _ h => h, fun p hp q hq e =>
      injective_narrow (fun z => (hw₀ z).ne') Function.injective_id (hN.2.2.2.1 hp hq e),
    fun p hp => hN.2.2.2.2.1 hp, fun p hp => ((IsRegularAt.of_isChartInto hN hp).comp (hwr p)).pos⟩,
    fun p hp => ⟨?_, ?_⟩, fun p hp hz => ?_, fun z hz => ?_⟩
  · obtain ⟨x, y, z⟩ := p
    have hz : z ≤ 1 := hp.2.2.2
    have h : (squeeze false (x, y, z)).2.2 ≤ 1 / 2 := by
      simp only [squeeze, level, Bool.false_eq_true, if_false]
      linarith
    rw [Function.comp_apply, hwid fun h' => h'.1.not_ge h, hΦA _ (h.trans (by linarith))]
    congr 1
    simp [narrow, squeeze, level]
    ring
  · obtain ⟨x, y, z⟩ := p
    have hz : 0 ≤ z := hp.1.2.2
    have h : 3 / 4 ≤ (squeeze true (squeeze true (x, y, z))).2.2 := by
      simp only [squeeze, level, if_true]
      linarith
    rw [Function.comp_apply, hwid fun h' => h'.2.not_ge h, hΦB _ (le_trans (by linarith) h)]
    congr 1
    simp [narrow, squeeze, level]
    ring
  · rcases (hwN p hp).2 hz with h | ⟨hx, hy, h | h⟩
    · exact interior_subset (s := Φ ⁻¹' V) h
    · rw [Function.comp_apply, hΦA (narrow w id p) (le_of_lt h)]
      have := hAV _ hx _ hy (2 * p.2.2) ⟨by linarith [hz.1], by linarith⟩
      simpa [narrow] using this
    · rw [Function.comp_apply, hΦB (narrow w id p) (le_of_lt h)]
      have := hBV _ hx _ hy (4 * p.2.2 - 3) ⟨by linarith, by linarith [hz.2]⟩
      simpa [narrow] using this
  · change (Φ ∘ narrow w id) (axisPoint z) = c z ∧ ∃ b > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ (Φ ∘ narrow w id) (axisPoint z) (1, 0, 0) = b • n z + e • deriv c z
    obtain ⟨hs, h₀, b, hb, e, h₁⟩ : axisPoint z ∈ spindle ∧ Φ (axisPoint z) = c z ∧
        ∃ b > (0 : ℝ), ∃ e : ℝ, fderiv ℝ Φ (axisPoint z) (1, 0, 0) = b • n z + e • deriv c z := by
      rcases le_total z (1 / 2) with h | h
      · have hs : axisPoint z ∈ Icc 0 (1, 1, 1 / 2) := by
          norm_num [axisPoint, Prod.le_def, hz.1]
          linarith
        have hz' := hcA z ⟨hz.1, by linarith⟩
        have hd := (IsRegularAt.of_isChartInto hA (hA.2.1 (hA' hs))).differentiableAt
        rw [hlA hs, (hlow h).fderiv_eq, fderiv_comp_narrow (by fun_prop) hd, narrow_axisPoint]
        exact ⟨.inl (.inl hs), hz'.1.symm, hz'.2⟩
      rcases le_total (3 / 4) z with h' | h'
      · have hs : axisPoint z ∈ Icc (0, 0, 3 / 4) 1 := by
          norm_num [axisPoint, Prod.le_def, hz.2]
          linarith
        have hz' := hcB z ⟨by linarith, hz.2⟩
        have hd := (IsRegularAt.of_isChartInto hB (hB.2.1 (hB' hs))).differentiableAt
        rw [huB hs, (hup h').fderiv_eq, fderiv_comp_narrow (by fun_prop) hd, narrow_axisPoint]
        exact ⟨.inr hs, hz'.1.symm, hz'.2⟩
      · exact ⟨.inl (.inr ⟨z, ⟨h, h'⟩, rfl⟩), hmid ⟨h, h'⟩, (hΦ z ⟨h, h'⟩).framing⟩
    refine ⟨by rw [Function.comp_apply, narrow_axisPoint, id, h₀], w z * b, mul_pos (hw₀ z) hb,
      w z * e, ?_⟩
    have hd : DifferentiableAt ℝ Φ (narrow w id (axisPoint z)) := by
      rw [narrow_axisPoint]
      exact (hreg _ hs).differentiableAt
    rw [fderiv_comp _ hd (hwr _).differentiableAt, ContinuousLinearMap.comp_apply,
      fderiv_narrow hw contDiff_id, narrow_axisPoint, mul_smul, mul_smul, ← smul_add, id, ← h₁,
      ← map_smul]
    simp [axisPoint]

end DefectTQFT

end
