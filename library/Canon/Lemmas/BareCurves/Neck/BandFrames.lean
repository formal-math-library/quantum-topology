/-
Frames and sections for the rotations along curves with a band.
-/
import Canon.Lemmas.BareCurves.Linear.HalfPlaneDirections
import Canon.Lemmas.BareCurves.Neck.BandNeck
import Canon.Lemmas.BareCurves.Neck.GluedFrames
import Canon.Lemmas.BareCurves.Neck.ModelSections
import Canon.Lemmas.BareCurves.Neck.NodeSigns

/-!
# Frames along curves with a band

Off the node the frames along the boundary of a curve with a band, and the section of its normal
planes, are carried from the limit curve. Over the neck they are given by their coordinates.

## Main definition

* `BareCurves.Band.frameCoordinates`: the coordinates of the frames over the neck.

## Main results

* `BareCurves.Band.Turns.exists_frame_neck`: the frames over the neck.
* `BareCurves.Band.Turns.eventually_exists_frames`: the frames along the whole boundary.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}
  {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ} {B : Band J' i t₀ u}

/-- The coordinates of the last two vectors of the frames at a band. -/
def frameCoordinates : Fin 3 → Fin 3 → ℂ :=
  ![0, ![-1, 1, 0], ![0, 0, 1]]

/-- The curves and the rotations over the neck, in coordinates. -/
theorem Turns.eventually_neck (T : B.Turns N W) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ B.neck ρ (ε ^ 2), ∃ a ∈ halfDisc ρ, ε ^ 2 < ρ * ‖a‖ ∧
      (ε ^ 2, (B.curve (ε ^ 2)).toFun q) ∈ B.region ∧
      B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q) = ![a, -(ε ^ 2 : ℝ) / a, 0] ∧
      (q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier ↔ a.im = 0) ∧
      ∀ v, chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q) (T.turn ε q v) =
        N (a / ε) (chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q) v) := by
  filter_upwards [T.turn_left, Ioo_mem_nhdsGT hρ.1] with ε hT hε q hq
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hr : ε ^ 2 ∈ Ioo 0 (ρ ^ 2) := ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le two_ne_zero⟩
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr.1, hr.2.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  obtain ⟨a, ha, har, rfl⟩ := (eventually_of_mem_neck hρB hr hq).self_of_nhds
  have haB : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans_le hρB.2⟩
  have harB := har.trans_le (mul_le_mul_of_nonneg_right hρB.2 (norm_nonneg a))
  obtain ⟨h1, h2, h3⟩ := B.chart_curve hrB haB harB
  refine ⟨a, ha, har, h2, h3, ?_, fun v => ?_⟩
  · exact (B.map_mem_boundary_iff _ hrB _ ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint
      haB).2 harB)).trans (B.isEdgeDisc_left.mem_boundary_iff a haB)
  · rw [← h1]
    exact hT a ⟨ha.1, ha.2.trans_le hρ.2⟩
      (har.trans_le (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))) v

/-- The direction of the boundary over the neck. -/
theorem Turns.eventually_direction (T : B.Turns N W) (hN : IsBandModel N W e)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 T.size) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ B.neck ρ (ε ^ 2),
      q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier → ∃ c : ℝ, 0 < c ∧
        chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q)
          (curveDeriv (E := E) (B.curve (ε ^ 2)).toFun q (EuclideanSpace.single 1 1)) =
            (c : ℂ) • bandTangent (B.chart (ε ^ 2) ((B.curve (ε ^ 2)).toFun q) 0 / ε) := by
  filter_upwards [T.eventually_neck hρ, hB, T.isBoundaryRotation, Ioo_mem_nhdsGT hρ.1]
    with ε hn hv hI hε q hq hqS
  obtain ⟨a, ha, har, h1, h2, h3, h4⟩ := hn q hq
  have h0 := h3.1 hqS
  set v := (B.curve (ε ^ 2)).toFun with hv'
  have ha0 : a ≠ 0 := norm_pos_iff.1 (pos_of_mul_pos_right ((pow_pos hε.1 2).trans har) hρ.1.le)
  have h5 : B.chart (ε ^ 2) (v q) 0 = a := by rw [h2]; rfl
  have h6 : a / ε ∈ {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} := by
    refine ⟨div_ne_zero ha0 (Complex.ofReal_ne_zero.2 hε.1.ne'), ?_⟩
    rw [Complex.div_ofReal_im, h0, zero_div]
    norm_num
  obtain ⟨c, hc⟩ := (hN.1.turn_eq_zero_iff _ h6 (chartVector (E := E) (B.chart (ε ^ 2)) (v q)
    (curveDeriv v q (EuclideanSpace.single 1 1)))).1 (by
      rw [← h4, ((hI.1.2 q _).1.2 ⟨_, rfl⟩), map_zero])
  let l : (Fin 3 → ℂ) →L[ℂ] ℂ := .proj 0
  obtain ⟨h7, h8⟩ := B.isFlatChart.hasMFDerivAt_comp hv h1 l
  have h7' : mvfderiv (𝓡∂ 2) (fun q => l (B.chart (ε ^ 2) (v q))) q = _ := h7.mfderiv
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  obtain ⟨c', hc', h9⟩ := exists_mvfderiv_eq_of_im_nonneg h7.mdifferentiableAt (r := 1)
    ((congrArg Complex.im h5).trans h0) (by
      filter_upwards [(isOpen_neck hρB ⟨pow_pos hε.1 2, pow_lt_pow_left₀ hε.2 hε.1.le
        two_ne_zero⟩).mem_nhds hq] with q' hq'
      obtain ⟨a', ha', -, -, h9, -⟩ := hn q' hq'
      rw [h9]
      exact ha'.1) (fun d => by
        rw [h7']
        exact h8 d) zero_le_one
  rw [h7'] at h9
  have h10 : c = c' := by
    refine Eq.trans ?_ h9
    refine Eq.trans ?_ (congrFun hc 0).symm
    simp [bandTangent]
  rw [h10] at hc
  refine ⟨c', hc'.lt_of_ne fun h11 => ?_, by rw [hc, h5]⟩
  rw [← h11, Complex.ofReal_zero, zero_smul] at hc
  have h12 := hv.injective q (B.isFlatChart.injective_mfderiv _ h1 (hc.trans (map_zero _).symm)
    |>.trans (map_zero _).symm)
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h12

/-- The formulas for the transport, for normal vectors. -/
private theorem add_smul_eq {z : Fin 3 → ℂ} (hz : z 0 + z 1 = 0) (w : Fin 3 → ℂ) :
    (z 0 + z 1) • w + z 1 • ![-1, 1, 0] + z 2 • ![0, 0, 1] = z ∧
      (z 0 + z 1) • w - z 0 • ![-1, 1, 0] + z 2 • ![0, 0, 1] = z := by
  rw [hz, eq_neg_of_add_eq_zero_left hz]
  constructor <;> funext k <;> fin_cases k <;> simp [eq_neg_of_add_eq_zero_left hz]

/-- Near the node transport keeps the coordinates of normal vectors. -/
theorem Turns.eventually_transport (T : B.Turns N W) {ρ δ : ℝ} (hρ : ρ ∈ Ioc 0 T.size)
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ halfDisc ρ, δ ≤ ‖a‖ → ∀ x,
      x = B.left a ∨ x = B.right a → (ε ^ 2, B.path (ε ^ 2) x) ∈ B.region ∧
      ‖B.chart (ε ^ 2) (B.path (ε ^ 2) x)‖ < ρ ∧
      (δ ≤ ‖B.chart (ε ^ 2) (B.path (ε ^ 2) x) 0‖ ∨
        ‖B.chart (ε ^ 2) (B.path (ε ^ 2) x) 0‖ * δ ≤ ε ^ 2) ∧ ∀ v,
        let z := chartVector (B.chart 0) (u.toFun x) v
        z 0 + z 1 = 0 →
          chartVector (B.chart (ε ^ 2)) (B.path (ε ^ 2) x) (T.transport ε x v) = z := by
  have h1 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => ε ^ 2 := by fun_prop
    simpa using h1.tendsto 0
  have hρB := hρ.2.trans T.size_lt.le
  filter_upwards [T.transport_left, T.transport_right, h1 (ball_mem_nhds 0 (pow_pos B.radius_pos
    2)), h1 (Iio_mem_nhds (mul_pos hρ.1 hδ))] with ε hl hr h2 h3 a ha haδ x hx
  have ha0 : a ≠ 0 := norm_pos_iff.1 (hδ.trans_le haδ)
  have h4 : ε ^ 2 < ρ * ‖a‖ := lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left haδ hρ.1.le)
  have h5 := h4.le.trans (mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg a))
  have h6 : |ε ^ 2| ≤ B.radius * ‖a‖ := by
    rw [abs_of_nonneg (sq_nonneg ε)]
    exact h4.le.trans (mul_le_mul_of_nonneg_right hρB (norm_nonneg a))
  have haB : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.trans_le hρB⟩
  have haT : a ∈ halfDisc T.size := ⟨ha.1, ha.2.trans_le hρ.2⟩
  have h7 : ‖-((ε ^ 2 : ℝ) : ℂ) / a‖ < ρ := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε),
      div_lt_iff₀ (norm_pos_iff.2 ha0)]
    exact h4
  rcases hx with rfl | rfl
  · obtain ⟨h8, h9⟩ := B.path_left _ h2 a haB h6
    refine ⟨h8, ?_, .inl (h9 ▸ haδ), fun v => ?_⟩
    · rw [h9, pi_norm_lt_iff hρ.1]
      intro k
      fin_cases k
      exacts [ha.2, h7, by simpa using hρ.1]
    · intro z hz
      exact (hl a haT ha0 h5 v).trans (add_smul_eq hz _).1
  · obtain ⟨h8, h9⟩ := B.path_right _ h2 a haB h6
    refine ⟨h8, ?_, .inr ?_, fun v => ?_⟩
    · rw [h9, pi_norm_lt_iff hρ.1]
      intro k
      fin_cases k
      exacts [h7, ha.2, by simpa using hρ.1]
    · rw [h9]
      change ‖-((ε ^ 2 : ℝ) : ℂ) / a‖ * δ ≤ ε ^ 2
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε),
        div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.2 ha0)]
      exact mul_le_mul_of_nonneg_left haδ (sq_nonneg ε)
    · intro z hz
      exact (hr a haT ha0 h5 v).trans (add_smul_eq hz _).2

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Frames along the boundary of the neck. -/
theorem Turns.exists_frame_neck (T : B.Turns N W) (hN : IsBandModel N W e)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.left 0))) :
    ∃ δ > 0, ∀ ρ ∈ Ioc 0 T.size, ρ ≤ δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ B.neck ρ (ε ^ 2),
      q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier → ∃ F : OrientedFrameBundle o,
        i F.1.1 = (B.curve (ε ^ 2)).toFun q ∧ (∃ r > 0, frameVector i F 0 =
          curveDeriv (E := E) (B.curve (ε ^ 2)).toFun q (EuclideanSpace.single 1 r)) ∧
        ∀ k ≠ 0, chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q)
          (frameVector (E := E) i F k) = frameCoordinates k := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  obtain ⟨δ, hδ, F, hF⟩ := B.isFlatChart.exists_coordinateFrames (o := o) hu.finrank_eq
    hu.isSmoothEmbedding (B.chart_left h0).1 (by simp [(B.chart_left h0).2]) hp
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  filter_upwards [T.eventually_neck hρ, T.eventually_direction hN hB hρ,
    Ioo_mem_nhdsGT (lt_min hρ.1 one_pos)] with ε hn hv hε q hq hqS
  obtain ⟨a, ha, har, h1, h2, h3, h4⟩ := hn q hq
  obtain ⟨c, hc, h5⟩ := hv q hq hqS
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = a := ⟨a.re, Complex.ext rfl (h3.1 hqS).symm⟩
  have hx : ‖(x : ℂ)‖ = |x| := by simp
  have hx0 : 0 < |x| := hx ▸ pos_of_mul_pos_right ((pow_pos hε.1 2).trans har) hρ.1.le
  let m : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![c, c * ((x / ε) ^ 2)⁻¹, 0], ![-1, 1, 0], ![0, 0, 1]]
  let z : Fin 3 → ℝ := ![x, -ε ^ 2 / x, 0]
  have hm : 0 < m.det := by
    have hm : m.det = c + c * ((x / ε) ^ 2)⁻¹ := by simp [m, Matrix.det_fin_three]
    rw [hm]
    positivity
  have hz : ‖z‖ < δ := by
    refine (pi_norm_lt_iff hδ).2 fun k => ?_
    have h6 : ε ^ 2 / |x| < ρ := (div_lt_iff₀ hx0).2 (hx ▸ har)
    have h7 : |x| < δ := (hx ▸ ha.2).trans_le hρδ
    fin_cases k
    · simpa [z] using h7
    · simpa [z, abs_div] using h6.trans_le hρδ
    · simpa [z] using hδ
  have hε' : |ε ^ 2| < δ := by
    rw [abs_of_nonneg (sq_nonneg ε)]
    nlinarith [hε.1, hε.2.trans_le (min_le_left ρ 1), hε.2.trans_le (min_le_right ρ 1)]
  obtain ⟨h6, h7, h8⟩ := hF ⟨(ε ^ 2, z, m), hε', hz, hm⟩
  have h9 : i (F ⟨(ε ^ 2, z, m), hε', hz, hm⟩).1.1 = (B.curve (ε ^ 2)).toFun q :=
    B.isFlatChart.injOn _ h6 h1 (by
      rw [h7, h2]
      funext k
      fin_cases k <;> simp [z])
  simp only [h9] at h8
  refine ⟨_, h9, ⟨1, one_pos, ?_⟩, fun k hk => ?_⟩
  · refine B.isFlatChart.injective_mfderiv _ h1 ((h8 0).trans (Eq.trans ?_ h5.symm))
    rw [h2]
    funext k
    fin_cases k <;> simp [m, bandTangent]
  · rw [h8]
    funext j
    fin_cases k
    · exact absurd rfl hk
    all_goals fin_cases j <;> simp [m, frameCoordinates]

variable [FiniteDimensional ℝ E]

/-- Points of the neck that come from the limit curve, in the coordinate of the model. -/
private theorem half_le_norm_div_sub_I {c : ℂ} {ε δ : ℝ} (hε : ε ∈ Ioo 0 (δ / 2))
    (h : δ ≤ ‖c‖ ∨ ‖c‖ * δ ≤ ε ^ 2) : 1 / 2 ≤ ‖c / ε - Complex.I‖ := by
  have h1 : ‖c / ε‖ * ε = ‖c‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le, div_mul_cancel₀ _ hε.1.ne']
  have h2 := norm_sub_norm_le (c / ε) Complex.I
  have h3 := norm_sub_norm_le Complex.I (c / ε)
  rw [norm_sub_rev] at h3
  rw [Complex.norm_I] at h2 h3
  rcases h with h | h
  · have h4 : 2 ≤ ‖c / ε‖ := le_of_mul_le_mul_right (by linarith [hε.2]) hε.1
    linarith
  · have h4 : ‖c / ε‖ ≤ 1 / 2 := by
      have h5 : 2 * ε * ‖c / ε‖ ≤ δ * ‖c / ε‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hε.2]) (norm_nonneg _)
      have h6 := hε.1
      have h7 := mul_pos h6 h6
      rw [← h1] at h
      by_contra h8
      push Not at h8
      nlinarith
    linarith

/-- **The glued frames.** Rotations along the curves with a band are adapted to frames that are
carried from the limit curve, and have given coordinates over the neck. -/
theorem Turns.eventually_exists_frames (T : B.Turns N W) (hN : IsBandModel N W e)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o)} {n : u.carrier → E}
    (hA : IsAdaptedWith (J' t₀) u.toFun i ∅ T.limit f n)
    (hf : ∀ p, i (f p).1.1 = u.toFun p) {ρ δ : ℝ} (hρ : ρ ∈ Ioc 0 T.size)
    (hδ : δ ∈ Ioo 0 ρ) (hs : ∀ p ∈ B.parts (ball 0 ρ),
      chartVector (B.chart 0) (u.toFun p) (n p) = ![-1, 1, -Complex.I] ∧ ∀ h, ∀ k ≠ 0,
        chartVector (E := E) (B.chart 0) (u.toFun p) (frameVector i (f ⟨p, h⟩) k) =
          frameCoordinates k)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ B.neck ρ (ε ^ 2),
      q ∈ (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier → ∃ F : OrientedFrameBundle o,
        i F.1.1 = (B.curve (ε ^ 2)).toFun q ∧ (∃ r > 0, frameVector i F 0 =
          curveDeriv (E := E) (B.curve (ε ^ 2)).toFun q (EuclideanSpace.single 1 r)) ∧
        ∀ k ≠ 0, chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q)
          (frameVector (E := E) i F k) = frameCoordinates k)
    (hF' : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p : (𝓡∂ 2).boundary u.carrier, p.1 ∈ (B.parts (ball 0 δ))ᶜ →
      ∃ F : OrientedFrameBundle o, i F.1.1 = B.path (ε ^ 2) p ∧ (∃ r > 0, frameVector i F 0 =
        curveDeriv (E := E) (B.path (ε ^ 2)) p (EuclideanSpace.single 1 r)) ∧
          ∀ k ≠ 0, frameVector i F k = T.transport ε p (frameVector i (f p) k)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (g : C((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier,
        OrientedFrameBundle o)) (n' : (B.curve (ε ^ 2)).carrier → E),
      (∀ p, i (g p).1.1 = (B.curve (ε ^ 2)).toFun p ∧ ∃ r > 0, frameVector i (g p) 0 =
        curveDeriv (E := E) (B.curve (ε ^ 2)).toFun p (EuclideanSpace.single 1 r)) ∧
      IsAdaptedWith (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun i ∅ (T.turn ε) g n' ∧
      (∀ x ∈ (B.parts (ball 0 δ))ᶜ, ∀ hx hx', i (g ⟨B.map (ε ^ 2) x, hx'⟩).1.1 = B.path (ε ^ 2) x ∧
        ∀ k ≠ 0, frameVector i (g ⟨B.map (ε ^ 2) x, hx'⟩) k =
          T.transport ε x (frameVector i (f ⟨x, hx⟩) k)) ∧
      ∀ q : (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier, q.1 ∈ B.neck ρ (ε ^ 2) → ∀ k ≠ 0,
        chartVector (B.chart (ε ^ 2)) ((B.curve (ε ^ 2)).toFun q) (frameVector (E := E) i (g q) k) =
          frameCoordinates k := by
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hi := hu.isSmoothEmbedding
  obtain ⟨ψ, hψ⟩ := T.exists_isCommonPart hu hB (δ := δ) ⟨hδ.1, hδ.2.trans_le hρB.2⟩
  filter_upwards [hψ, hB, hF, nhdsWithin_le_nhds hF', T.eventually_neck hρ,
    nhdsWithin_le_nhds (T.eventually_transport hρ hδ.1), Ioo_mem_nhdsGT (half_pos hδ.1)]
    with ε hC hv hF hF' hn hT hε
  have hr : ε ^ 2 ∈ Ioo 0 (δ ^ 2) := ⟨pow_pos hε.1 2, pow_lt_pow_left₀ (hε.2.trans
    (half_lt_self hδ.1)) hε.1.le two_ne_zero⟩
  have hrρ : ε ^ 2 ∈ Ioo 0 (ρ ^ 2) := ⟨hr.1, hr.2.trans (pow_lt_pow_left₀ hδ.2 hδ.1.le two_ne_zero)⟩
  have hrB : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨hr.1, hrρ.2.trans_le (pow_le_pow_left₀ hρ.1.le hρB.2 2)⟩
  set v := (B.curve (ε ^ 2)).toFun with hv'
  set K := (B.parts (ball 0 δ))ᶜ with hK
  have hKo : K ⊆ offDiscs B.radius (ε ^ 2) B.left B.right := fun x hx a ha har =>
    (B.notMem_parts_iff (hδ.2.le.trans hρB.2)).1 hx a ⟨ha.1, by nlinarith [hr.2, hδ.1, hδ.2, hρB.2]⟩
  have hvK (x) (hx : x ∈ K) : v (B.map (ε ^ 2) x) = B.path (ε ^ 2) x :=
    B.curve_map _ hrB x (hKo hx)
  have hinv (q) (hq : q ∈ B.neck ρ (ε ^ 2)) :
      (chartVector (E := E) (B.chart (ε ^ 2)) (v q)).IsInvertible := by
    obtain ⟨-, -, -, h1, -⟩ := hn q hq
    exact B.isFlatChart.isInvertible_chartVector hu.finrank_eq h1
  -- transport over the part of the neck that comes from the limit curve
  have hTK (x) (hx : x ∈ K) (hxn : B.map (ε ^ 2) x ∈ B.neck ρ (ε ^ 2)) :
      x ∈ B.parts (ball 0 ρ) ∧ ∀ w {z : Fin 3 → ℂ},
        chartVector (E := E) (B.chart 0) (u.toFun x) w = z → z 0 + z 1 = 0 →
          chartVector (E := E) (B.chart (ε ^ 2)) (v (B.map (ε ^ 2) x)) (T.transport ε x w) = z := by
    obtain ⟨a, ha, haδ, hxa⟩ := exists_of_map_mem_neck hx hxn
    refine ⟨?_, ?_⟩
    · rw [B.parts_ball hρB.2]
      exact hxa.imp (fun h => ⟨a, ha, h.symm⟩) fun h => ⟨a, ha, h.symm⟩
    · rintro w z rfl hz
      rw [hvK x hx]
      exact (hT a ha haδ x hxa).2.2.2 w hz
  have hw (k : Fin 3) (hk : k ≠ 0) : ∃ w : (B.curve (ε ^ 2)).carrier → E, (∀ x ∈ K, ∀ hx,
      w (B.map (ε ^ 2) x) = T.transport ε x (frameVector i (f ⟨x, hx⟩) k)) ∧
      ∀ q ∈ B.neck ρ (ε ^ 2),
        w q = (chartVector (E := E) (B.chart (ε ^ 2)) (v q)).inverse (frameCoordinates k) := by
    let F : u.carrier → E := Function.extend Subtype.val (fun p => frameVector i (f p) k) 0
    have hF (p) (hp) : F p = frameVector i (f ⟨p, hp⟩) k :=
      Subtype.val_injective.extend_apply _ _ (⟨p, hp⟩ : (𝓡∂ 2).boundary u.carrier)
    obtain ⟨w, h1, h2⟩ := hC.exists_field hinv (Q := K ∩ (𝓡∂ 2).boundary u.carrier)
      inter_subset_left (w := F) (c := fun _ => frameCoordinates k) fun x hx hxn => by
        obtain ⟨h1, h2⟩ := hTK x hx.1 hxn
        refine h2 _ (by rw [hF _ hx.2]; exact (hs x h1).2 hx.2 k hk) ?_
        fin_cases k
        · exact absurd rfl hk
        all_goals simp [frameCoordinates]
    exact ⟨w, fun x hx hxS => (h1 x ⟨hx, hxS⟩).trans (by rw [hF]), h2⟩
  obtain ⟨w₁, h11, h12⟩ := hw 1 (by simp)
  obtain ⟨w₂, h21, h22⟩ := hw 2 (by simp)
  -- the section
  let κ (q : (B.curve (ε ^ 2)).carrier) : ℂ := B.chart (ε ^ 2) (v q) 0 / ε
  have hκ (q) (hq : q ∈ B.neck ρ (ε ^ 2)) : κ q ∈ {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} := by
    obtain ⟨a, ha, har, -, h2, -⟩ := hn q hq
    have ha0 := norm_pos_iff.1 (pos_of_mul_pos_right (hr.1.trans har) hρ.1.le)
    have h3 : κ q = a / ε := by simp [κ, h2]
    rw [h3]
    refine ⟨div_ne_zero ha0 (Complex.ofReal_ne_zero.2 hε.1.ne'), ?_⟩
    rw [Complex.div_ofReal_im]
    exact lt_of_lt_of_le (by norm_num) (div_nonneg ha.1 hε.1.le)
  obtain ⟨n', hn1, hn2⟩ := hC.exists_field hinv (Q := K) subset_rfl (w := n)
    (c := fun q => e (κ q)) fun x hx hxn => by
      obtain ⟨h1, h2⟩ := hTK x hx hxn
      refine (h2 _ (hs x h1).1 (by simp)).trans (hN.2 _ (hκ _ hxn).1 (hκ _ hxn).2 ?_).2.2.2.symm
      obtain ⟨a, ha, haδ, hxa⟩ := exists_of_map_mem_neck hx hxn
      have h3 := (hT a ha haδ x hxa).2.2.1
      rw [← hvK x hx] at h3
      exact half_le_norm_div_sub_I hε h3
  -- the frames
  have hAK (q) (hq : q ∉ B.neck ρ (ε ^ 2)) := exists_map_eq_of_notMem_neck hρB hδ hq
  have hcont {k : Fin 3} {w : (B.curve (ε ^ 2)).carrier → E} (h1 : ∀ x ∈ K, ∀ hx,
      w (B.map (ε ^ 2) x) = T.transport ε x (frameVector i (f ⟨x, hx⟩) k))
      (h2 : ∀ q ∈ B.neck ρ (ε ^ 2),
        w q = (chartVector (E := E) (B.chart (ε ^ 2)) (v q)).inverse (frameCoordinates k)) :
      ContinuousOn (fun q => (⟨v q, w q⟩ : TangentBundle 𝓘(ℝ, E) X))
        ((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) := by
    refine hC.continuousOn_frameVector hi.contMDiff hu.contMDiff hf hAK h1 fun q hq => ?_
    obtain ⟨-, -, -, h3, -⟩ := hn q hq
    refine (B.isFlatChart.contMDiffAt_inverse h3 hu.finrank_eq (hv.contMDiff q)
      (z := fun _ => frameCoordinates k) contMDiffAt_const).continuousAt.congr ?_
    filter_upwards [(isOpen_neck hρB hrρ).mem_nhds hq] with q' hq'
    rw [h2 q' hq']
  obtain ⟨g, hg⟩ := exists_frames_of_fields (o := o) hi hv.contMDiff (hcont h11 h12)
    (hcont h21 h22) fun q hqS => by
      by_cases hq : q ∈ B.neck ρ (ε ^ 2)
      · obtain ⟨F, h1, h2, h3⟩ := hF q hq hqS
        refine ⟨F, h1, h2, ?_, ?_⟩
        · rw [h12 q hq, ← h3 1 (by simp), (hinv q hq).inverse_apply_self]
        · rw [h22 q hq, ← h3 2 (by simp), (hinv q hq).inverse_apply_self]
      · obtain ⟨x, hx, rfl⟩ := hAK q hq
        have hxK := interior_subset hx
        have hxS := (hC.mem_boundary_iff x hxK).1 hqS
        obtain ⟨F, h1, ⟨r, hr, h2⟩, h3⟩ := hF' ⟨x, hxS⟩ hxK
        obtain ⟨r', hr', h4⟩ := exists_curveDeriv_single_eq
          ((hC.contMDiffAt_map x hxK).mdifferentiableAt (by simp))
          (B.preservesAt_map _ hrB x (hKo hxK)) hqS ((hv.contMDiff _).mdifferentiableAt (by simp))
          (by filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy using hvK y hy) hr
        exact ⟨F, h1.trans (hvK x hxK).symm, ⟨r', hr', h2.trans h4⟩,
          (h3 1 (by simp)).trans (h11 x hxK hxS).symm, (h3 2 (by simp)).trans (h21 x hxK hxS).symm⟩
  have hg' (x) (hx : x ∈ K) (hxS) (hxS') (k : Fin 3) (hk : k ≠ 0) :
      frameVector i (g ⟨B.map (ε ^ 2) x, hxS'⟩) k =
        T.transport ε x (frameVector i (f ⟨x, hxS⟩) k) := by
    fin_cases k
    exacts [absurd rfl hk, (hg _).2.1.trans (h11 x hx hxS), (hg _).2.2.trans (h21 x hx hxS)]
  have hgn (q : (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier) (hq : q.1 ∈ B.neck ρ (ε ^ 2)) (k : Fin 3)
      (hk : k ≠ 0) : chartVector (E := E) (B.chart (ε ^ 2)) (v q) (frameVector i (g q) k) =
        frameCoordinates k := by
    fin_cases k
    · exact absurd rfl hk
    · exact (congrArg _ ((hg q).2.1.trans (h12 q hq))).trans ((hinv q hq).self_apply_inverse _)
    · exact (congrArg _ ((hg q).2.2.trans (h22 q hq))).trans ((hinv q hq).self_apply_inverse _)
  have hΩ : IsOpen {s : ℂ | s ≠ 0 ∧ -1 / 2 < s.im} :=
    isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsec (q) (hq : q ∈ B.neck ρ (ε ^ 2)) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨v q, n' q⟩ : TangentBundle 𝓘(ℝ, E) X)) q ∧ n' q ≠ 0 ∧
        T.turn ε q (n' q) = structureAt (J' (B.time (ε ^ 2))) (v q) (n' q) := by
    obtain ⟨a, -, -, h1, h2, -, h3⟩ := hn q hq
    have h4 := contMDiffAt_pi_space.1 ((B.isFlatChart.contMDiffAt h1).comp q (hv.contMDiff q)) 0
    refine IsTurnModel.isAdapted_section B.isFlatChart hN.1 hΩ hu.finrank_eq (hv.contMDiff q) h1
      (κ := κ) ((contDiff_id.div_const (ε : ℂ)).contMDiff.contMDiffAt.comp q h4) (hκ q hq)
      (fun w => ?_) ?_
    · rw [h3, show κ q = a / ε by simp [κ, h2]]
    · filter_upwards [(isOpen_neck hρB hrρ).mem_nhds hq] with q' hq' using hn2 q' hq'
  refine ⟨g, n', fun p => (hg p).1, hC.isAdaptedWith hA (B.isOpen_parts isOpen_ball).isClosed_compl
    (empty_disjoint K) (fun x hx => mem_interior_or_mem_neck hρB hδ hr hx) hAK
    (fun q hq => not_disjoint_of_mem_neck hρB hrρ hq) hn1 (fun x hx hxS hxS' =>
      ⟨hg' x hx hxS hxS' 1 (by simp), hg' x hx hxS hxS' 2 (by simp)⟩) (fun q hq => (hsec q hq).1)
    (fun q hq => (hsec q hq).2) fun q hq => ?_, fun x hx hxS hxS' =>
      ⟨(hg _).1.1.trans (hvK x hx), hg' x hx hxS hxS'⟩, hgn⟩
  obtain ⟨a, -, -, h1, h2, h3, h4⟩ := hn q hq
  have h5 : κ q = a / ε := by simp [κ, h2]
  have h6 : (κ q).im = 0 := by rw [h5, Complex.div_ofReal_im, h3.1 q.2, zero_div]
  obtain ⟨h7, h8, -, h9⟩ := hN.2 (κ q) (hκ q hq).1 (hκ q hq).2 (by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, h6, Complex.I_im]
    norm_num)
  have h10 : N (κ q) ![0, 0, 1] = -![-1, 1, 0] := h8.trans (by simp)
  have h11' : frameCoordinates 1 = ![-1, 1, 0] := rfl
  have h12' : frameCoordinates 2 = ![0, 0, 1] := rfl
  refine B.isFlatChart.isAdapted_frame h1 (s := κ q) (fun w => by rw [h4, h5]) ?_ ?_
  · rw [hgn q hq 1 (by simp), hgn q hq 2 (by simp), h11', h12', h10, map_neg, neg_neg]
  · rw [hgn q hq 1 (by simp), hgn q hq 2 (by simp), h11', h12', hn2 q hq,
      (hinv q hq).self_apply_inverse, h9, map_sub, map_smul, h7, h10, map_sub, map_smul, h10,
      map_neg, h7]
    simp

end BareCurves.Band
