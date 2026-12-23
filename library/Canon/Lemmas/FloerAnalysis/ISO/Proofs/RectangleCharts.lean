/-
A chart over an embedded convex region and the directions of graphs in it.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth

/-!
# Charts and directions over convex regions

An injectively mapped compact convex region of the plane has an inner part inside one chart of
the surface.  Read in such a chart, the lines of given slope through the points of a positively
mapped convex region have continuous arguments that increase with the slope by less than a half
turn.

## Main results

* `FloerAnalysis.Isotopy.exists_chart_of_injOn`: the chart.
* `FloerAnalysis.Isotopy.exists_frame_of_contDiffOn`, `exists_frame`, `exists_directions`: the
  arguments.
* `FloerAnalysis.Isotopy.chartVelocity_of_graph`: the direction of a graph.
-/

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The inner image of a disc chart is the domain of a chart of the maximal atlas. -/
theorem exists_chart_of_discChart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (C : NICE.DiscChart S) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, φ.source = C.param '' ball 0 1 := by
  let φ : OpenPartialHomeomorph S ℂ :=
    { toFun := C.coord
      invFun := C.param
      source := C.param '' ball 0 1
      target := ball 0 1
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        rwa [C.coord_param z (ball_subset_closedBall hz)]
      map_target' := fun z hz => mem_image_of_mem _ hz
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [C.coord_param z (ball_subset_closedBall hz)]
      right_inv' := fun z hz => C.coord_param z (ball_subset_closedBall hz)
      open_source := C.isOpen_image
      open_target := isOpen_ball
      continuousOn_toFun := C.mdifferentiableOn_coord.continuousOn
      continuousOn_invFun := C.continuous_param.continuousOn }
  refine ⟨φ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun x hx => ?_)
    (fun z hz => ?_), rfl⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set c := chartAt ℂ x
    have hO : IsOpen (c.target ∩ c.symm ⁻¹' (C.param '' ball 0 1)) :=
      c.isOpen_inter_preimage_symm C.isOpen_image
    have hd : DifferentiableOn ℂ (C.coord ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' (C.param '' ball 0 1)) := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1 (((C.mdifferentiableOn_coord _ hw.2).mdifferentiableAt
        (C.isOpen_image.mem_nhds hw.2)).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x)
          hw.1))).differentiableWithinAt
    have hx' : c x ∈ c.target ∩ c.symm ⁻¹' (C.param '' ball 0 1) :=
      ⟨c.map_source (mem_chart_source ℂ x), by
        rw [mem_preimage, c.left_inv (mem_chart_source ℂ x)]
        exact hx⟩
    rw [contMDiffAt_iff]
    refine ⟨φ.continuousAt hx, ?_⟩
    have h := (hd.analyticAt (hO.mem_nhds hx')).contDiffAt (n := ω)
    simp [Function.comp_def, φ, c, chartAt_self_eq, contDiffWithinAt_univ] at h ⊢
    exact h
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set c := chartAt ℂ (C.param z)
    have hO : IsOpen (ball (0 : ℂ) 1 ∩ C.param ⁻¹' c.source) :=
      isOpen_ball.inter (c.open_source.preimage C.continuous_param)
    have hd : DifferentiableOn ℂ (c ∘ C.param) (ball 0 1 ∩ C.param ⁻¹' c.source) := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
        hw.2).comp w ((C.mdifferentiableOn_param w hw.1).mdifferentiableAt
          (isOpen_ball.mem_nhds hw.1)))).differentiableWithinAt
    rw [contMDiffAt_iff]
    refine ⟨C.continuous_param.continuousAt, ?_⟩
    have h := (hd.analyticAt (hO.mem_nhds ⟨hz, mem_chart_source ℂ _⟩)).contDiffAt (n := ω)
    simp [Function.comp_def, φ, c, chartAt_self_eq, contDiffWithinAt_univ] at h ⊢
    exact h

/-- **A chart over a convex region.**  A compact convex region of the plane, mapped injectively
and continuously into a connected surface, has its inner part in one chart. -/
theorem exists_chart_of_injOn {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [PreconnectedSpace S] {G : ℝ × ℝ → S} {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) (hG : ContinuousOn G K) (hinj : InjOn G K) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, G '' interior K ⊆ φ.source := by
  -- the disc of the region
  set T := Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨g, hgi, hgc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hK.linear_preimage Complex.equivRealProdCLM.toLinearMap)
    (show (interior (T ⁻¹' K)).Nonempty by
      rw [← T.preimage_interior]
      obtain ⟨p, hp⟩ := hne
      exact ⟨T.symm p, by simpa using hp⟩)
    (T.isCompact_preimage.2 hKc).isBounded
  change g '' interior (T ⁻¹' K) = ball 0 1 at hgi
  change g '' closure (T ⁻¹' K) = closedBall 0 1 at hgc
  rw [(T.isCompact_preimage.2 hKc).isClosed.closure_eq] at hgc
  rw [← T.preimage_interior] at hgi
  set e : ℂ → S := fun z => G (T (g.symm z))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, T (g.symm z) ∈ K := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hgc.symm ▸ hz
    simpa using hw
  have he : ContinuousOn e (closedBall 0 1) :=
    hG.comp (T.continuous.comp g.symm.continuous).continuousOn hmem
  have hei : InjOn e (closedBall 0 1) := fun z hz w hw hzw =>
    g.symm.injective (T.injective (hinj (hmem z hz) (hmem w hw) hzw))
  obtain ⟨ho, hne'⟩ := isOpen_image_ball_and_ne_univ he hei
  obtain ⟨C, -, hCb, -⟩ := exists_discChart he hei ho hne'
  obtain ⟨φ, hφ, hsrc⟩ := exists_chart_of_discChart C
  refine ⟨φ, hφ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [hsrc, hCb.image_eq]
  refine ⟨g (T.symm p), hgi ▸ mem_image_of_mem g (by simpa using hp), by simp [e]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- In a chart of the maximal atlas a positive map of the plane is positive. -/
theorem signedArea_fderiv_pos {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {G : ℝ × ℝ → S} {p : ℝ × ℝ}
    (hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G p) (hp : G p ∈ φ.source)
    (hpos : 0 < HS.bandArea G (G p) p) :
    0 < signedArea (fderiv ℝ (fun r => φ (G r)) p (1, 0))
      (fderiv ℝ (fun r => φ (G r)) p (0, 1)) := by
  set c := chartAt ℂ (G p)
  have hc : G p ∈ c.source := mem_chart_source ℂ (G p)
  obtain ⟨hd, hk⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G p)) hφ hc hp
  set k := deriv (φ ∘ c.symm) (c (G p))
  have hΓ : DifferentiableAt ℝ (fun r => c (G r)) p :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas (G p)) hc).comp p hG)).differentiableAt one_ne_zero
  have hd' : HasFDerivAt (fun r => φ (G r)) (k • fderiv ℝ (fun r => c (G r)) p) p := by
    refine (((hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p hΓ.hasFDerivAt).congr_fderiv
      (by ext <;> simp [mul_comm, k, c])).congr_of_eventuallyEq ?_
    filter_upwards [hG.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)] with r hr
    simp only [Function.comp_apply]
    rw [show (chartAt ℂ (G p)).symm (c (G r)) = G r from c.left_inv hr]
  rw [hd'.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm k, mul_comm k, signedArea_mul_mul]
  exact mul_pos (Complex.normSq_pos.2 hk) hpos

/-- Two arguments, less than one and a half turns apart, of numbers with positive cross product
differ by less than a half turn. -/
theorem arg_sub_mem_of_cross {a b : ℂ} (hab : 0 < a.im * b.re - a.re * b.im)
    (hlo : -π < a.arg - b.arg) (hhi : a.arg - b.arg < 2 * π) : a.arg - b.arg ∈ Ioo 0 π := by
  have hne : a ≠ 0 ∧ b ≠ 0 := by constructor <;> rintro rfl <;> simp at hab
  have hsin : 0 < Real.sin (a.arg - b.arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hne.1, Complex.sin_arg,
      Complex.cos_arg hne.2]
    have h1 := norm_pos_iff.2 hne.1
    have h2 := norm_pos_iff.2 hne.2
    have : a.im / ‖a‖ * (b.re / ‖b‖) - a.re / ‖a‖ * (b.im / ‖b‖) =
        (a.im * b.re - a.re * b.im) / (‖a‖ * ‖b‖) := by
      field_simp
    rw [this]
    exact div_pos hab (mul_pos h1 h2)
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hlo.le)
  · by_contra h
    have h' := Real.sin_nonneg_of_nonneg_of_le_pi (x := a.arg - b.arg - π)
      (by linarith [not_lt.1 h]) (by linarith)
    rw [Real.sin_sub_pi] at h'
    linarith

/-- A number on the line `1 + ℝ ρ`, with `ρ` above the axis, is off the non-positive reals. -/
theorem one_add_mul_mem_slitPlane {ρ : ℂ} (hρ : 0 < ρ.im) (m : ℝ) :
    (1 : ℂ) + m * ρ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hm : m = 0
  · left; simp [hm]
  · right; simpa using mul_ne_zero hm hρ.ne'

/-- Two arguments of numbers on the line `1 + ℝ ρ`, with `ρ` above the axis, differ by less than
a half turn, in the order of the points. -/
theorem arg_sub_arg_mem {ρ : ℂ} (hρ : 0 < ρ.im) {m m' : ℝ} (hm : m' < m) :
    (1 + m * ρ).arg - (1 + m' * ρ).arg ∈ Ioo 0 π := by
  have him : ∀ x : ℝ, ((1 : ℂ) + x * ρ).im = x * ρ.im := fun x => by simp
  have hlt : ∀ x : ℝ, ((1 : ℂ) + x * ρ).arg < π := fun x =>
    (Complex.arg_le_pi _).lt_of_ne (Complex.slitPlane_arg_ne_pi (one_add_mul_mem_slitPlane hρ x))
  refine arg_sub_mem_of_cross ?_ ?_ (by linarith [hlt m, Complex.neg_pi_lt_arg (1 + m' * ρ)])
  · have e : ((1 : ℂ) + m * ρ).im * ((1 : ℂ) + m' * ρ).re -
        ((1 : ℂ) + m * ρ).re * ((1 : ℂ) + m' * ρ).im = (m - m') * ρ.im := by
      simp
      ring
    rw [e]
    exact mul_pos (sub_pos.2 hm) hρ
  rcases le_or_gt 0 m with h | h
  · have : 0 ≤ ((1 : ℂ) + m * ρ).arg :=
      Complex.arg_nonneg_iff.2 (by rw [him]; exact mul_nonneg h hρ.le)
    linarith [hlt m']
  · have : ((1 : ℂ) + m' * ρ).arg < 0 := Complex.arg_neg_iff.2
      (by rw [him]; exact mul_neg_of_neg_of_pos (hm.trans h) hρ)
    linarith [Complex.neg_pi_lt_arg (1 + m * ρ)]

/-- The arguments of `m + ρ` and `1 + m' ρ`, with `ρ` above the axis and `m m' < 1`, differ by
less than a half turn. -/
theorem arg_sub_arg_mem_vertical {ρ : ℂ} (hρ : 0 < ρ.im) {m m' : ℝ} (hm : m * m' < 1) :
    ((m : ℂ) + ρ).arg - (1 + m' * ρ).arg ∈ Ioo 0 π := by
  have h1 : 0 ≤ ((m : ℂ) + ρ).arg := Complex.arg_nonneg_iff.2 (by simpa using hρ.le)
  have h2 : ((1 : ℂ) + m' * ρ).arg < π := (Complex.arg_le_pi _).lt_of_ne
    (Complex.slitPlane_arg_ne_pi (one_add_mul_mem_slitPlane hρ m'))
  refine arg_sub_mem_of_cross ?_ (by linarith)
    (by linarith [Complex.arg_le_pi ((m : ℂ) + ρ), Complex.neg_pi_lt_arg (1 + m' * ρ)])
  have e : ((m : ℂ) + ρ).im * ((1 : ℂ) + m' * ρ).re -
      ((m : ℂ) + ρ).re * ((1 : ℂ) + m' * ρ).im = (1 - m * m') * ρ.im := by
    simp
    ring
  rw [e]
  exact mul_pos (sub_pos.2 hm) hρ

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- **A frame over a convex region mapped positively.**  The image of `(1, 0)` under the derivative
of `f` has a continuous argument `U` and that of `(0, 1)` is its multiple by a number `ρ` above
the axis. -/
theorem exists_frame_of_contDiffOn {f : ℝ × ℝ → ℂ} {O P : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hPO : P ⊆ O) (hPc : IsCompact P) (hP : Convex ℝ P) (hf : ContDiffOn ℝ 1 f O)
    (harea : ∀ p ∈ P, 0 < signedArea (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1))) :
    ∃ (U : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ → ℂ), ContinuousOn U P ∧ ContinuousOn ρ P ∧
      (∀ p ∈ P, 0 < (ρ p).im) ∧
      ∀ p ∈ P, ∀ v : ℝ × ℝ, v ≠ 0 → turn (fderiv ℝ f p v) =
        Complex.exp ((2 * (U p + ((v.1 : ℂ) + v.2 * ρ p).arg) : ℝ) * Complex.I) := by
  set D := fderiv ℝ f
  have hDc : ContinuousOn D P := (hf.continuousOn_fderiv_of_isOpen hO le_rfl).mono hPO
  have hne : ∀ p ∈ P, D p (1, 0) ≠ 0 := fun p hp h => by
    simpa [h, signedArea] using harea p hp
  have hu : ContinuousOn (fun p => D p (1, 0)) P := hDc.clm_apply continuousOn_const
  obtain ⟨A, hA, hAe⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hPc hP hu hne
  set ρ : ℝ × ℝ → ℂ := fun p => D p (0, 1) / D p (1, 0)
  have hρ : ∀ p ∈ P, 0 < (ρ p).im := fun p hp => by
    have h := harea p hp
    simp only [ρ, Complex.div_im, ← sub_div]
    exact div_pos (by rw [signedArea] at h; linarith) (Complex.normSq_pos.2 (hne p hp))
  have hρc : ContinuousOn ρ P := (hDc.clm_apply continuousOn_const).div hu hne
  refine ⟨fun p => (A p).im, ρ, Complex.continuous_im.comp_continuousOn hA, hρc, hρ,
    fun p hp v hv => ?_⟩
  have e1 : D p v = D p (1, 0) * ((v.1 : ℂ) + v.2 * ρ p) := by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    simp only [ρ]
    field_simp [hne p hp]
  have h0 : (v.1 : ℂ) + v.2 * ρ p ≠ 0 := fun h0 => hv <| by
    have h2 : v.2 = 0 := by
      have := congrArg Complex.im h0
      simp at this
      exact this.resolve_right (hρ p hp).ne'
    exact Prod.ext (by simpa [h2] using h0) h2
  rw [e1, show D p (1, 0) = Complex.exp (A p) from hAe p hp, turn_mul,
    Polygon.turn_eq_exp_arg h0, Polygon.turn_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **A frame over a positive convex region.**  Read in the chart `φ` the image of `(1, 0)` has a
continuous argument `U` and that of `(0, 1)` is its multiple by a number `ρ` above the axis. -/
theorem exists_frame {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {G : ℝ × ℝ → S} {O P : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hPO : P ⊆ O) (hPc : IsCompact P) (hP : Convex ℝ P)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G O) (hGφ : MapsTo G O φ.source)
    (hpos : ∀ p ∈ P, 0 < HS.bandArea G (G p) p) :
    ∃ (U : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ → ℂ), ContinuousOn U P ∧ ContinuousOn ρ P ∧
      (∀ p ∈ P, 0 < (ρ p).im) ∧
      ∀ p ∈ P, ∀ v : ℝ × ℝ, v ≠ 0 → turn (fderiv ℝ (fun r => φ (G r)) p v) =
        Complex.exp ((2 * (U p + ((v.1 : ℂ) + v.2 * ρ p).arg) : ℝ) * Complex.I) := by
  refine exists_frame_of_contDiffOn hO hPO hPc hP (fun p hp => ?_) fun p hp =>
    signedArea_fderiv_pos hφ (hG.contMDiffAt (hO.mem_nhds (hPO hp))) (hGφ (hPO hp)) (hpos p hp)
  exact (contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas
    (mem_maximalAtlas_real hφ) (hGφ hp)).of_le (by simp)).comp p
      (hG.contMDiffAt (hO.mem_nhds hp)))).contDiffWithinAt

/-- **The directions over a positive convex region.**  Read in the chart `φ` the line of slope `m`
at a point `p` has an argument, continuous in both, that grows with the slope by less than a half
turn. -/
theorem exists_directions {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {G : ℝ × ℝ → S} {O P : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hPO : P ⊆ O) (hPc : IsCompact P) (hP : Convex ℝ P)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G O) (hGφ : MapsTo G O φ.source)
    (hpos : ∀ p ∈ P, 0 < HS.bandArea G (G p) p) :
    ∃ L : ℝ × ℝ → ℝ → ℝ, ContinuousOn (fun q : (ℝ × ℝ) × ℝ => L q.1 q.2) (P ×ˢ univ) ∧
      (∀ p ∈ P, ∀ m : ℝ, turn (fderiv ℝ (fun r => φ (G r)) p (1, m)) =
        Complex.exp ((2 * L p m : ℝ) * Complex.I)) ∧
      ∀ p ∈ P, ∀ m m' : ℝ, m' < m → L p m - L p m' ∈ Ioo 0 π := by
  obtain ⟨U, ρ, hU, hρc, hρ, hturn⟩ := exists_frame hφ hO hPO hPc hP hG hGφ hpos
  refine ⟨fun p m => U p + (1 + m * ρ p).arg, ?_, fun p hp m => ?_, fun p hp m m' h => ?_⟩
  · refine (hU.comp continuousOn_fst fun q hq => hq.1).add (fun q hq => ?_)
    refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt
      ((continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn continuousOn_snd).mul
        (hρc.comp continuousOn_fst fun q hq => hq.1))) q hq)
    rw [Complex.mem_slitPlane_iff]
    by_cases hm : q.2 = 0
    · left; simp [hm]
    · right
      simpa using mul_ne_zero hm (hρ _ hq.1).ne'
  · simpa using hturn p hp (1, m) (by simp)
  · rw [add_sub_add_left_eq_sub]
    exact arg_sub_arg_mem (hρ p hp) h

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The direction in a chart of a closed curve that runs along a graph with speed `σ = ± 1`. -/
theorem chartVelocity_of_graph {φ : OpenPartialHomeomorph S ℂ} {G : ℝ × ℝ → S} {c : Circle → S}
    {w : ℝ → ℝ} {w' s σ b : ℝ} (hσ : σ * σ = 1)
    (hc : ∀ t, c (Circle.exp (σ * t + b)) = G (t, w t)) (hw : HasDerivAt w w' s)
    (hd : DifferentiableAt ℝ (fun r => φ (G r)) (s, w s)) :
    chartVelocity φ c (Circle.exp (σ * s + b)) =
      σ * fderiv ℝ (fun r => φ (G r)) (s, w s) (1, w') := by
  have hlin : HasDerivAt (fun t : ℝ => s + σ * t) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s
  have h1 : HasDerivAt (fun t : ℝ => (s + σ * t, w (s + σ * t))) (σ, w' * σ) 0 :=
    hlin.prodMk (HasDerivAt.comp (h₂ := w) (0 : ℝ) (by simpa using hw) hlin)
  rw [← Complex.real_smul, ← map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm σ w']
  refine ((HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (l := fun r => φ (G r)) (by simpa using hd.hasFDerivAt) h1).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)).deriv
  simp only [Function.comp_apply, ← Circle.exp_add, ← hc]
  rw [show σ * (s + σ * t) + b = σ * s + b + σ * σ * t by ring, hσ, one_mul]

end FloerAnalysis.Isotopy

end
