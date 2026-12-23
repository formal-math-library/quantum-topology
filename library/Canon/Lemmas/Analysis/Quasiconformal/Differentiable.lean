import Canon.Lemmas.Analysis.QuasisymmetricDifferentiable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Metrically quasiconformal embeddings are differentiable almost everywhere

An open embedding `f` of an open subset of a finite-dimensional real normed space whose images of
small spheres have bounded eccentricity is differentiable almost everywhere, and at a point where
the eccentricity is at most `K` the `n`-th power of the norm of the derivative is at most `K ^ n`
times the Jacobian.

## Main results

* `Quasiconformal.IsEmbeddingOn.ae_differentiableAt`
* `Quasiconformal.norm_pow_le_det`
-/

open Set Metric Filter MeasureTheory Module
open scoped Topology ENNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E]

/-- The images of small spheres around `x` have eccentricity at most `H`, with the outer sphere
slightly larger: for every factor `c > 1` and all small `r`, a point at distance `r` from `x` goes
at most `H` times as far from `f x` as a point at distance `c * r`. For an open embedding this is
weaker than the same condition with `c = 1`, and it does not change when the metric of the source
is replaced by a conformally equivalent one. -/
def DistortionAt (f : E → E) (H : ℝ) (x : E) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y z : E, dist y x = r → dist z x = c * r →
    dist (f y) (f x) ≤ H * dist (f z) (f x)

theorem DistortionAt.mono {f : E → E} {H H' : ℝ} {x : E} (h : DistortionAt f H x) (hH : H ≤ H') :
    DistortionAt f H' x :=
  fun c hc => Eventually.mono (h c hc) fun _ hr y z hy hz => (hr y z hy hz).trans (by gcongr)

/-- An open embedding of an open set with bounded image and bounded eccentricity. -/
structure IsEmbeddingOn (f : E → E) (U : Set E) : Prop where
  isOpen : IsOpen U
  continuousOn : ContinuousOn f U
  injOn : InjOn f U
  isOpen_image : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)
  isBounded_image : Bornology.IsBounded (f '' U)
  exists_distortion : ∃ H, ∀ x ∈ U, DistortionAt f H x

variable {f : E → E} {U : Set E}

theorem IsEmbeddingOn.exists_distortion_one_le (hf : IsEmbeddingOn f U) :
    ∃ H, 1 ≤ H ∧ ∀ x ∈ U, DistortionAt f H x :=
  let ⟨H, hH⟩ := hf.exists_distortion
  ⟨max H 1, le_max_right _ _, fun x hx => (hH x hx).mono (le_max_left _ _)⟩

/-- All small closed balls about a point of `U` lie in `U`. -/
theorem eventually_closedBall_subset (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ U :=
  nhdsWithin_le_nhds (_root_.eventually_closedBall_subset (hU.mem_nhds hx))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The image of a closed ball contains a ball about the image of the centre. -/
theorem IsEmbeddingOn.ball_subset_image (hf : IsEmbeddingOn f U) {x y : E} {r H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hsub : closedBall x r ⊆ U)
    (h : ∀ z, dist z x = r → dist (f y) (f x) ≤ H * dist (f z) (f x)) :
    ball (f x) (dist (f y) (f x) / H) ⊆ f '' closedBall x r := by
  set O := ball (f x) (dist (f y) (f x) / H)
  by_cases hne : (O ∩ f '' ball x r).Nonempty
  · refine (Subset.trans ?_ (image_mono ball_subset_closedBall))
    refine IsPreconnected.subset_left_of_subset_union
      (hf.isOpen_image _ (ball_subset_closedBall.trans hsub) isOpen_ball)
      ((isCompact_closedBall x r).image_of_continuousOn (hf.continuousOn.mono hsub)).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) ?_ hne
      (convex_ball _ _).isPreconnected
    intro w hw
    by_cases hwc : w ∈ f '' closedBall x r
    · obtain ⟨z, hz, rfl⟩ := hwc
      rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, hlt, rfl⟩
      · exfalso
        have h1 := h z heq
        rw [mem_ball, lt_div_iff₀ hH] at hw
        linarith
    · exact Or.inr hwc
  · intro w hw
    exact absurd ⟨f x, mem_ball_self (pos_of_mem_ball hw), x, mem_ball_self hr, rfl⟩ hne

/-- Bounded eccentricity of the images of spheres of equal radius gives `DistortionAt`, for an
injective open continuous map: the farthest image point of a closed ball comes from its sphere. -/
theorem distortionAt_of_sphere (hU : IsOpen U) (hc : ContinuousOn f U) (hinj : InjOn f U)
    (ho : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) {x : E} (hx : x ∈ U) {H : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y z : E, dist y x = r → dist z x = r →
      dist (f y) (f x) ≤ H * dist (f z) (f x)) : DistortionAt f H x := by
  intro c hc'
  have hd : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul c).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) =>
        mul_pos (zero_lt_one.trans hc') hr⟩
  filter_upwards [hd.eventually (h.and (eventually_closedBall_subset hU hx)),
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r) y z hy hz
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall x (c * r)).exists_isMaxOn
    (nonempty_closedBall.2 (mul_pos (zero_lt_one.trans hc') hr0).le)
    (f := fun a => dist (f a) (f x))
    (continuous_dist.comp_continuousOn ((hc.mono hr.2).prodMk continuousOn_const))
  have hle : dist (f y) (f x) ≤ dist (f m) (f x) :=
    hmax (mem_closedBall.2 (by rw [hy]; nlinarith))
  rcases (mem_closedBall.1 hm).eq_or_lt with heq | hlt
  · exact hle.trans (hr.1 m z heq hz)
  exfalso
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
    (ho _ (ball_subset_closedBall.trans hr.2) (isOpen_ball (x := x) (ε := c * r))) _ ⟨m, hlt, rfl⟩
  set a := f m
  set b := f x
  have hab : 0 < dist a b := by
    refine lt_of_lt_of_le (dist_pos.2 (hinj.ne (hr.2 (mem_closedBall.2 hz.le)) hx ?_))
      (hmax (mem_closedBall.2 hz.le))
    rintro rfl
    rw [dist_self] at hz
    nlinarith
  obtain ⟨u, hu, hue⟩ := hδsub (show a + (δ / 2 / dist a b) • (a - b) ∈ ball a δ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← dist_eq_norm, div_mul_cancel₀ _ hab.ne']
    linarith)
  have := hmax (ball_subset_closedBall hu)
  simp only [mem_ofPred_eq, hue] at this
  rw [dist_eq_norm, show a + (δ / 2 / dist a b) • (a - b) - b =
    (1 + δ / 2 / dist a b) • (a - b) by module, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), ← dist_eq_norm] at this
  nlinarith [div_mul_cancel₀ (δ / 2) hab.ne']

/-- Bounded eccentricity of the images of spheres of equal radius gives `DistortionAt`. -/
theorem IsEmbeddingOn.distortionAt_of_sphere (hf : IsEmbeddingOn f U) {x : E} (hx : x ∈ U)
    {H : ℝ} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y z : E, dist y x = r → dist z x = r →
      dist (f y) (f x) ≤ H * dist (f z) (f x)) : DistortionAt f H x :=
  Quasiconformal.distortionAt_of_sphere hf.isOpen hf.continuousOn hf.injOn hf.isOpen_image hx h

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The measure of images, as a finite measure. -/
theorem IsEmbeddingOn.exists_imageMeasure (hf : IsEmbeddingOn f U) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ν A = μ (f '' (A ∩ U)) := by
  have hm := hf.continuousOn.measurableEmbedding hf.isOpen.measurableSet hf.injOn
  set ν : Measure E := (μ.comap (U.domRestrict f)).map ((↑) : U → E)
  have hν : ∀ A, MeasurableSet A → ν A = μ (f '' (A ∩ U)) := fun A hA => by
    rw [Measure.map_apply measurable_subtype_coe hA, hm.comap_apply]
    congr 1
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ⟨ha, a.2⟩, rfl⟩
    · rintro ⟨a, ⟨ha, haU⟩, rfl⟩
      exact ⟨⟨a, haU⟩, ha, rfl⟩
  refine ⟨ν, ⟨?_⟩, hν⟩
  rw [hν _ MeasurableSet.univ, univ_inter]
  exact hf.isBounded_image.measure_lt_top

/-- The measure of the image of a ball controls the distance of image points. -/
theorem IsEmbeddingOn.ofReal_dist_pow_le [Nontrivial E] (hf : IsEmbeddingOn f U) {x y : E}
    {r H : ℝ} (hr : 0 ≤ r) (hH : 0 < H) (hy : dist y x ≤ r) (hsub : closedBall x r ⊆ U)
    (h : ∀ z, dist z x = r → dist (f y) (f x) ≤ H * dist (f z) (f x))
    {ν : Measure E} (hν : ∀ A, MeasurableSet A → ν A = μ (f '' (A ∩ U))) :
    ENNReal.ofReal (dist (f y) (f x) ^ finrank ℝ E) * μ (closedBall 0 1) ≤
      ENNReal.ofReal (H ^ finrank ℝ E) * ν (closedBall x r) := by
  have hn : finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ)).ne'
  rcases hr.eq_or_lt with rfl | hr
  · simp [dist_le_zero.1 hy, hn]
  rw [hν _ measurableSet_closedBall, inter_eq_left.2 hsub]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (measure_mono
    (hf.ball_subset_image hr hH hsub h)) _)
  rw [Measure.addHaar_ball μ _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, mul_div_cancel₀ _ hH.ne', Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]

include μ in
/-- A quasiconformal embedding is pointwise Lipschitz almost everywhere. -/
theorem IsEmbeddingOn.ae_pointwise_lipschitz [Nontrivial E] (hf : IsEmbeddingOn f U) :
    ∀ᵐ a ∂μ, a ∈ U → ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (f b) (f a) ≤ C * dist b a := by
  obtain ⟨H, hH1, hH⟩ := hf.exists_distortion_one_le
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  obtain ⟨ν, hνf, hν⟩ := hf.exists_imageMeasure μ
  set n := finrank ℝ E
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ)).ne'
  have hω0 : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have hωt : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, ν.rnDeriv_lt_top μ] with a ha hfin haU
  obtain ⟨L, hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hfin
  set c : ℝ := (L : ℝ) + 1
  have hc : (L : ℝ≥0∞) ≤ ENNReal.ofReal (c ^ n) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_self_pow₀ (show 1 ≤ c from le_add_of_nonneg_left L.2) hn
    linarith [show (L : ℝ) ≤ c from le_add_of_nonneg_right zero_le_one]
  have hd : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
        simp only [mem_Ioi]; positivity⟩
  obtain ⟨ε, hε, hεr⟩ := Metric.mem_nhdsWithin_iff.1 (((hd.eventually (ha.eventually_le_const
    hL.1)).and (hd.eventually (eventually_closedBall_subset hf.isOpen haU))).and
    (hH a haU 2 one_lt_two))
  refine ⟨H * (c * 2), Metric.eventually_nhds_iff.2 ⟨ε, hε, fun {b} hb => ?_⟩⟩
  rcases eq_or_ne b a with rfl | hba
  · simp
  set r := dist b a
  have hr : 0 < r := dist_pos.2 hba
  obtain ⟨⟨hball, hsub⟩, hdist⟩ := hεr ⟨by simpa [abs_of_pos hr] using hb, hr⟩
  have h2r : 0 < 2 * r := by positivity
  have h1 : ν (closedBall a (2 * r)) ≤ ENNReal.ofReal (c ^ n) * μ (closedBall a (2 * r)) := by
    refine le_trans ?_ (mul_le_mul_left hc _)
    rwa [← ENNReal.div_le_iff (measure_closedBall_pos μ a h2r).ne'
      measure_closedBall_lt_top.ne]
  have h2 := hf.ofReal_dist_pow_le μ h2r.le hH0 (show dist b a ≤ 2 * r by linarith) hsub
    (fun z hz => hdist b z rfl hz) hν
  have h3 := h2.trans (mul_le_mul_right h1 _)
  rw [Measure.addHaar_closedBall' μ a h2r.le, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    ← mul_pow, ENNReal.mul_le_mul_iff_left hω0 hωt,
    ENNReal.ofReal_le_ofReal_iff (by positivity),
    pow_le_pow_iff_left₀ dist_nonneg (by positivity) hn] at h3
  linarith

include μ in
/-- A quasiconformal embedding is differentiable almost everywhere. -/
theorem IsEmbeddingOn.ae_differentiableAt [Nontrivial E] (hf : IsEmbeddingOn f U) :
    ∀ᵐ a ∂μ, a ∈ U → DifferentiableAt ℝ f a := by
  have hρ : ∀ a ∈ U, ∃ ρ > 0, closedBall a (2 * ρ) ⊆ U := fun a ha => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hf.isOpen.mem_nhds ha)
    exact ⟨δ / 2, half_pos hδ, by rwa [mul_div_cancel₀ δ two_ne_zero]⟩
  choose! ρ hρ0 hρU using hρ
  obtain ⟨T, hTU, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun a => ball a (ρ a)) (s := U)
    fun a ha => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (hρ0 a ha))
  have key : ∀ c ∈ T, ∀ᵐ a ∂μ, a ∈ ball c (ρ c) → DifferentiableAt ℝ f a := by
    intro c hcT
    have hc : c ∈ U := hTU hcT
    have hρc : 0 < ρ c := hρ0 c hc
    set χ : E → ℝ := fun a => max 0 (min 1 (2 - dist a c / ρ c))
    have hχ : Continuous χ := by fun_prop
    set g : E → E := fun a => χ a • f a
    have hout : ∀ a, 2 * ρ c ≤ dist a c → g a = 0 := fun a ha => by
      have : χ a = 0 := by
        refine max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ?_))
        rwa [le_div_iff₀ hρc]
      simp [g, this]
    have hg : Continuous g := by
      refine continuous_iff_continuousAt.2 fun a => ?_
      by_cases ha : a ∈ U
      · exact hχ.continuousAt.smul (hf.continuousOn.continuousAt (hf.isOpen.mem_nhds ha))
      · refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
        have hne : a ∈ (closedBall c (2 * ρ c))ᶜ := fun h => ha (hρU c hc h)
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hne] with b hb
        exact (hout b (not_le.1 (mem_closedBall.not.1 hb)).le).symm
    have hL : ∀ a b, |χ b - χ a| ≤ dist b a / ρ c := fun a b => by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
      calc |2 - dist b c / ρ c - (2 - dist a c / ρ c)| = |dist a c - dist b c| / ρ c := by
            rw [← abs_of_pos hρc, ← abs_div, abs_of_pos hρc]; congr 1; ring
        _ ≤ dist b a / ρ c := by
            gcongr; rw [dist_comm b a]; exact abs_dist_sub_le _ _ _
    have hlip : ∀ᵐ a ∂μ, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (g b) (g a) ≤ C * dist b a := by
      filter_upwards [hf.ae_pointwise_lipschitz μ] with a ha
      by_cases haU : a ∈ U
      · obtain ⟨C, hC⟩ := ha haU
        refine ⟨‖f a‖ / ρ c + C, ?_⟩
        filter_upwards [hC] with b hb
        have hχ1 : |χ b| ≤ 1 := by
          rw [abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)
        calc dist (g b) (g a) = ‖(χ b - χ a) • f a + χ b • (f b - f a)‖ := by
              rw [dist_eq_norm]; congr 1; simp only [g, sub_smul, smul_sub]; abel
          _ ≤ dist b a / ρ c * ‖f a‖ + 1 * dist (f b) (f a) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← dist_eq_norm]
              gcongr
              exact hL a b
          _ ≤ dist b a / ρ c * ‖f a‖ + C * dist b a := by rw [one_mul]; gcongr
          _ = (‖f a‖ / ρ c + C) * dist b a := by ring
      · refine ⟨0, ?_⟩
        have hne : a ∈ (closedBall c (2 * ρ c))ᶜ := fun h => haU (hρU c hc h)
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hne] with b hb
        rw [hout b (not_le.1 (mem_closedBall.not.1 hb)).le, hout a (not_le.1 (mem_closedBall.not.1 hne)).le, dist_self, zero_mul]
    filter_upwards [ae_differentiableAt_of_ae_pointwise_lipschitz μ hg hlip] with a ha hab
    refine ha.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hab] with b hb
    have : χ b = 1 := by
      refine max_eq_right_of_lt ?_ |>.trans ?_ <;>
      · have : dist b c / ρ c < 1 := (div_lt_one hρc).2 hb
        first
          | exact lt_min one_pos (by linarith)
          | exact min_eq_left (by linarith)
    simp [g, this]
  filter_upwards [(ae_ball_iff hTc).2 key] with a ha haU
  obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hTcov haU)
  exact ha c hc hac

include μ in
/-- Where the eccentricity is at most `K`, the derivative is bounded by the Jacobian. -/
theorem norm_pow_le_det [Nontrivial E] {K : ℝ} {a : E} {A : E →L[ℝ] E}
    (hA : HasFDerivAt f A a) (hK : 0 < K) (h : DistortionAt f K a) :
    ‖A‖ ^ finrank ℝ E ≤ K ^ finrank ℝ E * |A.det| := by
  have hq : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ‖A u‖ ≤ K * ‖A v‖ := by
    intro u v hu hv
    have hl : ∀ w, Tendsto (fun t : ℝ => ‖t⁻¹ • (f (a + t • w) - f a)‖) (𝓝[>] 0)
        (𝓝 ‖A w‖) := fun w =>
      (hA.hasLineDerivAt w).tendsto_slope_zero_right.norm
    have hc : ∀ c : ℝ, 1 < c → ‖A u‖ ≤ K * (c * ‖A v‖) := fun c hc => by
      have hlc : ‖A (c • v)‖ = c * ‖A v‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc.le)]
      rw [← hlc]
      refine le_of_tendsto_of_tendsto (hl u) ((hl (c • v)).const_mul K) ?_
      filter_upwards [h c hc, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      have := ht (a + t • u) (a + t • c • v) (by simp [dist_eq_norm, norm_smul, hu, ht0.le])
        (by simp [dist_eq_norm, norm_smul, hv, ht0.le, abs_of_pos (zero_lt_one.trans hc), mul_comm])
      rw [dist_eq_norm, dist_eq_norm] at this
      rw [norm_smul, norm_smul]
      calc ‖t⁻¹‖ * ‖f (a + t • u) - f a‖ ≤ ‖t⁻¹‖ * (K * ‖f (a + t • c • v) - f a‖) := by gcongr
        _ = K * (‖t⁻¹‖ * ‖f (a + t • c • v) - f a‖) := by ring
    have hcont : Tendsto (fun c : ℝ => K * (c * ‖A v‖)) (𝓝[>] 1) (𝓝 (K * ‖A v‖)) :=
      ((by fun_prop : Continuous fun c : ℝ => K * (c * ‖A v‖)).tendsto' 1 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono hc)
  have hn : finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ)).ne'
  rcases (norm_nonneg A).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow hn]; positivity
  have hlow : ∀ x, ‖A‖ * ‖x‖ ≤ K * ‖A x‖ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hle : ‖A‖ ≤ K * ‖A (‖x‖⁻¹ • x)‖ := by
      refine A.opNorm_le_bound (by positivity) fun w => ?_
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
      have := hq (‖w‖⁻¹ • w) (‖x‖⁻¹ • x) (norm_smul_inv_norm hw) (norm_smul_inv_norm hx)
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, div_le_iff₀ hw0] at this
      exact this
    rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc, mul_comm K, mul_assoc,
      ← div_eq_inv_mul, le_div_iff₀ hx0] at hle
    exact hle
  have hsurj : Function.Surjective A := by
    refine LinearMap.surjective_of_injective (f := (A : E →ₗ[ℝ] E))
      ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have := hlow x
    rw [show A x = 0 from hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this h0)
  have hsub : closedBall (0 : E) (‖A‖ / K) ⊆ A '' closedBall 0 1 := fun w hw => by
    obtain ⟨x, rfl⟩ := hsurj w
    refine ⟨x, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hK] at hw
    rw [mem_closedBall_zero_iff]
    nlinarith [hlow x]
  have hm := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall' _ _ (by positivity),
    ENNReal.mul_le_mul_iff_left (measure_closedBall_pos _ _ one_pos).ne'
      measure_closedBall_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), div_pow,
    div_le_iff₀ (by positivity)] at hm
  rw [mul_comm]
  exact hm

end Quasiconformal
