import Canon.Lemmas.AdditionalLemmas.NormalDiscs.LocalShear

/-!
# Charts in which a surface, a curve on it and discs over the curve are straight

## Main results

* `AdditionalLemmas.NormalDiscs.IsStraight`: such a chart.
* `AdditionalLemmas.NormalDiscs.eventually_exists_isStraight`: near an interior point of the curve, short
  discs in two directions normal to the surface have such a chart.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

/-- The projection to the plane does not increase the norm. -/
theorem norm_planeProj_le (q : E₄) : ‖planeProj q‖ ≤ ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [planeProj_apply]
  fin_cases i <;> simp [sq_nonneg]

/-- The point of `ℝ⁴` over `q` with the last two coordinates moved by `a` and `b`. -/
def lift (q : E₄) (a b : ℝ) : E₄ :=
  q + (a • EuclideanSpace.single 2 1 + b • EuclideanSpace.single 3 1)

/-- Its coordinates. -/
theorem lift_apply (q : E₄) (a b : ℝ) (i : Fin (3 + 1)) :
    lift q a b i = ![q 0, q 1, q 2 + a, q 3 + b] i := by
  fin_cases i <;> simp [lift]

/-- It lies over `q`, if `q` is in the plane. -/
theorem planeProj_lift {q : E₄} (h2 : q 2 = 0) (h3 : q 3 = 0) (a b : ℝ) :
    planeProj (lift q a b) = q := by
  ext i
  rw [planeProj_apply, lift_apply, lift_apply]
  fin_cases i <;> simp [h2, h3]

/-- Its distance from `q`. -/
theorem norm_lift_sub_le (q : E₄) (a b : ℝ) : ‖lift q a b - q‖ ≤ |a| + |b| := by
  rw [lift, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp [norm_smul]

variable {W P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- A chart in which a surface, a curve on it and the discs of radius `δ` over the points of the
curve are straight: the surface is the plane of the first two coordinates, the curve the axis of the
first, and the discs lie in the planes of the last two, up to a reflection. -/
structure IsStraight (S C : Set W) (D : W → ℂ → W) (δ : ℝ)
    (κ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))) : Prop where
  mem_maximalAtlas : κ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W
  mem_surface : ∀ y ∈ κ.source, y ∈ S ↔ (κ y).1 2 = 0 ∧ (κ y).1 3 = 0
  mem_curve : ∀ y ∈ κ.source, y ∈ C ↔ (κ y).1 1 = 0 ∧ (κ y).1 2 = 0 ∧ (κ y).1 3 = 0
  apply_disc : ∀ x ∈ C, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℂ, ‖z‖ < δ → D x z ∈ κ.source →
    x ∈ κ.source ∧ (κ (D x z)).1 0 = (κ x).1 0 ∧ (κ (D x z)).1 1 = 0 ∧
      (κ (D x z)).1 2 = z.re ∧ (κ (D x z)).1 3 = ε * z.im
  exists_disc : ∀ y ∈ κ.source, (κ y).1 1 = 0 → (κ y).1 2 ^ 2 + (κ y).1 3 ^ 2 < δ ^ 2 →
    ∃ x ∈ C, ∃ z : ℂ, ‖z‖ < δ ∧ D x z = y

variable [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The disc over the point `x`. -/
def disc (F : W × P → W) (e : P) (m : W → P) (x : W) (z : ℂ) : W :=
  F (x, z.re • e + z.im • m x)

/-- The size of the vector that leads to a point of the disc. -/
theorem norm_re_smul_add_im_smul_le (e : P) {m : P} (hm : ‖m‖ = 1) (z : ℂ) :
    ‖z.re • e + z.im • m‖ ≤ ‖z‖ * (‖e‖ + 1) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg e))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) zero_le_one)

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W] [FiniteDimensional ℝ P] [T2Space W] [CompactSpace W]
  {F : W × P → W} {S C : Set W} {e : P} {m : W → P} {x₀ : W}

/-- **Short discs are straight in some chart.** -/
theorem eventually_exists_isStraight
    (hF : ContMDiff ((𝓡∂ (3 + 1)).prod 𝓘(ℝ, P)) (𝓡∂ (3 + 1)) ∞ F) (hF0 : ∀ x, F (x, 0) = x)
    (hn : ∀ x ∈ C, IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x e))
    (hm : ∀ x ∈ C, IsUnitNormal S F e x (m x)) (hx₀ : x₀ ∈ C)
    (hi : (𝓡∂ (3 + 1)).IsInteriorPoint x₀) (hspan : Spans S F x₀)
    (hchart : ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x₀ ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ C ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0)) :
    ∀ᶠ p : ℝ × W in 𝓝 (0, x₀), 0 < p.1 → ∃ κ, IsStraight S C (disc F e m) p.1 κ ∧
      ∀ᶠ x in 𝓝 p.2, x ∈ C → ∀ z, ‖z‖ < p.1 → disc F e m x z ∈ κ.source := by
  obtain ⟨φ, hφ, hxφ, hφ'⟩ := hchart
  let Φ := Manifold.interiorFlatChart φ hφ
  have hΦs : Φ.source = φ.source ∩ (𝓡∂ (3 + 1)).interior W := Manifold.interiorFlatChart_source hφ
  have hx₀Φ : x₀ ∈ Φ.source := hΦs.symm.subset ⟨hxφ, hi⟩
  have hΦS : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 ∧ Φ y 3 = 0 := fun y hy =>
    (hφ' y (hΦs.subset hy).1).1
  have hΦC : ∀ y ∈ Φ.source, y ∈ C ↔ Φ y 1 = 0 ∧ Φ y 2 = 0 ∧ Φ y 3 = 0 := fun y hy =>
    (hφ' y (hΦs.subset hy).1).2
  have hCS : ∀ y ∈ Φ.source, y ∈ C → y ∈ S := fun y hy h =>
    (hΦS y hy).2 ((hΦC y hy).1 h).2
  -- a vector read in the chart
  have hFd : ∀ x, MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0 := fun x =>
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  let q₀ : E₄ := Φ x₀
  have hq₀s : Φ.symm q₀ = x₀ := Φ.left_inv' hx₀Φ
  obtain ⟨h1, h2, h3⟩ := (hΦC x₀ hx₀Φ).1 hx₀
  obtain ⟨Γ, U, hU, hUt, hq₀U, hUs, hq₀Γ, hΓ, hΓs, hΓs'⟩ := exists_shear (Φ := Φ) hF hF0 (e := e)
    (q₀ := q₀) (Φ.map_source' hx₀Φ) h2 h3 (by
      rw [hq₀s]
      have hxS := hCS x₀ hx₀Φ hx₀
      exact slope_ne_zero ((spans_iff hΦS (hFd x₀) (hF0 x₀) hx₀Φ hxS).1 hspan)
        ((isNormalVector_velocity_iff hΦS (hFd x₀) (hF0 x₀) hx₀Φ hxS e).1 (hn x₀ hx₀)))
  have hshear : ∀ q : E₄, q 2 = 0 → q 3 = 0 → shear F Φ e q = Φ.symm q := fun q h2 h3 => by
    rw [shear, h2, h3, zero_smul, zero_smul, add_zero, hF0, planeProj_eq_self h2 h3]
  have hinj : InjOn (shear F Φ e) Γ.source := fun q hq q' hq' h =>
    Γ.injOn hq hq' (by rw [(hΓ q hq).2.2, (hΓ q' hq').2.2, h])
  -- the discs over the points near `x₀`
  have hdisc : ∀ x ∈ C, x ∈ Φ.source → Φ x ∈ U → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℂ, disc F e m x z = shear F Φ e (lift (Φ x) z.re (ε * z.im)) := by
    intro x hxC hx hxU
    obtain ⟨-, h2, h3⟩ := (hΦC x hx).1 hxC
    have hxs : Φ.symm (Φ x) = x := Φ.left_inv' hx
    have h4 := hUs _ hxU
    rw [hxs] at h4
    obtain ⟨hm1, hm2⟩ := (isUnitNormal_iff hΦS (hFd x) (hF0 x) hx (hCS x hx hxC) (hn x hxC)).1
      (hm x hxC)
    obtain ⟨ε, hε, hmε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ m x = ε • chartNormal F Φ e (Φ x) := by
      rw [chartNormal, hxs]
      rcases eq_or_eq_neg_unitNormal h4 hm1 hm2 with h | h
      · exact ⟨1, .inl rfl, by rw [one_smul, h]⟩
      · exact ⟨-1, .inr rfl, by rw [neg_one_smul, h]⟩
    refine ⟨ε, hε, fun z => ?_⟩
    rw [shear, planeProj_lift h2 h3, hxs, disc, hmε, smul_smul, lift_apply, lift_apply]
    simp [h2, h3, mul_comm]
  -- the radii
  have hshearc : ContinuousOn (shear F Φ e) Γ.source := by
    refine (Φ.symm.contMDiffOn.continuousOn.comp Γ.continuousOn fun q hq => ?_).congr fun q hq => ?_
    · rw [(hΓ q hq).2.2]
      exact Φ.map_source' (hΓ q hq).2.1
    · show _ = Φ.symm (Γ q)
      rw [(hΓ q hq).2.2]
      exact (Φ.left_inv' (hΓ q hq).2.1).symm
  have hshear₀ : shear F Φ e q₀ = x₀ := (hshear q₀ h2 h3).trans hq₀s
  have hΓ₀ : Γ q₀ = q₀ := by rw [(hΓ q₀ hq₀Γ).2.2, hshear₀]
  obtain ⟨r₁, hr₁, hr₁s⟩ : ∃ r₁ > 0, Metric.ball q₀ r₁ ⊆ (Γ.source ∩ U) ∩ {q | 0 < q 0} := by
    refine Metric.mem_nhds_iff.1 (inter_mem ((Γ.open_source.inter hU).mem_nhds ⟨hq₀Γ, hq₀U⟩) ?_)
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (3 + 1)) :
      E₄ →L[ℝ] ℝ).continuous).mem_nhds ((Manifold.isInteriorPoint_iff_pos φ hxφ).1 hi)
  let N : Set W := Φ.source ∩ Φ ⁻¹' Metric.ball q₀ (r₁ / 2)
  have hN : IsOpen N := Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source
    Metric.isOpen_ball
  have hx₀N : x₀ ∈ N := ⟨hx₀Φ, Metric.mem_ball_self (half_pos hr₁)⟩
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, Metric.closedBall q₀ r ⊆ {q | q ∈ Metric.ball q₀ r₁ ∧
      Γ q ∈ Metric.ball q₀ r₁ ∧ shear F Φ e q ∈ N} := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (Metric.ball_mem_nhds q₀ hr₁)
      (inter_mem ?_ ?_))
    · exact (Γ.continuousAt hq₀Γ).preimage_mem_nhds
        (by rw [hΓ₀]; exact Metric.ball_mem_nhds q₀ hr₁)
    · exact (hshearc.continuousAt (Γ.open_source.mem_nhds hq₀Γ)).preimage_mem_nhds
        (by rw [hshear₀]; exact hN.mem_nhds hx₀N)
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := exists_chart_of_shear (Φ := Φ) (e := e) (B := Metric.ball q₀ r)
    Metric.isOpen_ball (fun q hq => (hr₁s (hrs (Metric.ball_subset_closedBall hq)).1).1.1)
    (fun q hq => (hr₁s (hrs (Metric.ball_subset_closedBall hq)).1).2) (fun q hq => (hΓ q hq).2)
    hΓs hΓs'
  -- short discs that meet the chart start near `x₀`
  have hK : IsCompact (shear F Φ e '' Metric.closedBall q₀ r) :=
    (isCompact_closedBall q₀ r).image_of_continuousOn
      (hshearc.mono fun q hq => (hr₁s (hrs hq).1).1.1)
  have hκK : κ.source ⊆ shear F Φ e '' Metric.closedBall q₀ r := fun y hy =>
    ⟨_, Metric.ball_subset_closedBall (hκ1 y hy).1, (hκ1 y hy).2⟩
  have hfar : ∀ᶠ c in 𝓝 (0 : P), ∀ x ∈ Nᶜ, F (x, c) ∉ κ.source := by
    have h := hN.isClosed_compl.isCompact.eventually_forall_of_forall_eventually (x₀ := (0 : P))
      (P := fun c x => F (x, c) ∉ shear F Φ e '' Metric.closedBall q₀ r) fun x hx => by
        refine (hF.continuous.comp continuous_swap).continuousAt.eventually
          (hK.isClosed.isOpen_compl.mem_nhds ?_)
        show F (x, 0) ∉ _
        rw [hF0]
        rintro ⟨q, hq, rfl⟩
        exact hx (hrs hq).2.2
    filter_upwards [h] with c hc x hx h' using hc x hx (hκK h')
  obtain ⟨δ₁, hδ₁, hfar'⟩ := Metric.eventually_nhds_iff_ball.1 hfar
  have hM : IsOpen (Φ.source ∩ Φ ⁻¹' Metric.ball q₀ (r / 2)) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball
  have hδ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < r₁ / 4 ∧ δ < r / 4 ∧ δ * (‖e‖ + 1) < δ₁ :=
    (eventually_lt_nhds (by positivity)).and ((eventually_lt_nhds (by positivity)).and
      ((continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using hδ₁)))
  filter_upwards [prod_mem_nhds hδ (hM.mem_nhds ⟨hx₀Φ, Metric.mem_ball_self (half_pos hr)⟩)]
    with p hp hp0
  obtain ⟨⟨hδ1, hδ2, hδ3⟩, hpM⟩ := hp
  have hlift : ∀ (q : E₄) (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ z : ℂ, ‖z‖ < p.1 →
      ‖lift q z.re (ε * z.im) - q‖ < 2 * p.1 := by
    intro q ε hε z hz
    refine (norm_lift_sub_le _ _ _).trans_lt ?_
    have h : |ε * z.im| = |z.im| := by
      rcases hε with rfl | rfl <;> simp
    rw [h, two_mul]
    exact add_lt_add ((Complex.abs_re_le_norm z).trans_lt hz)
      ((Complex.abs_im_le_norm z).trans_lt hz)
  have hnear : ∀ x ∈ C, ∀ z : ℂ, ‖z‖ < p.1 → disc F e m x z ∈ κ.source → x ∈ N := by
    intro x hx z hz hd
    by_contra hxN
    refine hfar' (z.re • e + z.im • m x) (mem_ball_zero_iff.2
      ((norm_re_smul_add_im_smul_le e (hm x hx).1 z).trans_lt ?_)) x hxN hd
    exact (mul_le_mul_of_nonneg_right hz.le (by positivity)).trans_lt hδ3
  have hrU : ∀ q ∈ Metric.ball q₀ r, q ∈ Γ.source ∧ q ∈ U := fun q hq =>
    (hr₁s (hrs (Metric.ball_subset_closedBall hq)).1).1
  -- the new coordinates of a point of the surface are the old ones
  have hcoord : ∀ y ∈ κ.source, y ∈ Φ.source ∧
      (y ∈ S ∨ (κ y).1 2 = 0 ∧ (κ y).1 3 = 0 → (κ y).1 = Φ y) := by
    intro y hy
    obtain ⟨hq, hqy⟩ := hκ1 y hy
    have hqΓ := (hrU _ hq).1
    have hyΦ : y ∈ Φ.source := by
      have := (hΓ _ hqΓ).2.1
      rwa [hqy] at this
    refine ⟨hyΦ, ?_⟩
    rintro (hyS | ⟨h2, h3⟩)
    · obtain ⟨h2, h3⟩ := (hΦS y hyΦ).1 hyS
      have h4 : Γ (κ y).1 = Φ y := by rw [(hΓ _ hqΓ).2.2, hqy]
      refine hinj hqΓ ?_ ?_
      · rw [← h4]
        exact (hr₁s (hrs (Metric.ball_subset_closedBall hq)).2.1).1.1
      · rw [hqy, hshear _ h2 h3]
        exact (Φ.left_inv' hyΦ).symm
    · have h4 := (hΓ _ hqΓ).1
      rw [planeProj_eq_self h2 h3] at h4
      have h5 := hshear _ h2 h3
      rw [hqy] at h5
      exact (Φ.right_inv' (hUt h4)).symm.trans (congrArg Φ h5.symm)
  refine ⟨κ, ⟨hκ, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy h1 h23 => ?_⟩, ?_⟩
  · obtain ⟨hyΦ, h⟩ := hcoord y hy
    constructor
    · intro hyS
      rw [h (.inl hyS)]
      exact (hΦS y hyΦ).1 hyS
    · intro h23
      rw [hΦS y hyΦ, ← h (.inr h23)]
      exact h23
  · obtain ⟨hyΦ, h⟩ := hcoord y hy
    constructor
    · intro hyC
      rw [h (.inl (hCS y hyΦ hyC))]
      exact (hΦC y hyΦ).1 hyC
    · intro h123
      rw [hΦC y hyΦ, ← h (.inr h123.2)]
      exact h123
  · by_cases hxN : x ∈ N
    · obtain ⟨hxΦ, hxr⟩ := hxN
      obtain ⟨-, h2', h3'⟩ := (hΦC x hxΦ).1 hx
      have hxr₁ : Φ x ∈ Metric.ball q₀ r₁ := Metric.ball_subset_ball (by linarith) hxr
      obtain ⟨ε, hε, hd⟩ := hdisc x hx hxΦ (hr₁s hxr₁).1.2
      refine ⟨ε, hε, fun z hz hzκ => ?_⟩
      obtain ⟨hq, hqy⟩ := hκ1 _ hzκ
      have hw : lift (Φ x) z.re (ε * z.im) ∈ Metric.ball q₀ r₁ := by
        have h4 := hlift (Φ x) ε hε z hz
        rw [← dist_eq_norm] at h4
        have h5 : dist (Φ x) q₀ < r₁ / 2 := hxr
        exact (dist_triangle _ (Φ x) _).trans_lt (by linarith)
      have hqw : (κ (disc F e m x z)).1 = lift (Φ x) z.re (ε * z.im) :=
        hinj (hrU _ hq).1 (hr₁s hw).1.1 (by rw [hqy, hd])
      have hxball : Φ x ∈ Metric.ball q₀ r := by
        rw [hqw, mem_ball_iff_norm] at hq
        rw [mem_ball_iff_norm]
        refine lt_of_le_of_lt ?_ hq
        have h4 := norm_planeProj_le (lift (Φ x) z.re (ε * z.im) - q₀)
        rwa [map_sub, planeProj_lift h2' h3', planeProj_eq_self h2 h3] at h4
      obtain ⟨h4, h5⟩ := hκ2 _ hxball
      rw [hshear _ h2' h3', show Φ.symm (Φ x) = x from Φ.left_inv' hxΦ] at h4 h5
      refine ⟨h4, ?_⟩
      obtain ⟨h1', -, -⟩ := (hΦC x hxΦ).1 hx
      rw [hqw, h5]
      simp [lift_apply, h1', h2', h3']
    · exact ⟨1, .inl rfl, fun z hz hzκ => absurd (hnear x hx z hz hzκ) hxN⟩
  · obtain ⟨hq, hqy⟩ := hκ1 y hy
    have hqU := (hΓ _ (hrU _ hq).1).1
    have hxs : Φ (Φ.symm (planeProj (κ y).1)) = planeProj (κ y).1 := Φ.right_inv' (hUt hqU)
    have hxΦ : Φ.symm (planeProj (κ y).1) ∈ Φ.source := Φ.map_target' (hUt hqU)
    have hxC : Φ.symm (planeProj (κ y).1) ∈ C := by
      rw [hΦC _ hxΦ, hxs]
      simp [h1]
    obtain ⟨ε, hε, hd⟩ := hdisc _ hxC hxΦ (by rwa [hxs])
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨_, hxC, ⟨(κ y).1 2, ε * (κ y).1 3⟩, ?_, ?_⟩
    · rw [← abs_of_pos hp0, ← sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      calc _ = (κ y).1 2 ^ 2 + (ε * ε) * (κ y).1 3 ^ 2 := by ring
        _ < _ := by rwa [hε2, one_mul]
    · rw [hd, hxs]
      refine Eq.trans (congrArg (shear F Φ e) ?_) hqy
      ext i
      rw [lift_apply, ← mul_assoc, hε2]
      fin_cases i <;> simp
  · filter_upwards [hM.mem_nhds hpM] with x hxM hxC z hz
    obtain ⟨hxΦ, hxr⟩ := hxM
    obtain ⟨ε, hε, hd⟩ := hdisc x hxC hxΦ (hrU _ (Metric.ball_subset_ball (by linarith) hxr)).2
    rw [hd]
    refine (hκ2 _ ?_).1
    have h4 := hlift (Φ x) ε hε z hz
    rw [← dist_eq_norm] at h4
    have h5 : dist (Φ x) q₀ < r / 2 := hxr
    exact (dist_triangle _ (Φ x) _).trans_lt (by linarith)

end AdditionalLemmas.NormalDiscs
