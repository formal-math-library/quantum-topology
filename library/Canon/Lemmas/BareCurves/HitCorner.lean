/-
A surface and a four-chain that leave a threefold in different directions do not meet nearby.
-/
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.DiscEmbedding.BoundaryPush

/-!
# Hits near a corner

Let a surface and a four-chain in six-space have a common boundary point on a threefold, and let
them leave the threefold there in different directions.  Then the maps near both of them that keep
the boundaries on the threefold have no hits near that point.

## Main results

* `BareCurves.TendsC1.eventually_exists_foot`: a point near the boundary is reached from a boundary
  point along a line in a chart, for all maps near a given one.
* `BareCurves.eventually_mem_boundary_of_isCorner`: there are no hits near a corner.
-/

open Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Charts

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {κ D : Type*}
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] {l : Filter κ} {f' : κ → D → E'}
  {f : D → E'} {K : Set D}

/-- The values converge locally uniformly. -/
theorem TendsC1.tendsto_apply (h : TendsC1 I 𝓘(ℝ, E') l f' f K) {p : D} (hp : p ∈ K) :
    Tendsto (fun q : κ × D => f' q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (f p)) := by
  have h1 := ((FiberBundle.continuous_proj E' (TangentSpace 𝓘(ℝ, E') (M := E'))).tendsto _).comp
    (h ⟨p, 0⟩ hp)
  have h2 : Tendsto (fun q : κ × D => (q.1, (⟨q.2, 0⟩ : TangentBundle I D))) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝 ⟨p, 0⟩) :=
    tendsto_fst.prodMk (((Bundle.contMDiff_zeroSection (IB := I) (n := 0) ℝ
      (TangentSpace I (M := D))).continuous.tendsto p).comp tendsto_snd)
  exact h1.comp h2

/-- The vectors that are constant in a chart vary continuously. -/
private theorem tendsto_symm_extChartAt (p : D) (v : E) :
    Tendsto (fun y => (⟨(extChartAt I p).symm y,
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y v⟩ : TangentBundle I D))
      (𝓝[(extChartAt I p).target] extChartAt I p p) (𝓝 ⟨p, v⟩) := by
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have h1 : Tendsto (fun y => e.toOpenPartialHomeomorph.symm ((extChartAt I p).symm y, v))
      (𝓝[(extChartAt I p).target] extChartAt I p p)
      (𝓝 (e.toOpenPartialHomeomorph.symm (p, v))) := by
    refine (e.toOpenPartialHomeomorph.continuousAt_symm (x := (p, v)) (by simp [e])).tendsto.comp ?_
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have h := (continuousOn_extChartAt_symm (I := I) p) _ (mem_extChartAt_target p)
    rwa [ContinuousWithinAt, extChartAt_to_inv] at h
  have h2 : ∀ y ∈ (extChartAt I p).target,
      e.toOpenPartialHomeomorph.symm ((extChartAt I p).symm y, v) = ⟨(extChartAt I p).symm y,
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y v⟩ := by
    intro y hy
    have hy' : (extChartAt I p).symm y ∈ (chartAt H p).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I p).map_target hy
    have h3 := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) hy'
    rw [(extChartAt I p).right_inv hy] at h3
    have h4 : e.toOpenPartialHomeomorph.symm ((extChartAt I p).symm y, v) =
        ⟨(extChartAt I p).symm y, e.symmL ℝ ((extChartAt I p).symm y) v⟩ := by
      rw [e.symmL_apply (R := ℝ) (by simpa [e] using hy')]
      exact (e.mk_symm (by simpa [e] using hy') v).symm
    exact h4.trans (congrArg (fun A : E →L[ℝ] TangentSpace I ((extChartAt I p).symm y) =>
      (⟨(extChartAt I p).symm y, A v⟩ : TangentBundle I D)) h3)
  have h3 := h2 _ (mem_extChartAt_target p)
  rw [extChartAt_to_inv, mfderivWithin_range_extChartAt_symm] at h3
  rw [h3] at h1
  exact h1.congr' (eventually_mem_nhdsWithin.mono h2)

/-- The derivatives in a chart converge locally uniformly. -/
theorem TendsC1.tendsto_mfderiv (h : TendsC1 I 𝓘(ℝ, E') l f' f K) {p : D} (hp : p ∈ K) (v : E) :
    Tendsto (fun q : κ × E => (show E' from mfderiv I 𝓘(ℝ, E') (f' q.1) ((extChartAt I p).symm q.2)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) q.2 v)))
      (l ×ˢ 𝓝[(extChartAt I p).target] extChartAt I p p)
      (𝓝 (show E' from mfderiv I 𝓘(ℝ, E') f p v)) := by
  have h1 := ((contMDiff_snd_tangentBundle_modelSpace E' 𝓘(ℝ, E') (n := 0)).continuous.tendsto
    _).comp (h ⟨p, v⟩ hp)
  exact h1.comp (tendsto_fst.prodMk ((tendsto_symm_extChartAt p v).comp tendsto_snd))

end Charts

section Foot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ} [NeZero n] {κ D : Type*}
  [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace n) D] [IsManifold (𝓡∂ n) ∞ D]
  {l : Filter κ} {f' : κ → D → E'} {f : D → E'} {K : Set D}

/-- A point near the boundary is reached from a boundary point `b` along a line in a chart, and all
maps near a given one have about the same velocity there. -/
theorem TendsC1.eventually_exists_foot (h : TendsC1 (𝓡∂ n) 𝓘(ℝ, E') l f' f K) (hK : IsOpen K)
    (hf' : ∀ k, ContMDiffOn (𝓡∂ n) 𝓘(ℝ, E') ∞ (f' k) K) {p : D} (hpK : p ∈ K)
    (hp : p ∈ (𝓡∂ n).boundary D) {P : κ × D → Prop} (hP : ∀ᶠ q in l ×ˢ 𝓝 p, P q) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in l ×ˢ 𝓝 p, ∃ b ∈ (𝓡∂ n).boundary D, ∃ y : ℝ, 0 ≤ y ∧ (y = 0 → q.2 = b) ∧
      P (q.1, b) ∧ ‖f' q.1 q.2 - f' q.1 b - y •
        (show E' from mfderiv (𝓡∂ n) 𝓘(ℝ, E') f p (EuclideanSpace.single 0 (1 : ℝ)))‖ ≤ ε * y := by
  set φ := extChartAt (𝓡∂ n) p with hφ
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he
  set a := (show E' from mfderiv (𝓡∂ n) 𝓘(ℝ, E') f p e) with ha
  have hpφ : φ.symm (φ p) = p := extChartAt_to_inv p
  have hsymm : Tendsto φ.symm (𝓝[φ.target] φ p) (𝓝 p) := by
    have h := (continuousOn_extChartAt_symm (I := 𝓡∂ n) p) _ (mem_extChartAt_target p)
    rwa [ContinuousWithinAt, extChartAt_to_inv] at h
  have hb : ∀ x ∈ φ.target, φ.symm x ∈ (𝓡∂ n).boundary D ↔ x 0 = 0 := fun x hx => by
    rw [DiscEmbedding.mem_boundary_iff_extChartAt_eq_zero (φ.map_target hx), φ.right_inv hx]
  -- what holds near the point in the chart
  have h1 : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ n)] φ p, q.2 ∈ φ.target ∧ P (q.1, φ.symm q.2) ∧
      φ.symm q.2 ∈ K ∧ ‖(show E' from mfderiv (𝓡∂ n) 𝓘(ℝ, E') (f' q.1) (φ.symm q.2)
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) φ.symm (range (𝓡∂ n)) q.2 e)) - a‖ ≤
          ε := by
    rw [← nhdsWithin_extChartAt_target_eq]
    refine (tendsto_snd.eventually eventually_mem_nhdsWithin).and
      (((tendsto_fst.prodMk (hsymm.comp tendsto_snd)).eventually hP).and
        ((tendsto_snd.eventually (hsymm.eventually (hK.mem_nhds hpK))).and ?_))
    filter_upwards [(h.tendsto_mfderiv hpK e).eventually (Metric.closedBall_mem_nhds _ hε)] with
      q hq using mem_closedBall_iff_norm.1 hq
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 h1
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  have hp0 : φ p 0 = 0 := (hb _ (mem_extChartAt_target p)).1 (by rwa [hpφ])
  have hφc : ContinuousAt φ p := continuousAt_extChartAt p
  have hfoot : ContinuousAt (fun p' => φ p' - φ p' 0 • e) p := by fun_prop
  filter_upwards [tendsto_fst.eventually hU,
    tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ n) p),
    tendsto_snd.eventually (hφc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    tendsto_snd.eventually (hfoot.preimage_mem_nhds (by
      rw [hp0, zero_smul, sub_zero]
      exact Metric.ball_mem_nhds (φ p) hr))] with q hqU hqs hq1 hq2
  set x := φ q.2 with hx
  have hrange : range (𝓡∂ n) = {z | 0 ≤ z 0} := range_modelWithCornersEuclideanHalfSpace n
  have hx0 : 0 ≤ x 0 := by
    have h : x ∈ range (𝓡∂ n) := mem_range_self _
    rwa [hrange] at h
  have hray : ∀ s ∈ Icc 0 (x 0), x - x 0 • e + s • e ∈ range (𝓡∂ n) ∧
      V (x - x 0 • e + s • e) := by
    intro s hs
    have h2 : x - x 0 • e + s • e ∈ range (𝓡∂ n) := by
      rw [hrange]
      simpa [e] using hs.1
    refine ⟨h2, hrV ⟨?_, h2⟩⟩
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0, Icc_self] at hs
      simpa [mem_singleton_iff.1 hs] using hq2
    · convert (convex_ball (φ p) r).add_smul_sub_mem hq2 hq1
        (t := s / x 0) ⟨by have := hs.1; positivity, (div_le_one h0).2 hs.2⟩ using 2
      rw [sub_sub_cancel, smul_smul, div_mul_cancel₀ _ h0.ne']
  have hfoot0 := hUV hqU (hray 0 ⟨le_rfl, hx0⟩).2
  rw [zero_smul, add_zero] at hfoot0
  refine ⟨φ.symm (x - x 0 • e), (hb _ hfoot0.1).2 (by simp [e]), x 0, hx0, fun h => ?_,
    hfoot0.2.1, ?_⟩
  · rw [h, zero_smul, sub_zero, hx, φ.left_inv hqs]
  have hderiv : ∀ s ∈ Icc 0 (x 0), HasDerivWithinAt
      (fun s => f' q.1 (φ.symm (x - x 0 • e + s • e)) - s • a)
      ((show E' from mfderiv (𝓡∂ n) 𝓘(ℝ, E') (f' q.1) (φ.symm (x - x 0 • e + s • e))
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) φ.symm (range (𝓡∂ n))
          (x - x 0 • e + s • e) e)) - a) (Icc 0 (x 0)) s := by
    intro s hs
    obtain ⟨h3, -, h4, -⟩ := hUV hqU (hray s hs).2
    have h5 := (((hf' q.1).contMDiffAt (hK.mem_nhds h4)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (x - x 0 • e + s • e)
        (mdifferentiableWithinAt_extChartAt_symm h3).hasMFDerivWithinAt
    have h6 := (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h5).comp_hasDerivWithinAt s
      (((hasDerivWithinAt_id s (Icc 0 (x 0))).smul_const e).const_add (x - x 0 • e)) fun s hs =>
        (hray s hs).1
    have h7 := h6.sub ((hasDerivWithinAt_id s _).smul_const a)
    rw [one_smul, one_smul] at h7
    exact h7
  have h2 := (convex_Icc 0 (x 0)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun s hs => (hUV hqU (hray s hs).2).2.2.2) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩
  simp only [sub_add_cancel, zero_smul, add_zero, sub_zero, Real.norm_of_nonneg hx0] at h2
  rw [hx, φ.left_inv hqs] at h2
  rw [sub_right_comm]
  exact h2

end Foot

/-- Three directions with only `0` in common. -/
private theorem exists_bound_of_corner {F E' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {L : F →L[ℝ] E'}
    (hL : Function.Injective L) {a b : E'} (h : ∀ y q : ℝ, 0 ≤ y → 0 ≤ q →
      (∃ τ, L τ = y • a - q • b) → y = 0 ∧ q = 0) :
    ∃ c > 0, ∀ τ, ∀ y q : ℝ, 0 ≤ y → 0 ≤ q → ‖L τ + y • a - q • b‖ ≤ c * (‖τ‖ + y + q) →
      y = 0 ∧ q = 0 := by
  let Λ := L.coprod (((ContinuousLinearMap.id ℝ ℝ).smulRight a).coprod
      (-(ContinuousLinearMap.id ℝ ℝ).smulRight b))
  have hΛ : ∀ x, Λ x = L x.1 + x.2.1 • a - x.2.2 • b := fun x => by
    simp [Λ, sub_eq_add_neg, add_assoc]
  let C := {x : F × ℝ × ℝ | 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
  have hC : IsClosed C := (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).and
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
  obtain ⟨c, hc, h1⟩ := ((isCompact_sphere (0 : F × ℝ × ℝ) 1).inter_right hC).exists_forall_le'
    (f := fun x => ‖Λ x‖) (by fun_prop) (a := 0) fun x hx => norm_pos_iff.2 fun h0 => by
      rw [hΛ] at h0
      obtain ⟨h2, h3⟩ := h x.2.1 x.2.2 hx.2.1 hx.2.2 ⟨-x.1, by
        rw [map_neg, neg_eq_iff_add_eq_zero, ← add_sub_assoc, h0]⟩
      have h4 := mem_sphere_zero_iff_norm.1 hx.1
      rw [h2, h3, zero_smul, zero_smul, add_zero, sub_zero, map_eq_zero_iff L hL] at h0
      simp [Prod.norm_def, h0, h2, h3] at h4
  refine ⟨c / 4, by positivity, fun τ y q hy hq h2 => ?_⟩
  have h3 : ‖τ‖ + y + q ≤ 3 * ‖(τ, y, q)‖ := by
    have := norm_fst_le (τ, y, q)
    have := (le_abs_self y).trans ((norm_fst_le (y, q)).trans (norm_snd_le (τ, y, q)))
    have := (le_abs_self q).trans ((norm_snd_le (y, q)).trans (norm_snd_le (τ, y, q)))
    linarith
  rcases eq_or_ne (τ, y, q) 0 with h0 | h0
  · simpa using congrArg Prod.snd h0
  have h4 := norm_pos_iff.2 h0
  have h5 := h1 (‖(τ, y, q)‖⁻¹ • (τ, y, q)) ⟨by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4.ne'],
    mul_nonneg (by positivity) hy, mul_nonneg (by positivity) hq⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ h4, hΛ] at h5
  nlinarith

section Corner

variable {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room}

/-- The threefold near one of its points. -/
private theorem eventually_norm_sub_le (hj : ContMDiff (𝓡 3) 𝓘(ℝ, Room) ∞ j) (m : U) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r : U × U in 𝓝 m ×ˢ 𝓝 m, ‖j r.1 - j r.2 - (show R3 →L[ℝ] Room from
      mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) (r.1 - r.2)‖ ≤ ε * ‖(r.1 - r.2 : R3)‖ := by
  set φ := extChartAt (𝓡 3) m with hφ
  have hφ1 : ∀ m' : U, φ m' = m' := fun m' => rfl
  have hφ2 : ∀ᶠ m' : U in 𝓝 m, φ.symm (m' : R3) = m' := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) m] with m' hm'
    rw [← hφ1, φ.left_inv hm']
  have hJ : ContDiffAt ℝ ∞ (j ∘ φ.symm) (φ m) := by
    have h := (contMDiffAt_iff.1 (hj m)).2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h
  have h1 : (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) =
      fderiv ℝ (j ∘ φ.symm) (φ m) := by
    have h := ((hj m).mdifferentiableAt (by simp)).mfderiv
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    exact h
  have h2 := (hJ.hasStrictFDerivAt (by simp)).isLittleO.def hε
  rw [← h1, nhds_prod_eq, hφ1] at h2
  have h3 : Tendsto (fun r : U × U => ((r.1 : R3), (r.2 : R3))) (𝓝 m ×ˢ 𝓝 m)
      (𝓝 (m : R3) ×ˢ 𝓝 (m : R3)) :=
    (continuous_subtype_val.tendsto m).prodMap (continuous_subtype_val.tendsto m)
  filter_upwards [h3.eventually h2, tendsto_fst.eventually hφ2, tendsto_snd.eventually hφ2] with
    r hr hr1 hr2
  rwa [Function.comp_apply, Function.comp_apply, hr1, hr2] at hr

/-- The threefold is immersed. -/
theorem IsCore.injective_mfderiv (hj : IsCore j N) (m : U) :
    Function.Injective (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) := by
  refine (injective_iff_map_eq_zero _).2 fun τ hτ => ?_
  have h1 := LinearMap.det_eq_zero_iff_ker_ne_bot.not.1 (hj.det_neg m).ne
  rw [not_not] at h1
  refine congrArg Prod.fst (LinearMap.ker_eq_bot'.1 h1 (τ, 0) ?_)
  have h2 : halves ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ + N m 0) = 0 := by
    rw [hτ, map_zero, add_zero, map_zero]
  exact h2

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {K : Set S} {f : S → Room}
  {g : W → Room}

/-- **Corners.** Near a corner there are no hits, also for nearby maps. -/
theorem eventually_mem_boundary_of_isCorner (hj : IsCore j N) {κ : Type*} {l : Filter κ}
    {f' : κ → S → Room} {g' : κ → W → Room} (hK : IsOpen K)
    (hf' : ∀ k, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Room) ∞ (f' k) K)
    (hg' : ∀ k, ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ (g' k))
    (hff' : TendsC1 (𝓡∂ 2) 𝓘(ℝ, Room) l f' f K) (hgg' : TendsC1 (𝓡∂ 4) 𝓘(ℝ, Room) l g' g univ)
    {p : S} (hpK : p ∈ K) (hp : p ∈ (𝓡∂ 2).boundary S) {w : W} (hw : w ∈ (𝓡∂ 4).boundary W)
    (hpw : f p = g w) {m : U} (hm : j m = f p) (h : IsCorner j f g p w)
    (hfj : ∀ᶠ q in l ×ˢ 𝓝 p, q.2 ∈ (𝓡∂ 2).boundary S → f' q.1 q.2 ∈ range j)
    (hgj : ∀ᶠ q in l ×ˢ 𝓝 w, q.2 ∈ (𝓡∂ 4).boundary W → g' q.1 q.2 ∈ range j) :
    ∀ᶠ q in l ×ˢ 𝓝 (p, w), f' q.1 q.2.1 = g' q.1 q.2.2 →
      q.2.1 ∈ (𝓡∂ 2).boundary S ∧ q.2.2 ∈ (𝓡∂ 4).boundary W := by
  obtain ⟨c, hc, hcorner⟩ := exists_bound_of_corner (hj.injective_mfderiv m) (h m hm)
  obtain ⟨O, hO, hjO⟩ := mem_prod_self_iff.1 (eventually_norm_sub_le hj.contMDiff m hc)
  obtain ⟨O', hO', hjO'⟩ : ∃ O' ∈ 𝓝 (j m), j ⁻¹' O' ⊆ O := by
    rwa [hj.isEmbedding.isInducing.nhds_eq_comap m] at hO
  have h1 := hff'.eventually_exists_foot hK hf' hpK hp (hfj.and
    ((hff'.tendsto_apply hpK).eventually (hm ▸ hO'))) hc
  have h2 := hgg'.eventually_exists_foot isOpen_univ (fun k => (hg' k).contMDiffOn) (mem_univ w) hw
    (hgj.and ((hgg'.tendsto_apply (mem_univ w)).eventually (hpw ▸ hm ▸ hO'))) hc
  have h3 : Tendsto (fun q : κ × S × W => (q.1, q.2.1)) (l ×ˢ 𝓝 (p, w)) (l ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto (p, w)).comp tendsto_snd)
  have h4 : Tendsto (fun q : κ × S × W => (q.1, q.2.2)) (l ×ˢ 𝓝 (p, w)) (l ×ˢ 𝓝 w) :=
    tendsto_fst.prodMk ((continuous_snd.tendsto (p, w)).comp tendsto_snd)
  filter_upwards [h3.eventually h1, h4.eventually h2] with q ⟨b, hb, y, hy, hy0, hbj, hby⟩
    ⟨b', hb', y', hy', hy0', hbj', hby'⟩ hq
  obtain ⟨m', hm'⟩ := hbj.1 hb
  obtain ⟨m'', hm''⟩ := hbj'.1 hb'
  have h5 := hjO (mk_mem_prod (hjO' (mem_preimage.2 (hm' ▸ hbj.2)))
    (hjO' (mem_preimage.2 (hm'' ▸ hbj'.2))))
  obtain ⟨h6, h7⟩ := hcorner (m' - m'') y y' hy hy' (by
    refine (le_of_eq_of_le ?_ ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) hby'))).trans
      ((add_le_add_left (add_le_add h5 hby) _).trans_eq ?_)
    · rw [← norm_neg, hm', hm'', hq]
      congr 1
      abel
    · ring)
  exact ⟨hy0 h6 ▸ hb, hy0' h7 ▸ hb'⟩

end Corner

end BareCurves
