/-
Lemmas only: the hits of a surface that passes the boundary of a four-manifold.
-/
import Canon.Lemmas.BareCurves.HitCoordinates
import Canon.Lemmas.Manifold.SignedZeros.HalfSpace

/-!
# A surface that passes the boundary of a four-manifold

A surface and a four-manifold with boundary move in six-space.  If an interior point of the surface
passes a boundary point of the four-manifold, then one hit appears or disappears.

## Main result

* `BareCurves.exists_eventually_hasZeroNumber`
-/

open Filter Manifold Metric Module Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The coordinate space. -/
private abbrev V (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The derivative in the coordinates at a boundary point. -/
theorem hasFDerivWithinAt_chartParameter {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₀ : W} (hw : w₀ ∈ (𝓡∂ n).boundary W)
    (A : V n ≃L[ℝ] V n) {g : ℝ × W → F} {t₀ : ℝ} {g' : ℝ × V n →L[ℝ] F}
    (hg : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, F) g (t₀, w₀) g') :
    HasFDerivWithinAt (fun q : ℝ × V n => g (t₀ + q.1, chartParameter w₀ A q.2))
      (g'.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap (A : V n →L[ℝ] V n))) {q | 0 ≤ A q.2 0} 0 := by
  let e := extChartAt (𝓡∂ n) w₀
  have he0 : e w₀ 0 = 0 :=
    (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ w₀)).1 hw
  have h1 : HasFDerivWithinAt (fun z : ℝ × V n => g (z.1, e.symm z.2)) g'
      (range (𝓘(ℝ, ℝ).prod (𝓡∂ n))) (t₀, e w₀) := by
    have h2 := hg.2
    rw [writtenInExtChartAt, extChartAt_prod] at h2
    exact h2
  have h3 : HasFDerivAt (fun q : ℝ × V n => (t₀ + q.1, e w₀ + A q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (A : V n →L[ℝ] V n)) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) _).const_add t₀).prodMap (p := (0 : ℝ × V n))
      (A.hasFDerivAt.const_add (e w₀))
  refine HasFDerivWithinAt.comp (t := range (𝓘(ℝ, ℝ).prod (𝓡∂ n))) (0 : ℝ × V n) (by simpa using h1)
    h3.hasFDerivWithinAt fun q hq => ?_
  have h4 : e w₀ + A q.2 ∈ range (𝓡∂ n) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (e w₀ + A q.2) 0
    rwa [PiLp.add_apply, he0, zero_add]
  obtain ⟨y, hy⟩ := h4
  exact ⟨(t₀ + q.1, y), Prod.ext rfl hy⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **A surface passes the boundary of a four-manifold**: one hit appears or disappears. -/
theorem exists_eventually_hasZeroNumber {f : ℝ × S → Room} (hf : Continuous f) {g : ℝ × W → Room}
    (hg : Continuous g) {t₀ : ℝ} {w₀ : W} (hw : w₀ ∈ (𝓡∂ 4).boundary W) {α : V 2 → S} {ρ : ℝ}
    (hρ : 0 < ρ) (hα : IsOrientedParameter (BorderedRiemannSurface.orientation S) (ball 0 ρ) α)
    (hfg : f (t₀, α 0) = g (t₀, w₀)) {f' : ℝ × V 2 →L[ℝ] Room}
    (hf' : HasFDerivAt (fun q : ℝ × V 2 => f (q.1, α q.2)) f' (t₀, 0)) {g' : ℝ × V 4 →L[ℝ] Room}
    (hg' : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) g (t₀, w₀) g') {A : V 4 ≃L[ℝ] V 4}
    {c : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) w₀)}
    (hc : o.toFun w₀ = (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation)
    (hA : ∀ i, A (EuclideanSpace.single i 1) = c i) {T : Room →L[ℝ] Room} (hT : T.det ≠ 0)
    (hT' : ∀ x, T x = f' (0, x.1) - g' (0, A x.2)) {z : Room} (hz : T z = g' (1, 0) - f' (1, 0))
    (hz0 : A z.2 0 ≠ 0) {O : Set (S × W)} (hO : O ∈ 𝓝 (α 0, w₀)) :
    ∃ N ⊆ O, IsOpen N ∧ (α 0, w₀) ∈ N ∧ ∀ᶠ t in 𝓝[≠] t₀, ∀ κ κ',
      IsInsideAtlas (BorderedRiemannSurface.orientation S) κ → IsInsideAtlas o κ' →
        HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | ((r.1 : S), (r.2 : W)) ∈ N}
          (fun r => f (t, r.1) - g (t, r.2))
            (if 0 < (t - t₀) * A z.2 0 then (SignType.sign T.det : ℤ) else 0) := by
  let l : Room →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).comp ((A : V 4 →L[ℝ] V 4).comp (.snd ℝ _ _))
  let F (q : ℝ × Room) : Room := f (t₀ + q.1, α q.2.1) - g (t₀ + q.1, chartParameter w₀ A q.2.2)
  have h0 : chartParameter w₀ A 0 = w₀ := by
    rw [chartParameter, map_zero, add_zero, extChartAt_to_inv]
  have hF0 : F 0 = 0 := by simp [F, h0, hfg]
  have hF : HasFDerivWithinAt F (T.comp (.snd ℝ ℝ Room -
      (ContinuousLinearMap.fst ℝ ℝ Room).smulRight z)) {q | 0 ≤ l q.2} 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × Room => (t₀ + q.1, q.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ Room).prod
          ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ ℝ Room))) 0 :=
      (hasFDerivAt_fst.const_add t₀).prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd)
    have h2 : HasFDerivAt (fun q : ℝ × Room => (q.1, q.2.2))
        ((ContinuousLinearMap.fst ℝ ℝ Room).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ ℝ Room))) 0 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_snd)
    have h3 := (HasFDerivAt.comp (0 : ℝ × Room) (by simpa using hf') h1).hasFDerivWithinAt
      (s := {q | 0 ≤ l q.2})
    have h4 := (hasFDerivWithinAt_chartParameter hw A hg').comp (0 : ℝ × Room)
      (s := {q | 0 ≤ l q.2}) h2.hasFDerivWithinAt fun q hq => hq
    refine (h3.sub h4).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    obtain ⟨s, x⟩ := q
    have h5 : f' (s, x.1) = f' (0, x.1) + s • f' (1, 0) := by
      rw [← map_smul, ← map_add]
      simp
    have h6 : g' (s, A x.2) = g' (0, A x.2) + s • g' (1, 0) := by
      rw [← map_smul, ← map_add]
      simp
    show f' (s, x.1) - g' (s, A x.2) = T (x - s • z)
    rw [map_sub, map_smul, hT', hz, h5, h6]
    module
  obtain ⟨O₁, hO₁, O₂, hO₂, hO₁₂⟩ := mem_nhds_prod_iff.1 hO
  have hα0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ball 0 δ ⊆ ball (0 : V 2) ρ ∩ α ⁻¹' O₁ := by
    have h1 := (hα.contMDiffOn.contMDiffAt (ball_mem_nhds 0 hρ)).continuousAt hO₁
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds 0 hρ) h1)
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ using (ball_subset_ball hδ.2.le).trans h2
  have hpar := eventually_isOrientedParameter hw hc hA hO₂
  have hFc : ∀ᶠ q in 𝓝 (0 : ℝ × Room), 0 < l q.2 → ContinuousAt (fun x => F (q.1, x)) q.2 := by
    obtain ⟨ε, ⟨h1, -⟩, hε⟩ := (hpar.and self_mem_nhdsWithin).exists
    have h2 : Tendsto (fun q : ℝ × Room => q.2) (𝓝 0) (𝓝 (0, 0)) := continuous_snd.tendsto 0
    filter_upwards [h2 (prod_mem_nhds (ball_mem_nhds 0 hρ) (ball_mem_nhds 0 hε))] with q hq hq0
    have h3 := (hα.contMDiffAt hq.1).continuousAt
    have h4 := (h1.contMDiffAt ⟨mem_ball_zero_iff.1 hq.2, hq0⟩).continuousAt
    exact (hf.continuousAt.comp (continuousAt_const.prodMk (h3.comp continuousAt_fst))).sub
      (hg.continuousAt.comp (continuousAt_const.prodMk (h4.comp continuousAt_snd)))
  obtain ⟨δ, ⟨h1, h2, h3, N, hN, hNo, hwN, hN'⟩, hδ⟩ :=
    (((eventually_hasZeroNumber_halfSpace hT hF0 hF hFc hz0).and (hα0.and hpar)).and
      self_mem_nhdsWithin).exists
  have hαδ := hα.mono isOpen_ball fun x hx => (h2 hx).1
  refine ⟨(α '' ball 0 δ) ×ˢ N,
    (prod_mono (image_subset_iff.2 fun x hx => (h2 hx).2) hN).trans hO₁₂, hαδ.isOpen_image.prod hNo,
    ⟨mem_image_of_mem α (mem_ball_self hδ), hwN⟩, ?_⟩
  have h4 : Tendsto (fun t => t - t₀) (𝓝[≠] t₀) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (((continuous_sub_right t₀).tendsto'
      t₀ 0 (sub_self t₀)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using sub_ne_zero.2 ht)
  filter_upwards [h4.eventually h1] with t ht κ κ' hκ hκ'
  have h5 : {x : Room | ‖x‖ < δ ∧ 0 < l x} = ball 0 δ ×ˢ {y | ‖y‖ < δ ∧ 0 < A y 0} := by
    ext x
    rw [mem_prod, mem_ball_zero_iff]
    exact ⟨fun h => ⟨(le_max_left _ _).trans_lt h.1, (le_max_right _ _).trans_lt h.1, h.2⟩,
      fun h => ⟨max_lt h.1 h.2.1, h.2.2⟩⟩
  have h6 : {r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W |
      ((r.1 : S), (r.2 : W)) ∈ (α '' ball 0 δ) ×ˢ N} = {r | (r.1 : S) ∈ α '' ball 0 δ ∧
        (r.2 : W) ∈ chartParameter w₀ A '' {y | ‖y‖ < δ ∧ 0 < A y 0}} := by
    rw [← hN']
    ext r
    exact and_congr_right fun _ => ⟨fun h => ⟨h, r.2.2⟩, fun h => h.1⟩
  rw [h6]
  refine hαδ.hasZeroNumber h3 (f := fun p => f (t, p)) (g := fun w => g (t, w)) ?_ hκ hκ'
  rw [h5] at ht
  exact ht.congr fun x _ => by simp [F]

end BareCurves
