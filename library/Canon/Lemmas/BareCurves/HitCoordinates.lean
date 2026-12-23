/-
Lemmas only: oriented coordinates of the surface and of the four-manifold near a hit.
-/
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.SignedZeros.Restrict
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# Hits in oriented coordinates

The number of hits of a surface with a four-manifold can be counted in oriented parametrisations of
open parts of both.  Near a boundary point there are parametrisations with a given derivative.

## Main definitions

* `BareCurves.IsOrientedParameter o A α`: `α` is an oriented parametrisation by the open set `A`.
* `BareCurves.chartParameter w₀ A`: the parametrisation near `w₀` with the derivative `A`.

## Main results

* `BareCurves.IsOrientedParameter.hasZeroNumber`: the number of hits in coordinates.
* `BareCurves.eventually_isOrientedParameter`: coordinates near a boundary point.

This file contains definitions for lemmas only.
-/

open Filter Manifold Metric Module Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The coordinate space. -/
private abbrev V (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

section Parameter

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W] {o : Manifold.Orientation (𝓡∂ n) W} {A : Set (EuclideanSpace ℝ (Fin n))}
  {α : EuclideanSpace ℝ (Fin n) → W}

/-- The map `α` is an oriented parametrisation of a part of the interior of a manifold by the open
set `A`. -/
structure IsOrientedParameter (o : Manifold.Orientation (𝓡∂ n) W)
    (A : Set (EuclideanSpace ℝ (Fin n))) (α : EuclideanSpace ℝ (Fin n) → W) : Prop where
  isOpen : IsOpen A
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡∂ n) ∞ α A
  injOn : InjOn α A
  preservesAt : ∀ x ∈ A, (Manifold.Orientation.euclidean n).PreservesAt o α x

namespace IsOrientedParameter

variable (h : IsOrientedParameter o A α)
include h

/-- The coordinates are smooth. -/
theorem contMDiffAt {x : V n} (hx : x ∈ A) : ContMDiffAt (𝓡 n) (𝓡∂ n) ∞ α x :=
  h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)

/-- The coordinates are a local homeomorphism. -/
theorem map_nhds_eq {x : V n} (hx : x ∈ A) : map α (𝓝 x) = 𝓝 (α x) :=
  Manifold.map_nhds_eq_of_surjective_mfderiv ((h.contMDiffAt hx).of_le (by simp))
    (h.preservesAt x hx).bijective_mfderiv.2 BoundarylessManifold.isInteriorPoint

/-- The coordinates have an open image. -/
theorem isOpen_image : IsOpen (α '' A) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h.map_nhds_eq hx ▸ image_mem_map (h.isOpen.mem_nhds hx)

/-- The coordinates on a smaller set. -/
theorem mono {B : Set (V n)} (hB : IsOpen B) (hBA : B ⊆ A) : IsOrientedParameter o B α :=
  ⟨hB, h.contMDiffOn.mono hBA, h.injOn.mono hBA, fun x hx => h.preservesAt x (hBA hx)⟩

/-- The coordinates as a map to the interior. -/
private theorem exists_lift : ∃ φ : V n → (𝓡∂ n).interior W, (∀ x ∈ A, (φ x : W) = α x) ∧
    (∀ x ∈ A, map φ (𝓝 x) = 𝓝 (φ x)) ∧ ∀ κ, IsInsideAtlas o κ → ∀ x ∈ A,
      ContDiffAt ℝ ∞ (κ (φ x) ∘ φ) x ∧ 0 < (fderiv ℝ (κ (φ x) ∘ φ) x).det := by
  have h1 (x : V n) : ∃ q : (𝓡∂ n).interior W, x ∈ A → (q : W) = α x := by
    by_cases hx : x ∈ A
    · exact ⟨⟨α x, ((h.contMDiffAt hx).mdifferentiableAt
        (by simp)).isInteriorPoint_of_surjective_mfderiv (h.preservesAt x hx).bijective_mfderiv.2
          BoundarylessManifold.isInteriorPoint⟩, fun _ => rfl⟩
    · have : Nonempty W := ⟨α x⟩
      obtain ⟨q, hq⟩ := ((𝓡∂ n).dense_interior (M := W)).nonempty
      exact ⟨⟨q, hq⟩, fun h => absurd h hx⟩
  choose φ hφ using h1
  have hφα {x : V n} (hx : x ∈ A) : (fun y => (φ y : W)) =ᶠ[𝓝 x] α := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using hφ y hy
  have hint : IsOpen ((𝓡∂ n).interior W) := (𝓡∂ n).isOpen_interior (n := ∞) (by simp)
  refine ⟨φ, hφ, fun x hx => map_injective Subtype.val_injective ?_, fun κ hκ x hx => ?_⟩
  · rw [hint.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map, hφ x hx]
    exact (map_congr (hφα hx)).trans (h.map_nhds_eq hx)
  · exact contDiffAt_and_det_pos_of_preservesAt (hκ.contMDiffOn (φ x)) (hκ.preservesAt (φ x))
      ((h.contMDiffAt hx).congr_of_eventuallyEq (hφα hx))
      ((h.preservesAt x hx).congr_of_eventuallyEq (hφα hx).symm) (hκ.isOrientedAtlas.mem_source _)

end IsOrientedParameter

/-- The parametrisation near `w₀` by the chart there, with the derivative `A`. -/
def chartParameter (w₀ : W) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : W :=
  (extChartAt (𝓡∂ n) w₀).symm (extChartAt (𝓡∂ n) w₀ w₀ + A y)

/-- **Coordinates near a boundary point**, with a given derivative. -/
theorem eventually_isOrientedParameter {w₀ : W} (hw : w₀ ∈ (𝓡∂ n).boundary W) {A : V n ≃L[ℝ] V n}
    {c : Basis (Fin n) ℝ (TangentSpace (𝓡∂ n) w₀)}
    (hc : o.toFun w₀ = (c.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation)
    (hA : ∀ i, A (EuclideanSpace.single i 1) = c i) {O : Set W} (hO : O ∈ 𝓝 w₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOrientedParameter o {y | ‖y‖ < δ ∧ 0 < A y 0} (chartParameter w₀ A) ∧
      ∃ N ⊆ O, IsOpen N ∧ w₀ ∈ N ∧
        N ∩ (𝓡∂ n).interior W = chartParameter w₀ A '' {y | ‖y‖ < δ ∧ 0 < A y 0} := by
  let e := extChartAt (𝓡∂ n) w₀
  let ψ (w : W) : V n := A.symm (e w - e w₀)
  have he0 : e w₀ 0 = 0 :=
    (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ w₀)).1 hw
  have hψ : ContMDiffOn (𝓡∂ n) (𝓡 n) ∞ ψ e.source :=
    A.symm.contDiff.contMDiff.comp_contMDiffOn
      ((extChartAt_source (I := 𝓡∂ n) w₀ ▸ contMDiffOn_extChartAt).sub contMDiffOn_const)
  have hψ0 {w : W} (hw : w ∈ e.source) : ContMDiffAt (𝓡∂ n) (𝓡 n) ∞ ψ w :=
    hψ.contMDiffAt ((isOpen_extChartAt_source w₀).mem_nhds hw)
  have hw₀ : w₀ ∈ e.source := mem_extChartAt_source w₀
  have h1 : o.PreservesAt (Manifold.Orientation.euclidean n) ψ w₀ := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin c (EuclideanSpace.basisFun (Fin n) ℝ).toBasis hc ?_ ?_
    · exact Basis.orientation_reindex _ _ |>.symm
    · have h2 (v : V n) : (show V n from mfderiv (𝓡∂ n) (𝓡 n) ψ w₀ v) = A.symm v := by
        have h3 : HasFDerivAt (fun y => A.symm (y - e w₀)) (A.symm : V n →L[ℝ] V n) (e w₀) :=
          A.symm.hasFDerivAt.comp (e w₀) ((hasFDerivAt_id _).sub_const _)
        have h4 := (h3.hasMFDerivAt.comp w₀
          ((contMDiffAt_extChartAt (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
        rw [mfderiv_extChartAt_self] at h4
        exact DFunLike.congr_fun h4 v
      have h3 : (fun i => (show V n from mfderiv (𝓡∂ n) (𝓡 n) ψ w₀ (c i))) =
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
        ext1 i
        exact (h2 _).trans ((A.symm_apply_eq.2 (hA i).symm).trans (by simp))
      exact (zero_lt_one' ℝ).trans_eq ((congrArg _ h3).trans (Basis.det_self _)).symm
  have h2 : ∀ᶠ w in 𝓝 w₀, w ∈ e.source ∧ w ∈ O ∧
      o.PreservesAt (Manifold.Orientation.euclidean n) ψ w := by
    filter_upwards [(isOpen_extChartAt_source w₀).mem_nhds hw₀, hO,
      h1.eventually ((hψ0 hw₀).of_le (by simp))] with w h h' h'' using ⟨h, h', h''⟩
  obtain ⟨N, hN, hNo, hwN⟩ := eventually_nhds_iff.1 h2
  -- the parametrisation
  have h3 : ∀ᶠ y in 𝓝 (0 : V n), 0 ≤ A y 0 →
      e w₀ + A y ∈ e.target ∧ chartParameter w₀ A y ∈ N := by
    have h4 : Tendsto (fun y => e w₀ + A y) (𝓝 0) (𝓝 (e w₀)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h5 : Tendsto e.symm (𝓝[range (𝓡∂ n)] e w₀) (𝓝 w₀) :=
      (map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ n) w₀).le
    filter_upwards [h4.eventually (eventually_nhdsWithin_iff.1
      ((h5.eventually (hNo.mem_nhds hwN)).and
        (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) w₀)))] with y hy hy0
    refine (hy ?_).symm
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (e w₀ + A y) 0
    rwa [PiLp.add_apply, he0, zero_add]
  obtain ⟨δ₀, hδ₀, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have h5 {y : V n} (hy : ‖y‖ < δ) (hy' : 0 ≤ A y 0) :
      e w₀ + A y ∈ e.target ∧ chartParameter w₀ A y ∈ N ∧ ψ (chartParameter w₀ A y) = y ∧
        e (chartParameter w₀ A y) 0 = A y 0 := by
    obtain ⟨h6, h7⟩ := h4 y (mem_ball_zero_iff.2 (hy.trans hδ.2)) hy'
    have h8 : e (chartParameter w₀ A y) = e w₀ + A y := e.right_inv h6
    exact ⟨h6, h7, by simp [ψ, h8], by simp [h8, he0]⟩
  have hB : IsOpen {y : V n | ‖y‖ < δ ∧ 0 < A y 0} :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin n)).continuous.comp A.continuous))
  have hβ : ContMDiffOn (𝓡 n) (𝓡∂ n) ∞ (chartParameter w₀ A) {y | ‖y‖ < δ ∧ 0 < A y 0} :=
    (contMDiffOn_extChartAt_symm w₀).comp (contDiff_const.add A.contDiff).contMDiff.contMDiffOn
      fun y hy => (h5 hy.1 hy.2.le).1
  have hψβ {w : W} (hw : w ∈ e.source) : chartParameter w₀ A (ψ w) = w := by
    have h6 : e w₀ + A (ψ w) = e w := by simp [ψ]
    exact (congrArg e.symm h6).trans (e.left_inv hw)
  have hint {w : W} (hw : w ∈ e.source) : w ∈ (𝓡∂ n).interior W ↔ 0 < e w 0 := by
    have h6 := HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (extChartAt_source (I := 𝓡∂ n) w₀ ▸ hw)
    have h7 : e w ∈ range (𝓡∂ n) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at h7
    rw [← (𝓡∂ n).compl_boundary]
    exact (not_congr h6).trans ⟨fun h => lt_of_le_of_ne h7 (Ne.symm h), fun h => h.ne'⟩
  refine ⟨⟨hB, hβ, fun y hy y' hy' h => ?_, fun y hy => ?_⟩, N ∩ ψ ⁻¹' ball 0 δ,
    fun w hw => (hN w hw.1).2.1,
    (hψ.continuousOn.mono fun w hw => (hN w hw).1).isOpen_inter_preimage hNo isOpen_ball,
    ⟨hwN, by simp [ψ, hδ.1]⟩, Subset.antisymm ?_ ?_⟩
  · rw [← (h5 hy.1 hy.2.le).2.2.1, h, (h5 hy'.1 hy'.2.le).2.2.1]
  · obtain ⟨h6, h7, h8, h9⟩ := h5 hy.1 hy.2.le
    rw [← h8]
    refine (hN _ h7).2.2.of_comp_right ((o.preservesAt_id _).congr_of_eventuallyEq ?_)
      (h8.symm ▸ (hβ.contMDiffAt (hB.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hψ0 (hN _ h7).1).mdifferentiableAt (by simp))
    filter_upwards [(isOpen_extChartAt_source w₀).mem_nhds (hN _ h7).1] with w hw
    exact (hψβ hw).symm
  · rintro w ⟨⟨hw, hwδ⟩, hwi⟩
    refine ⟨ψ w, ⟨mem_ball_zero_iff.1 hwδ, ?_⟩, hψβ (hN _ hw).1⟩
    have h6 : A (ψ w) 0 = e w 0 := by simp [ψ, he0]
    exact ((hint (hN _ hw).1).1 hwi).trans_eq h6.symm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h6, h7, h8, h9⟩ := h5 hy.1 hy.2.le
    refine ⟨⟨h7, ?_⟩, ?_⟩
    · rw [mem_preimage, h8]
      exact mem_ball_zero_iff.2 hy.1
    · exact (hint (hN _ h7).1).2 (hy.2.trans_eq h9.symm)

end Parameter

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **The number of hits in oriented coordinates** of the surface and of the four-manifold. -/
theorem IsOrientedParameter.hasZeroNumber {A : Set (V 2)} {α : V 2 → S}
    (hα : IsOrientedParameter (BorderedRiemannSurface.orientation S) A α) {B : Set (V 4)}
    {β : V 4 → W} (hβ : IsOrientedParameter o B β) {f : S → Room} {g : W → Room} {n : ℤ}
    (h : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl Room) (A ×ˢ B)
      (fun x => f (α x.1) - g (β x.2)) n) {κ κ'}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ') :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ α '' A ∧ (r.2 : W) ∈ β '' B}
      (fun r => f r.1 - g r.2) n := by
  obtain ⟨φ, hφ, hφn, hφd⟩ := hα.exists_lift
  obtain ⟨ψ, hψ, hψn, hψd⟩ := hβ.exists_lift
  refine HasZeroNumber.of_comp (Φ := fun x => (φ x.1, ψ x.2)) (h.congr fun x hx => ?_)
    (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas) isOrientedAtlas_refl ⟨fun x hx => ?_,
      fun x hx y hy h => ?_, ?_⟩ (fun x hx => ?_) fun x hx => ?_
  · simp only [Function.comp_apply, hφ x.1 hx.1, hψ x.2 hx.2]
  · exact ⟨⟨x.1, hx.1, (hφ x.1 hx.1).symm⟩, ⟨x.2, hx.2, (hψ x.2 hx.2).symm⟩⟩
  · have h1 : (φ x.1 : S) = φ y.1 := congrArg (fun q => (q.1 : S)) h
    have h2 : (ψ x.2 : W) = ψ y.2 := congrArg (fun q => (q.2 : W)) h
    rw [hφ x.1 hx.1, hφ y.1 hy.1] at h1
    rw [hψ x.2 hx.2, hψ y.2 hy.2] at h2
    exact Prod.ext (hα.injOn hx.1 hy.1 h1) (hβ.injOn hx.2 hy.2 h2)
  · rintro r ⟨⟨x, hx, hxr⟩, y, hy, hyr⟩
    exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext (Subtype.ext ((hφ x hx).trans hxr))
      (Subtype.ext ((hψ y hy).trans hyr))⟩
  · rw [nhds_prod_eq, nhds_prod_eq, ← hφn x.1 hx.1, ← hψn x.2 hx.2]
    exact (prod_map_map_eq' φ ψ _ _).symm
  · obtain ⟨h1, h2⟩ := hφd κ hκ x.1 hx.1
    obtain ⟨h3, h4⟩ := hψd κ' hκ' x.2 hx.2
    refine ⟨h1.prodMap h3, (mul_pos h2 h4).trans_eq ?_⟩
    refine Eq.trans ?_ (congrArg ContinuousLinearMap.det (HasFDerivAt.prodMap
      (p := x) (h1.differentiableAt (by simp)).hasFDerivAt
        (h3.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
    exact (LinearMap.det_prodMap _ _).symm

end BareCurves
