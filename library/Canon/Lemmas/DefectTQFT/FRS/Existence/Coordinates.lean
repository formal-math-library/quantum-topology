/-
Drawing maps from charts, and charts of a collar with a push.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted
import Canon.Manifold.ModelChangeEuclidean

/-!
# Coordinates for drawing

Charts composed with immersions of the plane, moved by an immersion of the surface, are drawing
maps.  A collar gives charts with the depth as first coordinate, in which the push is a
translation near the boundary.

## Main results

* `DefectTQFT.FRS.isDrawingMap_chart`: drawing maps from charts.
* `DefectTQFT.FRS.BoundaryCollar.exists_chart`: charts of a collar.
-/

open Set Filter Manifold Metric Topology
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **Charts give drawing maps.** -/
theorem isDrawingMap_chart {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {g : Plane → Plane} {U : Set Plane}
    (hconv : Convex ℝ U) (hne : (interior U).Nonempty) (hg : ContDiff ℝ ∞ g) (hgi : InjOn g U)
    (hgd : ∀ z ∈ U, Function.Injective (fderiv ℝ g z))
    (hU : MapsTo g U (φ.extend (𝓡∂ 2)).target) {f : X → X}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Function.Injective f)
    (hfd : ∀ z ∈ U, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f ((φ.extend (𝓡∂ 2)).symm (g z)))) :
    IsDrawingMap (f ∘ (φ.extend (𝓡∂ 2)).symm ∘ g) U := by
  set e := φ.extend (𝓡∂ 2) with he
  have hh : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (e.symm ∘ g) U :=
    (contMDiffOn_extend_symm hφ).comp hg.contMDiff.contMDiffOn fun z hz => by
      have h := hU hz
      rwa [OpenPartialHomeomorph.extend_target'] at h
  refine ⟨hconv, hne, hf.comp_contMDiffOn hh, fun z hz z' hz' h => hgi hz hz' ?_, fun z hz => ?_⟩
  · have h' : e.symm (g z) = e.symm (g z') := hfi h
    rw [← e.right_inv (hU hz), h', e.right_inv (hU hz')]
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) U z :=
      (uniqueDiffOn_convex hconv hne z hz).uniqueMDiffWithinAt
    have hd1 := ((hh z hz).mdifferentiableWithinAt (by simp))
    have hd2 := (hf.mdifferentiableAt (x := (e.symm ∘ g) z) (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt z hd1.hasMFDerivWithinAt
    rw [hd2.mfderivWithin hu]
    refine (hfd z hz).comp ?_
    -- the coordinates undo the chart
    have hsrc : (e.symm ∘ g) z ∈ φ.source := φ.extend_source (I := 𝓡∂ 2) ▸ e.map_target (hU hz)
    have hd3 := ((φ.contMDiffAt_extend hφ hsrc).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z hd1.hasMFDerivWithinAt
    have heq := hu.eq hd3 (((hg.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
      (s := U)).hasMFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun w hw => e.right_inv (hU hw)) (e.right_inv (hU hz)))
    intro a b hab
    have h := congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) e ((e.symm ∘ g) z)) hab
    have hcomp := fun w => congrArg (fun L : Plane →L[ℝ] Plane => L w) heq
    exact hgd z hz ((hcomp a).symm.trans (h.trans (hcomp b)))

namespace BoundaryCollar

variable (c : BoundaryCollar X)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The push is an immersion. -/
theorem injective_mfderiv_push [T2Space X] (x : X) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.push x) := by
  by_cases hx : x ∈ (𝓡∂ 2).boundary X
  swap
  · exact ((c.isLocalDiffeomorphAt_push hx).mfderivToContinuousLinearEquiv (by simp)).injective
  have h0 : c.depth x = 0 := (c.isCollar.1.eq_zero_iff x).2 hx
  have hev : ∀ᶠ y in 𝓝 x, c.depth (c.push y) = c.depth y + 1 ∧ c.proj (c.push y) = c.proj y := by
    filter_upwards [(c.contMDiff_depth.continuous.tendsto x).eventually_lt_const
      (show c.depth x < 1 by rw [h0]; exact one_pos)] with y hy
    obtain ⟨t, ht, m, rfl⟩ := c.exists_point_eq one_lt_two hy.le
    rw [c.push_point_of_le ht.1 ht.2, c.proj_point, c.proj_point,
      c.depth_point (by linarith [ht.1]) (by linarith [ht.2]),
      c.depth_point ht.1 (ht.2.trans one_le_two)]
    exact ⟨rfl, rfl⟩
  have hp := (c.contMDiff_push.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv =>
    c.isCollar.2.2.2.1 x (by linarith) v ?_ ?_
  · have h1 := (c.contMDiff_depth.mdifferentiableAt (x := c.push x) (by simp)).hasMFDerivAt.comp x hp
    have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (c.depth ∘ c.push) x (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth x) :=
      ((c.contMDiff_depth.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const (1 : ℝ) x)).congr_of_eventuallyEq (hev.mono fun y hy => hy.1)
        |>.congr_mfderiv (add_zero _)
    rw [hasMFDerivAt_unique h2 h1]
    show (mfderiv _ _ _ _) (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.push x v) = 0
    rw [hv]
    exact map_zero _
  · have hs : ∀ y, c.depth y ≤ 1 → MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) c.proj y := fun y hy =>
      (c.isCollar.2.1 y hy).mdifferentiableAt (by simp)
    have hd : c.depth (c.push x) ≤ 1 := (c.push_boundary hx).1.le
    have h1 := (hs _ hd).hasMFDerivAt.comp x hp
    have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (c.proj ∘ c.push) x (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.proj x) :=
      (hs x (by linarith)).hasMFDerivAt.congr_of_eventuallyEq (hev.mono fun y hy => hy.2)
    rw [hasMFDerivAt_unique h2 h1]
    show (mfderiv _ _ _ _) (mfderiv (𝓡∂ 2) (𝓡∂ 2) c.push x v) = 0
    rw [hv]
    exact map_zero _

/-- **Charts of a collar.** Around a boundary point there is a chart with the depth as first
coordinate up to the depth `2`, in which the push adds `1` up to the depth `1` and the projection
forgets the depth. -/
theorem exists_chart {x : X} (hx : x ∈ (𝓡∂ 2).boundary X) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X, ∃ u δ : ℝ, 0 < δ ∧ x ∈ φ.source ∧
      φ.extend (𝓡∂ 2) x = !₂[0, u] ∧ ∀ t ∈ Ico (0 : ℝ) 2, ∀ s ∈ Ioo (u - δ) (u + δ),
        !₂[t, s] ∈ (φ.extend (𝓡∂ 2)).target ∧
        c.depth ((φ.extend (𝓡∂ 2)).symm !₂[t, s]) = t ∧
        c.proj ((φ.extend (𝓡∂ 2)).symm !₂[t, s]) = (φ.extend (𝓡∂ 2)).symm !₂[0, s] ∧
        (t ≤ 1 → c.push ((φ.extend (𝓡∂ 2)).symm !₂[t, s]) =
          (φ.extend (𝓡∂ 2)).symm !₂[t + 1, s]) := by
  obtain ⟨m₀, rfl⟩ := c.mem_boundary_iff.1 hx
  have : Nonempty (EuclideanHalfSpace 1 × c.base.carrier) := ⟨(halfLineMk 0, m₀)⟩
  have hop : IsOpenEmbedding c.map :=
    c.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective
  set e₁ := chartAt (EuclideanSpace ℝ (Fin 1)) m₀
  set κ := hop.toOpenPartialHomeomorph with hκ
  set Ψ : OpenPartialHomeomorph (EuclideanHalfSpace 1 × c.base.carrier) (EuclideanHalfSpace 2) :=
    ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod e₁).transHomeomorph
      (halfSpaceProdHomeomorph 1) with hΨ
  set φ := κ.symm ≫ₕ Ψ with hφdef
  have hκs : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ κ.symm κ.target := by
    intro y hy
    obtain ⟨p, rfl⟩ : ∃ p, c.map p = y := by simpa [hκ] using hy
    have hl := c.isLocalDiffeomorph p
    refine (hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
    refine c.injective ?_
    rw [hl.localInverse_right_inv hz]
    exact κ.right_inv (by
      simp only [hκ, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, hl.localInverse_right_inv hz⟩)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓡 1) (n := ∞) m₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := by
    have hin : ContMDiffOn ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
        (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 1) =>
          (halfSpaceProdHomeomorph 1 p : EuclideanHalfSpace 2)) univ := by
      rw [chartedSpaceSelf_prod]
      exact contMDiffOn_halfSpaceProdHomeomorph 1 ∞ univ
    have hout : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun y : EuclideanHalfSpace 2 =>
          ((((halfSpaceProdHomeomorph 1).symm y).1, ((halfSpaceProdHomeomorph 1).symm y).2) :
            EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 1))) univ := by
      rw [chartedSpaceSelf_prod]
      exact contMDiffOn_halfSpaceProdHomeomorph_symm 1 ∞ univ
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine hin.comp ?_ (mapsTo_univ _ _)
      exact (contMDiffOn_id.prodMap (contMDiffOn_of_mem_maximalAtlas he)).comp
        (hκs.mono fun y hy => hy.1) fun y hy => ⟨mem_univ _, hy.2.2⟩
    · refine c.isLocalDiffeomorph.contMDiff.comp_contMDiffOn ?_
      exact (contMDiffOn_id.prodMap (contMDiffOn_symm_of_mem_maximalAtlas he)).comp
        (hout.mono (subset_univ _)) fun y hy => ⟨mem_univ _, hy.1.2⟩
  set u := e₁ m₀ 0 with hu
  obtain ⟨δ, hδ, hδe⟩ := Metric.mem_nhds_iff.1
    (e₁.open_target.mem_nhds (e₁.map_source (mem_chart_source _ m₀)))
  have hpoint : ∀ t, 0 ≤ t → ∀ m ∈ e₁.source, c.point t m ∈ φ.source ∧
      φ.extend (𝓡∂ 2) (c.point t m) = !₂[t, e₁ m 0] := by
    intro t ht m hm
    have hk : κ.symm (c.map (halfLineMk t, m)) = (halfLineMk t, m) := κ.left_inv (by simp [hκ])
    refine ⟨⟨by simp [hκ, point], ?_⟩, ?_⟩
    · show κ.symm (c.map _) ∈ Ψ.source
      rw [hk]
      exact ⟨mem_univ _, hm⟩
    · show ((halfSpaceProdHomeomorph 1) (Prod.map id e₁ (κ.symm (c.map _)))).val = _
      rw [hk]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [halfSpaceProdHomeomorph_apply_zero]
        exact halfLineCoord_mk_of_nonneg ht
      · rw [halfSpaceProdHomeomorph_apply_succ, Subsingleton.elim j 0]
        simp
  obtain ⟨hsrc, hext⟩ := hpoint 0 le_rfl m₀ (mem_chart_source _ m₀)
  refine ⟨φ, hφ, u, δ, hδ, hsrc, hext, fun t ht s hs => ?_⟩
  have hz : (!₂[s] : EuclideanSpace ℝ (Fin 1)) ∈ e₁.target := hδe (by
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, ← hu]
    exact abs_sub_lt_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  set m := e₁.symm !₂[s] with hm
  have hms : m ∈ e₁.source := e₁.map_target hz
  have hem : e₁ m 0 = s := by simp [hm, e₁.right_inv hz]
  have key : ∀ t', 0 ≤ t' → !₂[t', s] ∈ (φ.extend (𝓡∂ 2)).target ∧
      (φ.extend (𝓡∂ 2)).symm !₂[t', s] = c.point t' m := by
    intro t' ht'
    obtain ⟨h1, h2⟩ := hpoint t' ht' m hms
    rw [hem] at h2
    rw [← φ.extend_source (I := 𝓡∂ 2)] at h1
    exact ⟨h2 ▸ (φ.extend (𝓡∂ 2)).map_source h1, by rw [← h2, (φ.extend (𝓡∂ 2)).left_inv h1]⟩
  obtain ⟨h1, h2⟩ := key t ht.1
  refine ⟨h1, by rw [h2]; exact c.depth_point ht.1 ht.2.le m,
    by rw [h2, (key 0 le_rfl).2, c.proj_point], fun ht1 => ?_⟩
  rw [h2, (key (t + 1) (by linarith [ht.1])).2, c.push_point_of_le ht.1 ht1]

end BoundaryCollar

end DefectTQFT.FRS

end
