/-
The components of a neat surface in the solid cylinder are compact orientable surfaces.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.OpenedCorners
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceTypeChart
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# The type of a neat surface

A compact connected neat surface in the solid cylinder is an orientable surface of some genus with
some boundary circles.  Its corners can be opened, and it is orientable since it can be pushed
inside the cylinder, where a neat surface is the zero set of one function.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_isOfType_of_isNeatSurface`: its type.
-/

open Set Filter Topology Metric FurtherNotions BarNatan BarNatan.CylinderCobordism
open Module
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {K : Set (ℂ × ℝ)}

/-- The open cylinder as a copy of the whole space. -/
def openCylinderMap : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
  (OpenPartialHomeomorph.univBall (0 : ℂ) 1).prod
    (OpenPartialHomeomorph.univBall (1 / 2 : ℝ) (1 / 2))

/-- The map `openCylinderMap` is defined everywhere. -/
theorem source_openCylinderMap : openCylinderMap.source = univ := by
  simp [openCylinderMap]

/-- The values of `openCylinderMap` are the points inside the cylinder. -/
theorem target_openCylinderMap : openCylinderMap.target = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [openCylinderMap, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.univBall_target _ one_pos,
    OpenPartialHomeomorph.univBall_target _ (by norm_num), Real.ball_eq_Ioo]
  norm_num

/-- The map `openCylinderMap` is smooth. -/
theorem contDiff_openCylinderMap : ContDiff ℝ ∞ openCylinderMap :=
  (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)

/-- The inverse of `openCylinderMap` is smooth. -/
theorem contDiffOn_openCylinderMap_symm :
    ContDiffOn ℝ ∞ openCylinderMap.symm openCylinderMap.target := by
  refine (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst fun q hq => ?_).prodMk
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_snd fun q hq => ?_)
  · have := hq.1
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos] at this
  · have := hq.2
    rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num)] at this

/-- The part of a neat surface inside the cylinder is a hypersurface. -/
theorem isHypersurface_preimage (hK : IsNeatSurface K) :
    FurtherNotions.IsHypersurface (openCylinderMap ⁻¹' K) := by
  have hmap : ∀ x, openCylinderMap x ∈ openCylinderMap.target := fun x =>
    openCylinderMap.map_source (source_openCylinderMap ▸ mem_univ x)
  intro p hp
  obtain ⟨U, g, hU, hpU, hg, hv, hKU⟩ := hK _ hp
  refine ⟨openCylinderMap ⁻¹' U, g ∘ openCylinderMap,
    hU.preimage contDiff_openCylinderMap.continuous, hpU,
    (hg.comp contDiff_openCylinderMap).contDiffOn, fun x hx => ?_, fun h0 => ?_⟩
  · have h1 := Set.ext_iff.1 hKU (openCylinderMap x)
    have h2 := hmap x
    rw [target_openCylinderMap] at h2
    refine ⟨fun h => (h1.1 ⟨h, hx⟩).2.2, fun h => (h1.2 ⟨hx, ?_, h⟩).1⟩
    exact ⟨ball_subset_closedBall h2.1, Ioo_subset_Icc_self h2.2⟩
  · obtain ⟨v, -, hv⟩ := hv _ hpU
    apply hv
    have h1 : g =ᶠ[𝓝 (openCylinderMap p)] (g ∘ openCylinderMap) ∘ openCylinderMap.symm := by
      filter_upwards [openCylinderMap.open_target.mem_nhds (hmap p)] with q hq
      exact congrArg g (openCylinderMap.right_inv hq).symm
    have h2 : openCylinderMap.symm (openCylinderMap p) = p :=
      openCylinderMap.left_inv (source_openCylinderMap ▸ mem_univ p)
    rw [h1.fderiv_eq, fderiv_comp, h2, h0]
    · rfl
    · exact ((hg.comp contDiff_openCylinderMap).differentiable (by simp)) _
    · exact (contDiffOn_openCylinderMap_symm.contDiffAt
        (openCylinderMap.open_target.mem_nhds (hmap p))).differentiableAt (by simp)

/-- A neat surface is a smooth surface with corners. -/
theorem exists_isManifold_quadrant (hK : IsNeatSurface K) :
    ∃ _ : ChartedSpace (EuclideanQuadrant 2) K,
      IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ K := by
  choose e he _ hef h hh using exists_quadrantChart hK
  choose f hf hef using hef
  let _ : ChartedSpace (EuclideanQuadrant 2) K :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  refine ⟨inferInstance, isManifold_of_contMDiffOn ?_⟩
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  refine Manifold.contMDiffOn_of_model_eq (Φ := f q ∘ h p) (U := {y | ContDiffAt ℝ ∞ (h p) y})
    ((e p).symm.trans (e q)).continuousOn
    (fun y hy => ((hf q).contDiffAt.comp y hy).contDiffWithinAt) ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (hh p y hy.1).1
  · exact (hef q _ hy.2).trans (congrArg (f q) (hh p y hy.1).2)

/-- **The type of a neat surface.**  A compact connected neat surface in the solid cylinder is an
orientable surface of some genus with some boundary circles. -/
theorem exists_isOfType_of_isNeatSurface (hc : IsCompact K) (hK : IsNeatSurface K)
    (hn : IsConnected K) : ∃ g n, Surface.IsOfType K g n 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hn
  obtain ⟨_, _⟩ := exists_isManifold_quadrant hK
  obtain ⟨_, _⟩ := exists_isManifold_halfSpace (X := K)
  -- the part inside the cylinder is orientable
  obtain ⟨G, hG⟩ := (isHypersurface_preimage hK).exists_isSubmersiveLevelSet
    (hc.isClosed.preimage contDiff_openCylinderMap.continuous)
  have hE : finrank ℝ (ℂ × ℝ) = 2 + finrank ℝ ℝ := by simp
  let _ := hG.chartedSpace hE
  have := hG.isManifold hE
  -- push the surface there
  obtain ⟨φ, hφ, -, hφu, hφi⟩ := Manifold.exists_inward_push (I := 𝓡∂ 2) (isCompact_univ (X := K))
  have hin : ∀ x, (φ 1 x : ℂ × ℝ) ∈ openCylinderMap.target := fun x => by
    have h1 := (isTopologicalManifold_of_isNeatSurface hc hK).2 (φ 1 x)
    rw [Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin] at h1
    have h2 := h1.1 (hφi 1 one_pos x (mem_univ x))
    obtain ⟨U, g, -, hxU, -, -, hKU⟩ := hK _ (φ 1 x).2
    have h3 : (φ 1 x : ℂ × ℝ) ∈ solidCylinder := (hKU.le ⟨(φ 1 x).2, hxU⟩).2.1
    rw [not_or, not_or] at h2
    rw [target_openCylinderMap]
    exact ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 h3.1) h2.1),
      lt_of_le_of_ne' h3.2.1 h2.2.1, lt_of_le_of_ne h3.2.2 h2.2.2⟩
  let f : K → openCylinderMap ⁻¹' K := fun x => ⟨openCylinderMap.symm (φ 1 x), by
    rw [mem_preimage, openCylinderMap.right_inv (hin x)]
    exact (φ 1 x).2⟩
  have hf : Continuous f := Continuous.subtype_mk (openCylinderMap.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp (hφ.continuous.comp (.prodMk_right 1))) hin) _
  have hfi : Function.Injective f := fun x y h => (hφu 1).1 (Subtype.ext
    (openCylinderMap.symm.injOn (hin x) (hin y) (congrArg Subtype.val h)))
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_continuous_injective (I := 𝓡∂ 2) (I' := 𝓡 2) hf hfi
    (hG.nonempty_orientation hE)
  obtain ⟨g, h⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  exact ⟨g, _, h⟩

end ComparisonTheorems.WehrliEmbedded
