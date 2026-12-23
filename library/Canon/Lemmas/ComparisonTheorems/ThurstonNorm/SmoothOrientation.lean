/-
Fundamental classes of a topological 3-manifold by fundamental cycles of a smooth structure.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.OrientationSign
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.FundamentalChain
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LinkingFormSign
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Orientations in homology and smooth orientations

Let `M` be a compact connected smooth 3-manifold, with or without boundary.  An orientation of its
interior in local homology comes from exactly one orientation of the tangent spaces, and the
chains that represent the relative fundamental class are the fundamental cycles of the latter.

## Main results

* `ComparisonTheorems.ThurstonNorm.nonempty_orientation`: the tangent spaces are orientable.
* `ComparisonTheorems.ThurstonNorm.exists_orientation_isFundamentalCycle_iff`: the fundamental cycles.
-/

open AlgebraicTopology Set Topology TopologicalSpace TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.ThurstonNorm

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A smooth 3-manifold whose interior is oriented in local homology has orientable tangent
spaces. -/
theorem nonempty_orientation [IsManifold (𝓡∂ 3) 1 M] (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) :
    Nonempty (Manifold.Orientation (𝓡∂ 3) M) := by
  have hU : ∀ z : M, (𝓡∂ 3).IsInteriorPoint z ↔ z ∈ (boundary 3 M)ᶜ := fun z => by
    rw [boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
    rfl
  let U : Opens M := ⟨(boundary 3 M)ᶜ, by
    rw [boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
    exact ModelWithCorners.isOpen_interior one_ne_zero⟩
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun z =>
    (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2 (by
      obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3)
        (z : M)).1 ((hU z).2 z.2)
      exact ⟨e.subtypeRestr ⟨z⟩, by simpa using he⟩)⟩
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem (U := U)
    (fun z => (hU z).1) ((Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡∂ 3)).2 ?_)
  rw [finrank_euclideanSpace_fin]
  exact ⟨μ⟩

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The class of a chain modulo the boundary restricts to its class at an interior point. -/
theorem map_relChainClass_interior {z : singularChain M 3}
    (hz : singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2)
    (x : ↥(manifoldBoundary 3 M)ᶜ) :
    (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ (manifoldBoundary 3 M))
      (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val x) 3).hom
        (relChainClass (manifoldBoundary 3 M) 3 z) = relChainClass {(x : M)}ᶜ 3 z := by
  have h := map_relChainClass (n := 3) (ContinuousMap.id M) (mapsTo_id_compl_singleton_val x) hz
  rwa [show singularChainPush 3 (ContinuousMap.id M) z = z from Finsupp.mapDomain_id] at h

omit [T2Space M] in
/-- The interior points are those off the boundary. -/
theorem isInteriorPoint_iff_notMem_boundary (x : M) :
    (𝓡∂ 3).IsInteriorPoint x ↔ x ∉ boundary 3 M := by
  rw [boundary_eq_modelBoundary, ← mem_compl_iff, ModelWithCorners.compl_boundary]
  rfl

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A chain with boundary in the boundary is a cycle modulo the complement of an interior point. -/
theorem singularChainBoundary_mem_compl_singleton {z : singularChain M 3}
    (hz : singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2) {x : M}
    (hx : x ∉ boundary 3 M) :
    singularChainBoundary M 3 z ∈ singularChainsIn M ({x}ᶜ : Set M) 2 :=
  singularChainsIn_mono (subset_compl_singleton_iff.2 hx) 2 hz

section

variable [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {z z₀ : singularChain M 3}

omit [T2Space M] in
/-- The boundary of a fundamental cycle lies in the boundary. -/
theorem singularChainBoundary_mem_of_isFundamentalCycle (hz : Manifold.IsFundamentalCycle o z) :
    singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2 := by
  rw [boundary_eq_modelBoundary]
  exact hz.2.1

/-- A fundamental cycle generates the local homology at the interior points. -/
theorem span_relChainClass_of_isFundamentalCycle (hz : Manifold.IsFundamentalCycle o z) {x : M}
    (hx : x ∉ boundary 3 M) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) 3 z} = ⊤ := by
  have hb := singularChainBoundary_mem_compl_singleton
    (singularChainBoundary_mem_of_isFundamentalCycle hz) hx
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({x}ᶜ : Set M) 2 κ
  have hxi := (isInteriorPoint_iff_notMem_boundary x).2 hx
  obtain ⟨a, ha⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul hz.1 hxi (hz.2.2 x hxi) hc
  rw [relChainClass_eq_of_homologousRel (n := 3) hc ha.symm, relChainClass_zsmul (n := 3) hb]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) a

/-- A fundamental cycle represents the relative fundamental class of an orientation of the
interior. -/
theorem exists_isRelativeFundamentalClass_of_isFundamentalCycle [CompactSpace M]
    (hz : Manifold.IsFundamentalCycle o z) : ∃ ν : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ,
      IsRelativeFundamentalClass ν (relChainClass (manifoldBoundary 3 M) 3 z) := by
  have hb := singularChainBoundary_mem_of_isFundamentalCycle hz
  have hB : IsClosed (boundary 3 M) := isClosed_boundary_of_forall_exists_chart fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ) (B := manifoldBoundary 3 M) hB
    (relChainClass (manifoldBoundary 3 M) 3 z) fun x => by
      rw [map_relChainClass_interior hb x]
      exact span_relChainClass_of_isFundamentalCycle hz x.2
  exact ⟨ν, fun x => (hν x).symm⟩

omit [T2Space M] in
/-- If one fundamental cycle represents the relative fundamental class of `μ`, the fundamental
cycles are the chains that represent it. -/
theorem isFundamentalCycle_iff_of_isFundamentalCycle {μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ}
    (hz₀ : Manifold.IsFundamentalCycle o z₀)
    (hμ : IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 3 M) 3 z₀)) :
    Manifold.IsFundamentalCycle o z ↔
      singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2 ∧
        IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 3 M) 3 z) := by
  have hb₀ := singularChainBoundary_mem_of_isFundamentalCycle hz₀
  refine ⟨fun hz => ?_, fun ⟨hz, hzμ⟩ => ⟨hz₀.1, ?_, fun x hxi => ?_⟩⟩
  · have hb := singularChainBoundary_mem_of_isFundamentalCycle hz
    refine ⟨hb, fun x => ?_⟩
    have hxi := (isInteriorPoint_iff_notMem_boundary (x : M)).2 x.2
    rw [← hμ x, map_relChainClass_interior hb x, map_relChainClass_interior hb₀ x]
    exact relChainClass_eq_of_homologousRel (n := 3)
      (singularChainBoundary_mem_compl_singleton hb x.2)
      (Manifold.IsLocalCycleAt.homologousRel hz₀.1 hxi (hz.2.2 x hxi) (hz₀.2.2 x hxi))
  · rw [← boundary_eq_modelBoundary]
    exact hz
  · have hxb := (isInteriorPoint_iff_notMem_boundary x).1 hxi
    let y : ↥(manifoldBoundary 3 M)ᶜ := ⟨x, hxb⟩
    refine Manifold.IsLocalCycleAt.of_homologousRel (hz₀.2.2 x hxi)
      (homologousRel_of_relChainClass_eq (d := 2)
        (singularChainBoundary_mem_compl_singleton hb₀ hxb)
        (singularChainBoundary_mem_compl_singleton hz hxb) ?_)
    have h := (hμ y).trans (hzμ y).symm
    rwa [map_relChainClass_interior hb₀ y, map_relChainClass_interior hz y] at h

end

/-- **Fundamental classes by smooth orientations.**  For an orientation `μ` of the interior of a
compact connected smooth 3-manifold in local homology there is an orientation of the tangent spaces
whose fundamental cycles are the chains that represent the relative fundamental class of `μ`. -/
theorem exists_orientation_isFundamentalCycle_iff [CompactSpace M] [ConnectedSpace M]
    [IsManifold (𝓡∂ 3) ∞ M] (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ) :
    ∃ o : Manifold.Orientation (𝓡∂ 3) M, ∀ z : singularChain M 3,
      Manifold.IsFundamentalCycle o z ↔
        singularChainBoundary M 3 z ∈ singularChainsIn M (boundary 3 M) 2 ∧
          IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 3 M) 3 z) := by
  have hM : IsTopologicalManifold 3 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨o⟩ := nonempty_orientation μ
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 2) o
  obtain ⟨ν, hν⟩ := exists_isRelativeFundamentalClass_of_isFundamentalCycle hz
  obtain ⟨ζ, hζ⟩ := exists_isRelativeFundamentalClass hM (n := 2) μ
  -- the given orientation is that of the cycle or the opposite one
  rcases eq_or_eq_neg_of_isRelativeFundamentalClass (n := 2) hM hν hζ with rfl | rfl
  · exact ⟨o, fun w => isFundamentalCycle_iff_of_isFundamentalCycle hz hζ⟩
  · refine ⟨-o, fun w => isFundamentalCycle_iff_of_isFundamentalCycle hz.neg_orientation ?_⟩
    have h := relChainClass_zsmul (n := 3) (S := manifoldBoundary 3 M)
      (singularChainBoundary_mem_of_isFundamentalCycle hz) (-1)
    rw [neg_one_zsmul, neg_one_zsmul] at h
    rwa [h]

end ComparisonTheorems.ThurstonNorm
