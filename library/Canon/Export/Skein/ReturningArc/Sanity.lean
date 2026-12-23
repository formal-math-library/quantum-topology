/-
Tests for returning arcs of stated tangle diagrams.
-/
import Canon.Export.Skein.ReturningArc
import Canon.Lemmas.Export.Skein.ArcAroundPuncture
import Canon.Lemmas.Export.Skein.ArcOverLoop
import Canon.Skein.SimpleIncreasingClasses.Sanity

/-!
# Tests for `Export.HasReturningArc`

The standard trivial arc of the half-plane has a returning arc.  The empty tangle and an arc
across the strip have none, the latter because the ends of a returning arc lie on one edge.
An arc round the puncture of the half-plane has both ends on one edge and is not returning.
Neither is an arch over a closed component, which it would have to cross on the way to the edge.
-/

namespace Export.ReturningArcSanity

open scoped Manifold ContDiff
open Skein Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A returning arc has two distinct ends, and they lie on one boundary edge. -/
theorem exists_ends {T : StatedTangle I X L} (h : HasReturningArc I T) :
    ∃ x y : S, x ≠ y ∧ x ∈ Prod.fst '' T.1.1 ∧ y ∈ Prod.fst '' T.1.1 ∧
      x ∈ I.boundary S ∧ y ∈ connectedComponentIn (I.boundary S) x := by
  obtain ⟨-, γ, hγ, h0, -, hr, ht⟩ := h
  refine ⟨γ 0, γ 1, fun e => zero_ne_one (hγ.injective e), ?_, ?_, h0,
    SimpleTangleDiagramSanity.mem_connectedComponentIn_of_isTrivialArcOf ht⟩
  · exact connectedComponentIn_subset _ _ (hr ▸ mem_range_self (0 : unitInterval))
  · exact connectedComponentIn_subset _ _ (hr ▸ mem_range_self (1 : unitInterval))

/-- The empty tangle has no returning arc. -/
theorem not_hasReturningArc_empty :
    ¬ HasReturningArc I (StatedTangle.empty I X L) := by
  intro h
  obtain ⟨x, y, -, ⟨p, hp, -⟩, -⟩ := exists_ends h
  exact hp

/-- The standard trivial arc of the half-plane has a returning arc, for all states. -/
theorem hasReturningArc_returnTangle (μ ν : ℤˣ) :
    HasReturningArc (𝓡∂ 2) (returnTangle μ ν) := by
  obtain ⟨himg, hc, -⟩ :=
    SimpleIncreasingClassesSanity.not_isSimpleTangleDiagram_returnShadow μ ν
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have hγ : Topology.IsEmbedding (SimpleIncreasingClassesSanity.returnShadow 0) := by
    refine (hc.isClosedEmbedding fun t t' e => ?_).isEmbedding
    have := (HalfPlaneBand.pt_eq_iff.1 e).2
    exact Subtype.ext (by linarith)
  refine ⟨isInDiagramPosition_returnTangle μ ν, _, hγ, ?_, ?_, ?_, ?_⟩
  · rw [SimpleIncreasingClassesSanity.returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
    norm_num
  · rw [SimpleIncreasingClassesSanity.returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
    norm_num
  · rw [himg]
    exact ((isPreconnected_range hc).connectedComponentIn (mem_range_self _)).symm
  · rw [himg]
    refine ⟨fun p => SimpleIncreasingClassesSanity.returnShadow p.1 p.2, ?_, fun t => rfl,
      fun s => ⟨?_, ?_⟩, fun p hp => hp, SimpleIncreasingClassesSanity.returnShadow 1 0,
      fun t => ?_⟩
    · refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
      simp only [Function.comp_def, SimpleIncreasingClassesSanity.returnShadow,
        HalfPlaneBand.pt_val]
      fun_prop
    · simp [SimpleIncreasingClassesSanity.returnShadow]
    · simp [SimpleIncreasingClassesSanity.returnShadow]
    · refine isPreconnected_boundary_halfPlane.subset_connectedComponentIn ?_
        subset_rfl ?_
      · rw [SimpleIncreasingClassesSanity.returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
        norm_num
      · change SimpleIncreasingClassesSanity.returnShadow (1 : ℝ) t ∈ _
        rw [SimpleIncreasingClassesSanity.returnShadow, HalfPlaneBand.pt_mem_boundary_iff]
        norm_num

/-- The arc across the strip has no returning arc: its two ends lie on different edges. -/
theorem not_hasReturningArc_stripTangle (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : ℤˣ) :
    ¬ HasReturningArc ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripTangle h₀ h₁ r hr ε₀ ε₁) := by
  intro h
  obtain ⟨x, y, hne, hx, hy, hxb, hy'⟩ := exists_ends h
  rw [StripBoundary.fst_image_stripTangle] at hx hy
  rw [connectedComponentIn_boundary_strip hxb] at hy'
  exact hne (Prod.ext (Subtype.ext hy'.symm) ((hx : x.2 = 0).trans (hy : y.2 = 0).symm))

/-- The two ends of the arc round the puncture lie on one boundary edge. -/
theorem aroundPuncture_ends :
    ArcAroundPuncture.path 1 ∈ connectedComponentIn
      ((𝓡∂ 2).boundary SurfaceDiagram.PuncturedPlane.surface) (ArcAroundPuncture.path 0) :=
  ArcAroundPuncture.ends_mem_connectedComponentIn

/-- The arc round the puncture is not returning, although both of its ends are on one edge: it
cannot be moved into that edge with its ends fixed. -/
theorem not_hasReturningArc_aroundPuncture (μ ν : ℤˣ) :
    ¬ HasReturningArc (𝓡∂ 2) (ArcAroundPuncture.tangle μ ν) := by
  rintro ⟨-, γ, hγ, h0, h1, hr, h, hc, hstart, hfix, -, x, hend⟩
  have hmem : ∀ t, γ t ∈ ArcAroundPuncture.path '' Icc 0 1 := fun t => by
    rw [← ArcAroundPuncture.fst_image_tangle μ ν]
    exact connectedComponentIn_subset _ _ (hr ▸ mem_range_self t)
  have hne : (γ 0).1.1 1 ≠ (γ 1).1.1 1 := fun e => by
    refine zero_ne_one (hγ.injective (Subtype.ext (Surface.HalfPlaneArcs.ext_val ?_ e)))
    rw [(ArcAroundPuncture.mem_path_image (hmem 0)).2,
      (ArcAroundPuncture.mem_path_image (hmem 1)).2, e]
  refine ArcAroundPuncture.not_homotopy_into_boundary hc (fun t => hstart t ▸ hmem t)
    (fun s => ⟨(hfix s).1.trans (hstart 0).symm, (hfix s).2.trans (hstart 1).symm⟩)
    (fun t => (HalfPlaneOpens.mem_boundary_opens_iff _).1
      (connectedComponentIn_subset _ _ (hend t))) ?_
  rw [hstart, hstart]
  rcases ArcAroundPuncture.val_one_eq_of_mem_boundary (hmem 0) h0 with e | e <;>
    rcases ArcAroundPuncture.val_one_eq_of_mem_boundary (hmem 1) h1 with e' | e' <;>
    simp_all

/-- **In the complement of the other components.**  An arch over a closed component has both ends
on one edge and would be returning if it stood alone, but it is not: it cannot be moved into the
edge without crossing the closed component. -/
theorem not_hasReturningArc_arcOverLoop (μ ν : ℤˣ) :
    ¬ HasReturningArc (𝓡∂ 2) (ArcOverLoop.tangle μ ν) := by
  rintro ⟨-, γ, hγ, h0, h1, hr, ht⟩
  exact ArcOverLoop.not_isTrivialArcOf μ ν hγ.injective h0 h1 hr ht

/-- The arch over the closed component does meet every other condition: it is a component of a
diagram in position, has both ends on one edge, and is trivial among its own points. -/
theorem arcOverLoop_trivial_alone (μ ν : ℤˣ) :
    (ArcOverLoop.tangle μ ν).IsInDiagramPosition ∧
      ∃ γ : unitInterval → EuclideanHalfSpace 2, Topology.IsEmbedding γ ∧
        range γ = connectedComponentIn (Prod.fst '' (ArcOverLoop.tangle μ ν).1.1) (γ 0) ∧
        IsTrivialArcOf (𝓡∂ 2) (range γ) γ ∧
        γ 1 ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (γ 0) := by
  obtain ⟨γ, hγ, -, -, hr, ht, he⟩ := ArcOverLoop.exists_isTrivialArcOf_range μ ν
  exact ⟨ArcOverLoop.isInDiagramPosition_tangle μ ν, γ, hγ, hr, ht, he⟩

end

end Export.ReturningArcSanity
