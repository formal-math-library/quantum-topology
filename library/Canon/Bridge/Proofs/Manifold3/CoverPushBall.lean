/-
The interior of the universal cover of an irreducible manifold with boundary.
-/
import Canon.Bridge.Proofs.Manifold3.CoverIrreducible
import Canon.Lemmas.Covering.SigmaCompact
import Canon.Lemmas.TopManifold.CoverPush
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.MonotoneUnion

/-!
# The interior of the universal cover is a cell

The simply connected cover of a compact orientable irreducible 3-manifold with non-empty boundary
is exhausted by balls.  A collar push which fixes the image of a compact set moves such a ball
into the points over the interior, so these are exhausted by balls as well and form a cell.

## Main results

* `Manifold3.nonempty_homeomorph_preimage_compl_boundary`
-/

open Set Metric Topology

namespace Manifold3

/-- The points over the interior in the simply connected covering space of a compact connected
orientable irreducible 3-manifold with non-empty boundary form a copy of 3-space. -/
theorem nonempty_homeomorph_preimage_compl_boundary {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (hbd : (TopManifold.boundary 3 M).Nonempty) {V : Type} [TopologicalSpace V]
    [SimplyConnectedSpace V] {q : V → M} (hq : IsCoveringMap q) (hqs : Function.Surjective q) :
    Nonempty (EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ)) := by
  classical
  have := hM.t2Space
  have := IsCoveringMap.t2Space hq
  have : SigmaCompactSpace V := hq.sigmaCompactSpace
  have := TopManifold.sigmaCompactSpace_preimage_compl_boundary hM hq
  -- a chart at each point over the interior
  have hchart : ∀ u : ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ),
      ∃ Φ : OpenPartialHomeomorph ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ)
        (EuclideanSpace ℝ (Fin 3)), u ∈ Φ.source := by
    intro u
    obtain ⟨Φ, hΦ⟩ := (hM.exists_chart (q u)).resolve_right fun h => u.2 h
    obtain ⟨e, he, heq⟩ := hq.isLocalHomeomorph u.1
    have hU : IsOpen (q ⁻¹' (TopManifold.boundary 3 M)ᶜ) :=
      ((TopManifold.isClosed_boundary_of_forall_exists_chart
        fun x => hM.exists_halfSpace_chart x).isOpen_compl).preimage hq.continuous
    have : Nonempty ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ) := ⟨u⟩
    refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
      (e.trans Φ), mem_univ _, he, ?_⟩
    show e u.1 ∈ Φ.source
    rwa [← congrFun heq u.1]
  choose Φ hΦ using hchart
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ) :=
    { atlas := range Φ, chartAt := Φ, mem_chart_source := hΦ,
      chart_mem_atlas := mem_range_self }
  refine Canon.IsBallExhausted.nonempty_homeomorph fun C _ hC => ?_
  obtain ⟨b, hb, -, hsub⟩ := isBallExhausted_of_simplyConnected_covering hM hor hirr hbd hq hqs
    (Subtype.val '' C) (subset_univ _) (hC.image continuous_subtype_val)
  obtain ⟨H, -, hH1, -, hHinj, hHK, -⟩ := TopManifold.exists_push_covering hM hq
    (hC.image (hq.continuous.comp continuous_subtype_val))
    (disjoint_left.2 (by rintro _ ⟨u, -, rfl⟩; exact u.2))
  let r : V → ↥(q ⁻¹' (TopManifold.boundary 3 M)ᶜ) := fun v => ⟨H (v, 1), hH1 v⟩
  refine ⟨r ∘ b, (Continuous.isClosedEmbedding ((show Continuous r by fun_prop).comp hb.continuous)
    fun v w h => hb.injective (hHinj 1 (congrArg Subtype.val h))).isEmbedding, subset_univ _,
    fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := hsub ⟨u, hu, rfl⟩
  exact ⟨v, Subtype.ext (show H (b v, 1) = u.1 by rw [hv]; exact hHK _ ⟨u, hu, rfl⟩ 1)⟩

end Manifold3
