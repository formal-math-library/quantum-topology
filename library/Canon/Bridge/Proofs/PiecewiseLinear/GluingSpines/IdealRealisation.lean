/-
Ideal triangulations of one manifold off their vertices.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Ptolemy.ToManifold
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The glued space of an ideal triangulation off its vertices

Off its vertices the glued space of an ideal triangulation is the interior of the manifold: it is
a 3-manifold, and two ideal triangulations of one manifold are homeomorphic there.

## Main results

* `CollapsedIdealTriangulation.nonempty_chartedSpace`: the charts.
* `CollapsedIdealTriangulation.nonempty_homeomorph_offVertices`: the homeomorphism.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace CollapsedIdealTriangulation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : CollapsedIdealTriangulation M)

/-- Off its vertices an ideal triangulation is the collapsed manifold off its cone points. -/
theorem nonempty_homeomorph_compl_conePoints :
    Nonempty (↥(range fun x : Fin T.n × Fin 4 => T.gluing.vertex x.1 x.2)ᶜ ≃ₜ
      ↥(BoundaryCollapse.conePoints M)ᶜ) := by
  refine ⟨T.homeo.subtype fun p => not_congr ?_⟩
  rw [← T.image_vertices]
  exact T.homeo.injective.mem_set_image.symm

/-- Two ideal triangulations of one manifold are homeomorphic off their vertices. -/
theorem nonempty_homeomorph_offVertices (T' : CollapsedIdealTriangulation M) :
    Nonempty (↥(range fun x : Fin T.n × Fin 4 => T.gluing.vertex x.1 x.2)ᶜ ≃ₜ
      ↥(range fun x : Fin T'.n × Fin 4 => T'.gluing.vertex x.1 x.2)ᶜ) :=
  let ⟨e⟩ := T.nonempty_homeomorph_compl_conePoints
  let ⟨e'⟩ := T'.nonempty_homeomorph_compl_conePoints
  ⟨e.trans e'.symm⟩

/-- Off its vertices an ideal triangulation is a 3-manifold. -/
theorem nonempty_chartedSpace [T2Space T.gluing.space] :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥(range fun x : Fin T.n × Fin 4 => T.gluing.vertex x.1 x.2)ᶜ) := by
  obtain ⟨e⟩ := T.nonempty_homeomorph_compl_conePoints
  have : T2Space (BoundaryCollapse M) := T.homeo.t2Space
  have hopen : IsOpen (BoundaryCollapse.conePoints M)ᶜ := by
    rw [isOpen_compl_iff, ← T.image_vertices]
    exact ((finite_range _).image _).isClosed
  let φ := e.trans (BoundaryCollapse.interiorHomeo hopen).symm
  have hU : IsOpen (Quot.mk _ ⁻¹' (BoundaryCollapse.conePoints M)ᶜ : Set M) :=
    hopen.preimage continuous_quot_mk
  have hint : ∀ p, (𝓡∂ 3).IsInteriorPoint (φ p).1 := fun p => by
    by_contra hb
    exact (φ p).2 ⟨_, (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb, rfl⟩
  let c := fun p => (φ.toOpenPartialHomeomorph.trans
    (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ Subtype.val hU.isOpenEmbedding_subtypeVal
      ⟨φ p⟩)).trans (Canon.interiorExtChart (𝓡∂ 3) (φ p).1)
  exact ⟨{ atlas := range c
           chartAt := c
           mem_chart_source := fun p =>
             ⟨⟨mem_univ _, mem_univ _⟩, mem_extChartAt_source _, hint p⟩
           chart_mem_atlas := fun p => mem_range_self p }⟩

end CollapsedIdealTriangulation
