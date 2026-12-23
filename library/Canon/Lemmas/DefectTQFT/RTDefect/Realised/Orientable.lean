/-
The underlying manifold of a decorated bordism is orientable.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Boundary
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Facets
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Orientation
import Canon.Lemmas.FurtherTheory.RTDefect.LinearRealisation
import Canon.Lemmas.TopManifold.BoundaryCharts

/-!
# Bordisms are orientable

The orientations of the simplices of a decorated bordism orient its underlying manifold.

## Main results

* `DefectTQFT.DefectBordism.nonempty_rOrientation`.
-/

open AbstractSimplicialComplex TopManifold DefectTQFT.RTDefect DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect
open scoped Manifold

universe u

namespace DefectTQFT.DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- **Bordisms are orientable.** -/
theorem nonempty_rOrientation [NeZero n] (W : DefectBordism M N) (hn : 1 < n) :
    Nonempty (ROrientation ℤ n ↥(boundary n W.complex.Space)ᶜ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hW := W.isTopologicalManifold d.succ_pos
  choose e he using hW.exists_halfSpace_chart
  let _ : ChartedSpace (EuclideanHalfSpace (d + 1)) W.complex.Space :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := Set.mem_range_self }
  obtain ⟨m, K, v, φ, hv, hV, hK, hφ⟩ := exists_spaceComplex W.complex
  let T := TriangulationB.ofHomeomorph K φ.symm
  have hB : boundary (d + 1) W.complex.Space = (𝓡∂ (d + 1)).boundary W.complex.Space :=
    boundary_eq_modelBoundary
  have hz := singularChainBoundary_signedChain_mem (P := W.complex) (T := T) (d := d) rfl hv hK
    (fun t ht x hx => by simpa using hV.ge (subset_vertexFinset ht hx))
    (B := boundary (d + 1) W.complex.Space) fun t => by
      refine (W.hasTwoCofaces_or_mem_ends hn ((hK _).1 t.2.1) (by
        rw [Finset.card_image_of_injective _ hv.injective, t.2.2])).imp_right fun h => ?_
      rintro _ ⟨b, rfl⟩
      rw [boundary_eq_ends]
      refine h _ fun p hp => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hV.ge (Finset.mem_of_mem_filter p hp))
      refine Finset.mem_image_of_mem v (by_contra fun hi => (ne_zero_iff_mem_support _ _).2 hp ?_)
      rw [← hφ]
      exact (congrFun (congrArg Subtype.val (φ.apply_symm_apply _)) i).trans
        ((map_mem_closedFace t.vertex (Finset.orderEmbOfFin_mem _ _) b).2 i hi)
  obtain ⟨ν, -⟩ := TriangulationB.exists_rOrientation_homologousRel
    (W.boundary_eq_ends ▸ W.isClosed_ends) hz fun x hx =>
      TriangulationB.span_relChainClass_signedChain (I := 𝓡∂ (d + 1)) (by simp) (hB ▸ hz) (by
        rw [hB] at hx
        exact (Set.ext_iff.1 ModelWithCorners.compl_boundary x).1 hx)
  exact ⟨ν⟩

end DefectTQFT.DefectBordism
