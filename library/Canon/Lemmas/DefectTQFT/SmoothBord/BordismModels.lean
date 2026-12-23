/-
Stratified manifolds around the points of decorated bordisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BordismCharts
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels

/-!
# Local models of decorated closed manifolds and bordisms

Let the defect data `D` triangulate the system `F` of adjacency maps for manifolds with smooth
strata.  Every point of a closed manifold over `D`, and every point of a bordism off its ends, has
arbitrarily small neighbourhoods that `F` allows.

## Main results

* `DefectTQFT.DefectObj.exists_isOpenPart`, `DefectTQFT.DefectBordism.exists_isOpenPart`
-/

open Set Topology OrientedStratified

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}

/-- Every point of a closed manifold over defect data has neighbourhoods that the triangulated
adjacency maps allow. -/
theorem DefectObj.exists_isOpenPart (hF : D.IsTriangulationOf F) (M : DefectObj D)
    (p : M.complex.Space) {U : Set M.complex.Space} (hU : U ∈ 𝓝 p) :
    ∃ T ∈ (adjacencyLevel n).models F.1, ∃ g : Euc n → M.complex.Space, p ∈ range g ∧
      range g ⊆ U ∧
        M.complex.IsOpenPart T.toStratification (fun y => Decorated.raise (T.label y)) g := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces p.2.2.2.1
  obtain ⟨-, ⟨T, hT, rfl⟩, g, hg⟩ := isLocally_closedModels hF
    (M.isModelled v (mem_vertices_of_mem p.2.2.2.1 hv))
    ((p.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support p v).2 hv)) U hU
  exact ⟨T, hT, g, hg⟩

/-- Every point of a bordism over defect data off its ends has neighbourhoods that the triangulated
adjacency maps allow. -/
theorem DefectBordism.exists_isOpenPart (hF : D.IsTriangulationOf F) {M N : DefectObj D}
    (W : DefectBordism M N) {p : W.complex.Space} (hp : p ∉ W.ends) {U : Set W.complex.Space}
    (hU : U ∈ 𝓝 p) :
    ∃ T ∈ (adjacencyLevel (n + 1)).models F, ∃ g : Euc (n + 1) → W.complex.Space, p ∈ range g ∧
      range g ⊆ U ∧ W.complex.IsOpenPart T.toStratification T.label g := by
  obtain ⟨E, hM, hN⟩ := isoRelEnds_collared W
  let V := ((cylinder M).comp W).comp (cylinder N)
  change Iso V.complex W.complex at E
  let x : V.complex.Space := E.toHomeomorph.symm p
  have hxp : E.toHomeomorph x = p := E.toHomeomorph.apply_symm_apply p
  have hx : x ∉ V.ends := fun h => hp (hxp ▸ mem_ends_of_fixes hM hN h)
  obtain ⟨v, hv, hxv⟩ := exists_notMem_endVertices W hx
  rw [endVertices, Set.mem_union, not_or] at hv
  have hloc := (isLocally_of_isModelledAt hF (V.isModelled v (mem_vertices_of_mem x.2.2.2.1
    ((ne_zero_iff_mem_support x v).1 hxv.ne')) hv.1 hv.2) hxv).iso rfl E
  obtain ⟨-, ⟨T, hT, rfl⟩, g, hg⟩ := (hxp ▸ hloc) U hU
  exact ⟨T, hT, g, hg⟩

end DefectTQFT
