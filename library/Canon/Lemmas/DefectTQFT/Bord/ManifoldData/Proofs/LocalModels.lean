/-
Decorated complexes triangulate manifolds with the prescribed neighbourhoods.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Smoothing
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.SpheresAgree
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothModels

/-!
# Neighbourhoods in triangulated manifolds

Let the defect data `D` triangulate the system `F` of adjacency maps for manifolds with smooth
strata.  A manifold of dimension at most three that is triangulated by a complex modelled on `D` is
modelled on `F`.

## Main results

* `OrientedStratified.Decorated.isProductAt_of_isModelledAt`
* `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation.isModelledAt`
-/

open Set Filter Topology SignedModel OrientedStratified OrientedStratified.Stratification

universe u

namespace DefectTQFT

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- A manifold with the neighbourhoods that adjacency maps allow is a product along its strata. -/
theorem _root_.OrientedStratified.Decorated.isProductAt_of_isModelledAt {L : Fin (n + 1) → Type u}
    {M : Decorated fullSpace L X} {F : (adjacencyLevel n).Maps L} {x : X}
    (h : M.IsModelledAt ((adjacencyLevel n).models F) x) : M.IsProductAt x := fun j hx => by
  obtain ⟨T, hT, f, hf, ⟨y, rfl⟩, h⟩ := h
  obtain ⟨c, hc, hxc⟩ := (M.strataAtlas j).exists_mem_source ⟨f y, hx⟩
  exact ⟨⟨c, hc, hxc, by simp [fullSpace]⟩, (isProductFiltrationAt_of_mem_models hT y).map hf
    (fun j z => (h z).1.2.1.self_of_nhds j) j hx⟩

namespace StratifiedComplex.IsDecoratedTriangulation

variable {D : DefectData.{u} n} {F : (adjacencyLevel.{u} n).Maps D.Label}
  {P : StratifiedComplex D.Label 0} {M : Decorated fullSpace D.Label X} {h : P.Space ≃ₜ X}

/-- **A complex modelled on defect data triangulates a manifold modelled on them**, up to dimension
three. -/
theorem isModelledAt (hh : P.IsDecoratedTriangulation M h) (hn : n ≤ 3) (hF : D.IsTriangulationOf F)
    (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) (hM : M.IsTopOriented) (x : X) :
    M.IsModelledAt ((adjacencyLevel n).models F) x := by
  have ho : P.IsOpenPart M.toStratification M.label h.symm :=
    hh.isOpenPart rfl hM fun y => ⟨_, rfl, M.mem_stratum y⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (h.symm x).2.2.2.1
  obtain ⟨-, ⟨T, hT, rfl⟩, g, hxg, -, hg⟩ := isLocally_of_isModelledAt hF
    (hP v (mem_vertices_of_mem (h.symm x).2.2.2.1 hv))
    (((h.symm x).2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ v).2 hv)) univ univ_mem
  exact ho.isModelledAt hn hT hg (by simp) hxg

end StratifiedComplex.IsDecoratedTriangulation

end DefectTQFT
