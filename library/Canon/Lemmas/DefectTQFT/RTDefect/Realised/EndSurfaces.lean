/-
The boundary of a decorated bordism between defect surfaces.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Boundary
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# The surfaces at the ends of a bordism

A decorated bordism between the complexes of two defect surfaces has the two surfaces as boundary,
and its complex is there linear in their triangulations.

## Main results

* `DefectTQFT.RTDefect.exists_endSurfaces`.
-/

open DefectTQFT.StratifiedComplex TopManifold FieldTheoryResults.RTDefect

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3} {S K : DefectSurface D}

/-- **The surfaces at the ends** of a bordism parametrise its boundary, linearly in their
triangulations. -/
theorem exists_endSurfaces (W : DefectBordism S.shape K.shape) :
    ∃ (b : S.surface.carrier ⊕ K.surface.carrier ≃ₜ boundary 3 W.complex.Space)
      (r : Fin (S.triangulation.sum K.triangulation).numVertices → ℕ),
      (∀ x, (b (.inl (surfaceSpace S x))).1.1 =
        markPoint W.inMap S.shape.complex.vertexFinset x.1) ∧
      (∀ x, (b (.inr (surfaceSpace K x))).1.1 =
        markPoint W.outMap K.shape.complex.vertexFinset x.1) ∧
      ∀ (y : (S.triangulation.sum K.triangulation).complex.stdRealization) i,
        (b ((S.triangulation.sum K.triangulation).toHomeomorph y)).1.1 (r i) = y.1 i := by
  obtain ⟨b, hin, hout⟩ := W.exists_homeomorph_boundary
  have key {S : DefectSurface D} (y : S.triangulation.complex.stdRealization) :
      ∃ x, surfaceSpace S x = S.triangulation.toHomeomorph y ∧ ∀ i, x.1 (S.vertex i) = y.1 i := by
    obtain ⟨x, hx⟩ := (surfaceSpace S).surjective (S.triangulation.toHomeomorph y)
    refine ⟨x, hx, fun i => ?_⟩
    have h := (realise_eq S.isRealisation x ⟨_, mem_stdRealization_of_realisation S.isRealisation x⟩
      fun _ => rfl).symm.trans hx
    exact congrFun (congrArg Subtype.val (S.triangulation.toHomeomorph.injective h)) i
  have hv {S : DefectSurface D} (i) : S.vertex i ∈ S.shape.complex.vertexFinset :=
    mem_vertexFinset.2 <| mem_vertices_of_mem
      ((S.isRealisation.2.2.1 {i}).1 (S.triangulation.singleton_mem i)) (by simp)
  have hdisj := Set.disjoint_left.1 W.disjoint_ends
  let f := ((surfaceSpace S).symm.sumCongr (surfaceSpace K).symm).trans b
  have hfin : ∀ x, (f (.inl (surfaceSpace S x))).1.1 =
      markPoint W.inMap S.shape.complex.vertexFinset x.1 := fun x => by
    rw [← hin]
    exact congrArg (fun z => (b (.inl z)).1.1) ((surfaceSpace S).symm_apply_apply x)
  have hfout : ∀ x, (f (.inr (surfaceSpace K x))).1.1 =
      markPoint W.outMap K.shape.complex.vertexFinset x.1 := fun x => by
    rw [← hout]
    exact congrArg (fun z => (b (.inr z)).1.1) ((surfaceSpace K).symm_apply_apply x)
  let r : Fin (S.triangulation.numVertices + K.triangulation.numVertices) → ℕ :=
    Fin.addCases (fun i => W.inMap (S.vertex i)) fun j => W.outMap (K.vertex j)
  have hr : ∀ i, r (Fin.castAdd _ i) = W.inMap (S.vertex i) := fun i => Fin.addCases_left i
  have hr' : ∀ j, r (Fin.natAdd _ j) = W.outMap (K.vertex j) := fun j => Fin.addCases_right j
  refine ⟨f, r, hfin, hfout, fun y => ?_⟩
  obtain ⟨y | y, rfl⟩ := (S.triangulation.bijective_sumRealizationMap K.triangulation).2 y
  · obtain ⟨x, hx, hxy⟩ := key y
    rw [TriangulationB.sum_toHomeomorph_inl, ← hx, hfin]
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · exact (congrArg _ (hr i)).trans <| (markPoint_apply W.injOn_in (hv i) _).trans <|
        (hxy i).trans (Fin.append_left _ _ i).symm
    · refine (congrArg _ (hr' j)).trans <| (markPoint_eq_zero (fun h => ?_) _).trans
        (Fin.append_right y.1 0 j).symm
      obtain ⟨v, hv', h⟩ := Finset.mem_image.1 h
      exact hdisj ⟨v, mem_vertexFinset.1 hv', h⟩ ⟨_, mem_vertexFinset.1 (hv j), rfl⟩
  · obtain ⟨x, hx, hxy⟩ := key y
    rw [TriangulationB.sum_toHomeomorph_inr, ← hx, hfout]
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · refine (congrArg _ (hr i)).trans <| (markPoint_eq_zero (fun h => ?_) _).trans
        (Fin.append_left 0 y.1 i).symm
      obtain ⟨v, hv', h⟩ := Finset.mem_image.1 h
      exact hdisj ⟨_, mem_vertexFinset.1 (hv i), rfl⟩ ⟨v, mem_vertexFinset.1 hv', h⟩
    · exact (congrArg _ (hr' j)).trans <| (markPoint_apply W.injOn_out (hv j) _).trans <|
        (hxy j).trans (Fin.append_right _ _ j).symm

end DefectTQFT.RTDefect
