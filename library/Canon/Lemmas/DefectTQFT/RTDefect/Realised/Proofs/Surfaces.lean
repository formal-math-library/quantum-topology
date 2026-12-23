/-
Every decorated surface is the shape of a defect surface.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Orientation
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Plain
import Canon.Lemmas.FurtherTheory.RTDefect.LinearRealisation
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.Triangulation.Proofs.SmoothSurface

/-!
# Decorated surfaces are smooth

Every object of the defect bordism category is the shape of a defect surface.

## Main results

* `DefectTQFT.RTDefect.exists_shape_eq`.
-/

open Finset DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open scoped Manifold ContDiff

universe u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3}

/-- **Decorated surfaces are smooth.**  Every object of the defect bordism category is the shape of
a defect surface. -/
theorem exists_shape_eq (M : DefectObj D) : ∃ S : DefectSurface D, S.shape = M := by
  obtain ⟨m, K, v, φ, hv, hV, hK, -⟩ := exists_spaceComplex M.complex
  let T := TriangulationB.ofHomeomorph K φ.symm
  obtain ⟨_, _, hT⟩ := (TopManifold.isClosedManifold_of_compactSpace fun x => by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
    exact (M.isModelled v (mem_vertices_of_mem x.2.2.2.1 hv)).exists_chart rfl
      (((ne_zero_iff_mem_support x v).2 hv).lt_of_le' (x.2.1 v))).exists_isOfClass T
  obtain ⟨o, ho⟩ := exists_orientation_isRealisation (d := 1) (P := M.complex) rfl (by simp) hT
    hv hK (fun t ht x hx => by simpa using hV.ge (subset_vertexFinset ht hx)) fun t => .inl (by
      have ht := (hK _).1 t.2.1
      have hP := faces_underlying M.complex
      obtain ⟨x, hx⟩ := nonempty_of_mem_faces ht
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (hP.ge ht))
      refine hasTwoCofaces_of_isModelledAt (fun _ (y : bulkLabels 3 _) => isEmptyElim y)
        ((M.plain (by norm_num)).isModelled x (mem_vertices_of_mem (hP.ge ht) hx)) hy ?_ hx
      rw [card_image_of_injective _ hv.injective, t.2.2, y.2.2]
      simp)
  obtain ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB
    { carrier := M.complex.Space, orientation := o }
  exact ⟨{ toExtendedSurface := ⟨_, L, hL⟩, shape := M, triangulation := T, vertex := v,
           isRealisation := ho }, rfl⟩

end DefectTQFT.RTDefect
