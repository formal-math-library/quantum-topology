/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.TetrahedraSystem

/-!
# The free triangles of a triangulated bordism

The system of a triangulated bordism reads every simplex backwards.  Its free triangles are those
of the two triangulated ends, read backwards as well.

## Main results

* `FieldTheoryResults.RimSystem.faceMapping_of_end`: a face over a triangle of an end.
* `FieldTheoryResults.RimSystem.freeFaces_of_bordismTriangulation`: the free triangles.
-/

open Function Set
open DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.RimSystem

open Orbifold

variable {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
  {τ : OrderedTriangulation P} {τ' : OrderedTriangulation Q} (t : BordismTriangulation V τ τ')

/-- **A face over a triangle of an end** is that triangle read backwards. -/
theorem faceMapping_of_end {Z : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation Z}
    {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hι : StrictMono ι) {incl : Z.carrier → V.carrier}
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = incl (σ.toTriangulation.toHomeomorph y))
    {a : Fin (orbifoldSystem t).card × Fin 4} {r : σ.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι) :
    faceMapping (orbifoldSystem t) a = incl ∘ (reversedSimplex r).toSingular := by
  classical
  funext q
  rw [comp_apply, reversedSimplex_toSingular]
  refine (orbifoldSystem_cell t _ _).trans (happly _ _ fun v => ?_)
  -- the weight of a vertex of the end is that of its place in the tetrahedron
  have hv : ∀ i : Fin 3, (orbifoldTet t a.1).vertex (a.2.succAbove i).rev = ι (r.vertex i.rev) :=
    fun i => by rw [Fin.rev_succAbove, vertex_of_face_eq t hι h]
  show (stdSimplex.map (orbifoldTet t a.1).vertex (stdSimplex.map Fin.rev
      (stdSimplex.map a.2.succAbove q)) : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
    (stdSimplex.map r.vertex (stdSimplex.map Fin.rev q) :
      Fin σ.toTriangulation.numVertices → ℝ) v
  simp only [stdSimplex.map_comp_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_congr (Finset.filter_congr fun i _ => by
    rw [comp_apply, comp_apply, comp_apply, hv, hι.injective.eq_iff]) fun _ _ => rfl

/-- **The free triangles of a triangulated bordism** are those of its ends, read backwards. -/
theorem freeFaces_of_bordismTriangulation : freeFaces (orbifoldSystem t) =
    range (fun r : (reversed τ.toTriangulation).Simplex 2 => V.inEnd ∘ r.toSingular) ∪
      range (fun r : (reversed τ'.toTriangulation).Simplex 2 => V.outEnd ∘ r.toSingular) := by
  have hin := fun a r => faceMapping_of_end t (a := a) (r := r) (incl := fun x => V.inEnd x)
    t.strictMono_inVertex fun y y' hy =>
      t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hy
  have hout := fun a r => faceMapping_of_end t (a := a) (r := r) (incl := fun x => V.outEnd x)
    t.strictMono_outVertex fun y y' hy =>
      t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hy
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    rcases exists_end_triangle t ha with ⟨r, hr⟩ | ⟨r, hr⟩
    exacts [.inl ⟨_, (hin a r hr).symm⟩, .inr ⟨_, (hout a r hr).symm⟩]
  · rintro _ ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := reversedSimplex.surjective r
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.inVertex) (.inl ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans r.2.2)
    exact ⟨a, ha, hin a r hr⟩
  · rintro _ ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := reversedSimplex.surjective r
    obtain ⟨a, ha, hr⟩ := exists_free_face t (q := r.1.image t.outVertex) (.inr ⟨r.1, r.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans r.2.2)
    exact ⟨a, ha, hout a r hr⟩

end FieldTheoryResults.RimSystem

end
