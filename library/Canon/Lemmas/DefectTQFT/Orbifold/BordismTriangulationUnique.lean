/-
A smooth triangulation with numbered vertices of a bordism that extends the triangulations of the
ends is a triangulation of the bordism in exactly one way.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Triangulations of a bordism that extend those of its ends

A triangulation with total order of a bordism is a triangulation of class `C¹` with numbered
vertices that extends the ordered triangulations of the two ends: the vertices of these are vertices
of it, in the same order, and a point of an end has the same barycentric coordinates in both. The
maps of the vertices and the signs of the top simplices are no further data.

## Main results

* `TriangulationB.forall_symm_apply_eq_iff`: a map between triangulated spaces that keeps the
  barycentric coordinates.
* `DefectTQFT.BordismTriangulation.existsUnique_toTriangulation_eq_iff`: the statement.
-/

open Finset
open scoped Manifold

noncomputable section

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : TriangulationB X}
  {T : TriangulationB Y} {j : X → Y}

/-- A map keeps the barycentric coordinates, for an injective map of the vertices, exactly when it
carries simplices to simplices and is given by the coordinates. -/
theorem forall_symm_apply_eq_iff {f : Fin S.numVertices → Fin T.numVertices}
    (hf : Function.Injective f) :
    (∀ y v, (T.toHomeomorph.symm (j (S.toHomeomorph y))).1 (f v) = y.1 v) ↔
      (∀ s ∈ S.faces, s.image f ∈ T.faces) ∧
        ∀ (y : S.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, y'.1 (f v) = y.1 v) → T.toHomeomorph y' = j (S.toHomeomorph y) := by
  have h0 : ∀ (y : S.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, y'.1 (f v) = y.1 v) → ∀ i, (∀ v, f v ≠ i) → y'.1 i = 0 := fun y y' h _ =>
    HQFT.StateSum.apply_eq_zero_of_sum_eq_one y' hf
      ((sum_congr rfl fun v _ => h v).trans (mem_closedFace_support y).1.2)
  constructor
  · refine fun h => ⟨fun s hs => ?_, fun y y' hy => ?_⟩
    · have h1 : ∀ v, (S.barycentreCoord s hs).1 v ≠ 0 ↔ v ∈ s := fun v => by
        simp [barycentreCoord, (S.nonempty_of_mem s hs).ne_empty]
      convert support_mem_faces (T.toHomeomorph.symm (j (S.toHomeomorph (S.barycentreCoord s hs))))
      ext i
      by_cases hi : ∃ v, f v = i
      · obtain ⟨v, rfl⟩ := hi
        rw [hf.mem_finset_image, mem_filter_univ, h, h1]
      · rw [mem_filter_univ, h0 _ _ (h _) i fun v hv => hi ⟨v, hv⟩]
        simpa using fun v _ hv => hi ⟨v, hv⟩
    · rw [← T.toHomeomorph.eq_symm_apply]
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : ∃ v, f v = i
      · obtain ⟨v, rfl⟩ := hi
        rw [hy, h]
      · rw [h0 _ _ hy i fun v hv => hi ⟨v, hv⟩, h0 _ _ (h y) i fun v hv => hi ⟨v, hv⟩]
  · rintro ⟨h1, h2⟩ y v
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hf h1 y
    have h3 : ∀ v, y'.1 (f v) = y.1 v := fun v => by rw [hy', hf.extend_apply]
    rw [← h2 y y' h3, T.toHomeomorph.symm_apply_apply, h3]

/-- The map of the vertices is determined by the barycentric coordinates. -/
theorem eq_of_forall_symm_apply_eq {f g : Fin S.numVertices → Fin T.numVertices}
    (hf : ∀ y v, (T.toHomeomorph.symm (j (S.toHomeomorph y))).1 (f v) = y.1 v)
    (hg : ∀ y v, (T.toHomeomorph.symm (j (S.toHomeomorph y))).1 (g v) = y.1 v) : f = g := by
  funext v
  by_contra h
  have h1 := hf (S.complex.vertex v) v
  have h2 := hg (S.complex.vertex v) v
  rw [S.complex.coe_vertex, Pi.single_eq_same] at h1 h2
  rw [HQFT.StateSum.apply_eq_zero_of_sum_eq_one (ι := Unit) _ (κ := fun _ => f v)
    (Function.injective_of_subsingleton _) (by simpa using h1) fun _ => h] at h2
  exact zero_ne_one h2

end TriangulationB

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The points of the source keep their barycentric coordinates. -/
theorem BordismTriangulation.symm_inCollar_apply (t : BordismTriangulation W τ₁ τ₂) (y v) :
    (t.toTriangulation.toHomeomorph.symm
      (W.inCollar (0, τ₁.toTriangulation.toHomeomorph y))).1 (t.inVertex v) = y.1 v :=
  (TriangulationB.forall_symm_apply_eq_iff (j := fun x => W.inCollar (0, x))
    t.strictMono_inVertex.injective).2 ⟨t.inVertex_mem, fun y y' => t.inVertex_apply y y' 0 rfl⟩ y v

/-- The points of the target keep their barycentric coordinates. -/
theorem BordismTriangulation.symm_outCollar_apply (t : BordismTriangulation W τ₁ τ₂) (y v) :
    (t.toTriangulation.toHomeomorph.symm
      (W.outCollar (0, τ₂.toTriangulation.toHomeomorph y))).1 (t.outVertex v) = y.1 v :=
  (TriangulationB.forall_symm_apply_eq_iff (j := fun x => W.outCollar (0, x))
    t.strictMono_outVertex.injective).2
      ⟨t.outVertex_mem, fun y y' => t.outVertex_apply y y' 0 rfl⟩ y v

/-- **A triangulation of a bordism that extends the ordered triangulations of its ends is one in
exactly one way**: its vertices are numbered, it is of class `C¹`, and for both ends the vertices
are vertices of it in the same order, so that the points of the end keep their barycentric
coordinates. -/
theorem BordismTriangulation.existsUnique_toTriangulation_eq_iff (T : TriangulationB W.carrier) :
    (∃! t : BordismTriangulation W τ₁ τ₂, t.toTriangulation = T) ↔
      T.IsOfClass (𝓡∂ (m + 1)) 1 ∧
        (∃ f : Fin τ₁.toTriangulation.numVertices → Fin T.numVertices, StrictMono f ∧ ∀ y v,
          (T.toHomeomorph.symm (W.inCollar (0, τ₁.toTriangulation.toHomeomorph y))).1 (f v) =
            y.1 v) ∧
        ∃ f : Fin τ₂.toTriangulation.numVertices → Fin T.numVertices, StrictMono f ∧ ∀ y v,
          (T.toHomeomorph.symm (W.outCollar (0, τ₂.toTriangulation.toHomeomorph y))).1 (f v) =
            y.1 v := by
  constructor
  · rintro ⟨t, rfl, -⟩
    exact ⟨t.isOfClass, ⟨_, t.strictMono_inVertex, t.symm_inCollar_apply⟩,
      _, t.strictMono_outVertex, t.symm_outCollar_apply⟩
  · rintro ⟨hT, ⟨f, hf, hfy⟩, g, hg, hgy⟩
    obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle W.orientation
      (d := m) finrank_euclideanSpace_fin
    have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = 0 := fun t ht =>
      Subtype.ext (by ext i; rw [Subsingleton.elim i 0, ht]; rfl)
    have h1 := (TriangulationB.forall_symm_apply_eq_iff
      (j := fun x => W.inCollar (0, x)) hf.injective).1 hfy
    have h2 := (TriangulationB.forall_symm_apply_eq_iff
      (j := fun x => W.outCollar (0, x)) hg.injective).1 hgy
    refine ⟨⟨T, hT, ε, hε, f, g, hf, hg, h1.1, h2.1, fun y y' t ht h => ?_,
      fun y y' t ht h => ?_⟩, rfl, ?_⟩
    · rw [h0 t ht, h1.2 y y' h]
    · rw [h0 t ht, h2.2 y y' h]
    · rintro t rfl
      obtain rfl := hT.signs_unique hε t.isFundamentalCycle
      obtain rfl := TriangulationB.eq_of_forall_symm_apply_eq
        (j := fun x => W.inCollar (0, x)) t.symm_inCollar_apply hfy
      obtain rfl := TriangulationB.eq_of_forall_symm_apply_eq
        (j := fun x => W.outCollar (0, x)) t.symm_outCollar_apply hgy
      rfl

end DefectTQFT
