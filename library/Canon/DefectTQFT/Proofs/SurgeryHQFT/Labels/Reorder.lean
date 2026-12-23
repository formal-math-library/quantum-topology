/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.NamedSigns
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# Changes of order

Two vertices next to each other in the numbering of a named triangulation change places. Only the
simplices on the edge between them are reordered, and they lie in a star; so the orientation is
kept when the edge is inner.

## Main definitions

* `DefectTQFT.NamedTriangulation.IsReorderOf`: equal triangulations with the order changed at one
  pair of vertices.

## Main results

* `DefectTQFT.NamedTriangulation.exists_reorder`: neighbours can change places.
* `DefectTQFT.NamedTriangulation.IsReorderOf.exists_signs`: the orientation is kept.
-/

open Finset Function
open DefectTQFT.Away (Agree)
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W] {V : Type*} [DecidableEq V]

/-- The second named triangulation is the first with the order of the vertices changed at most at
the pair `a`, `b`. -/
structure IsReorderOf (p q : NamedTriangulation W V) (a b : V) : Prop where
  faces_eq : q.faces = p.faces
  coincide : Coincide p q
  lt_of_lt : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' → i < j →
    ({p.name i, p.name j} : Finset V) ≠ {a, b} → i' < j'

/-- Renumbering gives a named triangulation with the same faces and points. -/
theorem reindex_faces_coincide (p : NamedTriangulation W V)
    (σ : Equiv.Perm (Fin p.T.numVertices)) :
    (⟨p.T.reindex σ, σ.symm.toEmbedding.trans p.name⟩ : NamedTriangulation W V).faces = p.faces ∧
      Coincide p ⟨p.T.reindex σ, σ.symm.toEmbedding.trans p.name⟩ := by
  constructor
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image σ.symm, ?_, image_image⟩
      rcases hs with rfl | hs
      · exact Or.inl (image_empty _)
      · exact Or.inr (map_eq_image σ.symm.toEmbedding s ▸ hs)
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.image σ, ?_, ?_⟩
      · rcases hs with rfl | hs
        · exact Or.inl (image_empty _)
        · refine Or.inr ?_
          show (s.image σ).map σ.symm.toEmbedding ∈ p.T.faces
          rwa [map_eq_image, image_image, Equiv.coe_toEmbedding, σ.symm_comp_self, image_id]
      · show (s.image σ).image (p.name ∘ σ.symm) = s.image p.name
        rw [image_image, comp_assoc, σ.symm_comp_self, comp_id]
  · intro w z e
    show p.T.toHomeomorph w = p.T.toHomeomorph (TriangulationB.reindexHomeomorph p.T.faces σ z)
    refine congrArg p.T.toHomeomorph (Subtype.ext (funext fun i => ?_))
    rw [← p.coord_name w i, e]
    have := coord_name (⟨p.T.reindex σ, σ.symm.toEmbedding.trans p.name⟩ :
      NamedTriangulation W V) z (σ i)
    refine Eq.trans ?_ this
    show _ = coord _ z (p.name (σ.symm (σ i)))
    rw [σ.symm_apply_apply]

/-- Two neighbours in the numbering can change places. -/
theorem exists_reorder (p : NamedTriangulation W V) {i j : Fin p.T.numVertices}
    (hij : (j : ℕ) = i + 1) :
    p.IsReorderOf ⟨p.T.reindex (Equiv.swap i j), (Equiv.swap i j).symm.toEmbedding.trans p.name⟩
      (p.name i) (p.name j) := by
  obtain ⟨hfaces, hco⟩ := p.reindex_faces_coincide (Equiv.swap i j)
  refine ⟨hfaces, hco, fun u v u' v' hu hv huv hne => ?_⟩
  have hu' : Equiv.swap i j u = u' := by
    rw [p.name.injective hu]
    exact (Equiv.swap i j).apply_symm_apply u'
  have hv' : Equiv.swap i j v = v' := by
    rw [p.name.injective hv]
    exact (Equiv.swap i j).apply_symm_apply v'
  rw [← hu', ← hv']
  have hpair : ¬(u = i ∧ v = j) := fun h => hne (by rw [h.1, h.2])
  rw [Fin.lt_def] at huv
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;> simp only [Fin.ext_iff] at * <;> omega

namespace IsReorderOf

variable {p q : NamedTriangulation W V} {a b : V} (h : p.IsReorderOf q a b)
include h

/-- A change of order agrees outside the star of the pair. -/
theorem agreeOff : AgreeOff p q {a, b} {a, b} := by
  have hlt : ∀ {r : Finset (Fin p.T.numVertices)}, ¬({a, b} : Finset V) ⊆ r.image p.name →
      ∀ i j i' j', i ∈ r → j ∈ r → p.name i = q.name i' → p.name j = q.name j' → i < j →
        i' < j' :=
    fun {r} hr i j i' j' hi hj ei ej hij => h.lt_of_lt i j i' j' ei ej hij fun e => hr <| by
      rw [← e]
      exact insert_subset (mem_image_of_mem _ hi)
        (singleton_subset_iff.2 (mem_image_of_mem _ hj))
  refine ⟨fun {d} s hs => ?_, fun {d} s hs => ?_, fun {d} s c hs => ?_⟩
  · obtain ⟨s', hv, hT⟩ := h.coincide.exists_simplex_eq s
      (h.faces_eq ▸ q.image_name_mem_faces s) fun i j i' j' hi hj ei ej hij =>
        h.lt_of_lt i j i' j' ei ej hij fun e => hs <| by
          rw [← e, ei, ej]
          exact insert_subset (mem_image_of_mem _ hi)
            (singleton_subset_iff.2 (mem_image_of_mem _ hj))
    exact ⟨s', by rwa [← p.image_name_vertex, ← hv, q.image_name_vertex], hv, hT⟩
  · obtain ⟨s', hv, hT⟩ := h.coincide.exists_simplex_eq' s
      (h.faces_eq.symm ▸ p.image_name_mem_faces s) (hlt hs)
    exact ⟨s', by rwa [← q.image_name_vertex, hv, p.image_name_vertex], hv, hT⟩
  · obtain ⟨w, hw⟩ := p.exists_coord_eq (h.faces_eq ▸ q.inFaces_coord
      ⟨stdSimplex.map s.vertex c, q.T.complex.map_mem_realization s.vertex s.2.1
        (Finset.orderEmbOfFin_mem _ _) c⟩)
    refine ⟨w, ?_, h.coincide w _ hw⟩
    show Away.InFaces _ (p.coord w)
    rw [hw]
    exact q.inFaces_coord_map s c _
      ⟨h.faces_eq ▸ q.image_name_mem_faces s, hs⟩ subset_rfl

variable [T2Space W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I 1 W] {d : ℕ}

/-- A change of order at an inner edge keeps the orientation and the values. -/
theorem exists_signs {o : Manifold.Orientation I W} {ε : p.T.Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hA : ∀ f : Fin (d + 1) → V, ({a, b} : Finset V) ⊆ univ.image f →
      ∑ᶠ x, push p.name (signedTuples p.T ε) (Fin.cons x f) = 0) :
    ∃ ε' : q.T.Simplex (d + 1) → ℤˣ, Manifold.IsFundamentalCycle o (q.T.signedChain ε') ∧
      push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T ε') := by
  classical
  have hor : IsOrientation (d + 1) Set.univ p.faces (push p.name (signedTuples p.T ε)) :=
    isOrientation_push_signedTuples fun t ht => absurd (Set.mem_univ _) ht
  obtain ⟨ε', hε', he⟩ := h.agreeOff.exists_signs (insert_nonempty a _) hε
    (ω := push p.name (signedTuples p.T ε)) (h.faces_eq.symm ▸ hor.mem_of_ne_zero)
    (h.faces_eq.symm ▸ hor.natAbs_eq) hor.alternating (fun g _ _ => rfl) (fun _ => rfl) hA hA
  exact ⟨ε', hε', DFunLike.coe_injective he⟩

end IsReorderOf

end DefectTQFT.NamedTriangulation

end
