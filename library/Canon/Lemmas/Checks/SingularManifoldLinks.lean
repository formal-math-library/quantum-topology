/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold

/-!
# Singular 3-manifolds are the complexes whose vertex links are closed surfaces

Barrett and Westbury (Definition 4.10, page 19 of their paper) ask of a singular manifold that
the link of every edge is a circle and that of every triangle two points, and remark that the link
of a vertex then is a surface.  The remark has a converse, so that it describes the singular
manifolds completely: a finite complex of dimension at most three is a singular manifold exactly
when the link of every vertex is a closed surface, that is, a complex in which the link of a
vertex is a circle and the link of an edge consists of two points.
-/

namespace Checks.SingularManifoldLinks

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- **Singular manifolds and their vertex links.**  A finite complex of dimension at most three is
a singular manifold exactly when in the link of every vertex the link of a vertex is a circle and
the link of an edge consists of two points. -/
theorem isSingularManifold_iff_link_vertex :
    K.IsSingularManifold ↔ K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
      ∀ v ∈ K.vertices, ∀ e ∈ (K.link {v}).faces,
        (e.card = 1 → ((K.link {v}).link e).IsCircle) ∧
          (e.card = 2 → ((K.link {v}).link e).IsTwoPoints) := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun v _ e he => h.link_vertex he⟩, fun ⟨hfin, hdim, h⟩ => ?_⟩
  have key : ∀ s ∈ K.faces, ∀ v ∈ s, s ≠ {v} → v ∈ K.vertices ∧
      s.erase v ∈ (K.link {v}).faces ∧ (K.link {v}).link (s.erase v) = K.link s := by
    intro s hs v hv hne
    have hne' : (s.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h0 => ((Finset.erase_eq_empty_iff s v).1 h0).elim
        (fun h1 => by simp [h1] at hv) hne
    have hd : Disjoint {v} (s.erase v) := by simp
    have hu : {v} ∪ s.erase v = s := by
      rw [← Finset.insert_eq, Finset.insert_erase hv]
    refine ⟨(K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), ⟨hne', hd.symm, ?_⟩, ?_⟩
    · rwa [Finset.union_comm, hu]
    · rw [link_link K hd, hu]
  refine ⟨hfin, hdim, fun s hs h2 => ?_, fun s hs h3 => ?_⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h2]; decide : 0 < s.card)
    obtain ⟨hvK, he, hl⟩ := key s hs v hv fun h0 => by simp [h0] at h2
    rw [← hl]
    exact (h v hvK _ he).1 (by rw [Finset.card_erase_of_mem hv, h2])
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h3]; decide : 0 < s.card)
    obtain ⟨hvK, he, hl⟩ := key s hs v hv fun h0 => by simp [h0] at h3
    rw [← hl]
    exact (h v hvK _ he).2 (by rw [Finset.card_erase_of_mem hv, h3])

end Checks.SingularManifoldLinks
