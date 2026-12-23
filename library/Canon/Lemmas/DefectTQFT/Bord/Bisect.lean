/-
Starring an edge at its midpoint.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge

/-!
# Bisection of an edge

* `DefectTQFT.StratifiedComplex.IsBisection P Q a u x`: `P` is `Q` with the edge between `a` and
  `u` divided at the new vertex `x`.
* `DefectTQFT.StratifiedComplex.IsBisection.eq_starEdge`: then `P` is `Q` starred at that edge.
* `DefectTQFT.StratifiedComplex.IsBisection.exists_iso`: so the two are isomorphic, the
  simplices without `x` being fixed.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b x : ℕ}

/-- The complex `P` is obtained from `Q` by dividing the edge between `a` and `b` at the new
vertex `x`, each simplex of `P` lying in the stratum, with the orientation, of the simplex of `Q`
that holds it. -/
structure IsBisection (P Q : StratifiedComplex L c) (a b x : ℕ) : Prop where
  ne : a ≠ b
  left_ne : a ≠ x
  right_ne : b ≠ x
  notMem : x ∉ Q.vertices
  edge : {a, b} ∈ Q.faces
  mem_faces : ∀ s, s ∈ P.faces ↔ ¬(a ∈ s ∧ b ∈ s) ∧
    (x ∉ s ∧ s ∈ Q.faces ∨ x ∈ s ∧ insert a (insert b (s.erase x)) ∈ Q.faces)
  label_of_notMem : ∀ s ∈ P.faces, x ∉ s → P.label s = Q.label s
  label_of_mem : ∀ s ∈ P.faces, x ∈ s → P.label s = Q.label (insert a (insert b (s.erase x)))
  orient_of_notMem : ∀ s, P.IsTop s → x ∉ s → P.orient s = Q.orient s
  orient_left : ∀ s, P.IsTop s → x ∈ s → a ∈ s →
    P.orient s = Q.orient (s.image (Function.update id x b)) *
      relabelSign (Function.update id x b) s
  orient_right : ∀ s, P.IsTop s → x ∈ s → b ∈ s →
    P.orient s = Q.orient (s.image (Function.update id x a)) *
      relabelSign (Function.update id x a) s

namespace IsBisection

variable (h : IsBisection P Q a b x)
include h

/-- A bisection is the complex starred at the edge. -/
theorem eq_starEdge : P = Q.starEdge a b x := by
  classical
  have hpar : ∀ s : Finset ℕ, x ∈ s →
      starParent a b x s = insert a (insert b (s.erase x)) := fun s hxs => by
    ext p
    simp only [starParent, if_pos hxs, mem_union, mem_insert, mem_erase, mem_singleton]
    tauto
  have hmem : ∀ s, s ∈ P.faces ↔ s ∈ (Q.starEdge a b x).faces := fun s => by
    rw [h.mem_faces, mem_faces_starEdge,
      show ({a, b} : Finset ℕ) ⊆ s ↔ a ∈ s ∧ b ∈ s by simp [insert_subset_iff]]
    refine and_congr_right fun _ => ?_
    by_cases hxs : x ∈ s
    · simp [hxs, hpar s hxs]
    · simp [hxs, starParent_of_notMem hxs]
  have hlab : ∀ s, P.label s = (Q.starEdge a b x).label s := fun s => by
    by_cases hs : s ∈ P.faces
    · rw [label_starEdge, starLabel, if_neg (mem_faces_starEdge.1 ((hmem s).1 hs)).1]
      by_cases hxs : x ∈ s
      · rw [h.label_of_mem s hs hxs, hpar s hxs]
      · rw [h.label_of_notMem s hs hxs, starParent_of_notMem hxs]
    · rw [Option.not_isSome_iff_eq_none.1 hs,
        Option.not_isSome_iff_eq_none.1 (fun h' => hs ((hmem s).2 h'))]
  refine ext_of_isTop hlab fun s hs => ?_
  have hs' : (Q.starEdge a b x).IsTop s := by simpa only [IsTop, hlab] using hs
  by_cases hxs : x ∈ s
  · obtain ⟨-, hcard⟩ := isTop_starParent hs'
    have hnot := (mem_faces_starEdge.1 hs'.mem_faces).1
    rw [orient_starEdge_of_mem hs' hxs]
    rw [hpar s hxs] at hcard ⊢
    by_cases has : a ∈ s
    · have hbs : b ∉ s := fun hbs => hnot (insert_subset has (singleton_subset_iff.2 hbs))
      rw [h.orient_left s hs hxs has, show starRenaming a b x s = Function.update id x b from
        funext fun p => by simp [starRenaming, has, Function.update_apply]]
      congr 2
      ext p
      simp only [mem_image, Function.update_apply, id, mem_insert, mem_erase]
      constructor
      · rintro ⟨q, hq, rfl⟩
        split_ifs with hqx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hqx, hq⟩)
      · rintro (rfl | rfl | ⟨hpx, hp⟩)
        · exact ⟨p, has, if_neg h.left_ne⟩
        · exact ⟨x, hxs, if_pos rfl⟩
        · exact ⟨p, hp, if_neg hpx⟩
    · have hbs : b ∈ s := by
        by_contra hbs
        rw [card_insert_of_notMem (by simp [has, h.ne]), card_insert_of_notMem (by simp [hbs]),
          card_erase_of_mem hxs] at hcard
        have := card_pos.2 ⟨x, hxs⟩
        omega
      rw [h.orient_right s hs hxs hbs, show starRenaming a b x s = Function.update id x a from
        funext fun p => by simp [starRenaming, has, Function.update_apply]]
      congr 2
      ext p
      simp only [mem_image, Function.update_apply, id, mem_insert, mem_erase]
      constructor
      · rintro ⟨q, hq, rfl⟩
        split_ifs with hqx
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hqx, hq⟩)
      · rintro (rfl | rfl | ⟨hpx, hp⟩)
        · exact ⟨x, hxs, if_pos rfl⟩
        · exact ⟨p, hbs, if_neg h.right_ne⟩
        · exact ⟨p, hp, if_neg hpx⟩
  · rw [h.orient_of_notMem s hs hxs, orient_starEdge_of_notMem hs' hxs]

/-- Dividing an edge gives an isomorphic complex. -/
theorem exists_iso : ∃ e : Iso P Q, e.Fixes {s | s ∈ P.faces ∧ x ∉ s} id id := by
  obtain rfl := h.eq_starEdge
  refine ⟨(isoStarEdge h.ne h.notMem h.edge).symm,
    (fixes_isoStarEdge h.ne h.notMem h.edge (fun s hs => ?_) fun s hs => ?_).symm⟩
  · rw [image_id]
    have := (mem_faces_starEdge.1 hs.1).2
    rwa [starParent_of_notMem hs.2] at this
  · rw [image_id]
    exact (mem_faces_starEdge.1 hs.1).1

end IsBisection

end DefectTQFT.StratifiedComplex

end
