/-
The oriented smoothing of the designed grid is crossingless, with every block turned.
-/
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Dowlin.MergeCrossingless

/-!
# The oriented smoothing of the designed grid

With every block showing the oriented smoothing the designed grid of a word draws nested circles,
so that the degrees of its marks form a crossingless grid; at every block the rows take their
other marks from the left, so that every block turns, whatever is chosen at the blocks.

## Main results

* `Grid.BraidGrid.isCrossingless_markDegree`: the smoothed grid is crossingless.
* `Grid.BraidGrid.isTurn_markDegree`: every block turns.
-/

namespace Grid

/-- The degrees of the marks of a grid diagram: one at every mark. -/
def Diagram.markDegree {n : ℕ} (G : Diagram n) (p : Fin n × Fin n) : ℕ :=
  (if G.O p.1 = p.2 then 1 else 0) + (if G.X p.1 = p.2 then 1 else 0)

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The choice of the oriented smoothing at every block. -/
abbrev oriented : Fin w.length → Bool := fun _ => true

/-- The key of the `X` column of a strand, whatever is chosen at the blocks. -/
theorem colKey_colX_strand_of_choice (r : Fin w.length → Bool) (k : Fin m)
    (t : Fin (w.length + 1)) :
    colKey w (colX w r (.strand k t)) =
      toLex (t.val + 1, if t.val = w.length then m - 1 - k.val else k.val) := by
  rw [show colX w r (.strand k t) = colX w (crossings w) (.strand k t) from rfl,
    colKey_colX_strand]

/-- The keys of the two rows joined by the vertical segment of a column with every block
smoothed. -/
theorem rowKey_span (c : Col w) :
    ∃ a b a' b', rowKey w (rowX w (oriented w) c) = toLex (a, b) ∧
      rowKey w (rowO w c) = toLex (a', b') ∧
      match c with
      | .left k => a = 2 * m ∧ b = m - 1 - k.val ∧ a' = 2 * k.val ∧ b' = 0
      | .step t k => a = 2 * k.val ∧ b = t.val ∧
          ((k.val = pos w t ∧ a' = a + 1 ∧ b' = 2 * t.val) ∨
            (k.val = pos w t + 1 ∧ a' + 1 = a ∧ b' = 2 * t.val + 1) ∨
            (a' = a ∧ b' = t.val + 1))
      | .exit t _ => a = 2 * pos w t + 1 ∧ b' = t.val + 1 ∧
          ((b = 2 * t.val ∧ a' = 2 * pos w t) ∨ (b = 2 * t.val + 1 ∧ a' = 2 * pos w t + 2))
      | .right k => a = 2 * k.val ∧ b = w.length ∧ a' = 2 * m ∧ b' = m - 1 - k.val := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases h1 : k = lo w t
    · subst h1
      exact ⟨2 * pos w t, t.val, 2 * pos w t + 1, 2 * t.val, rfl, by simp [rowO, rowKey], rfl, rfl,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
    · by_cases h2 : k = hi w t
      · subst h2
        exact ⟨2 * (pos w t + 1), t.val, 2 * pos w t + 1, 2 * t.val + 1, rfl,
          by simp [rowO, rowKey, h1], rfl, rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)⟩
      · exact ⟨2 * k.val, t.val, 2 * k.val, t.val + 1, rfl, by simp [rowO, rowKey, h1, h2], rfl,
          rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · cases he : (sgn w t ^^ e)
    · exact ⟨2 * pos w t + 1, 2 * t.val + 1, 2 * pos w t + 2, t.val + 1,
        by cases hs : sgn w t <;> cases e <;> simp_all [rowX, rowKey],
        by simp [rowO, rowKey, side, hi, he]; omega, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨2 * pos w t + 1, 2 * t.val, 2 * pos w t, t.val + 1,
        by cases hs : sgn w t <;> cases e <;> simp_all [rowX, rowKey],
        by simp [rowO, rowKey, side, lo, he], rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, _, _, rfl, rfl, rfl, by simp, rfl, rfl⟩

/-- The keys of the two columns joined by the horizontal segment of a row. -/
theorem colKey_span (r : Fin w.length → Bool) (x : Row w) :
    ∃ a b a' b', colKey w (colO w x) = toLex (a, b) ∧ colKey w (colX w r x) = toLex (a', b') ∧
      match x with
      | .top k => a = w.length + 1 ∧ b = m - 1 - k.val ∧ a' = 0 ∧ b' = k.val
      | .strand k t => a = t.val ∧ (b = k.val ∨ m ≤ b) ∧ a' = t.val + 1 ∧
          (t.val = w.length ∧ b' = m - 1 - k.val ∨ t.val ≠ w.length ∧ b' = k.val)
      | .block t u => a = t.val + 1 ∧ b = pos w t + (if u then 1 else 0) ∧ a' = t.val + 1 ∧
          m ≤ b' := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨b, hb, hb'⟩ := colKey_colO_strand w k t
    refine ⟨t.val, b, t.val + 1, _, hb, colKey_colX_strand_of_choice w r k t, rfl, ?_, rfl, ?_⟩
    · rcases hb' with ⟨-, h, -⟩ | ⟨t', -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact Or.inl h
      · exact Or.inr (h ▸ Nat.le_add_right _ _)
      · exact Or.inr (h ▸ Nat.le_add_right _ _)
    · split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  · refine ⟨t.val + 1, pos w t + (if u then 1 else 0), t.val + 1, _, ?_, rfl, rfl, rfl, rfl,
      Nat.le_add_right _ _⟩
    cases u <;> rfl

/-- The vertical segment of a column and the horizontal segment of a row of the smoothed grid do
not cross. -/
theorem not_between_oriented (c : Col w) (x : Row w)
    (hc : (colO w x < c ∧ c < colX w (oriented w) x) ∨ (colX w (oriented w) x < c ∧ c < colO w x))
    (hx : (rowX w (oriented w) c < x ∧ x < rowO w c) ∨
      (rowO w c < x ∧ x < rowX w (oriented w) c)) : False := by
  obtain ⟨a, b, a', b', hA, hB, hC⟩ := rowKey_span w c
  obtain ⟨p, q, p', q', hP, hQ, hR⟩ := colKey_span w (oriented w) x
  simp only [col_lt_iff, row_lt_iff, hA, hB, hP, hQ] at hc hx
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k <;> rcases x with j | ⟨j, s⟩ | ⟨s, u⟩ <;>
    simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hx hC hR <;>
    (try have := k.isLt) <;> (try have := j.isLt) <;> (try have := s.isLt) <;>
    (try have := t.isLt) <;> (try have := (hi w t).isLt) <;> (try have := (hi w s).isLt) <;>
    (try simp only [hi] at *) <;> (try cases u) <;> (try cases e) <;>
    (try simp only [Bool.false_eq_true, if_false, if_true] at *) <;> omega

/-- A mark of a diagram is at the column of the `O` or of the `X` of its row, and at the row of
the `O` or of the `X` of its column. -/
theorem eq_or_eq_of_markDegree_pos (r : Fin w.length → Bool) {c : Col w} {x : Row w}
    (h : 0 < (diagram w r).markDegree (colIdx w c, rowIdx w x)) :
    (c = colO w x ∨ c = colX w r x) ∧ (x = rowO w c ∨ x = rowX w r c) := by
  simp only [Diagram.markDegree, diagram_O, diagram_X, EmbeddingLike.apply_eq_iff_eq] at h
  split_ifs at h with h1 h2 h2
  · subst x
    simp [colO_rowO]
  · subst x
    simp [colO_rowO]
  · subst x
    simp [colX_rowX]
  · simp at h

/-- **The oriented smoothing of the designed grid is crossingless.** -/
theorem isCrossingless_markDegree :
    IsCrossingless (diagram w (oriented w)).markDegree := by
  refine ⟨fun j => ?_, fun i => ?_, ?_⟩
  · simp only [Diagram.markDegree, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ((diagram w (oriented w)).O.symm j) (fun b _ hb => if_neg fun e =>
        hb (by rw [← e, Equiv.symm_apply_apply])) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ((diagram w (oriented w)).X.symm j) (fun b _ hb => if_neg fun e =>
        hb (by rw [← e, Equiv.symm_apply_apply])) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp [Diagram.markDegree, Finset.sum_add_distrib]
  intro a b c s j u ha hb hs hu hac hcb hsj hju
  obtain ⟨A, rfl⟩ := (colIdx w).surjective a
  obtain ⟨B, rfl⟩ := (colIdx w).surjective b
  obtain ⟨C, rfl⟩ := (colIdx w).surjective c
  obtain ⟨X, rfl⟩ := (rowIdx w).surjective j
  obtain ⟨S, rfl⟩ := (rowIdx w).surjective s
  obtain ⟨T, rfl⟩ := (rowIdx w).surjective u
  rw [OrderIso.lt_iff_lt] at hac hcb hsj hju
  refine not_between_oriented w C X ?_ ?_
  · rcases (eq_or_eq_of_markDegree_pos w _ ha).1 with rfl | rfl <;>
      rcases (eq_or_eq_of_markDegree_pos w _ hb).1 with rfl | rfl <;>
      first
        | exact absurd (hac.trans hcb) (lt_irrefl _)
        | exact Or.inl ⟨hac, hcb⟩
        | exact Or.inr ⟨hac, hcb⟩
  · rcases (eq_or_eq_of_markDegree_pos w _ hs).2 with rfl | rfl <;>
      rcases (eq_or_eq_of_markDegree_pos w _ hu).2 with rfl | rfl <;>
      first
        | exact absurd (hsj.trans hju) (lt_irrefl _)
        | exact Or.inl ⟨hsj, hju⟩
        | exact Or.inr ⟨hsj, hju⟩

/-- **Every block turns**, whatever is chosen at the blocks. -/
theorem isTurn_markDegree (r : Fin w.length → Bool) (t : Fin w.length) :
    IsTurn (diagram w r).markDegree (colW w t) (colE w t) (rowS w t) (rowN w t) := by
  refine ⟨(colE_val w t).symm, (rowN_val w t).symm, ?_, ?_, ?_, ?_, fun a b hab hb haW haE => ?_⟩
  iterate 4
    simp only [Diagram.markDegree, colW, colE, rowS, rowN, diagram_O, diagram_X, rowO, rowX,
      EmbeddingLike.apply_eq_iff_eq]
    cases (sgn w t ^^ r t) <;> simp
  obtain ⟨A, rfl⟩ := (colIdx w).surjective a
  have hA : ∀ u, b = rowIdx w (.block t u) → A = .step t (side w t u) := by
    rintro u rfl
    rcases (eq_or_eq_of_markDegree_pos w r hab).1 with h | h
    · exact h
    · subst h
      simp only [colX, colW, colE, ne_eq, EmbeddingLike.apply_eq_iff_eq] at haW haE
      cases hx : ((sgn w t ^^ r t) ^^ u) <;> simp [hx] at haW haE
  have key : ∀ u, colIdx w (.step t (side w t u)) < colW w t := fun u => by
    rw [colW, OrderIso.lt_iff_lt, col_lt_iff]
    simp [colKey, Prod.Lex.toLex_lt_toLex, (side w t u).isLt]
  rcases hb with rfl | rfl
  · rw [hA false rfl]; exact key false
  · rw [hA true rfl]; exact key true

end BraidGrid

end Grid
