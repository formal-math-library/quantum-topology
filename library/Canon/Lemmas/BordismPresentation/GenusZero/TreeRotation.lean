/-
How the nodes of a bracketing change under a rotation.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry

/-!
# Rotations and nodes

A rotation `((a b) c) ↦ (a (b c))` replaces the nodes `(s, p + q, r)`, `(s, p, q)` by
`(s, p, q + r)`, `(s + p, q, r)` and keeps the others, whose closed nodes miss the four-holed
sphere formed by the two.

## Main results

* `BordismPresentation.GenusZero.exists_pieces_of_rotates`.
* `BordismPresentation.GenusZero.disjoint_nodeClosure_fourRegion`.
-/

open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s p q r : ℕ} {t t' : Bracketing Unit} {x : ℕ × ℕ × ℕ}

/-- The nodes after a rotation are the two new nodes and all but two of the old ones. -/
theorem exists_pieces_of_rotates (h : t.Rotates t') (s₀ : ℕ) :
    ∃ s p q r, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ (s, p + q, r) ∈ pieces s₀ t ∧ (s, p, q) ∈ pieces s₀ t ∧
      ∀ x, x ∈ pieces s₀ t' ↔ x = (s, p, q + r) ∨ x = (s + p, q, r) ∨
        x ∈ pieces s₀ t ∧ x ≠ (s, p + q, r) ∧ x ≠ (s, p, q) := by
  induction h generalizing s₀ with
  | root a b c =>
    refine ⟨s₀, size a, size b, size c, one_le_size a, one_le_size b, one_le_size c, ?_, ?_,
      fun x => ?_⟩
    · simp [pieces, size_join]
    · simp [pieces]
    · simp only [pieces, List.mem_cons, List.mem_append, size_join, ← Nat.add_assoc]
      have ha := one_le_size a
      have hb := one_le_size b
      constructor
      · rintro (h | h | h | h | h)
        · exact Or.inl h
        · refine Or.inr (Or.inr ⟨Or.inr (Or.inl (Or.inr (Or.inl h))), ?_, ?_⟩) <;> rintro rfl <;>
            (have := mem_pieces h; simp only at this; omega)
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨Or.inr (Or.inl (Or.inr (Or.inr h))), ?_, ?_⟩) <;> rintro rfl <;>
            (have := mem_pieces h; simp only at this; omega)
        · refine Or.inr (Or.inr ⟨Or.inr (Or.inr h), ?_, ?_⟩) <;> rintro rfl <;>
            (have := mem_pieces h; simp only at this; omega)
      · rintro (h | h | ⟨h | (h | h | h) | h, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd h h1
        · exact absurd h h2
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  | @left l l' u hl ih =>
    obtain ⟨s, p, q, r, hp, hq, hr, hA, hB, h⟩ := ih s₀
    have hsz : size l' = size l := by rw [size, size, hl.word_eq]
    refine ⟨s, p, q, r, hp, hq, hr, by simp [pieces, hA], by simp [pieces, hB], fun x => ?_⟩
    simp only [pieces, List.mem_cons, List.mem_append, hsz, h]
    have hm := mem_pieces hA
    simp only at hm
    have := one_le_size u
    constructor
    · rintro (rfl | (e | e | ⟨e, e'⟩) | e)
      · refine Or.inr (Or.inr ⟨Or.inl rfl, ?_, ?_⟩) <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inl e), e'⟩)
      · refine Or.inr (Or.inr ⟨Or.inr (Or.inr e), ?_, ?_⟩) <;> rintro rfl <;>
          (have := mem_pieces e; simp only at this; omega)
    · rintro (e | e | ⟨e | e | e, e'⟩)
      · exact Or.inr (Or.inl (Or.inl e))
      · exact Or.inr (Or.inl (Or.inr (Or.inl e)))
      · exact Or.inl e
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨e, e'⟩)))
      · exact Or.inr (Or.inr e)
  | @right l u u' hu ih =>
    obtain ⟨s, p, q, r, hp, hq, hr, hA, hB, h⟩ := ih (s₀ + size l)
    have hsz : size u' = size u := by rw [size, size, hu.word_eq]
    refine ⟨s, p, q, r, hp, hq, hr, by simp [pieces, hA], by simp [pieces, hB], fun x => ?_⟩
    simp only [pieces, List.mem_cons, List.mem_append, hsz, h]
    have hm := mem_pieces hA
    simp only at hm
    have := one_le_size l
    constructor
    · rintro (rfl | e | e | e | ⟨e, e'⟩)
      · refine Or.inr (Or.inr ⟨Or.inl rfl, ?_, ?_⟩) <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
      · refine Or.inr (Or.inr ⟨Or.inr (Or.inl e), ?_, ?_⟩) <;> rintro rfl <;>
          (have := mem_pieces e; simp only at this; omega)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨Or.inr (Or.inr e), e'⟩)
    · rintro (e | e | ⟨e | e | e, e'⟩)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e'⟩)))

/-- The four-holed sphere of three consecutive blocks: the disc of their union less the closed
discs of the blocks. -/
def fourRegion (k s p q r : ℕ) : Set ℂ :=
  ball (nodeCentre k s (p + q + r)) (nodeRadius (p + q + r)) \
    (closedBall (nodeCentre k s p) (nodeRadius p) ∪
      closedBall (nodeCentre k (s + p) q) (nodeRadius q) ∪
        closedBall (nodeCentre k (s + p + q) r) (nodeRadius r))

/-- The four-holed sphere is two open nodes and the circle between them. -/
theorem fourRegion_eq (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    fourRegion k s p q r =
      nodeRegion k (s, p + q, r) ∪ nodeRegion k (s, p, q) ∪ nodeCircle k (s, p, q) := by
  have h1 : Disjoint (closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)))
      (closedBall (nodeCentre k (s + p + q) r) (nodeRadius r)) :=
    disjoint_closedBall_node (by omega) (by omega)
  have h2 : closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) ⊆
      ball (nodeCentre k s (p + q + r)) (nodeRadius (p + q + r)) :=
    closedBall_node_subset_ball (by omega) (by omega) le_rfl (by omega)
  have h3 : closedBall (nodeCentre k s p) (nodeRadius p) ⊆
      ball (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
    closedBall_node_subset_ball hp (by omega) le_rfl (by omega)
  have h4 : closedBall (nodeCentre k (s + p) q) (nodeRadius q) ⊆
      ball (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
    closedBall_node_subset_ball hq (by omega) (by omega) (by omega)
  simp only [nodeRegion, nodeCircle, ← Nat.add_assoc]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    simp only [mem_union, not_or] at hn
    rcases lt_trichotomy (dist z (nodeCentre k s (p + q))) (nodeRadius (p + q)) with h | h | h
    · exact Or.inl (Or.inr ⟨h, fun h' => h'.elim hn.1.1 hn.1.2⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hz, fun h' => h'.elim (fun h'' => not_le.2 h h'') hn.2⟩)
  · rintro ((⟨hz, hn⟩ | ⟨hz, hn⟩) | hz)
    · refine ⟨hz, fun h => hn (h.elim (fun h' => Or.inl ?_) Or.inr)⟩
      exact h'.elim (fun e => ball_subset_closedBall (h3 e))
        fun e => ball_subset_closedBall (h4 e)
    · refine ⟨h2 (ball_subset_closedBall hz), fun h => h.elim hn fun e => ?_⟩
      exact disjoint_left.1 h1 (ball_subset_closedBall hz) e
    · refine ⟨h2 (sphere_subset_closedBall hz), fun h => h.elim (fun h' => ?_) fun e => ?_⟩
      · exact (mem_ball.1 (h'.elim (fun e => h3 e) fun e => h4 e)).ne hz
      · exact disjoint_left.1 h1 (sphere_subset_closedBall hz) e

/-- A node of the bracketing other than the two rotated ones misses their four-holed sphere. -/
theorem disjoint_nodeClosure_fourRegion {s₀ : ℕ} (hA : (s, p + q, r) ∈ pieces s₀ t)
    (hB : (s, p, q) ∈ pieces s₀ t) (hx : x ∈ pieces s₀ t) (hxA : x ≠ (s, p + q, r))
    (hxB : x ≠ (s, p, q)) : Disjoint (nodeClosure k x) (fourRegion k s p q r) := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hB
  obtain ⟨hpq, hr, -, -⟩ := mem_pieces hA
  obtain ⟨hx1, hx2, -, -⟩ := mem_pieces hx
  simp only at hp hq hpq hr
  rw [fourRegion_eq hp hq hr]
  simp only [disjoint_union_right]
  refine ⟨⟨disjoint_nodeClosure_nodeRegion hx hA hxA,
    disjoint_nodeClosure_nodeRegion hx hB hxB⟩, disjoint_left.2 fun z hzx hzB => ?_⟩
  have hz : z ∈ closedBall (nodeCentre k s (p + q)) (nodeRadius (p + q)) :=
    sphere_subset_closedBall hzB
  rcases pieces_laminar hx hB with h | h | h | h
  · exact hxB h
  · obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    exact (mem_ball.1 (closedBall_node_subset_ball (m := p + q) (by omega) (by omega) h1 (by omega)
      (nodeClosure_subset_closedBall hzx))).ne hzB
  · obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    rcases pieces_laminar hx hA with e | e | e | e
    · exact hxA e
    · obtain ⟨e1, e2, e3⟩ := e
      simp only at e1 e2 e3
      omega
    · obtain ⟨e1, e2, e3⟩ := e
      simp only at e1 e2 e3
      rcases e3 with e3 | e3
      · exact hzx.2 (Or.inl (closedBall_node_subset_ball (by omega) (by omega) h1 (by omega) hz))
      · exact hzx.2 (Or.inr (closedBall_node_subset_ball (by omega) (by omega) e3 (by omega) hz))
    · simp only at e
      omega
  · simp only at h
    exact disjoint_left.1 (disjoint_closedBall_node_or (k := k) (m := x.2.1 + x.2.2) (by omega)
      (by omega) (h.imp (fun e => by omega) fun e => by omega))
      (nodeClosure_subset_closedBall hzx) hz

/-- The four-holed sphere of two rotated nodes lies in the open model. -/
theorem fourRegion_subset_modelRegion (ht : size t = k) (hA : (s, p + q, r) ∈ pieces 0 t)
    (hB : (s, p, q) ∈ pieces 0 t) : fourRegion k s p q r ⊆ modelRegion k := by
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hB
  obtain ⟨-, hr, -, he⟩ := mem_pieces hA
  simp only at hp hq hr he
  rw [fourRegion_eq hp hq hr]
  refine union_subset (union_subset (nodeRegion_subset_modelRegion ht hA)
    (nodeRegion_subset_modelRegion ht hB)) (nodeCircle_subset_modelRegion ht ?_)
  rcases eq_root_or_mem_tail hB with ⟨h1, h2⟩ | h
  · simp only at h1 h2
    omega
  · exact h

end BordismPresentation.GenusZero
