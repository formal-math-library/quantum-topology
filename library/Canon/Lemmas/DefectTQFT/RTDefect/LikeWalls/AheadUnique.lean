/-
The marks before and after a point of a wall.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Words

/-!
# The marks before and after a point of a wall

At a point of a wall one edge of the wall arrives and one leaves.  So in the direction of the wall
at most one mark comes next, and at most one comes before.

## Main results

* `DefectTQFT.RTDefect.IsAhead.right_unique`, `DefectTQFT.RTDefect.IsAhead.left_unique`
* `DefectTQFT.RTDefect.mem_of_isWallEdge`: a piece of wall contains the next points of the wall.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1} {M : Set ℕ} {w : WallLabel P} {p p' q q' : ℕ}
  (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
  (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M)
include hS hM

/-- From a point of a wall at most one mark comes next. -/
theorem IsAhead.right_unique (hp : S.label {p} = some ⟨2, w⟩) (h : IsAhead S M p q)
    (h' : IsAhead S M p q') : q = q' := by
  obtain ⟨a, b, -, hab, hi⟩ := exists_wallEdges hS hp
  have key {q : ℕ} (h : IsAhead S M p q) : ∃ l, IsArc S M (l ++ [q]) ∧ [p, b] <+: l ++ [q] := by
    obtain ⟨l, hl, hc⟩ := h
    obtain ⟨u, t, ht⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil q l)
    rw [List.cons_append, ht] at hc hl
    have hu := (List.isChain_cons_cons.1 hl.2.1).1
    obtain rfl : u = b := ((hab u).1 hu).resolve_left fun e =>
      (isInward_iff_not hu.1.symm).1 (List.isChain_cons_cons.1 hc).1 ((hi u hu).2.2 e)
    exact ⟨p :: l, by rwa [List.cons_append, ht], t, by simp [ht]⟩
  obtain ⟨l, hl, hb⟩ := key h
  obtain ⟨l', hl', hb'⟩ := key h'
  simpa using congrArg List.getLast? (eq_of_isArc hS hM hl hl' hb.isInfix hb'.isInfix)

/-- To a point of a wall one comes from at most one mark. -/
theorem IsAhead.left_unique (hq : S.label {q} = some ⟨2, w⟩) (h : IsAhead S M p q)
    (h' : IsAhead S M p' q) : p = p' := by
  obtain ⟨a, b, -, hab, hi⟩ := exists_wallEdges hS hq
  have key {p : ℕ} (h : IsAhead S M p q) : ∃ l, IsArc S M (p :: l) ∧ [a, q] <:+ p :: l := by
    obtain ⟨l, hl, hc⟩ := h
    obtain ⟨t, u, ht⟩ := (p :: l).eq_nil_or_concat'.resolve_left (List.cons_ne_nil p l)
    have hs : [u, q] <:+ p :: l ++ [q] := ⟨t, by simp [ht]⟩
    have hu := (List.isChain_pair.1 (hl.2.1.infix hs.isInfix)).symm
    have hi' := List.isChain_pair.1 (hc.infix hs.isInfix)
    obtain rfl : u = a := (hi u hu).2.1 hi'
    exact ⟨l ++ [q], hl, hs⟩
  obtain ⟨l, hl, hb⟩ := key h
  obtain ⟨l', hl', hb'⟩ := key h'
  simpa using congrArg List.head? (eq_of_isArc hS hM hl hl' hb.isInfix hb'.isInfix)

/-- The neighbours in the wall of a point between the ends of a piece lie on this piece. -/
theorem mem_of_isWallEdge {L : List ℕ} {a b : ℕ} (hL : IsArc S M L) (ha : a ∈ L) (haM : a ∉ M)
    (h : IsWallEdge S a b) : b ∈ L := by
  obtain ⟨w, hw⟩ := (label_of_isWallEdge hS h).resolve_right fun ⟨x, hx⟩ => haM (hM a x hx)
  obtain ⟨x, y, -, hxy, -⟩ := exists_wallEdges hS hw
  have hn := (hL.2.2 a ha).not.1 haM
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases s.eq_nil_or_concat' with rfl | ⟨s, c, rfl⟩
  · simp at hn
  rcases t with _ | ⟨d, t⟩
  · simp at hn
  have hc := (List.isChain_pair.1 (hL.2.1.infix (l₁ := [c, a]) ⟨s, d :: t, by simp⟩)).symm
  have hd := List.isChain_pair.1 (hL.2.1.infix (l₁ := [a, d]) ⟨s ++ [c], t, by simp⟩)
  have hcd : c ≠ d := by
    rintro rfl
    simpa [List.nodup_append] using hL.1
  have h₁ := (hxy b).1 h
  have h₂ := (hxy c).1 hc
  have h₃ := (hxy d).1 hd
  have : b = c ∨ b = d := by omega
  rcases this with rfl | rfl <;> simp

end DefectTQFT.RTDefect

end
