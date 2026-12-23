/-
The pieces of the walls of a decorated sphere between the marks of their words.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Words
import Canon.Lemmas.FurtherNotions.RTDefect.WallIntervals

/-!
# The pieces of a wall and its word

If every wall of a decorated sphere has a list of its marks, all edges in walls lie between two
marks.

## Main definitions

* `DefectTQFT.RTDefect.IsArcOf S M l m`: the arcs of the wall with the marks `l`.

## Main results

* `DefectTQFT.RTDefect.HasWords.exists_isArcOf`: every edge in a wall lies in such an arc.
* `DefectTQFT.RTDefect.IsArcOf.exists_isArcOf`: the next arcs of the same wall.
* `DefectTQFT.RTDefect.HasWords.exists_piece`: the walls consist of arcs between marks.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Words

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {M : Set ℕ} {l m : List ℕ} {p q : ℕ}

variable (S M l m) in
/-- The arc `m` lies in the wall with the marks `l`. -/
structure IsArcOf : Prop where
  isArc : IsArc S M m
  exists_mem : ∃ q ∈ m, q ∈ l
  /-- If the wall is not closed, it may end at a point of a line. -/
  mem_or : ∀ q ∈ m, q ∈ M → q ∈ l ∨ ¬ IsClosedWord S M l ∧ ∃ x, S.label {q} = some ⟨1, x⟩

theorem IsArcOf.reverse (h : IsArcOf S M l m) : IsArcOf S M l m.reverse where
  isArc := isArc_iff.2 ⟨List.nodup_reverse.2 h.isArc.1, isPiece_reverse (isArc_iff.1 h.isArc).2⟩
  exists_mem := by simpa using h.exists_mem
  mem_or := by simpa using h.mem_or

theorem IsAhead.isArcOf (h : IsAhead S M p q)
    (hp : p ∈ l ∨ ¬ IsClosedWord S M l ∧ ∃ x, S.label {p} = some ⟨1, x⟩)
    (hq : q ∈ l ∨ ¬ IsClosedWord S M l ∧ ∃ x, S.label {q} = some ⟨1, x⟩) (hpq : p ∈ l ∨ q ∈ l) :
    ∃ m, IsArcOf S M l (p :: m ++ [q]) ∧ (p :: m ++ [q]).IsChain fun u v => IsInward S v u := by
  obtain ⟨m, hm, hc⟩ := h
  refine ⟨m, ⟨hm, ?_, fun x hx hxM => ?_⟩, hc⟩
  · rcases hpq with h | h
    exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩]
  · rcases (hm.2.2 x hx).1 hxM with h | h
    · obtain rfl : p = x := by simpa using h
      exact hp
    · rw [List.getLast?_concat, Option.some_inj] at h
      exact h ▸ hq

variable {α : Type*} {f : ℕ → α} {N : Set (List ℕ)}

/-- On a wall every mark has a next one and one before it. -/
theorem HasWords.exists_isAhead (hN : HasWords S M f N) (hl : l ∈ N) (hp : p ∈ l) :
    (∃ q, IsAhead S M p q ∧ (q ∈ l ∨ ¬ IsClosedWord S M l ∧ ∃ x, S.label {q} = some ⟨1, x⟩)) ∧
      ∃ q, IsAhead S M q p ∧ (q ∈ l ∨ ¬ IsClosedWord S M l ∧ ∃ x, S.label {q} = some ⟨1, x⟩) := by
  have hc := hN.isChain l hl
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  constructor
  · rcases B with _ | ⟨q, B⟩
    · by_cases h : IsClosedWord S M l
      · obtain ⟨q, hq, p', hp', h⟩ := h
        obtain rfl : p = p' := by simpa [hAB] using hp'
        exact ⟨q, h, .inl (List.mem_of_mem_head? hq)⟩
      · obtain ⟨q, x, hx, hq⟩ := (hN.exists_line l hl h).2 p (by simp [hAB])
        exact ⟨q, hq, .inr ⟨h, x, hx⟩⟩
    · exact ⟨q, List.isChain_pair.1 (hc.infix ⟨A, B, by simp [hAB]⟩), .inl (by simp [hAB])⟩
  · rcases A.eq_nil_or_concat' with rfl | ⟨A, q, rfl⟩
    · by_cases h : IsClosedWord S M l
      · obtain ⟨p', hp', q, hq, h⟩ := h
        obtain rfl : p = p' := by simpa [hAB] using hp'
        exact ⟨q, h, .inl (List.mem_of_mem_getLast? hq)⟩
      · obtain ⟨q, x, hx, hq⟩ := (hN.exists_line l hl h).1 p (by simp [hAB])
        exact ⟨q, hq, .inr ⟨h, x, hx⟩⟩
    · exact ⟨q, List.isChain_pair.1 (hc.infix ⟨A, B, by simp [hAB]⟩), .inl (by simp [hAB])⟩

end Words

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S : StratifiedComplex (HigherLabel P E) 1} {M : Set ℕ} {α : Type*} {f : ℕ → α}
  {N : Set (List ℕ)} {l m : List ℕ} {p u v : ℕ}

section Sphere

variable (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
include hS

/-- At a point of a wall one edge leads in each direction. -/
theorem eq_of_isInward_iff {a b : ℕ} {w : WallLabel P} (hp : S.label {p} = some ⟨2, w⟩)
    (ha : IsWallEdge S p a) (hb : IsWallEdge S p b) (h : IsInward S p a ↔ IsInward S p b) :
    a = b := by
  obtain ⟨x, y, hxy, hn, hi⟩ := exists_wallEdges hS hp
  rw [(hi a ha).2, (hi b hb).2] at h
  rcases (hn a).1 ha with rfl | rfl
  · exact (h.1 rfl).symm
  · rcases (hn b).1 hb with rfl | rfl
    · exact h.2 rfl
    · rfl

variable (hN : HasWords S M f N) (hl : l ∈ N)
include hN hl

/-- The edges at a mark in a wall. -/
theorem HasWords.exists_isArcOf_of_mem (hp : p ∈ l) (h : IsWallEdge S p u) :
    ∃ m, IsArcOf S M l m ∧ [p, u] <:+: m ∧ ((m.IsChain fun u v => IsInward S v u) ∨
      m.reverse.IsChain fun u v => IsInward S v u) := by
  obtain ⟨-, w, hw⟩ := (hN.mem_iff p).1 ⟨l, hl, hp⟩
  obtain ⟨⟨q, hq, hq'⟩, r, hr, hr'⟩ := hN.exists_isAhead hl hp
  by_cases hi : IsInward S p u
  · obtain ⟨m, hm, hc⟩ := hr.isArcOf hr' (.inl hp) (.inr hp)
    obtain ⟨A, c, hA⟩ := (List.eq_nil_or_concat' (r :: m)).resolve_left (List.cons_ne_nil r m)
    have hcp : [c, p] <:+: r :: m ++ [p] := ⟨A, [], by rw [hA]; simp⟩
    obtain rfl : c = u := eq_of_isInward_iff hS hw
      (List.isChain_pair.1 (hm.isArc.2.1.infix hcp)).symm h
      (iff_of_true (List.isChain_pair (R := fun u v => IsInward S v u).1 (hc.infix hcp)) hi)
    exact ⟨_, hm.reverse, by simpa using List.reverse_infix.2 hcp, .inr (by simpa using hc)⟩
  · obtain ⟨m, hm, hc⟩ := hq.isArcOf (.inl hp) hq' (.inl hp)
    obtain ⟨c, B, hB⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil q m)
    have hpc : [p, c] <:+: p :: m ++ [q] := ⟨[], B, by rw [List.cons_append, hB]; rfl⟩
    have h' := List.isChain_pair.1 (hm.isArc.2.1.infix hpc)
    obtain rfl : c = u := eq_of_isInward_iff hS hw h' h
      (iff_of_false ((isInward_iff_not h'.1.symm).1
        (List.isChain_pair (R := fun u v => IsInward S v u).1 (hc.infix hpc))) hi)
    exact ⟨_, hm, hpc, .inl hc⟩

/-- The edges at a point of a wall. -/
theorem IsArcOf.exists_isArcOf (hm : IsArcOf S M l m) (hu : u ∈ m) {w : WallLabel P}
    (hw : S.label {u} = some ⟨2, w⟩) (h : IsWallEdge S u v) :
    ∃ m, IsArcOf S M l m ∧ [u, v] <:+: m := by
  by_cases huM : u ∈ M
  · obtain ⟨m, hm, h, -⟩ := hN.exists_isArcOf_of_mem hS hl
      ((hm.mem_or u hu huM).resolve_right fun ⟨_, x, hx⟩ => by
        rw [hw] at hx
        simpa using congrArg (Option.map Sigma.fst) hx) h
    exact ⟨m, hm, h⟩
  · obtain ⟨a, b, hab⟩ := exists_triple hu (fun h => huM ((hm.isArc.2.2 u hu).2 (.inl h)))
      fun h => huM ((hm.isArc.2.2 u hu).2 (.inr h))
    have h₁ := List.isChain_cons_cons.1 (hm.isArc.2.1.infix hab)
    obtain ⟨x, y, -, hn, -⟩ := exists_wallEdges hS hw
    have ha := (hn a).1 h₁.1.symm
    have hb := (hn b).1 (List.isChain_pair.1 h₁.2)
    have hv := (hn v).1 h
    have hne : a ≠ b := by
      have := hm.isArc.1.sublist hab.sublist
      simp only [List.nodup_cons, List.mem_cons] at this
      tauto
    obtain rfl | rfl : v = a ∨ v = b := by omega
    · exact ⟨_, hm.reverse, by
        simpa using List.reverse_infix.2 (List.IsInfix.trans (l₁ := [v, u]) ⟨[], [b], rfl⟩ hab)⟩
    · exact ⟨_, hm, List.IsInfix.trans ⟨[a], [], rfl⟩ hab⟩

end Sphere

/-- Every edge in a wall lies between two marks, at least one of which is in the wall. -/
theorem HasWords.exists_isArcOf (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M) (hN : HasWords S M f N)
    (h : ∃ p ∈ M, Relation.ReflTransGen (IsWallEdge S) u p) (huv : IsWallEdge S u v) :
    ∃ l ∈ N, ∃ m, IsArcOf S M l m ∧ [u, v] <:+: m := by
  obtain ⟨p, hp, h⟩ := h
  -- at a point of a line
  have hline {u v : ℕ} (huv : IsWallEdge S u v) (hu : ∃ x, S.label {u} = some ⟨1, x⟩) :
      ∃ l ∈ N, ∃ m, IsArcOf S M l m ∧ [u, v] <:+: m := by
    obtain ⟨x, hx⟩ := hu
    obtain ⟨A, q, w, hA, hu, hq⟩ := hN.exists_isArc u x v hx huv
    obtain ⟨l, hl, hql⟩ := (hN.mem_iff q).2 ⟨(hA.2.2 q (by simp)).2 (.inr (by simp)), w, hq⟩
    obtain ⟨B, c, rfl⟩ := A.eq_nil_or_concat'.resolve_left (by
      rintro rfl
      exact absurd hu.length_le (by simp))
    have hcq : [c, q] <:+: B ++ [c] ++ [q] := ⟨B, [], by simp⟩
    obtain ⟨m, hm, hm', -⟩ := hN.exists_isArcOf_of_mem hS hl hql
      (List.isChain_pair.1 (hA.2.1.infix hcq)).symm
    refine ⟨l, hl, m.reverse, hm.reverse, ?_⟩
    rw [eq_of_isArc hS hM hm.reverse.isArc hA (by simpa using List.reverse_infix.2 hm') hcq]
    exact hu.isInfix
  induction h using Relation.ReflTransGen.head_induction_on generalizing v with
  | refl =>
    rcases label_of_isWallEdge hS huv with hw | hx
    · obtain ⟨l, hl, hp⟩ := (hN.mem_iff p).2 ⟨hp, hw⟩
      obtain ⟨m, hm, h, -⟩ := hN.exists_isArcOf_of_mem hS hl hp huv
      exact ⟨l, hl, m, hm, h⟩
    · exact hline huv hx
  | @head u c huc _ ih =>
    rcases label_of_isWallEdge hS huv with ⟨w, hw⟩ | hx
    · obtain ⟨l, hl, m, hm, h⟩ := ih huc.symm
      exact ⟨l, hl, hm.exists_isArcOf hS hN hl (h.subset (by simp)) hw huv⟩
    · exact hline huv hx

/-- The walls consist of arcs between the points of lines and walls in two rows. -/
theorem HasWords.exists_piece {left right : ℕ} {row : Bool → List ℕ} {X : ℕ → StrandLabel P E I}
    (h : IsRowed S left right row X) (hN : HasWords S (rowMarks S row) f N) (u t : ℕ)
    (hut : IsWallEdge S u t) : ∃ l, IsArc S (rowMarks S row) l ∧ [u, t] <:+: l := by
  have hM (v x) (hx : S.label {v} = some ⟨1, x⟩) : v ∈ rowMarks S row := by
    refine ⟨⟨_, h.mem_row v x hx⟩, fun c hc => ?_⟩
    rw [hx] at hc
    simpa using congrArg (Option.map Sigma.fst) hc
  obtain ⟨p, b, hp, hc, hp'⟩ := h.exists_mem u t hut
  obtain ⟨_, _, m, hm, hm'⟩ := hN.exists_isArcOf h.isDefectSphere.1 hM ⟨p, ⟨⟨b, hp⟩, hc⟩, hp'⟩ hut
  exact ⟨m, hm.isArc, hm'⟩

end DefectTQFT.RTDefect

end
