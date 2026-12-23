/-
The intervals of the ends pair the sides of marks, entries with exits.
-/
import Canon.ClarkMorrisonWalker.Surface

/-!
# Neighbours along intervals

An interval of an end joins a side of an entry mark to a side of an exit mark, and every side of a
mark is on exactly one interval.  So along the boundary of a disoriented surface a side of a seam
arc has one successor, over the interval at its entry end, which leads to an exit mark, and one
predecessor, over the interval at its exit end, which comes from an entry mark.

## Main results

* `ClarkMorrisonWalker.exists_intervalNeighbour`: the interval at a side of a mark.
* `ClarkMorrisonWalker.DisorientedSurface.exists_successor_predecessor`: a side of a seam arc.
-/

namespace ClarkMorrisonWalker

open Sum

variable {S T : DisorientedSmoothing}

/-- An interval step between sides of seams is a step between sides of marks. -/
theorem intervalStep_iff_marks {Z : Type} {seamOf : EndMark S T → Z}
    (p q : BoundaryPiece S T Z) :
    IntervalStep seamOf p q ↔ ∃ (m : EndMark S T) (i : Bool) (m' : EndMark S T) (i' : Bool),
      IntervalStep id (sidePiece id m i) (sidePiece id m' i') ∧
        p = sidePiece seamOf m i ∧ q = sidePiece seamOf m' i' := by
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    exacts [⟨_, _, _, _, .inl ⟨x, rfl, rfl⟩, rfl, rfl⟩,
      ⟨_, _, _, _, .inr ⟨x, rfl, rfl⟩, rfl, rfl⟩]
  · rintro ⟨m, i, m', i', h | h, rfl, rfl⟩ <;> obtain ⟨x, h, h'⟩ := h <;>
      simp only [sidePiece, inr.injEq, Prod.mk.injEq, id] at h h' <;>
      obtain ⟨rfl, rfl⟩ := h <;> obtain ⟨rfl, rfl⟩ := h'
    exacts [.inl ⟨x, rfl, rfl⟩, .inr ⟨x, rfl, rfl⟩]

/-- **Every side of a mark is on one interval**, which leads to a side of a mark of the other
direction. -/
theorem exists_intervalNeighbour (m : EndMark S T) (i : Bool) :
    ∃ (m' : EndMark S T) (i' : Bool), m'.isEntry = !m.isEntry ∧ ∀ (n : EndMark S T) (j : Bool),
      (IntervalStep id (sidePiece id m i) (sidePiece id n j) ∨
        IntervalStep id (sidePiece id n j) (sidePiece id m i)) ↔ n = m' ∧ j = i' := by
  rcases m with (s | t) | (s | t)
  · refine ⟨inl (inr (S.interval (s, i)).1), (S.interval (s, i)).2, rfl, fun n j => ⟨?_, ?_⟩⟩
    · rintro ((⟨x, h, h'⟩ | ⟨x, h, h'⟩) | (⟨x, h, h'⟩ | ⟨x, h, h'⟩)) <;>
        simp [sidePiece] at h h' ⊢
      obtain ⟨rfl, rfl⟩ := h; exact h'
    · rintro ⟨rfl, rfl⟩; exact .inl (.inl ⟨(s, i), rfl, rfl⟩)
  · refine ⟨inl (inl (S.interval.symm (t, i)).1), (S.interval.symm (t, i)).2, rfl,
      fun n j => ⟨?_, ?_⟩⟩
    · rintro ((⟨x, h, h'⟩ | ⟨x, h, h'⟩) | (⟨x, h, h'⟩ | ⟨x, h, h'⟩)) <;>
        simp [sidePiece] at h h' ⊢
      have hx : S.interval x = (t, i) := Prod.ext h'.1.symm h'.2.symm
      rw [← hx, Equiv.symm_apply_apply]; exact h
    · rintro ⟨rfl, rfl⟩
      exact .inr (.inl ⟨S.interval.symm (t, i), rfl, by simp [sidePiece]⟩)
  · refine ⟨inr (inr (T.interval (s, i)).1), (T.interval (s, i)).2, rfl, fun n j => ⟨?_, ?_⟩⟩
    · rintro ((⟨x, h, h'⟩ | ⟨x, h, h'⟩) | (⟨x, h, h'⟩ | ⟨x, h, h'⟩)) <;>
        simp [sidePiece] at h h' ⊢
      obtain ⟨rfl, rfl⟩ := h; exact h'
    · rintro ⟨rfl, rfl⟩; exact .inl (.inr ⟨(s, i), rfl, rfl⟩)
  · refine ⟨inr (inl (T.interval.symm (t, i)).1), (T.interval.symm (t, i)).2, rfl,
      fun n j => ⟨?_, ?_⟩⟩
    · rintro ((⟨x, h, h'⟩ | ⟨x, h, h'⟩) | (⟨x, h, h'⟩ | ⟨x, h, h'⟩)) <;>
        simp [sidePiece] at h h' ⊢
      have hx : T.interval x = (t, i) := Prod.ext h'.1.symm h'.2.symm
      rw [← hx, Equiv.symm_apply_apply]; exact h
    · rintro ⟨rfl, rfl⟩
      exact .inr (.inr ⟨T.interval.symm (t, i), rfl, by simp [sidePiece]⟩)

/-- **A side of a seam arc has one successor and one predecessor**: the only interval steps at it
are the one at its entry end, to a side at an exit mark, and the one at its exit end, from a side
at an entry mark. -/
theorem DisorientedSurface.exists_successor_predecessor (Y : DisorientedSurface S T) {z : Y.Seam}
    (hz : ∃ m, Y.seamOf m = z) (i : Bool) :
    ∃ (next : EndMark S T) (b : Bool) (prev : EndMark S T) (c : Bool),
      next.isEntry = false ∧ prev.isEntry = true ∧ ∀ q,
        (IntervalStep Y.seamOf (inr (inr (z, i))) q ∨
          IntervalStep Y.seamOf q (inr (inr (z, i)))) ↔
          q = sidePiece Y.seamOf next b ∨ q = sidePiece Y.seamOf prev c := by
  obtain ⟨a, e, ha, he, hmem⟩ := (Y.seam_ends z).resolve_left fun h => hz.elim h
  obtain ⟨next, b, hnext, hn⟩ := exists_intervalNeighbour a i
  obtain ⟨prev, c, hprev, hp⟩ := exists_intervalNeighbour e i
  refine ⟨next, b, prev, c, by simpa [ha] using hnext, by simpa [he] using hprev, fun q => ?_⟩
  have hside : ∀ m j, inr (inr (z, i)) = sidePiece Y.seamOf m j ↔ (m = a ∨ m = e) ∧ j = i :=
    fun m j => by rw [eq_comm]; simp [sidePiece, hmem]
  rw [intervalStep_iff_marks (inr (inr (z, i))) q, intervalStep_iff_marks q (inr (inr (z, i)))]
  simp only [hside]
  constructor
  · rintro (⟨m, j, n, k, h, ⟨hm, rfl⟩, rfl⟩ | ⟨n, k, m, j, h, rfl, ⟨hm, rfl⟩⟩) <;>
      rcases hm with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := (hn n k).1 (.inl h); exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (hp n k).1 (.inl h); exact .inr rfl
    · obtain ⟨rfl, rfl⟩ := (hn n k).1 (.inr h); exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (hp n k).1 (.inr h); exact .inr rfl
  · rintro (rfl | rfl)
    · exact ((hn next b).2 ⟨rfl, rfl⟩).imp (fun h => ⟨a, i, next, b, h, ⟨.inl rfl, rfl⟩, rfl⟩)
        fun h => ⟨next, b, a, i, h, rfl, .inl rfl, rfl⟩
    · exact ((hp prev c).2 ⟨rfl, rfl⟩).imp (fun h => ⟨e, i, prev, c, h, ⟨.inr rfl, rfl⟩, rfl⟩)
        fun h => ⟨prev, c, e, i, h, rfl, .inr rfl, rfl⟩

end ClarkMorrisonWalker
