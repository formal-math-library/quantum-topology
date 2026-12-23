/-
The end points of the seams of a disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.EndPieces
import Canon.Lemmas.Checks.DisorientedCobordism.SeamPieces
import Canon.Lemmas.Checks.NeatPiece.Corner

/-!
# The end points of the seams

A seam with end points leads from an entry to an exit mark, if it is parametrised against the
boundary of the regions.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.SeamCollars.exists_start`: where it starts.
* `ClarkMorrisonWalker.SmoothCobordism.SeamCollars.exists_finish`: where it finishes.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.SeamCollars

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T} (C : M.SeamCollars)
  (E : M.EndCollars)

include E

/-- A seam has its end points at marks; it starts at an entry and finishes at an exit mark. -/
theorem exists_mark (a : C.Arc) {s : Icc (0 : ℝ) 1} (hs : s = 0 ∨ s = 1) :
    ∃ m : EndMark S T, (∀ b, Cover.proj (M.piece.val (C.arc (a, b) (halfLineMk 0, s))) = M.mark m) ∧
      (m.isEntry = true ↔ s = 0) := by
  have hx : C.arc (a, true) (halfLineMk 0, s) ∈ M.piece.boundaryFace :=
    (NeatPiece.mem_faces_of_cornerIndex_eq_two ((cornerIndex_collar_eq_two_iff
      (C.isLocalDiffeomorph_arc (a, true)) _ s).2 ⟨rfl, by rw [boundary_Icc]; exact hs⟩)).2
  obtain ⟨m, hm⟩ := M.exists_mark_eq ((mem_boundaryFace_iff_proj _).1 hx)
    (C.isSide_arc a true s).mem_seam
  refine ⟨m, fun b => ?_, ?_⟩
  · cases b
    · have h := (Cover.proj_deck _).symm.trans (congrArg Cover.proj (C.deck_arc a true s))
      exact h.symm.trans hm.symm
    · exact hm.symm
  have hl : ∀ i, Continuous fun t => E.interval i (halfLineMk 0, t) := fun i =>
    (E.isLocalDiffeomorph_interval i).contMDiff.continuous.comp (Continuous.prodMk_right _)
  have hb : ∀ i t, E.interval i (halfLineMk 0, t) ∈ M.piece.boundaryFace := fun i t => by
    rw [mem_boundaryFace_iff_proj, E.proj_interval]
    exact M.isBoundaryPoint_interval i t.2
  have key : ∀ i (s' : Icc (0 : ℝ) 1), s' = 0 ∨ s' = 1 →
      M.IsSide (M.piece.val (E.interval i (halfLineMk 0, s'))) true → M.interval i s' = M.mark m →
        (i.isRight = true ↔ s = s') := fun i s' hs' hi hm' => by
    have h1 : C.arc (a, true) (halfLineMk 0, s) = E.interval i (halfLineMk 0, s') :=
      eq_of_isSide (hm.symm.trans (hm'.symm.trans (E.proj_interval i s').symm))
        (C.isSide_arc a true s) hi
    have h2 := NeatPiece.preservesAt_corner_iff (C.isLocalDiffeomorph_arc (a, true))
      (E.isLocalDiffeomorph_interval i)
      (fun s => mem_edge_piece_iff.2 (C.isSide_arc a true s).mem_seam) (hb i) hs hs' h1
      (C.preserves_arc (a, true) _)
    have h3 := E.preserves_interval i (halfLineMk 0, s')
    cases h4 : i.isRight
    · rw [h4] at h3
      exact iff_of_false Bool.false_ne_true (h2.1 h3)
    · rw [h4] at h3
      exact iff_of_true rfl (not_not.1 fun h5 => (h2.2 h5).not_neg h3)
  obtain ⟨i, hi | hi⟩ := exists_start_or_finish m true
  · have h1 := key i 0 (.inl rfl) (by
      have := isSide_start (hl i) (E.proj_interval i)
      rwa [hi] at this) ((M.interval_zero i).trans (by rw [hi]))
    have h2 : m.isEntry = i.isRight := by
      rw [show m = i.start.1 by rw [hi]]
      rcases i with i | i <;> rfl
    rwa [h2]
  · have h1 := key i 1 (.inr rfl) (by
      have := isSide_finish (hl i) (E.proj_interval i)
      rwa [hi] at this) ((M.interval_one i).trans (by rw [hi]))
    have h2 : m.isEntry = !i.isRight := by
      rw [show m = i.finish.1 by rw [hi]]
      rcases i with i | i <;> rfl
    rw [h2, Bool.not_eq_true', ← Bool.not_eq_true, h1]
    rcases hs with rfl | rfl <;> simp

/-- A seam starts at an entry mark. -/
theorem exists_start (a : C.Arc) :
    ∃ m : EndMark S T, (∀ b, Cover.proj (M.piece.val (C.arc (a, b) (halfLineMk 0, 0))) = M.mark m) ∧
      m.isEntry = true :=
  let ⟨m, h, h'⟩ := C.exists_mark E a (.inl rfl)
  ⟨m, h, h'.2 rfl⟩

/-- A seam finishes at an exit mark. -/
theorem exists_finish (a : C.Arc) :
    ∃ m : EndMark S T, (∀ b, Cover.proj (M.piece.val (C.arc (a, b) (halfLineMk 0, 1))) = M.mark m) ∧
      m.isEntry = false :=
  let ⟨m, h, h'⟩ := C.exists_mark E a (.inr rfl)
  ⟨m, h, Bool.eq_false_iff.2 fun h => one_ne_zero (h'.1 h)⟩

end ClarkMorrisonWalker.SmoothCobordism.SeamCollars
