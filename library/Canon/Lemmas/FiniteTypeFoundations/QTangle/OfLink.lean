import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase

/-!
# Parenthesised diagrams of links as q-tangle diagrams

A decomposed parenthesised diagram of a link has the levels and the components of a q-tangle
diagram between empty words, all of whose components are circles.

* `FiniteTypeFoundations.exists_qTangleDecomposition_of_parenthesized`.
-/

namespace FiniteTypeFoundations

open Kontsevich Diagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The directions along the cuts are those of the diagram of the link. -/
theorem dirs_eq_of_parenthesized : QTangle.dirs 1 D.slices = D.dirs := by
  have h := congrArg (List.map Level.signList) D.joins
  rw [List.map_append, List.map_map] at h
  exact h.symm

/-- The points of the cuts are those of the diagram of the link. -/
theorem points_eq_of_parenthesized :
    QTangle.points 1 D.slices = Level.cutPoints D.dirs D.levels.length := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hlast : D.dirs.getD D.slices.length [] = [] := by
    unfold ParenthesizedDiagram.dirs Level.dirsOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  unfold QTangle.points Level.cutPoints
  rw [dirs_eq_of_parenthesized, hlen, List.range_succ, List.flatMap_append]
  simp [List.getD_eq_getElem?_getD] at hlast ⊢
  simp [hlast]

/-- The successor of a point is the next entrance of the strand through it. -/
theorem next?_cutPoint_of_parenthesized {g : ℕ × Bool × ℕ} (hg : Sliced.IsEnd D.rows g)
    (ha : Sliced.along D.dirs g = true) :
    QTangle.next? 1 D.slices (Level.cutPoint g) =
      some (Level.cutPoint (Sliced.next D.rows g)) := by
  have hr : QTangle.rows D.slices = D.rows := by
    simp [QTangle.rows, ParenthesizedDiagram.rows, ParenthesizedDiagram.levels, Level.shapes,
      Function.comp_def]
  have hp := D.mem_cutPoints_iff.1 (D.isEnd_iff.1 hg)
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hu : ∀ s, QTangle.isUp 1 D.slices s = D.isUp s := fun s => by
    unfold QTangle.isUp ParenthesizedDiagram.isUp
    rw [dirs_eq_of_parenthesized]
  have hstep : ∀ (j : ℕ) (x : Bool × ℕ), (x.1 = true → Sliced.IsEnd D.rows (j, x.1, x.2)) →
      QTangle.exitPoint j x = Level.cutPoint (Sliced.cross (j, x)) := by
    rintro j ⟨b, i⟩ hx
    cases b
    · rfl
    · have h0 : j ≠ 0 := by
        rintro rfl
        obtain ⟨h1, h2⟩ := D.mem_cutPoints_iff.1 (D.isEnd_top_iff.1 (hx rfl))
        dsimp only at h1 h2
        rw [D.chained.cutWidth_zero, NonAssocWord.length_one] at h2
        exact Nat.not_lt_zero _ h2
      simp [QTangle.exitPoint, Level.cutPoint, Sliced.cross]
      omega
  have hexit := hg.exit
  obtain ⟨j, b, i⟩ := g
  cases b
  · have hi : D.isUp (j + 1, i) = true := by
      simpa [Sliced.along, ParenthesizedDiagram.isUp] using ha
    rw [show Level.cutPoint (j, false, i) = (j + 1, i) from rfl]
    unfold QTangle.next?
    rw [hu, hi, if_pos rfl, if_neg (Nat.succ_ne_zero j), hr]
    simp only [Nat.add_sub_cancel]
    exact congrArg some (hstep j _ fun _ => hexit)
  · have hi : D.isUp (j, i) = false := by
      simpa [Sliced.along, ParenthesizedDiagram.isUp] using ha
    rw [show Level.cutPoint (j, true, i) = (j, i) from rfl]
    unfold QTangle.next?
    rw [hu, hi, if_neg Bool.false_ne_true,
      if_pos (show (j, i).1 < D.slices.length from hlen ▸ hp.1), hr]
    exact congrArg some (hstep j _ fun _ => hexit)

/-- **A parenthesised diagram of a link is a q-tangle diagram without end points**, with the same
levels and the same components, every one a circle. -/
theorem exists_qTangleDecomposition_of_parenthesized :
    ∃ E : QTangleDecomposition (Fin k), E.levels = D.slices ∧ E.top = 1 ∧ E.bottom = 1 ∧
      E.walk = D.walk ∧ (∀ c, E.closed c = true) ∧ ∀ s, E.isUp s = D.isUp s := by
  have hpts := points_eq_of_parenthesized D
  have hcut : (Level.cutPoints D.dirs D.levels.length).Nodup :=
    List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2,
      List.nodup_range.imp fun h z hz hz' => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
        obtain ⟨b, -, hb⟩ := List.mem_map.1 hz'
        exact h (Prod.mk.inj hb).1.symm⟩
  obtain ⟨hnd, hdis⟩ := List.nodup_flatten.1 (D.covers.nodup_iff.2 hcut)
  refine ⟨{ levels := D.slices, top := 1, bottom := 1, joins := D.joins, closed := fun _ => true
            walk := D.walk
            walk_nodup := fun c => ⟨?_, fun s hs => hpts ▸ D.mem_cutPoints_of_mem_walk hs⟩
            covers := fun s hs => ?_
            walk_ne_nil := D.walk_ne_nil
            walk_arc := fun _ h => absurd h (by decide)
            walk_circle := fun c _ => ?_
            walk_start := fun c _ => dirs_eq_of_parenthesized D ▸ D.walk_start c },
    rfl, rfl, rfl, rfl, fun _ => rfl, fun s => ?_⟩
  · exact hnd _ ((List.mem_ofFn' _ _).2 ⟨c, rfl⟩)
  · obtain ⟨l, hl, hsl⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 (hpts ▸ hs))
    obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 hl
    refine ⟨c, hsl, fun c' hc' => ?_⟩
    have hc := (List.pairwise_ofFn).1 hdis
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hc h hc' hsl
    · exact hc h hsl hc'
  · obtain ⟨g, m, hg, hga, hm, hw⟩ := D.exists_entrance c (D.walk_ne_nil c)
    have halong : ∀ j, Sliced.along D.dirs ((Sliced.next D.rows)^[j] g) = true := by
      intro j
      induction j with
      | zero => exact hga
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (D.follows_next (hg.iterate_next D.isSliced j) ih).1
    rw [hw]
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.length_map, List.length_iterate] at h1
    simp only [List.getElem_map, List.getElem_iterate, List.getElem_rotate, List.length_map,
      List.length_iterate]
    rw [next?_cutPoint_of_parenthesized D (hg.iterate_next D.isSliced i) (halong i),
      ← Function.iterate_succ_apply' (f := Sliced.next D.rows)]
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain rfl : i + 1 = m := by omega
      rw [Nat.mod_self, hm]
      rfl
  · show QTangle.isUp 1 D.slices s = D.isUp s
    unfold QTangle.isUp ParenthesizedDiagram.isUp
    rw [dirs_eq_of_parenthesized]

end FiniteTypeFoundations
