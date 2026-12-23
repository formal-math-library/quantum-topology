/-
The cuts of a diagram and the word of the levels below a cut.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaWalks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Linked
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.SameValue

/-!
# Cuts of diagrams

The signs and named ends at a cut, the word of the levels below it, and the weight of the
crossings below it, one level after the other.  A point of a boundary line is an end of an arc.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.cutSigns`, `cutEnds`, `slabsBelow`, `lineCut`.
-/

open Kontsevich Diagram TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X)

/-- The signs at a cut. -/
def cutSigns (j : ℕ) : List Bool := ((QTangle.dirs D.top D.levels).getD j []).map not

/-- The named ends at a cut. -/
def cutEnds {κ : Type*} (r : ℕ × ℕ → κ) (j : ℕ) : List (κ × Bool) :=
  (List.range ((QTangle.dirs D.top D.levels).getD j []).length).map fun p =>
    (r (j, p), !D.isUp (j, p))

/-- The word of the levels below a cut. -/
def slabsBelow (j : ℕ) : List (Slab RibbonCat.sig) :=
  ((D.levels.drop j).map fun l => (levelSlab l).toList).reverse.flatten

theorem map_snd_cutEnds {κ : Type*} (r : ℕ × ℕ → κ) (j : ℕ) :
    (D.cutEnds r j).map Prod.snd = D.cutSigns j := by
  refine List.ext_getElem (by simp [cutEnds, cutSigns]) fun p h h' => ?_
  have hp : p < ((QTangle.dirs D.top D.levels).getD j []).length := by
    simpa [cutSigns] using h'
  simp [cutEnds, cutSigns, QTangleDecomposition.isUp, QTangle.isUp, -List.getD_eq_getElem?_getD,
    List.getD_eq_getElem _ _ hp]

theorem map_cutEnds {κ ι : Type*} (r : ℕ × ℕ → κ) (g : κ → ι) (j : ℕ) :
    (D.cutEnds r j).map (Prod.map g id) = D.cutEnds (g ∘ r) j := by
  simp [cutEnds, List.map_map, Function.comp_def]

theorem cutSigns_top {j : ℕ} (hj : j < D.levels.length) :
    D.cutSigns j = boundarySigns D.levels[j].top := by
  rw [cutSigns, QTangle.getD_dirs_top D.joins hj, boundarySigns]

theorem cutSigns_bottom {j : ℕ} (hj : j < D.levels.length) :
    D.cutSigns (j + 1) = boundarySigns D.levels[j].bottom := by
  rw [cutSigns, QTangle.getD_dirs_bottom hj, boundarySigns]

theorem cutSigns_zero : D.cutSigns 0 = boundarySigns D.top := rfl

theorem cutSigns_length : D.cutSigns D.levels.length = boundarySigns D.bottom := by
  rw [cutSigns, QTangle.dirs, ← D.joins, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_append_right (by simp)]
  simp [boundarySigns]

theorem slabsBelow_zero : D.slabsBelow 0 = D.slabWord := rfl

theorem slabsBelow_length : D.slabsBelow D.levels.length = [] := by simp [slabsBelow]

theorem slabsBelow_eq {j : ℕ} (hj : j < D.levels.length) :
    D.slabsBelow j = D.slabsBelow (j + 1) ++ (levelSlab D.levels[j]).toList := by
  rw [slabsBelow, slabsBelow, List.drop_eq_getElem_cons hj, List.map_cons, List.reverse_cons,
    List.flatten_append, List.flatten_singleton]

theorem isPath_slabsBelow {j : ℕ} (hj : j ≤ D.levels.length) :
    IsPath (D.cutSigns D.levels.length) (D.slabsBelow j) (D.cutSigns j) := by
  induction hn : D.levels.length - j generalizing j with
  | zero =>
    obtain rfl : j = D.levels.length := by omega
    rw [slabsBelow_length]
    rfl
  | succ n ih =>
    have h : j < D.levels.length := by omega
    rw [D.slabsBelow_eq h, D.cutSigns_top h]
    exact (ih (j := j + 1) h (by omega)).append (D.cutSigns_bottom h ▸ isPath_levelSlab _)

theorem weightBelow_succ (H : Option X → Option X → ℤ) {j : ℕ} (hj : j < D.levels.length) :
    D.weightBelow H j =
      D.weightBelow H (j + 1) + D.crossingWeight H j D.levels[j].shape := by
  classical
  rw [weightBelow, weightBelow,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin D.levels.length)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin D.levels.length))]
  simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, add_zero]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => if_congr ?_ rfl rfl)
  have : (k : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hk).1 (Fin.ext e)
  omega

section Step

variable {D} {j : ℕ} (hj : j < D.levels.length)

include hj

theorem mem_cut_above {p : ℕ} :
    (j, p) ∈ QTangle.points D.top D.levels ↔ p < D.levels[j].shape.above.length := by
  rw [QTangle.mem_points, QTangle.getD_dirs_top D.joins hj,
    (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).1]
  simp [hj.le]

theorem mem_cut_below {p : ℕ} :
    (j + 1, p) ∈ QTangle.points D.top D.levels ↔ p < D.levels[j].shape.below.length := by
  rw [QTangle.mem_points, QTangle.getD_dirs_bottom hj,
    (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.1]
  simp [Nat.succ_le_of_lt hj]

theorem cutEnds_above {κ : Type*} (r : ℕ × ℕ → κ) :
    D.cutEnds r j = (List.range D.levels[j].shape.above.length).map fun p =>
      (r (j, p), !D.isUp (j, p)) := by
  rw [cutEnds, QTangle.getD_dirs_top D.joins hj,
    (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).1]

theorem cutEnds_below {κ : Type*} (r : ℕ × ℕ → κ) :
    D.cutEnds r (j + 1) = (List.range D.levels[j].shape.below.length).map fun p =>
      (r (j + 1, p), !D.isUp (j + 1, p)) := by
  rw [cutEnds, QTangle.getD_dirs_bottom hj,
    (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.1]

theorem isUp_thru {p : ℕ} (hp : p < D.levels[j].shape.above.length)
    (hne : ¬D.levels[j].shape.IsCupEnd p) :
    D.isUp (j + 1, D.levels[j].shape.thru p) = D.isUp (j, p) := by
  simp only [QTangleDecomposition.isUp, QTangle.isUp, QTangle.getD_dirs_top D.joins hj,
    QTangle.getD_dirs_bottom hj]
  exact (Level.Shape.dirs_of_orientedRow D.levels[j].oriented).2.2.1 p hp hne

theorem compAt_thru {p : ℕ} (hp : p < D.levels[j].shape.above.length)
    (hne : ¬D.levels[j].shape.IsCupEnd p) :
    D.compAt (j + 1, D.levels[j].shape.thru p) = D.compAt (j, p) := by
  have h := D.compAt_exitPoint hj (e := (true, p))
    (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
  rw [(Level.Shape.simpleThrough_row hp hne).1] at h
  exact h

end Step

/-- The cut that is the top line, for `true`, or the bottom line. -/
def lineCut (D : QTangleDecomposition X) (top : Bool) : ℕ := if top then 0 else D.levels.length

theorem lineCut_le (D : QTangleDecomposition X) (top : Bool) : D.lineCut top ≤ D.levels.length := by
  cases top <;> simp [lineCut]

/-- A point of a boundary line is an end of an arc. -/
theorem exists_place (D : QTangleDecomposition X) (top : Bool) {p : ℕ}
    (hs : (D.lineCut top, p) ∈ QTangle.points D.top D.levels) :
    ∃ x, D.closed x = false ∧ (D.lineCut top, p) ∈ D.walk x ∧
      (D.isUp (D.lineCut top, p) = (!top) ∧ D.entryPlace x = (top, p) ∨
        D.isUp (D.lineCut top, p) = top ∧ D.exitPlace x = (top, p)) := by
  rcases Bool.eq_or_eq_not (D.isUp (D.lineCut top, p)) top with h | h
  · have hn : QTangle.next? D.top D.levels (D.lineCut top, p) = none := by
      simp only [QTangleDecomposition.isUp] at h
      cases top <;> simp [lineCut] at h ⊢ <;> simp [QTangle.next?, h]
    obtain ⟨x, hx, hl⟩ := D.exists_arc_of_next?_eq_none hs hn
    refine ⟨x, hx, hl ▸ List.getLast_mem _, Or.inr ⟨h, ?_⟩⟩
    rw [exitPlace, List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (D.walk_ne_nil x),
      Option.getD_some, hl, h]
  · have he : QTangle.enters D.top D.levels (D.lineCut top, p) = true := by
      simp only [QTangleDecomposition.isUp] at h
      cases top <;> simp [lineCut] at h ⊢ <;> simp [QTangle.enters, h]
    obtain ⟨x, hx, hl⟩ := D.exists_arc_of_enters hs he
    refine ⟨x, hx, hl ▸ List.head_mem _, Or.inl ⟨h, ?_⟩⟩
    rw [entryPlace, List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x),
      Option.getD_some, hl, h, Bool.not_not]

end FiniteTypeFoundations.QTangleDecomposition

end
