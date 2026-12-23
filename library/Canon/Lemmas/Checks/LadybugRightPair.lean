/-
The right pair of a ladybug configuration and the matching of circles.
-/
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Khovanov.Ladybug
import Canon.Lemmas.Khovanov.LadybugPlanar

/-!
# The right pair of a ladybug configuration

Lipshitz and Sarkar orient the circle of a ladybug configuration as the boundary of the disc inside
it.  Then one of the two surgery arcs lies on its left, inside, and the other one on its right,
outside.  The end points of the arcs cut the circle into four pieces, and the two that begin at the
outside arc are the right pair.  This is shown to be the pair by which the library matches circles,
for either direction of the circle.

## Main results

* `Checks.Ladybug.isOutside_or`: one of the two arcs lies outside and the other one inside.
* `Checks.Ladybug.ladybugMatched_iff`: two circles are matched when they contain one and the same
  piece that leaves the outside arc, or one and the same piece that arrives at the inside arc.
-/

open KhovanovB Diagram

namespace Checks.Ladybug

variable {D : PD} {s : D.State} {o : D.Dart → Bool} {a b : D.Crossing}

/-- A direction of the circles of a smoothing: `o d` says that the circle leaves the crossing
through the dart `d`, and otherwise it arrives there through `d`. -/
def IsDirection (s : D.State) (o : D.Dart → Bool) : Prop :=
  ∀ d, o (D.edge d) = !o d ∧ o (D.smooth s d) = !o d

/-- The surgery arc at the crossing `c` lies on the right of the circles, at both of its ends: they
leave the crossing through darts that the smoothing joins to their counterclockwise neighbours. -/
def IsOutside (s : D.State) (o : D.Dart → Bool) (c : D.Crossing) : Prop :=
  ∀ i, o (c, i) = true → D.smooth s (c, i) = (c, i + 1)

/-- The surgery arc at the crossing `c` lies on the left of the circles, at both of its ends. -/
def IsInside (s : D.State) (o : D.Dart → Bool) (c : D.Crossing) : Prop :=
  ∀ i, o (c, i) = true → D.smooth s (c, i) = (c, i - 1)

/-- The circles of every smoothing can be directed. -/
theorem exists_isDirection (s : D.State) : ∃ o, IsDirection s o := by
  obtain ⟨χ, hχ⟩ : ∃ χ, D.IsCheckerboardColouring χ := D.isPlanar.exists_checkerboard
  exact ⟨χ, fun d => ⟨hχ.2 d, hχ.apply_smooth s d⟩⟩

/-- **The two arcs of a ladybug configuration.**  For either direction of the circle one of them
lies outside and the other one inside. -/
theorem isOutside_or (h : IsLadybug D s a b) (ho : IsDirection s o) :
    IsOutside s o a ∧ IsInside s o b ∨ IsOutside s o b ∧ IsInside s o a := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain ⟨hab, hsa, hsb, hall, hne⟩ := h
  -- along a circle the direction agrees with the colouring, or it is opposite to it everywhere
  have hconst {d d' : D.Dart} (hd : StateCircles.circleSetoid D.edge (D.smooth s) d d') :
      (o d == χ d) = (o d' == χ d') := by
    induction hd with
    | rel x y hxy =>
      obtain rfl | rfl := hxy
      · rw [(ho x).1, h2]
        cases o x <;> cases χ x <;> rfl
      · rw [(ho x).2, PD.IsCheckerboardColouring.apply_smooth ⟨h1, h2⟩]
        cases o x <;> cases χ x <;> rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have hab' (i j : ZMod 4) : (o (a, i) == χ (a, i)) = (o (b, j) == χ (b, j)) :=
    hconst ((D.dartCircle_eq_iff_circleSetoid s _ _).1 (hall i j))
  have key {c : D.Crossing} (hc : s c = false)
      (hcb : ∀ i, (o (c, i) == χ (c, i)) = (o (b, 0) == χ (b, 0))) :
      ((D.isOver (c, 0) != χ (c, 0)) = (o (b, 0) == χ (b, 0)) → IsOutside s o c) ∧
        ((D.isOver (c, 0) != χ (c, 0)) ≠ (o (b, 0) == χ (b, 0)) → IsInside s o c) := by
    constructor <;> intro h i hi
    · rw [LadybugFace.smooth_eq_succ_iff, PD.isOver_eq_xor_checkerboard h1 h2, h, ← hcb i, hi, hc]
      cases χ (c, i) <;> rfl
    · rw [LadybugFace.smooth_eq_pred_iff, PD.isOver_eq_xor_checkerboard h1 h2, hc]
      rw [← hcb i, hi] at h
      revert h
      cases χ (c, i) <;> cases D.isOver (c, 0) != χ (c, 0) <;> decide
  have hside := LadybugFace.checkerboard_ne D.isPlanar h1 h2 hab hsa hsb hall hne
  have ha := key hsa fun i => hab' i 0
  have hb := key hsb fun j => (hab' 0 j).symm.trans (hab' 0 0)
  by_cases h : (D.isOver (a, 0) != χ (a, 0)) = (o (b, 0) == χ (b, 0))
  · exact .inl ⟨ha.1 h, hb.2 fun h' => hside (h.trans h'.symm)⟩
  · refine .inr ⟨hb.1 ?_, ha.2 h⟩
    revert h hside
    generalize (D.isOver (a, 0) != χ (a, 0)) = x, (D.isOver (b, 0) != χ (b, 0)) = y,
      (o (b, 0) == χ (b, 0)) = z
    revert x y z
    decide

/-- **The right pair.**  Let `x` be the arc of a ladybug configuration that lies outside the
circle, for a direction of the circle, and `y` the inside one.  The ladybug matching pairs two
circles that contain one and the same piece of the circle leaving `x`, and equally one and the same
piece arriving at `y`. -/
theorem ladybugMatched_iff (h : IsLadybug D s a b) (ho : IsDirection s o) {x y : D.Crossing}
    (hxy : x = a ∧ y = b ∨ x = b ∧ y = a) (hx : IsOutside s o x) (hy : IsInside s o y)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    (LadybugMatched D s a b Z₁ Z₂ ↔ ∃ i, o (x, i) = true ∧
      Z₁ = D.dartCircle _ (x, i) ∧ Z₂ = D.dartCircle _ (x, i)) ∧
    (LadybugMatched D s a b Z₁ Z₂ ↔ ∃ j, o (y, j) = false ∧
      Z₁ = D.dartCircle _ (y, j) ∧ Z₂ = D.dartCircle _ (y, j)) := by
  -- the darts through which the circle leaves `x`, and those through which it arrives at `y`
  have hx' i : D.smooth s (x, i) = (x, i + 1) ↔ o (x, i) = true := by
    refine ⟨fun hi => ?_, hx i⟩
    by_contra h'
    have h₁ := (ho (x, i)).2
    rw [hi, eq_false_of_ne_true h'] at h₁
    have h₂ := hx (i + 1) h₁
    rw [← hi, D.smooth_involutive s] at h₂
    exact (by decide : ∀ i : ZMod 4, i ≠ i + 1 + 1) i (congrArg Prod.snd h₂)
  have hy' i : D.smooth s (y, i) = (y, i + 1) ↔ o (y, i) = false := by
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · by_contra h'
      have h₁ := hi.symm.trans (hy i (eq_true_of_ne_false h'))
      exact (by decide : ∀ i : ZMod 4, i + 1 ≠ i - 1) i (congrArg Prod.snd h₁)
    · by_contra h'
      have h₀ : D.smooth s (y, i) = (y, i - 1) := if_neg fun h => h' (if_pos h)
      have h₁ := (ho (y, i)).2
      rw [h₀, hi] at h₁
      have h₂ := hy (i - 1) h₁
      rw [← h₀, D.smooth_involutive s] at h₂
      exact (by decide : ∀ i : ZMod 4, i ≠ i - 1 - 1) i (congrArg Prod.snd h₂)
  have hsymm : LadybugMatched D s a b Z₁ Z₂ ↔ LadybugMatched D s b a Z₂ Z₁ :=
    LadybugFace.matched_symm D.isPlanar h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 Z₁ Z₂
  simp only [← hx', ← hy']
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy
  · refine ⟨Iff.rfl, hsymm.trans ?_⟩
    exact exists_congr fun i => and_congr_right fun _ => and_comm
  · refine ⟨hsymm.trans ?_, Iff.rfl⟩
    exact exists_congr fun i => and_congr_right fun _ => and_comm

end Checks.Ladybug
