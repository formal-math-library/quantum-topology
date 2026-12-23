/-
Tests of stacked tangle diagram codes.
-/
import Canon.Khovanov.ArcAlgebra.Stack
import Canon.Khovanov.ArcAlgebra.Compose
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCrossings
import Canon.Lemmas.Tangle.ExampleCodes

/-!
# Tests of stacking

Vertical segments stack to vertical segments, a cap on a cup closes to one circle, circles of the
two codes are kept, the lower code keeps its bottom end points and the numbers of crossings
resolved along the orientation by either resolution add.
-/

namespace TangleB.PD.StackSanity

/-- A cup: an arc with both ends on the top line. -/
def cup : PD 0 2 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (Fin.rev j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 2

/-- A cap: an arc with both ends on the bottom line. -/
def cap : PD 2 0 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (Fin.rev j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 5

theorem loops_cap_cup : (cap.stack cup).loops = 8 := by decide

theorem loops_cup_cap : (cup.stack cap).loops = 7 := by decide

theorem edge_cup_cap : ∀ i : Fin 2, (cup.stack cap).edge (Sum.inr (Sum.inl i)) =
    Sum.inr (Sum.inl (Fin.rev i)) := by
  decide

theorem vertical_stack :
    ((KhovanovArc.vertical 2).stack (KhovanovArc.vertical 2)).loops = 0 ∧
      ∀ i : Fin 4, ((KhovanovArc.vertical 2).stack (KhovanovArc.vertical 2)).edge
        (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i) := by
  decide

/-- A vertical segment to the left of a cup. -/
def segmentCup : PD 1 3 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun _ => Sum.inr (Sum.inr 0))
    ![Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 2), Sum.inr (Sum.inr 1)])
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- A cap to the left of a vertical segment. -/
def capSegment : PD 3 1 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim
    ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0)] fun _ => Sum.inr (Sum.inl 2))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- The zigzag is a vertical segment: a strand that passes through all three middle points joins
the bottom end to the top end and nothing closes up. -/
theorem zigzag : (capSegment.stack segmentCup).loops = 0 ∧
    ((capSegment.stack segmentCup).edge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 0) ∧
      (capSegment.stack segmentCup).edge (Sum.inr (Sum.inr 0)) = Sum.inr (Sum.inl 0)) := by
  decide

/-- Vertical strands are a unit for stacking, from above and from below, also for codes whose end
points are not placed symmetrically. -/
theorem stack_strands :
    (∀ x, Sum.map (Prod.map (Fin.cast (rfl : _ = capSegment.numCrossings)) id) id
          (((PD.Example.strands 1).stack capSegment).edge x) =
        capSegment.edge
          (Sum.map (Prod.map (Fin.cast (rfl : _ = capSegment.numCrossings)) id) id x)) ∧
      (∀ x, Sum.map (Prod.map (Fin.cast (rfl : _ = capSegment.numCrossings)) id) id
          ((capSegment.stack (PD.Example.strands 3)).edge x) =
        capSegment.edge
          (Sum.map (Prod.map (Fin.cast (rfl : _ = capSegment.numCrossings)) id) id x)) ∧
      ((PD.Example.strands 1).stack capSegment).loops = 0 ∧
      (capSegment.stack (PD.Example.strands 3)).loops = 0 := by
  decide +kernel

/-- A cup under a cap leaves nothing but circles; over it, both arcs are kept. -/
theorem edge_cup_cap_top : ∀ j : Fin 2, (cup.stack cap).edge (Sum.inr (Sum.inr j)) =
    Sum.inr (Sum.inr (Fin.rev j)) := by
  decide

/-- A crossing on a crossing is the bigon: the arcs of the upper crossing run across the middle line
to those of the lower one, and the strands in front are kept. The bigon numbers its lower crossing
first. -/
theorem crossing_stack_crossing :
    ((PD.Example.crossing false).stack (PD.Example.crossing true)).loops = 0 ∧
      (∀ x, Sum.map (Prod.map (Fin.rev ∘ Fin.cast (rfl : _ = 2)) id) id
          (((PD.Example.crossing false).stack (PD.Example.crossing true)).edge x) =
        PD.Example.bigon.edge (Sum.map (Prod.map (Fin.rev ∘ Fin.cast (rfl : _ = 2)) id) id x)) ∧
      ∀ k, ((PD.Example.crossing false).stack (PD.Example.crossing true)).oddOver k =
        PD.Example.bigon.oddOver (Fin.rev (Fin.cast rfl k)) := by
  decide +kernel

/-- Vertical segments are a unit for stacking a crossing, from above and from below. -/
theorem crossing_stack_vertical (ov : Bool) :
    (∀ x, Sum.map (Prod.map (Fin.cast (rfl : _ = 1)) id) id
          (((KhovanovArc.vertical 1).stack (PD.Example.crossing ov)).edge x) =
        (PD.Example.crossing ov).edge (Sum.map (Prod.map (Fin.cast (rfl : _ = 1)) id) id x)) ∧
      (∀ x, Sum.map (Prod.map (Fin.cast (rfl : _ = 1)) id) id
          (((PD.Example.crossing ov).stack (KhovanovArc.vertical 1)).edge x) =
        (PD.Example.crossing ov).edge (Sum.map (Prod.map (Fin.cast (rfl : _ = 1)) id) id x)) ∧
      ((KhovanovArc.vertical 1).stack (PD.Example.crossing ov)).loops = 0 ∧
      ((PD.Example.crossing ov).stack (KhovanovArc.vertical 1)).loops = 0 := by
  revert ov
  decide +kernel

/-- The cup directed from its end `0` when `u`, its circles in the two directions. -/
def cupOrientation (u : Bool) : cup.Orientation where
  out := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => i.elim0) ![u, !u])
  out_edge := by revert u; decide
  out_opp := fun x => x.1.elim0
  loopDir := ![true, false]

/-- The cap that continues `cupOrientation u`. -/
def capOrientation (u : Bool) : cap.Orientation where
  out := Sum.elim (fun x => x.1.elim0) (Sum.elim ![!u, u] fun i => i.elim0)
  out_edge := by revert u; decide
  out_opp := fun x => x.1.elim0
  loopDir := ![false, true, true, false, true]

theorem out_middle : ∀ (u : Bool) (j : Fin 2), (capOrientation u).out (Sum.inr (Sum.inl j)) =
    !(cupOrientation u).out (Sum.inr (Sum.inr j)) := by
  decide

/-- The circles of the two codes keep their directions, and the circle closed through the middle
runs anticlockwise exactly when the cup runs from its left to its right end. -/
theorem loopDir_cap_cup : ∀ u : Bool,
    List.ofFn ((capOrientation u).stack (cupOrientation u) (out_middle u)).loopDir =
      [false, true, true, false, true, true, false, u] := by
  decide +kernel

/-- Two cups side by side. -/
def twoCups : PD 0 4 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => i.elim0)
    ![Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 3), Sum.inr (Sum.inr 2)])
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- Two caps side by side. -/
def twoCaps : PD 4 0 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim
    ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 3), Sum.inr (Sum.inl 2)]
    fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- The left cup directed from its end `0` when `u`, the right one from its end `2` when `v`. -/
def twoCupsOrientation (u v : Bool) : twoCups.Orientation where
  out := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => i.elim0) ![u, !u, v, !v])
  out_edge := by revert u v; decide
  out_opp := fun x => x.1.elim0
  loopDir := fun l => l.elim0

/-- The caps that continue `twoCupsOrientation u v`. -/
def twoCapsOrientation (u v : Bool) : twoCaps.Orientation where
  out := Sum.elim (fun x => x.1.elim0) (Sum.elim ![!u, u, !v, v] fun i => i.elim0)
  out_edge := by revert u v; decide
  out_opp := fun x => x.1.elim0
  loopDir := fun l => l.elim0

theorem out_middle_twoCups : ∀ (u v : Bool) (j : Fin 4),
    (twoCapsOrientation u v).out (Sum.inr (Sum.inl j)) =
      !(twoCupsOrientation u v).out (Sum.inr (Sum.inr j)) := by
  decide

/-- Each of two circles closed through the middle gets the direction of its own cup. -/
theorem loopDir_two_circles : ∀ u v : Bool,
    List.ofFn ((twoCapsOrientation u v).stack (twoCupsOrientation u v)
      (out_middle_twoCups u v)).loopDir = [u, v] := by
  decide +kernel

/-- A cap around a cap. -/
def nestedCaps : PD 4 0 where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim
    ![Sum.inr (Sum.inl 3), Sum.inr (Sum.inl 2), Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0)]
    fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- A meander through four middle points is one circle. -/
theorem loops_meander : (nestedCaps.stack twoCups).loops = 1 := by
  decide +kernel

/-- A closed chain through a crossing is not a circle without crossings: only the circles of the
two codes are counted. -/
theorem loops_closed_crossing (ov : Bool) :
    (cap.stack ((PD.Example.crossing ov).stack cup)).loops = 7 ∧
      (cap.stack ((PD.Example.crossing ov).stack cup)).numCrossings = 1 := by
  revert ov
  decide +kernel

variable {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b)

theorem numCrossings_stack :
    (D₂.stack D₁).numCrossings = D₂.numCrossings + D₁.numCrossings :=
  rfl

theorem oddOver_upper (l : Fin D₂.numCrossings) :
    (D₂.stack D₁).oddOver (Fin.castAdd D₁.numCrossings l) = D₂.oddOver l :=
  Fin.append_left _ _ l

theorem oddOver_lower (l : Fin D₁.numCrossings) :
    (D₂.stack D₁).oddOver (Fin.natAdd D₂.numCrossings l) = D₁.oddOver l :=
  Fin.append_right _ _ l

variable {D₂ D₁} (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
  (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))

theorem out_stack_ends (i : Fin a) (j : Fin c) :
    (o₂.stack o₁ h).out (Sum.inr (Sum.inl i)) = o₁.out (Sum.inr (Sum.inl i)) ∧
      (o₂.stack o₁ h).out (Sum.inr (Sum.inr j)) = o₂.out (Sum.inr (Sum.inr j)) :=
  ⟨rfl, rfl⟩

theorem out_stack_upper (l : Fin D₂.numCrossings) (i : ZMod 4) :
    (o₂.stack o₁ h).out (Sum.inl (Fin.castAdd D₁.numCrossings l, i)) = o₂.out (Sum.inl (l, i)) :=
  congrArg (Sum.elim o₁.out o₂.out) (stackIncl_castAdd D₂ D₁ l i)

theorem out_stack_lower (l : Fin D₁.numCrossings) (i : ZMod 4) :
    (o₂.stack o₁ h).out (Sum.inl (Fin.natAdd D₂.numCrossings l, i)) = o₁.out (Sum.inl (l, i)) :=
  congrArg (Sum.elim o₁.out o₂.out) (stackIncl_natAdd D₂ D₁ l i)

theorem respects_upper {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))
    (t : Bool) (l : Fin D₂.numCrossings) :
    (∀ i : ZMod 4, (o₂.stack o₁ h).out (Sum.inl ((D₂.stack D₁).smooth (fun _ => t)
        (Fin.castAdd D₁.numCrossings l, i))) =
      !(o₂.stack o₁ h).out (Sum.inl (Fin.castAdd D₁.numCrossings l, i))) ↔
    ∀ i : ZMod 4, o₂.out (Sum.inl (D₂.smooth (fun _ => t) (l, i))) = !o₂.out (Sum.inl (l, i)) := by
  have hc : (fun _ => t : (D₂.stack D₁).State) =
      Fin.append (fun _ : D₂.Crossing => t) fun _ : D₁.Crossing => t :=
    funext fun i => by induction i using Fin.addCases <;> simp
  refine forall_congr' fun i => Eq.congr ?_ (congrArg (!·) (out_stack_upper o₂ o₁ h l i))
  exact (congrArg (fun s => (o₂.stack o₁ h).out (Sum.inl ((D₂.stack D₁).smooth s
      (Fin.castAdd D₁.numCrossings l, i)))) hc).trans
    (congrArg (Sum.elim o₁.out o₂.out) (KhovanovArc.stackIncl_smooth_castAdd _ _ l i))

theorem xCount_yCount_add {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    (o₂ : D₂.Orientation) (o₁ : D₁.Orientation)
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    (D₂.stack D₁).xCount (o₂.stack o₁ h) = D₂.xCount o₂ + D₁.xCount o₁ ∧
      (D₂.stack D₁).yCount (o₂.stack o₁ h) = D₂.yCount o₂ + D₁.yCount o₁ :=
  ⟨KhovanovArc.xCount_stack h, KhovanovArc.yCount_stack h⟩

end TangleB.PD.StackSanity
