/-
The slide of the triangle on the darts of the two diagrams of a third move.
-/
import Canon.Bridge.Proofs.BarNatan.ActColour
import Canon.Lemmas.BarNatan.TriangleEntryValues

/-!
# The darts of the triangle of a third move

The two diagrams of a third move have the same crossings, in the sense of `TangleDiagram.SameEnd`
with the same numbers of darts, and the arcs of the second are those of the first after each dart
on a strand has changed places with the dart at the other crossing of that strand.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.triangleSideStart`: the darts at which the sides begin;
* `BarNatan.OrientedTangleDiagram.triangleFlip`: the change of places;
* `BarNatan.OrientedTangleDiagram.triangleTransfer`, `keepsColours_triangleTransfer`;
* `BarNatan.OrientedTangleDiagram.sameEnd_triangle`: darts keep their crossings and numbers;
* `BarNatan.OrientedTangleDiagram.frameCorner`, `frameLeave`, `frameStep`: the triangle named with
  the apex last, as the standard form of the third move needs it.
-/

namespace BarNatan.OrientedTangleDiagram

/-- The darts at the corners at which the sides of the triangle begin, the region of the triangle
on one side. -/
def triangleSideStart : Fin 3 → (Σ _ : Fin 3, Fin 4) := ![⟨0, 1⟩, ⟨2, 3⟩, ⟨1, 2⟩]

/-- The dart that takes the place of a dart when the strands slide over the crossing of each
other. -/
def flipTable (x : Σ _ : Fin 3, Fin 4) : Σ _ : Fin 3, Fin 4 :=
  (![![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨2, 2⟩], ![⟨0, 0⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨2, 3⟩],
    ![⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 3⟩, ⟨1, 3⟩]] : Fin 3 → Fin 4 → Σ _ : Fin 3, Fin 4) x.1 x.2

theorem flipTable_involutive : Function.Involutive flipTable := by
  show ∀ x, flipTable (flipTable x) = x
  decide +kernel

/-- The change of places as a permutation of the darts. -/
def triangleFlip : (Σ _ : Fin 3, Fin 4) ≃ (Σ _ : Fin 3, Fin 4) :=
  flipTable_involutive.toPerm _

/-- The arcs of the first diagram, which do not depend on the heights. -/
def firstArc : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) :=
  (TangleDiagram.triangle 1).arcs.pair

/-- The arcs of the second diagram, which do not depend on the heights. -/
def secondArc : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) :=
  (TangleDiagram.triangle' 1).arcs.pair

/-- The regions of the first diagram. -/
def firstRegion : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 7 := (TangleDiagram.triangle 1).region

/-- The regions of the second diagram. -/
def secondRegion : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 7 := (TangleDiagram.triangle' 1).region

/-- The regions at the corners of the first diagram. -/
theorem firstRegion_inr (d : Fin 3) (p : Fin 4) :
    firstRegion (Sum.inr ⟨d, p⟩) =
      (![![4, 6, 2, 3], ![5, 0, 6, 4], ![0, 1, 2, 6]] : Fin 3 → Fin 4 → Fin 7) d p := by
  revert d p
  decide +kernel

/-- Round the corners of the first diagram two colours alternate, fixed by the colour of one
region. -/
theorem eq_of_alternates (f : Fin 7 → Bool) (hf : ∀ (d : Fin 3) (p : Fin 4),
    f (firstRegion (Sum.inr ⟨d, p + 1⟩)) = !f (firstRegion (Sum.inr ⟨d, p⟩))) :
    f = ![f 0, !f 0, f 0, !f 0, f 0, !f 0, !f 0] := by
  simp only [firstRegion_inr] at hf
  have h₁ : f 1 = !f 0 := hf 2 0
  have h₂ : f 2 = !f 1 := hf 2 1
  have h₆ : f 6 = !f 2 := hf 2 2
  have h₃ : f 3 = !f 2 := hf 0 2
  have h₄ : f 4 = !f 3 := hf 0 3
  have h₅ : f 5 = !f 4 := hf 1 3
  rw [h₁, Bool.not_not] at h₂
  rw [h₂] at h₃ h₆
  rw [h₃, Bool.not_not] at h₄
  rw [h₄] at h₅
  funext r
  fin_cases r
  exacts [rfl, h₁, h₂, h₃, h₄, h₅, h₆]

theorem colouring_slide (b : Bool) :
    let f : Fin 7 → Bool := ![b, !b, b, !b, b, !b, !b]
    let g : Fin 7 → Bool := ![b, !b, b, !b, b, !b, b]
    (∀ q, g (secondRegion (Sum.inl q)) = f (firstRegion (Sum.inl q))) ∧
      (∀ x y, firstArc (Sum.inr x) = Sum.inr y →
        g (secondRegion (Sum.inr (triangleFlip y))) =
          !g (secondRegion (Sum.inr (triangleFlip x)))) ∧
      ∀ x q, firstArc (Sum.inr x) = Sum.inl q →
        g (secondRegion (Sum.inr (triangleFlip x))) = f (firstRegion (Sum.inr x)) := by
  revert b
  decide +kernel

/-- A colouring that alternates round the corners of the first diagram gives one of the second
with the same colours at the ends and at the base point. -/
theorem exists_colouring_slide (f : Fin 7 → Bool) (hf : ∀ (d : Fin 3) (p : Fin 4),
    f (firstRegion (Sum.inr ⟨d, p + 1⟩)) = !f (firstRegion (Sum.inr ⟨d, p⟩))) :
    ∃ g : Fin 7 → Bool,
      (∀ q, g (secondRegion (Sum.inl q)) = f (firstRegion (Sum.inl q))) ∧ g 5 = f 5 ∧
      (∀ x y, firstArc (Sum.inr x) = Sum.inr y →
        g (secondRegion (Sum.inr (triangleFlip y))) =
          !g (secondRegion (Sum.inr (triangleFlip x)))) ∧
      ∀ x q, firstArc (Sum.inr x) = Sum.inl q →
        g (secondRegion (Sum.inr (triangleFlip x))) = f (firstRegion (Sum.inr x)) := by
  have e := eq_of_alternates f hf
  have h₅ : ∀ b : Bool,
      (![b, !b, b, !b, b, !b, b] : Fin 7 → Bool) 5 = (![b, !b, b, !b, b, !b, !b] : _ → _) 5 := by
    decide
  obtain ⟨hq, hi, ho⟩ := colouring_slide (f 0)
  exact ⟨![f 0, !f 0, f 0, !f 0, f 0, !f 0, f 0], fun q => (hq q).trans (congrFun e _).symm,
    (h₅ (f 0)).trans (congrFun e 5).symm, hi,
    fun x q hx => (ho x q hx).trans (congrFun e _).symm⟩

/-- The end of the disk to which the strand through a dart leads, in either diagram. -/
def triangleStrandEnd : Fin 3 → Fin 4 → Fin 6 := ![![0, 1, 3, 4], ![0, 2, 3, 5], ![1, 2, 4, 5]]

theorem follow_eq_triangleStrandEnd : ∀ (d : Fin 3) (p : Fin 4),
    (TangleDiagram.triangle 1).follow 6 (Sum.inr ⟨d, p⟩) = Sum.inl (triangleStrandEnd d p) ∧
      (TangleDiagram.triangle' 1).follow 6 (Sum.inr ⟨d, p⟩) = Sum.inl (triangleStrandEnd d p) := by
  decide +kernel

/-- Two diagrams whose strands lead to the ends of the table have the same crossings. -/
theorem sameEnd_iff_of_follow {x y : Fin 3 → Fin 4 → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4)}
    (hx : ∀ d p, x d p = Sum.inl (triangleStrandEnd d p))
    (hy : ∀ d p, y d p = Sum.inl (triangleStrandEnd d p)) (d d' : Fin 3) (p p' : Fin 4) :
    (∃ q q', x d p = Sum.inl q ∧ y d' p' = Sum.inl q ∧ x d (p + 1) = Sum.inl q' ∧
      y d' (p' + 1) = Sum.inl q') ↔ d'.val = d.val ∧ p' = p := by
  simp only [hx, hy, Sum.inl.injEq, exists_and_left, exists_eq_left']
  revert d d' p p'
  decide

theorem sameEnd_iff_one :
    (∀ (d : Fin (TangleDiagram.triangle 1).numCrossings)
        (d' : Fin (TangleDiagram.triangle' 1).numCrossings) (p p' : Fin 4),
      (TangleDiagram.triangle 1).SameEnd (TangleDiagram.triangle' 1) d p d' p' ↔
        d'.val = d.val ∧ p' = p) ∧
    ∀ (d : Fin (TangleDiagram.triangle' 1).numCrossings)
        (d' : Fin (TangleDiagram.triangle 1).numCrossings) (p p' : Fin 4),
      (TangleDiagram.triangle' 1).SameEnd (TangleDiagram.triangle 1) d p d' p' ↔
        d'.val = d.val ∧ p' = p :=
  ⟨sameEnd_iff_of_follow (fun d p => (follow_eq_triangleStrandEnd d p).1)
      fun d p => (follow_eq_triangleStrandEnd d p).2,
    sameEnd_iff_of_follow (fun d p => (follow_eq_triangleStrandEnd d p).2)
      fun d p => (follow_eq_triangleStrandEnd d p).1⟩

theorem secondArc_flip (x : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4)) :
    secondArc (Sum.map id triangleFlip x) = Sum.map id triangleFlip (firstArc x) := by
  revert x
  decide +kernel

theorem flip_firstArc (x : Σ _ : Fin 3, Fin 4) :
    (∀ y, firstArc (Sum.inr x) = Sum.inr y → triangleFlip x = ⟨y.1, y.2 + 2⟩) ∧
      ∀ y, firstArc (Sum.inr ⟨x.1, x.2 + 2⟩) = Sum.inr y → triangleFlip x = y := by
  revert x
  decide +kernel

theorem firstArc_side (x : Σ _ : Fin 3, Fin 4) :
    ((∃ i, x = triangleSideStart i ∨ firstArc (Sum.inr (triangleSideStart i)) = Sum.inr x) ↔
        ∃ y, firstArc (Sum.inr x) = Sum.inr y) ∧
      ((∃ y, firstArc (Sum.inr x) = Sum.inr y) ∨
        ∃ y, firstArc (Sum.inr ⟨x.1, x.2 + 2⟩) = Sum.inr y) := by
  revert x
  decide +kernel

theorem firstArc_sideStart (i : Fin 3) :
    firstArc (Sum.inr (triangleSideStart i)) =
      Sum.inr ⟨(triangleSideStart (i + 1)).1, (triangleSideStart (i + 1)).2 - 1⟩ := by
  revert i
  decide +kernel

theorem exists_firstArc_inl (q : Fin 6) :
    (∃ x, firstArc (Sum.inl q) = Sum.inr x) ∧ ∃ x, secondArc (Sum.inl q) = Sum.inr x := by
  revert q
  decide +kernel

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

theorem arcs_triangle_eq (x) : (triangle h a b c).arcs.pair x = firstArc x := rfl

theorem arcs_triangle'_eq (x) : (triangle' h a b c).arcs.pair x = secondArc x := rfl

theorem pair_triangleFlip
    (x : ArcEnd (Fin (triangle h a b c).numCrossings) (fun _ => 4) [a, b, c, !a, !b, !c].length) :
    (triangle' h a b c).arcs.pair (Sum.map id triangleFlip x) =
      Sum.map id triangleFlip ((triangle h a b c).arcs.pair x) :=
  (arcs_triangle'_eq h a b c _).trans ((secondArc_flip x).trans
    (congrArg (Sum.map id triangleFlip) (arcs_triangle_eq h a b c x).symm))

theorem loops_triangle : (triangle h a b c).arcs.loops = 0 := rfl

theorem loops_triangle' : (triangle' h a b c).arcs.loops = 0 := rfl

/-- The arcs of the two diagrams of a third move correspond under the change of places. -/
def triangleTransfer : (triangle h a b c).DartTransfer (triangle' h a b c) where
  dart := triangleFlip
  pair_map := pair_triangleFlip h a b c
  loops_eq := (loops_triangle h a b c).trans (loops_triangle' h a b c).symm

/-- Colourings of the regions of the first diagram give colourings of the second. -/
theorem keepsColours_triangleTransfer : (triangleTransfer h a b c).KeepsColours :=
  fun f hf => exists_colouring_slide f hf

/-- Every end of the disk leads to a crossing. -/
theorem exists_pair_inl_triangle (q : Fin 6) :
    ∃ x, (triangle h a b c).arcs.pair (Sum.inl q) = Sum.inr x :=
  (exists_firstArc_inl q).1

theorem exists_pair_inl_triangle' (q : Fin 6) :
    ∃ x, (triangle' h a b c).arcs.pair (Sum.inl q) = Sum.inr x :=
  (exists_firstArc_inl q).2

/-- An end of a strand at a crossing keeps its crossing and its number. -/
theorem sameEnd_triangle (d : Fin 3) (p : Fin 4) (d' : Fin 3) (p' : Fin 4) :
    (triangle h a b c).toTangleDiagram.SameEnd (triangle' h a b c).toTangleDiagram d p d' p' ↔
      d' = d ∧ p' = p := by
  exact (sameEnd_iff_one.1 d d' p p').trans (and_congr_left fun _ => Fin.ext_iff.symm)

/-- The slides along the sides: a dart at an end of a side goes to the dart opposite the other
end, a dart opposite such an end to the other end. -/
theorem triangleFlip_side (x : Σ _ : Fin 3, Fin 4) :
    (∀ y, (triangle h a b c).arcs.pair (Sum.inr x) = Sum.inr y →
      triangleFlip x = ⟨y.1, y.2 + 2⟩) ∧
    ∀ y, (triangle h a b c).arcs.pair (Sum.inr ⟨x.1, x.2 + 2⟩) = Sum.inr y →
      triangleFlip x = y := by
  exact flip_firstArc x

/-- The sides of the triangle are the arcs between two crossings. -/
theorem isSide_triangle_iff (x : Σ _ : Fin 3, Fin 4) :
    (∃ i, x = triangleSideStart i ∨
        (triangle h a b c).arcs.pair (Sum.inr (triangleSideStart i)) = Sum.inr x) ↔
      ∃ y, (triangle h a b c).arcs.pair (Sum.inr x) = Sum.inr y := by
  exact (firstArc_side x).1

/-- Every dart or its opposite is at an end of a side. -/
theorem exists_side_or_opposite (x : Σ _ : Fin 3, Fin 4) :
    (∃ y, (triangle h a b c).arcs.pair (Sum.inr x) = Sum.inr y) ∨
      ∃ y, (triangle h a b c).arcs.pair (Sum.inr ⟨x.1, x.2 + 2⟩) = Sum.inr y := by
  exact (firstArc_side x).2

/-- Each side ends at the dart before the one at which the next begins. -/
theorem pair_triangleSideStart (i : Fin 3) :
    (triangle h a b c).arcs.pair (Sum.inr (triangleSideStart i)) =
      Sum.inr ⟨(triangleSideStart (i + 1)).1, (triangleSideStart (i + 1)).2 - 1⟩ := by
  exact firstArc_sideStart i

theorem injective_triangleSideStart_fst : Function.Injective fun i => (triangleSideStart i).1 := by
  decide +kernel

end BarNatan.OrientedTangleDiagram

namespace BarNatan.OrientedTangleDiagram

/-! ### The triangle named for the standard form -/

variable (o : Fin 3 → Bool)

/-- The corners with the apex last, the first one smoothed like the apex in the state with the
circle. -/
def frameCorner : Fin 3 → Fin 3 :=
  let q := if o 0 = o 1 then 1 else 2
  if triangleCircle o 0 = triangleCircle o (triangleApex o) then ![0, q, triangleApex o]
  else ![q, 0, triangleApex o]

/-- The turn at the corners taken in this order. -/
def frameStep : Fin 4 := if frameCorner o 1 = frameCorner o 0 + 1 then 3 else 1

/-- The darts at which the sides begin, the corners taken in this order. -/
def frameLeave (i : Fin 3) : Σ _ : Fin 3, Fin 4 :=
  ⟨frameCorner o i, if frameStep o = 3 then (![0, 1, 2] : Fin 3 → Fin 4) (frameCorner o i)
    else (![1, 2, 3] : Fin 3 → Fin 4) (frameCorner o i)⟩

/-- Whether a dart is on the upper strand, for given heights at the crossings. -/
def overBit (x : Σ _ : Fin 3, Fin 4) : Bool := decide ((x.2 : ℕ) % 2 = 1) == o x.1

theorem frameCorner_two : frameCorner o 2 = triangleApex o := by
  unfold frameCorner
  split <;> split <;> rfl

theorem frameStep_odd : frameStep o = 1 ∨ frameStep o = 3 := by
  unfold frameStep
  split
  exacts [.inr rfl, .inl rfl]

variable {o}

/-- The named triangle is the triangle of the first diagram. -/
theorem frame_facts (hv : o 0 = o 1 ∨ o 1 = o 2) :
    Function.Injective (frameCorner o) ∧
      (∀ i, firstArc (Sum.inr (frameLeave o i)) =
        Sum.inr ⟨(frameLeave o (i + 1)).1, (frameLeave o (i + 1)).2 - frameStep o⟩) ∧
      ∀ x, (∃ i, x = frameLeave o i ∨ firstArc (Sum.inr (frameLeave o i)) = Sum.inr x) ↔
        ∃ y, firstArc (Sum.inr x) = Sum.inr y := by
  revert o
  decide +kernel

/-- The heights at the ends of the sides of the named triangle: with the apex `0`-smoothed in the
state with the circle the first side is over exactly when the corners follow anticlockwise, and
otherwise exactly when they follow clockwise; the second side has the other height at its end. -/
theorem frame_heights (hv : o 0 = o 1 ∨ o 1 = o 2) :
    overBit o (frameLeave o 0) =
        (decide (frameStep o = 1) != triangleCircle o (triangleApex o)) ∧
      overBit o ⟨(frameLeave o 1).1, (frameLeave o 1).2 - frameStep o⟩ =
        overBit o (frameLeave o 0) ∧
      overBit o ⟨(frameLeave o 2).1, (frameLeave o 2).2 - frameStep o⟩ =
        !overBit o (frameLeave o 0) ∧
      triangleCircle o (frameCorner o 0) = triangleCircle o (triangleApex o) ∧
      triangleCircle o (frameCorner o 1) = !triangleCircle o (triangleApex o) := by
  revert o
  decide +kernel

end BarNatan.OrientedTangleDiagram
