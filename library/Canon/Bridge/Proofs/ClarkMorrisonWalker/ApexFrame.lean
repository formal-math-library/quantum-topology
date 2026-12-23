/-
The triangle of a third move named with the crossing of the two higher strands last.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleUnderlies
import Canon.ClarkMorrisonWalker.MoveThree

/-!
# The frame of a third move at the highest crossing

Clark, Morrison and Walker retract both sides of a third move along the crossing of the two higher
strands, so that the lowest strand slides.  The triangle of the first diagram, named with this
crossing last and first a crossing that is smoothed like it in the state with the circle, gives a
third move in standard position, in the configuration fixed by that smoothing, between the codes
of the records; it underlies the step of the movie and keeps the colours on the left.

## Main definitions and results

* `ClarkMorrisonWalker.Triangle.leave`, `frame_facts`: the named sides;
* `ClarkMorrisonWalker.apexTriangle`: the slid triangle so named;
* `ClarkMorrisonWalker.startsStandard_apexTriangle`, `startsStandard_mirror_apexTriangle`;
* `ClarkMorrisonWalker.underlies_dressedApex`, `compat_dressedApex` and those of the mirror.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' firstArc overBit)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (lastThreeCrossing)

namespace Triangle

variable (h : Equiv.Perm (Fin 3))

/-- The corners with the apex last, the first one smoothed like the apex in the state with the
circle. -/
def corner : Fin 3 → Fin 3 :=
  let k := apex h
  if triangleCircle (heights h) (k + 1) = triangleCircle (heights h) k then ![k + 1, k + 2, k]
  else ![k + 2, k + 1, k]

/-- The turn at the corners taken in this order. -/
def turn : Fin 4 := if corner h 1 = corner h 0 + 1 then 3 else 1

/-- The darts at which the sides begin. -/
def leave (i : Fin 3) : Σ _ : Fin 3, Fin 4 :=
  ⟨corner h i, if turn h = 3 then (![0, 1, 2] : Fin 3 → Fin 4) (corner h i)
    else (![1, 2, 3] : Fin 3 → Fin 4) (corner h i)⟩

theorem turn_odd : turn h = 1 ∨ turn h = 3 := by
  unfold turn
  split
  exacts [.inr rfl, .inl rfl]

theorem corner_two : corner h 2 = apex h := by
  simp only [corner]
  split <;> rfl

/-- The named triangle is that of the first diagram, with the heights of the standard form. -/
theorem frame_facts :
    Function.Injective (corner h) ∧
      (∀ i, firstArc (Sum.inr (leave h i)) =
        Sum.inr ⟨(leave h (i + 1)).1, (leave h (i + 1)).2 - turn h⟩) ∧
      (∀ x, (∃ i, x = leave h i ∨ firstArc (Sum.inr (leave h i)) = Sum.inr x) ↔
        ∃ y, firstArc (Sum.inr x) = Sum.inr y) ∧
      overBit (heights h) (leave h 0) =
        (decide (turn h = 1) != triangleCircle (heights h) (apex h)) ∧
      overBit (heights h) ⟨(leave h 1).1, (leave h 1).2 - turn h⟩ =
        overBit (heights h) (leave h 0) ∧
      overBit (heights h) ⟨(leave h 2).1, (leave h 2).2 - turn h⟩ =
        !overBit (heights h) (leave h 0) := by
  revert h
  decide +kernel

end Triangle

open Triangle (leave turn frame_facts)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

/-- The slot at which a side begins, the highest crossing being named last. -/
def apexSlot (i : Fin 3) : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4 :=
  D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, leave h i⟩

theorem edge_apexSlot (i : Fin 3) :
    (firstRecord D T J ν hJ).linkCode.edge (apexSlot D T J ν hJ i) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ
        ⟨0, (leave h (i + 1)).1, (leave h (i + 1)).2 - turn h⟩ :=
  D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ
    (composite_pair_active D T ((frame_facts h).2.1 i))

/-- The sides so named are those of the triangle. -/
theorem isSideOf_apexSlot_iff (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4) :
    (firstRecord D T J ν hJ).linkCode.IsSideOf (apexSlot D T J ν hJ) x ↔
      (firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ) x := by
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
  refine Iff.trans ⟨?_, ?_⟩ (isSideOf_slotOf_iff D T J ν hJ _).symm
  · rintro ⟨k, e | e⟩ ho
    · obtain ⟨y, hy⟩ := ((frame_facts h).2.2.1 (leave h k)).1 ⟨k, .inl rfl⟩
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ e) hy
    · obtain ⟨y, hy⟩ := ((frame_facts h).2.2.1 _).1 ⟨k, .inr ((frame_facts h).2.1 k)⟩
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ
        (e.trans (edge_apexSlot D T J ν hJ k))) hy
  · intro ho
    simp only [IsOuterDart, not_forall, not_not] at ho
    obtain ⟨v, y, e, hy⟩ := ho
    rw [e]
    obtain ⟨k, e' | e'⟩ := ((frame_facts h).2.2.1 v).2 ⟨y, hy⟩
    · exact ⟨k, .inl (by rw [e']; rfl)⟩
    · refine ⟨k, .inr ?_⟩
      rw [edge_apexSlot]
      exact congrArg (fun z => D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, z⟩)
        (Sum.inr_injective (e'.symm.trans ((frame_facts h).2.1 k)))

/-- The triangle named with the highest crossing last. -/
def apexTriangle :
    (firstRecord D T J ν hJ).linkCode.SlidTriangle ((firstRecord D T J ν hJ).linkCode.edgeAlong
      (X := (secondRecord D T J' ν' hJ').linkCode) (triangleCrossing D T J ν hJ J' ν' hJ')) :=
  (slidTriangle D T J ν hJ J' ν' hJ').reframe (apexSlot D T J ν hJ) (turn h)
    (Triangle.turn_odd h)
    (fun i k e => by
      refine (frame_facts h).1 ?_
      exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2)
    (fun i => by
      refine (edge_apexSlot D T J ν hJ i).trans ?_
      unfold apexSlot
      erw [slotOf_eq, slotOf_eq]
      exact Prod.ext rfl (sub_right_comm _ _ _))
    (isSideOf_apexSlot_iff D T J ν hJ)

/-- The parities at the ends of the sides. -/
theorem apexSlot_parities :
    ((((apexSlot D T J ν hJ 0).2 : ℕ) % 2 = 1 ↔
      (decide (turn h = 1) != triangleCircle (Triangle.heights h) (Triangle.apex h)) = true)) ∧
      (((firstRecord D T J ν hJ).linkCode.edge (apexSlot D T J ν hJ 0)).2 : ℕ) % 2 =
        ((apexSlot D T J ν hJ 0).2 : ℕ) % 2 ∧
      (((firstRecord D T J ν hJ).linkCode.edge (apexSlot D T J ν hJ 1)).2 : ℕ) % 2 ≠
        ((apexSlot D T J ν hJ 0).2 : ℕ) % 2 := by
  obtain ⟨-, -, -, h₀, h₁, h₂⟩ := frame_facts h
  have hs := slotOf_active_odd_iff D T J ν hJ (h := h) (leave h 0)
  refine ⟨hs.trans (iff_of_eq (congrArg (· = true) h₀)), ?_, ?_⟩
  · erw [edge_apexSlot]
    exact mod_two_eq_of_iff (((slotOf_active_odd_iff D T J ν hJ _).trans
      (iff_of_eq (congrArg (· = true) h₁))).trans hs.symm)
  · erw [edge_apexSlot]
    refine mod_two_ne_of_iff
      (((slotOf_active_odd_iff D T J ν hJ _).trans (iff_of_eq (congrArg (· = true) h₂))).trans ?_)
    rw [Bool.not_eq_true']
    exact ⟨fun e q => Bool.false_ne_true (e.symm.trans (hs.1 q)),
      fun q => Bool.eq_false_iff.2 fun e => q (hs.2 e)⟩

/-- With the apex `0`-smoothed in the state with the circle the named triangle starts in standard
form. -/
theorem startsStandard_apexTriangle
    (ha : triangleCircle (Triangle.heights h) (Triangle.apex h) = false) :
    (apexTriangle D T J ν hJ J' ν' hJ').StartsStandard := by
  obtain ⟨hs, hf, hn⟩ := apexSlot_parities D T J ν hJ (h := h)
  rw [ha, Bool.bne_false, decide_eq_true_iff] at hs
  refine ⟨?_, hf, hn⟩
  show turn h = Canon.LinkHomology.cornerTurn (apexSlot D T J ν hJ 0).2
  unfold Canon.LinkHomology.cornerTurn
  rcases Triangle.turn_odd h with e | e
  · exact e.trans (if_pos (hs.2 e)).symm
  · exact e.trans (if_neg fun q => absurd ((hs.1 q).symm.trans e) (by decide)).symm

/-- With the apex `1`-smoothed in the state with the circle its mirror image does. -/
theorem startsStandard_mirror_apexTriangle
    (ha : triangleCircle (Triangle.heights h) (Triangle.apex h) = true) :
    ((apexTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard := by
  obtain ⟨hs, hf, hn⟩ := apexSlot_parities D T J ν hJ (h := h)
  rw [ha, Bool.bne_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
  refine SlidTriangle.startsStandard_mirrorTriangle _ _ ?_ hf hn
  show turn h = if ((apexSlot D T J ν hJ 0).2 : ℕ) % 2 = 1 then 3 else 1
  rcases Triangle.turn_odd h with e | e
  · exact e.trans (if_neg fun q => hs.1 q e).symm
  · exact e.trans (if_pos (hs.2 fun e' => absurd (e'.symm.trans e) (by decide))).symm

theorem leftColour_slide_apex (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4)
    (hx : ¬(apexTriangle D T J ν hJ J' ν' hJ').IsSide x) :
    (secondRecord D T J' ν' hJ').leftColour (Sum.inl (Prod.map
        (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove
          (apexTriangle D T J ν hJ J' ν' hJ').leave x))) =
      (firstRecord D T J ν hJ).leftColour (Sum.inl x) := by
  have hside := isSideOf_apexSlot_iff D T J ν hJ (h := h)
  refine (congrArg (fun z => (secondRecord D T J' ν' hJ').leftColour (Sum.inl (Prod.map
    (triangleCrossing D T J ν hJ J' ν' hJ') id z)))
    (Canon.LinkDiagram.slideMove_congr (D := (firstRecord D T J ν hJ).linkCode)
      (z := sideSlot D T J ν hJ) (z' := apexSlot D T J ν hJ) hside x)).trans ?_
  exact leftColour_slide D T J ν hJ J' ν' hJ' x fun e => hx ((hside x).2 e)

variable (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((apexTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

section First

variable (hover : (apexTriangle D T J ν hJ J' ν' hJ').StartsStandard)

/-- The dressed third move of the first configuration underlies the step. -/
theorem underlies_dressedApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover).Underlies
        (thirdStep D T J ν hJ J' ν' hJ').toKnot :=
  have r := SlidTriangle.dressedThree_relations (apexTriangle D T J ν hJ J' ν' hJ')
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hover
  underlies_thirdStep D T J ν hJ J' ν' hJ' r.1 r.2.1 r.2.2.1 r.2.2.2

/-- It keeps the colours on the left. -/
theorem compat_dressedApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hover).Compat
        (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour :=
  SlidTriangle.dressedThree_compat _ _ _ _ _ _ _
    (leftColour_slide_apex D T J ν hJ J' ν' hJ') (leftColour_loopTransfer D T J ν hJ J' ν' hJ')

end First

section Second

variable (hmirror : ((apexTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
  (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard)

/-- The dressed third move of the second configuration underlies the step. -/
theorem underlies_dressedMirrorApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror).Underlies
        (thirdStep D T J ν hJ J' ν' hJ').toKnot :=
  have r := SlidTriangle.dressedMirrorThree_relations (apexTriangle D T J ν hJ J' ν' hJ')
    (thirdCircle D T J ν hJ J' ν' hJ') (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')
    σ h3 hσ hmirror
  underlies_thirdStep D T J ν hJ J' ν' hJ' r.1 r.2.1 r.2.2.1 r.2.2.2

/-- It keeps the colours on the left. -/
theorem compat_dressedMirrorApex :
    ((apexTriangle D T J ν hJ J' ν' hJ').dressedMirrorThree (thirdCircle D T J ν hJ J' ν' hJ')
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ hmirror).Compat
        (firstRecord D T J ν hJ).leftColour (secondRecord D T J' ν' hJ').leftColour :=
  SlidTriangle.dressedMirrorThree_compat _ _ _ _ _ _ _
    (leftColour_slide_apex D T J ν hJ J' ν' hJ') (leftColour_loopTransfer D T J ν hJ J' ν' hJ')

end Second

end ClarkMorrisonWalker
