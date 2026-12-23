/-
The triangle of a third move on the codes of the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleTransfer
import Canon.Bridge.Proofs.BarNatan.TriangleReading
import Canon.Bridge.Proofs.BarNatan.BigonCode
import Canon.Bridge.Proofs.BarNatan.EqualArcs

/-!
# The slid triangle on the codes of a third move

The code of a composite with the first diagram of a third move in the hole `0` has a triangle
whose slide gives the code of the composite with the second, the crossings, signs and slots
corresponding.  Off the triangle the colours on the left agree.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.slotOf`: the slot of a dart of a piece;
* `BarNatan.OrientedPlanarArcCode.triangleCrossing`: the crossing of the same two strands;
* `BarNatan.OrientedPlanarArcCode.slidTriangle`: the triangle;
* `BarNatan.OrientedPlanarArcCode.leftColour_slide`, `leftColour_loopTransfer`: the colours;
* `BarNatan.OrientedPlanarArcCode.frameTriangle`, `startsStandard_frameTriangle`,
  `startsStandard_mirror_frameTriangle`: named with the apex last it has the standard form.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

/-- The colour on the left at the slot of a dart. -/
theorem leftColour_dartSlot (X : OrientedTangleDiagram []) (c : Fin X.numCrossings) (p : Fin 4) :
    X.leftColour (Sum.inl (X.dartSlot c p)) = X.pointLeftColour (Sum.inr ⟨c, p⟩) := by
  rw [leftColour_inl]
  exact congrArg (fun z : Fin X.numCrossings × ZMod 4 =>
    X.pointLeftColour (Sum.inr ⟨z.1, z.2⟩)) (X.slotDart_dartSlot c p)

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

theorem numCrossings_triangle_eq_three : (triangle h a b c).numCrossings = 3 := rfl

theorem numCrossings_triangle'_eq_three : (triangle' h a b c).numCrossings = 3 := rfl

/-- The two diagrams of a third move have as many crossings. -/
theorem numCrossings_triangle :
    (triangle h a b c).numCrossings = (triangle' h a b c).numCrossings :=
  (numCrossings_triangle_eq_three h a b c).trans (numCrossings_triangle'_eq_three h a b c).symm

/-- A renumbering between two ways of counting three keeps each number. -/
theorem finCongr_three {n n' : ℕ} (hn : n = 3) (hn' : n' = 3) (k : Fin n) :
    Fin.cast hn' (finCongr (hn.trans hn'.symm) k) = Fin.cast hn k := rfl

theorem oddOver_triangle (k : Fin (triangle h a b c).numCrossings) :
    (triangle h a b c).oddOver k = ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)]
      (Fin.cast (numCrossings_triangle_eq_three h a b c) k) := rfl

theorem oddOver_triangle' (k : Fin (triangle' h a b c).numCrossings) :
    (triangle' h a b c).oddOver k = ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)]
      (Fin.cast (numCrossings_triangle'_eq_three h a b c) k) := rfl

theorem start_triangle (k : Fin (triangle h a b c).numCrossings) (p : Fin 4) :
    (triangle h a b c).start (Sum.inr ⟨k, p⟩) = triangleStart a b c
      (Sum.inr ⟨Fin.cast (numCrossings_triangle_eq_three h a b c) k, p⟩) := rfl

theorem start_triangle' (k : Fin (triangle' h a b c).numCrossings) (p : Fin 4) :
    (triangle' h a b c).start (Sum.inr ⟨k, p⟩) = triangleStart a b c
      (Sum.inr ⟨Fin.cast (numCrossings_triangle'_eq_three h a b c) k, p⟩) := rfl

/-- The heights at the crossings are the same after the move. -/
theorem oddOver_triangle_same (k : Fin (triangle h a b c).numCrossings) :
    (triangle' h a b c).oddOver (finCongr (numCrossings_triangle h a b c) k) =
      (triangle h a b c).oddOver k := by
  rw [oddOver_triangle', oddOver_triangle]
  exact congrArg _ (finCongr_three _ _ k)

/-- The directions at the darts are the same after the move. -/
theorem start_triangle_same (k : Fin (triangle h a b c).numCrossings) (p : Fin 4) :
    (triangle' h a b c).start (Sum.inr ⟨finCongr (numCrossings_triangle h a b c) k, p⟩) =
      (triangle h a b c).start (Sum.inr ⟨k, p⟩) := by
  rw [start_triangle', start_triangle]
  exact congrArg (fun z => triangleStart a b c (Sum.inr ⟨z, p⟩)) (finCongr_three _ _ k)

/-- A dart named by three crossings, among those of the second diagram. -/
theorem triangleTransfer_dart (w : Σ _ : Fin (triangle h a b c).numCrossings, Fin 4) :
    (triangleTransfer h a b c).dart w =
      ⟨finCongr (numCrossings_triangle h a b c) (triangleFlip w).1, (triangleFlip w).2⟩ := by
  have key : ∀ {n n' : ℕ} (hn : n = 3) (hn' : n' = 3) (z : Σ _ : Fin 3, Fin 4),
      (⟨Fin.cast hn'.symm z.1, z.2⟩ : Σ _ : Fin n', Fin 4) =
        ⟨finCongr (hn.trans hn'.symm) (Fin.cast hn.symm z.1), z.2⟩ := fun _ _ _ => rfl
  exact key (numCrossings_triangle_eq_three h a b c) (numCrossings_triangle'_eq_three h a b c)
    (triangleFlip w)

end OrientedTangleDiagram

/-- Two numbers are both odd or both even. -/
theorem mod_two_eq_of_iff {v w : ℕ} (h : v % 2 = 1 ↔ w % 2 = 1) : v % 2 = w % 2 := by omega

/-- One number is odd exactly when the other is not. -/
theorem mod_two_ne_of_iff {v w : ℕ} (h : v % 2 = 1 ↔ ¬w % 2 = 1) : v % 2 ≠ w % 2 := by omega

namespace OrientedPlanarArcCode

open OrientedTangleDiagram (triangle triangle' numCrossings_triangle triangleTransfer triangleFlip
  triangleSideStart)

section Slots

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The slot of the code at a dart of a piece. -/
noncomputable def slotOf (x : Σ i, Σ _ : Fin (T i).numCrossings, Fin 4) :
    Fin (D.composite T J ν hJ).numCrossings × Fin 4 :=
  (D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨x.1, x.2.1⟩) x.2.2

theorem slotOf_surjective : Function.Surjective (D.slotOf T J ν hJ) := fun z => by
  obtain ⟨c, p, rfl⟩ := (D.composite T J ν hJ).exists_dartSlot_eq z
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  exact ⟨⟨i, c, p⟩, rfl⟩

theorem slotOf_injective : Function.Injective (D.slotOf T J ν hJ) := fun x y e => by
  have h := congrArg ((OrientedTangleDiagram.toPD _).slotDart
    (OrientedTangleDiagram.toOrientation _)) e
  unfold slotOf at h
  erw [OrientedTangleDiagram.slotDart_dartSlot, OrientedTangleDiagram.slotDart_dartSlot] at h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine compositeDart_injective T (k := 0) (congrArg Sum.inr (Sigma.ext h₁ ?_))
  exact heq_of_eq h₂

theorem opposite_slotOf (i : Fin d) (w : Σ _ : Fin (T i).numCrossings, Fin 4) :
    (D.composite T J ν hJ).linkCode.opposite (D.slotOf T J ν hJ ⟨i, w⟩) =
      D.slotOf T J ν hJ ⟨i, w.1, w.2 + 2⟩ :=
  (D.composite T J ν hJ).dartSlot_opposite _ _

theorem edge_slotOf {x y : Σ i, Σ _ : Fin (T i).numCrossings, Fin 4}
    (h : (D.composite T J ν hJ).arcs.pair (compositeDart T x) = compositeDart T y) :
    (D.composite T J ν hJ).linkCode.edge (D.slotOf T J ν hJ x) = D.slotOf T J ν hJ y :=
  (D.composite T J ν hJ).edge_dartSlot h

theorem leftColour_slotOf (x : Σ i, Σ _ : Fin (T i).numCrossings, Fin 4) :
    (D.composite T J ν hJ).leftColour (Sum.inl (D.slotOf T J ν hJ x)) =
      (D.composite T J ν hJ).pointLeftColour (compositeDart T x) :=
  (D.composite T J ν hJ).leftColour_dartSlot _ _

/-- The position of a slot in terms of the dart. -/
theorem slotOf_eq (i : Fin d) (w : Σ _ : Fin (T i).numCrossings, Fin 4) :
    D.slotOf T J ν hJ ⟨i, w⟩ = (finSigmaFinEquiv ⟨i, w.1⟩, w.2 - inPosition ((T i).oddOver w.1)
      ((T i).start (Sum.inr ⟨w.1, 0⟩)) ((T i).start (Sum.inr ⟨w.1, 1⟩))) :=
  D.dartSlot_composite T J ν hJ i w.1 w.2

/-- The slot of a dart is odd exactly when the dart is on the upper strand. -/
theorem slotOf_odd_iff (i : Fin d) (w : Σ _ : Fin (T i).numCrossings, Fin 4) :
    ((D.slotOf T J ν hJ ⟨i, w⟩).2 : ℕ) % 2 = 1 ↔
      (decide ((w.2 : ℕ) % 2 = 1) == (T i).oddOver w.1) = true := by
  rw [slotOf_eq]
  generalize (T i).oddOver w.1 = o
  generalize (T i).start (Sum.inr ⟨w.1, 0⟩) = s₀
  generalize (T i).start (Sum.inr ⟨w.1, 1⟩) = s₁
  generalize w.2 = p
  show ((p - inPosition o s₀ s₁ : Fin 4) : ℕ) % 2 = 1 ↔ _
  clear w
  revert o s₀ s₁ p
  decide

end Slots

section SameCrossings

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  (hc : L.numCrossings = L'.numCrossings)
  (f : (Σ _ : Fin L.numCrossings, Fin 4) → Σ _ : Fin L.numCrossings, Fin 4)

/-- A dart of a piece as the dart with the same crossing and number after the step. -/
def sameDart (i : Fin (d + 1)) (w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    Σ _ : Fin (withActive L' T i).numCrossings, Fin 4 :=
  ⟨pieceCrossingEquiv T hc i w.1, w.2⟩

/-- A change of places of the darts in the hole `0`, on all pieces. -/
def movedDart : ∀ i, (Σ _ : Fin (withActive L T i).numCrossings, Fin 4) →
    Σ _ : Fin (withActive L T i).numCrossings, Fin 4 :=
  Fin.cases f fun _ w => w

theorem movedDart_movedDart (hf : Function.Involutive f) (i : Fin (d + 1))
    (w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    movedDart T f i (movedDart T f i w) = w := by
  revert w
  exact Fin.cases (motive := fun i => ∀ w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4,
    movedDart T f i (movedDart T f i w) = w) hf (fun _ _ => rfl) i

theorem pieceTransfer_eq_sameDart (φ : L.DartTransfer L')
    (hφ : ∀ w, φ.dart w = ⟨finCongr hc (f w).1, (f w).2⟩) (i : Fin (d + 1))
    (w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    pieceTransfer φ T i w = sameDart T hc i (movedDart T f i w) := by
  revert w
  exact Fin.cases (motive := fun i => ∀ w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4,
    pieceTransfer φ T i w = sameDart T hc i (movedDart T f i w)) hφ (fun _ _ => rfl) i

variable {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  (ho : ∀ k, L'.oddOver (finCongr hc k) = L.oddOver k)
  (hst : ∀ k p, L'.start (Sum.inr ⟨finCongr hc k, p⟩) = L.start (Sum.inr ⟨k, p⟩))

include ho hst in
/-- Equal heights and directions give equal slots. -/
theorem map_slotOf_actCrossingEquiv (i : Fin (d + 1))
    (w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4) :
    Prod.map (actCrossingEquiv T hc) id (D.slotOf (withActive L T) J ν hJ ⟨i, w⟩) =
      D.slotOf (withActive L' T) J' ν' hJ' ⟨i, sameDart T hc i w⟩ := by
  rw [slotOf_eq, slotOf_eq]
  refine Prod.ext (actCrossingEquiv_apply T hc i w.1) ?_
  revert w
  exact Fin.cases (motive := fun i => ∀ w : Σ _ : Fin (withActive L T i).numCrossings, Fin 4,
    w.2 - inPosition ((withActive L T i).oddOver w.1)
        ((withActive L T i).start (Sum.inr ⟨w.1, 0⟩))
        ((withActive L T i).start (Sum.inr ⟨w.1, 1⟩)) =
      (sameDart T hc i w).2 - inPosition ((withActive L' T i).oddOver (sameDart T hc i w).1)
        ((withActive L' T i).start (Sum.inr ⟨(sameDart T hc i w).1, 0⟩))
        ((withActive L' T i).start (Sum.inr ⟨(sameDart T hc i w).1, 1⟩)))
    (fun (w : Σ _ : Fin L.numCrossings, Fin 4) => by
      show w.2 - inPosition (L.oddOver w.1) (L.start (Sum.inr ⟨w.1, 0⟩))
          (L.start (Sum.inr ⟨w.1, 1⟩)) =
        w.2 - inPosition (L'.oddOver (finCongr hc w.1))
          (L'.start (Sum.inr ⟨finCongr hc w.1, 0⟩)) (L'.start (Sum.inr ⟨finCongr hc w.1, 1⟩))
      rw [ho, hst, hst])
    (fun _ _ => rfl) i

include ho hst in
/-- Equal heights and directions give equal signs. -/
theorem isPositive_actCrossingEquiv
    (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.isPositive (actCrossingEquiv T hc k) =
      (D.composite (withActive L T) J ν hJ).linkCode.isPositive k := by
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  erw [actCrossingEquiv_apply T hc i k, isPositive_composite, isPositive_composite]
  revert k
  exact Fin.cases (motive := fun i => ∀ k : Fin (withActive L T i).numCrossings,
    positiveBit ((withActive L' T i).oddOver (pieceCrossingEquiv T hc i k))
        ((withActive L' T i).start (Sum.inr ⟨pieceCrossingEquiv T hc i k, 0⟩))
        ((withActive L' T i).start (Sum.inr ⟨pieceCrossingEquiv T hc i k, 1⟩)) =
      positiveBit ((withActive L T i).oddOver k) ((withActive L T i).start (Sum.inr ⟨k, 0⟩))
        ((withActive L T i).start (Sum.inr ⟨k, 1⟩)))
    (fun (k : Fin L.numCrossings) => by
      show positiveBit (L'.oddOver (finCongr hc k)) (L'.start (Sum.inr ⟨finCongr hc k, 0⟩))
          (L'.start (Sum.inr ⟨finCongr hc k, 1⟩)) =
        positiveBit (L.oddOver k) (L.start (Sum.inr ⟨k, 0⟩)) (L.start (Sum.inr ⟨k, 1⟩))
      rw [ho, hst, hst])
    (fun _ _ => rfl) i

omit ho hst in
/-- The colours on the left at the slots of outer darts that correspond. -/
theorem leftColour_slotOf_transfer (φ : L.DartTransfer L') (hφ : φ.KeepsColours)
    (h0 : L.arcs.loops = 0) (x : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4)
    (hx : IsOuterDart T x) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour (Sum.inl
        (D.slotOf (withActive L' T) J' ν' hJ' ⟨x.1, pieceTransfer φ T x.1 x.2⟩)) =
      (D.composite (withActive L T) J ν hJ).leftColour
        (Sum.inl (D.slotOf (withActive L T) J ν hJ x)) := by
  rw [leftColour_slotOf, leftColour_slotOf]
  exact pointLeftColour_transfer D φ T hφ h0 hx

end SameCrossings

section Triangle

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

/-- The diagram before the move. -/
abbrev firstRecord : OrientedTangleDiagram [] := D.composite (withActive (triangle h a b c) T) J ν
    hJ

/-- The diagram after the move. -/
abbrev secondRecord : OrientedTangleDiagram [] := D.composite (withActive (triangle' h a b c) T) J'
    ν' hJ'

/-- The crossing of the same two strands after the move. -/
def triangleCrossing :
    Fin (firstRecord D T J ν hJ).numCrossings ≃ Fin (secondRecord D T J' ν' hJ').numCrossings :=
  actCrossingEquiv (L := triangle h a b c) (L' := triangle' h a b c) T
    (numCrossings_triangle h a b c)

/-- The dart that takes the place of a dart. -/
abbrev slidDart : ∀ i, (Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings, Fin 4) →
    Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings, Fin 4 :=
  movedDart (L := triangle h a b c) T triangleFlip

/-- A slot of the same crossing and number. -/
theorem map_slotOf (i : Fin (d + 1)) (w : Σ _ : Fin ((withActive (triangle h a b c) T)
    i).numCrossings, Fin 4) :
    Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id (D.slotOf (withActive (triangle h a b c) T)
        J ν hJ ⟨i, w⟩) =
      D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨i, sameDart T (numCrossings_triangle h
          a b c) i w⟩ :=
  map_slotOf_actCrossingEquiv D T _ (OrientedTangleDiagram.oddOver_triangle_same h a b c)
    (OrientedTangleDiagram.start_triangle_same h a b c) i w

/-- The signs of the crossings are the same. -/
theorem isPositive_triangleCrossing (k : Fin (firstRecord D T J ν hJ).numCrossings) :
    (secondRecord D T J' ν' hJ').linkCode.isPositive (triangleCrossing D T J ν hJ J' ν' hJ' k) =
      (firstRecord D T J ν hJ).linkCode.isPositive k :=
  isPositive_actCrossingEquiv D T _ (OrientedTangleDiagram.oddOver_triangle_same h a b c)
    (OrientedTangleDiagram.start_triangle_same h a b c) k

/-- The darts of the arcs after the move, named by the slide. -/
theorem pieceTransfer_eq (i : Fin (d + 1)) (w : Σ _ : Fin ((withActive (triangle h a b c) T)
    i).numCrossings, Fin 4) :
    pieceTransfer (triangleTransfer h a b c) T i w =
      sameDart T (numCrossings_triangle h a b c) i (slidDart T i w) :=
  pieceTransfer_eq_sameDart T _ _ _ (OrientedTangleDiagram.triangleTransfer_dart h a b c) i w

theorem slidDart_slidDart (i : Fin (d + 1)) (w : Σ _ : Fin ((withActive (triangle h a b c) T)
    i).numCrossings, Fin 4) :
    slidDart T i (slidDart T i w) = w :=
  movedDart_movedDart T _ OrientedTangleDiagram.flipTable_involutive i w

/-- The slot at which a side begins. -/
noncomputable def sideSlot (k : Fin 3) : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4 :=
  D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, triangleSideStart k⟩

theorem edge_sideSlot (k : Fin 3) :
    (firstRecord D T J ν hJ).linkCode.edge (sideSlot D T J ν hJ k) =
      ((sideSlot D T J ν hJ (k + 1)).1, (sideSlot D T J ν hJ (k + 1)).2 - 1) := by
  refine (D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ (composite_pair_active D T
    (OrientedTangleDiagram.firstArc_sideStart k))).trans ?_
  unfold sideSlot
  erw [slotOf_eq, slotOf_eq]
  exact Prod.ext rfl (sub_right_comm _ _ _)

/-- A slot is on a side exactly when its dart is joined to one of the changed hole inside it. -/
theorem isSideOf_slotOf_iff (x : Σ i, Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings,
    Fin 4) :
    (firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ) (D.slotOf (withActive
        (triangle h a b c) T) J ν hJ x) ↔
      ¬IsOuterDart T x := by
  have hedge : ∀ k, (firstRecord D T J ν hJ).linkCode.edge (sideSlot D T J ν hJ k) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ
      ⟨0, (triangleSideStart (k + 1)).1, (triangleSideStart (k + 1)).2 - 1⟩ := fun k =>
    D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ (composite_pair_active D T
      (OrientedTangleDiagram.firstArc_sideStart k))
  constructor
  · rintro ⟨k, e | e⟩ ho
    · obtain ⟨y, hy⟩ := ((OrientedTangleDiagram.isSide_triangle_iff h a b c
        (triangleSideStart k)).1 ⟨k, .inl rfl⟩)
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ e) hy
    · obtain ⟨y, hy⟩ := ((OrientedTangleDiagram.isSide_triangle_iff h a b c
        ⟨(triangleSideStart (k + 1)).1, (triangleSideStart (k + 1)).2 - 1⟩).1
          ⟨k, .inr (OrientedTangleDiagram.pair_triangleSideStart h a b c k)⟩)
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ (e.trans (hedge
          k))) hy
  · intro ho
    simp only [IsOuterDart, not_forall, not_not] at ho
    obtain ⟨w, y, rfl, hy⟩ := ho
    obtain ⟨k, e | e⟩ := (OrientedTangleDiagram.isSide_triangle_iff h a b c w).2 ⟨y, hy⟩
    · exact ⟨k, .inl (by rw [e]; rfl)⟩
    · refine ⟨k, .inr ?_⟩
      rw [hedge]
      exact congrArg (fun z => D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, z⟩)
          (Sum.inr_injective (e.symm.trans
        (OrientedTangleDiagram.pair_triangleSideStart h a b c k)))

/-- The slide moves each dart to the one that takes its place. -/
theorem slideMove_slotOf (i : Fin (d + 1)) (w : Σ _ : Fin ((withActive (triangle h a b c) T)
    i).numCrossings, Fin 4) :
    (firstRecord D T J ν hJ).linkCode.slideMove (sideSlot D T J ν hJ) (D.slotOf (withActive
        (triangle h a b c) T) J ν hJ ⟨i, w⟩) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, slidDart T i w⟩ := by
  revert w
  refine Fin.cases (motive := fun i => ∀ w : Σ _ : Fin ((withActive (triangle h a b c) T)
      i).numCrossings, Fin 4,
    (firstRecord D T J ν hJ).linkCode.slideMove (sideSlot D T J ν hJ) (D.slotOf (withActive
        (triangle h a b c) T) J ν hJ ⟨i, w⟩) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, slidDart T i w⟩) (fun w => ?_) (fun j w
          => ?_) i
  · obtain ⟨hs, ho⟩ := OrientedTangleDiagram.triangleFlip_side h a b c w
    unfold Canon.LinkDiagram.slideMove
    by_cases hw : (firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ)
        (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, w⟩)
    · rw [if_pos hw]
      have := (isSideOf_slotOf_iff D T J ν hJ _).1 hw
      simp only [IsOuterDart, not_forall, not_not] at this
      obtain ⟨v, y, e, hy⟩ := this
      obtain rfl : w = v := eq_of_heq (Sigma.mk.inj e).2
      rw [D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ (composite_pair_active D T hy)]
      erw [opposite_slotOf]
      exact congrArg (fun z => D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, z⟩) (hs y
          hy).symm
    · rw [if_neg hw]
      obtain ⟨y, hy⟩ | ⟨y, hy⟩ := OrientedTangleDiagram.exists_side_or_opposite h a b c w
      · exact absurd ((isSideOf_slotOf_iff D T J ν hJ _).2 fun ho => ho w y rfl hy) hw
      erw [opposite_slotOf]
      erw [if_pos ((isSideOf_slotOf_iff D T J ν hJ _).2 fun ho => ho _ y rfl hy)]
      erw [D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ (composite_pair_active D T hy)]
      exact congrArg (fun z => D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, z⟩) (ho y
          hy).symm
  · have hn : ∀ v, ¬(firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ)
        (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨j.succ, v⟩) := fun v hv =>
      (isSideOf_slotOf_iff D T J ν hJ _).1 hv fun u y e =>
        absurd (Sigma.mk.inj e).1 j.succ_ne_zero
    unfold Canon.LinkDiagram.slideMove
    rw [if_neg (hn w)]
    erw [opposite_slotOf]
    erw [if_neg (hn _)]
    rfl

/-- The triangle of the first code, whose slide gives the second. -/
noncomputable def slidTriangle :
    (firstRecord D T J ν hJ).linkCode.SlidTriangle ((firstRecord D T J ν hJ).linkCode.edgeAlong
      (X := (secondRecord D T J' ν' hJ').linkCode)
      (triangleCrossing D T J ν hJ J' ν' hJ')) where
  leave := sideSlot D T J ν hJ
  step := 1
  step_odd := .inl rfl
  corner_injective k l e := by
    refine OrientedTangleDiagram.injective_triangleSideStart_fst ?_
    exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2
  edge_leave := edge_sideSlot D T J ν hJ
  slide x := by
    obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
    obtain ⟨⟨j, v⟩, hv, -⟩ := exists_composite_pair_eq (D := D) (J := J) (ν := ν) (hJ := hJ) T
      ⟨i, slidDart T i w⟩
    have hY := composite_pair_transfer D (triangleTransfer h a b c) T (J' := J') (ν' := ν')
      (hJ' := hJ') hv
    rw [pieceTransfer_eq, pieceTransfer_eq, slidDart_slidDart] at hY
    rw [slideMove_slotOf, D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ hv,
        slideMove_slotOf]
    apply (triangleCrossing D T J ν hJ J' ν' hJ').injective.prodMap Function.injective_id
    refine (Canon.LinkDiagram.map_edgeAlong (D := (firstRecord D T J ν hJ).linkCode)
      (X := (secondRecord D T J' ν' hJ').linkCode)
      (triangleCrossing D T J ν hJ J' ν' hJ') _).trans ?_
    erw [map_slotOf, map_slotOf]
    exact D.edge_slotOf (withActive (triangle' h a b c) T) J' ν' hJ' hY

/-- Off the triangle the colours on the left agree. -/
theorem leftColour_slide (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4)
    (hx : ¬(firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ) x) :
    (secondRecord D T J' ν' hJ').leftColour (Sum.inl (Prod.map
        (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (sideSlot D T J ν hJ) x))) =
      (firstRecord D T J ν hJ).leftColour (Sum.inl x) := by
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
  have ho : IsOuterDart T ⟨i, w⟩ := by
    by_contra ho
    exact hx ((isSideOf_slotOf_iff D T J ν hJ _).2 ho)
  have h₁ := slideMove_slotOf D T J ν hJ i w
  have h₂ := map_slotOf D T J ν hJ J' ν' hJ' i (slidDart T i w)
  have h₃ := pieceTransfer_eq (h := h) (a := a) (b := b) (c := c) T i w
  refine (congrArg (fun z => (secondRecord D T J' ν' hJ').leftColour (Sum.inl z)) ?_).trans
    (leftColour_slotOf_transfer D T (triangleTransfer h a b c)
      (OrientedTangleDiagram.keepsColours_triangleTransfer h a b c)
      (OrientedTangleDiagram.loops_triangle h a b c) ⟨i, w⟩ ho)
  exact ((congrArg (Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id) h₁).trans h₂).trans
    (congrArg (fun z => D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨i, z⟩) h₃.symm)

/-- The colours on the left of the free circles agree. -/
theorem leftColour_loopTransfer (k : Fin (firstRecord D T J ν hJ).arcs.loops) :
    (secondRecord D T J' ν' hJ').leftColour (Sum.inr (loopTransfer D (triangleTransfer h a b c) T
        (J' := J') (ν' := ν') (hJ' := hJ') k)) =
      (firstRecord D T J ν hJ).leftColour (Sum.inr k) :=
  leftRegion_transfer D (triangleTransfer h a b c) T
    (OrientedTangleDiagram.keepsColours_triangleTransfer h a b c)
    (OrientedTangleDiagram.loops_triangle h a b c) k

/-- The heights at the three crossings. -/
abbrev heightBits (h : Equiv.Perm (Fin 3)) : Fin 3 → Bool :=
  fun k => (TangleDiagram.triangle h).oddOver k

/-- The slot at which a side begins, the apex being named last. -/
noncomputable def frameSlot (i : Fin 3) : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4 :=
  D.slotOf (withActive (triangle h a b c) T) J ν hJ
    ⟨0, OrientedTangleDiagram.frameLeave (heightBits h) i⟩

theorem edge_frameSlot (i : Fin 3) :
    (firstRecord D T J ν hJ).linkCode.edge (frameSlot D T J ν hJ i) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ
        ⟨0, (OrientedTangleDiagram.frameLeave (heightBits h) (i + 1)).1,
          (OrientedTangleDiagram.frameLeave (heightBits h) (i + 1)).2 -
            OrientedTangleDiagram.frameStep (heightBits h)⟩ :=
  D.edge_slotOf (withActive (triangle h a b c) T) J ν hJ (composite_pair_active D T
    ((OrientedTangleDiagram.frame_facts (TriangleEntryValues.oddOver_cases h)).2.1 i))

/-- The sides of the named triangle are those of the triangle. -/
theorem isSideOf_frameSlot_iff (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4) :
    (firstRecord D T J ν hJ).linkCode.IsSideOf (frameSlot D T J ν hJ) x ↔
      (firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ) x := by
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
  refine Iff.trans ⟨?_, ?_⟩ (isSideOf_slotOf_iff D T J ν hJ _).symm
  · rintro ⟨k, e | e⟩ ho
    · obtain ⟨y, hy⟩ := ((OrientedTangleDiagram.frame_facts
        (TriangleEntryValues.oddOver_cases h)).2.2
          (OrientedTangleDiagram.frameLeave (heightBits h) k)).1 ⟨k, .inl rfl⟩
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ e) hy
    · obtain ⟨y, hy⟩ := ((OrientedTangleDiagram.frame_facts
        (TriangleEntryValues.oddOver_cases h)).2.2 _).1 ⟨k, .inr
          ((OrientedTangleDiagram.frame_facts (TriangleEntryValues.oddOver_cases h)).2.1 k)⟩
      exact ho _ _ (D.slotOf_injective (withActive (triangle h a b c) T) J ν hJ
        (e.trans (edge_frameSlot D T J ν hJ k))) hy
  · intro ho
    simp only [IsOuterDart, not_forall, not_not] at ho
    obtain ⟨v, y, e, hy⟩ := ho
    rw [e]
    obtain ⟨k, e' | e'⟩ := ((OrientedTangleDiagram.frame_facts
      (TriangleEntryValues.oddOver_cases h)).2.2 v).2 ⟨y, hy⟩
    · exact ⟨k, .inl (by rw [e']; rfl)⟩
    · refine ⟨k, .inr ?_⟩
      rw [edge_frameSlot]
      exact congrArg (fun z => D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, z⟩)
        (Sum.inr_injective (e'.symm.trans ((OrientedTangleDiagram.frame_facts
          (TriangleEntryValues.oddOver_cases h)).2.1 k)))

/-- The triangle named with the apex last. -/
noncomputable def frameTriangle :
    (firstRecord D T J ν hJ).linkCode.SlidTriangle ((firstRecord D T J ν hJ).linkCode.edgeAlong
      (X := (secondRecord D T J' ν' hJ').linkCode) (triangleCrossing D T J ν hJ J' ν' hJ')) :=
  (slidTriangle D T J ν hJ J' ν' hJ').reframe (frameSlot D T J ν hJ)
    (OrientedTangleDiagram.frameStep (heightBits h)) (OrientedTangleDiagram.frameStep_odd _)
    (fun i k e => by
      refine (OrientedTangleDiagram.frame_facts (TriangleEntryValues.oddOver_cases h)).1 ?_
      exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2)
    (fun i => by
      refine (edge_frameSlot D T J ν hJ i).trans ?_
      unfold frameSlot
      erw [slotOf_eq, slotOf_eq]
      exact Prod.ext rfl (sub_right_comm _ _ _))
    (isSideOf_frameSlot_iff D T J ν hJ)

/-- The sides of the named triangle. -/
theorem frameTriangle_isSide_iff (x : Fin (firstRecord D T J ν hJ).numCrossings × Fin 4) :
    (firstRecord D T J ν hJ).linkCode.IsSideOf (frameTriangle D T J ν hJ J' ν' hJ').leave x ↔
      (firstRecord D T J ν hJ).linkCode.IsSideOf (sideSlot D T J ν hJ) x :=
  isSideOf_frameSlot_iff D T J ν hJ x

/-- The slot of a dart of the hole is odd exactly when the dart is over. -/
theorem slotOf_active_odd_iff (w : Σ _ : Fin 3, Fin 4) :
    ((D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, w⟩).2 : ℕ) % 2 = 1 ↔
      OrientedTangleDiagram.overBit (heightBits h) w = true :=
  D.slotOf_odd_iff (withActive (triangle h a b c) T) J ν hJ 0 w

/-- With the apex `0`-smoothed in the state with the circle, the named triangle starts in
standard form. -/
theorem startsStandard_frameTriangle
    (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = false) :
    (frameTriangle D T J ν hJ J' ν' hJ').StartsStandard := by
  obtain ⟨h₀, h₁, h₂, -⟩ :=
    OrientedTangleDiagram.frame_heights (TriangleEntryValues.oddOver_cases h)
  rw [ha, Bool.bne_false] at h₀
  have hs := slotOf_active_odd_iff D T J ν hJ (h := h)
    (OrientedTangleDiagram.frameLeave (heightBits h) 0)
  refine ⟨?_, ?_, ?_⟩
  · show OrientedTangleDiagram.frameStep (heightBits h) =
      Canon.LinkHomology.cornerTurn (frameSlot D T J ν hJ 0).2
    unfold Canon.LinkHomology.cornerTurn frameSlot
    rw [h₀, decide_eq_true_iff] at hs
    rcases OrientedTangleDiagram.frameStep_odd (heightBits h) with e | e
    · exact e.trans (if_pos (hs.2 e)).symm
    · exact e.trans (if_neg fun q => absurd ((hs.1 q).symm.trans e) (by decide)).symm
  · show (((firstRecord D T J ν hJ).linkCode.edge (frameSlot D T J ν hJ 0)).2 : ℕ) % 2 =
      ((frameSlot D T J ν hJ 0).2 : ℕ) % 2
    erw [edge_frameSlot]
    exact mod_two_eq_of_iff (((slotOf_active_odd_iff D T J ν hJ _).trans (by erw [h₁])).trans
      hs.symm)
  · show (((firstRecord D T J ν hJ).linkCode.edge (frameSlot D T J ν hJ 1)).2 : ℕ) % 2 ≠
      ((frameSlot D T J ν hJ 0).2 : ℕ) % 2
    erw [edge_frameSlot]
    refine mod_two_ne_of_iff (((slotOf_active_odd_iff D T J ν hJ _).trans (by erw [h₂])).trans ?_)
    rw [Bool.not_eq_true']
    exact ⟨fun e q => Bool.false_ne_true (e.symm.trans (hs.1 q)),
      fun q => Bool.eq_false_iff.2 fun e => q (hs.2 e)⟩

/-- With the apex `1`-smoothed in the state with the circle, the mirror of the named triangle
starts in standard form. -/
theorem startsStandard_mirror_frameTriangle
    (ha : triangleCircle (heightBits h) (triangleApex (heightBits h)) = true) :
    ((frameTriangle D T J ν hJ J' ν' hJ').mirrorTriangle
      (isPositive_triangleCrossing D T J ν hJ J' ν' hJ')).StartsStandard := by
  obtain ⟨h₀, h₁, h₂, -⟩ :=
    OrientedTangleDiagram.frame_heights (TriangleEntryValues.oddOver_cases h)
  rw [ha, Bool.bne_true] at h₀
  have hs := slotOf_active_odd_iff D T J ν hJ (h := h)
    (OrientedTangleDiagram.frameLeave (heightBits h) 0)
  refine Canon.LinkDiagram.SlidTriangle.startsStandard_mirrorTriangle _ _ ?_ ?_ ?_
  · show OrientedTangleDiagram.frameStep (heightBits h) =
      if ((frameSlot D T J ν hJ 0).2 : ℕ) % 2 = 1 then 3 else 1
    unfold frameSlot
    rw [h₀, Bool.not_eq_true', decide_eq_false_iff_not] at hs
    rcases OrientedTangleDiagram.frameStep_odd (heightBits h) with e | e
    · exact e.trans (if_neg fun q => hs.1 q e).symm
    · exact e.trans (if_pos (hs.2 fun e' => absurd (e'.symm.trans e) (by decide))).symm
  · show (((firstRecord D T J ν hJ).linkCode.edge (frameSlot D T J ν hJ 0)).2 : ℕ) % 2 =
      ((frameSlot D T J ν hJ 0).2 : ℕ) % 2
    erw [edge_frameSlot]
    exact mod_two_eq_of_iff (((slotOf_active_odd_iff D T J ν hJ _).trans (by erw [h₁])).trans
      hs.symm)
  · show (((firstRecord D T J ν hJ).linkCode.edge (frameSlot D T J ν hJ 1)).2 : ℕ) % 2 ≠
      ((frameSlot D T J ν hJ 0).2 : ℕ) % 2
    erw [edge_frameSlot]
    refine mod_two_ne_of_iff (((slotOf_active_odd_iff D T J ν hJ _).trans (by erw [h₂])).trans ?_)
    rw [Bool.not_eq_true']
    exact ⟨fun e q => Bool.false_ne_true (e.symm.trans (hs.1 q)),
      fun q => Bool.eq_false_iff.2 fun e => q (hs.2 e)⟩

end Triangle

end OrientedPlanarArcCode

end BarNatan
