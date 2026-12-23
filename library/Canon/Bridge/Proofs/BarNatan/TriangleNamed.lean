/-
The points that correspond in a third move, named on the codes before renumbering.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleUnderlies
import Canon.Bridge.Proofs.BarNatan.TriangleTables
import Canon.Bridge.Proofs.BarNatan.TransferLinks

/-!
# The tables of a third move on the named triangle

The maps of points of a third move in standard position made from a slid triangle are the moves of
the slots by two tables at the corners, followed by the slide.  On the triangle of a third move
named with the apex last these tables are those of `TriangleTables`, so the maps follow the tables
in the hole and keep the rest.

## Main definitions and results

* `Canon.LinkDiagram.SlidTriangle.bigonSlot`, `isotopySlot`: the tables on the slots;
* `Canon.LinkDiagram.SlidTriangle.bigonPoint_standardData`, `isotopyPoint_standardData`,
  `slidPoint_crossingB_standardData`;
* `BarNatan.OrientedPlanarArcCode.slide_bigonSlot`, `slide_isotopySlot`: the tables in the hole.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology

variable {D D' : LinkDiagram}

section Slots

variable {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4} (T : D.SlidTriangle F)

/-- Each side goes with an end of its arc at the smoothing with the bigon. -/
def bigonSlot (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if x ∈ [T.leave 0, D.edge (T.leave 0)] then ((T.leave 0).1, (T.leave 0).2 + T.step)
  else if x ∈ [T.leave 1, D.edge (T.leave 1), T.leave 2, D.edge (T.leave 2)] then
    ((T.leave 0).1, (T.leave 0).2 + 2)
  else x

/-- The two sides at the last corner go with ends of their arcs where it has the smoothing `1`. -/
def isotopySlot (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if x ∈ [T.leave 1, D.edge (T.leave 1)] then
    ((D.edge (T.leave 1)).1, (D.edge (T.leave 1)).2 - T.step)
  else if x ∈ [T.leave 2, D.edge (T.leave 2)] then
    ((D.edge (T.leave 1)).1, (D.edge (T.leave 1)).2 + 2)
  else x

variable {X : LinkDiagram} {G : Fin X.numCrossings × Fin 4 → Fin X.numCrossings × Fin 4}
  (e : Fin D.numCrossings ≃ Fin X.numCrossings) (k : Fin D.numCrossings → Fin 4)
  (he : ∀ x, X.edge (turnSlot e k x) = turnSlot e k (D.edge x)) (T' : X.SlidTriangle G)
  (hm : ∀ i, T'.leave i = turnSlot e k (T.leave i)) (hs : T'.step = T.step)

include he hm hs

theorem bigonSlot_turnSlot (x : Fin D.numCrossings × Fin 4) :
    T'.bigonSlot (turnSlot e k x) = turnSlot e k (T.bigonSlot x) := by
  unfold bigonSlot
  simp only [hm, hs, he, List.mem_cons, List.not_mem_nil, or_false,
    (turnSlot_bijective e k).1.eq_iff]
  split_ifs
  exacts [Prod.ext rfl (add_right_comm _ _ _), Prod.ext rfl (add_right_comm _ _ _), rfl]

theorem isotopySlot_turnSlot (x : Fin D.numCrossings × Fin 4) :
    T'.isotopySlot (turnSlot e k x) = turnSlot e k (T.isotopySlot x) := by
  unfold isotopySlot
  simp only [hm, hs, he, List.mem_cons, List.not_mem_nil, or_false,
    (turnSlot_bijective e k).1.eq_iff]
  split_ifs
  exacts [Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm, Prod.ext rfl (add_right_comm _ _ _), rfl]

end Slots

section Standard

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (T : D.SlidTriangle (D.edgeAlong e))
  (hover : T.StartsStandard) {X X' : LinkDiagram} (R : D.Relabelling X) (R' : D'.Relabelling X')
  (hn : X.numCrossings = X'.numCrossings) (h3 : 3 ≤ X.numCrossings)
  (hR : ∀ i, R.crossing (T.corner i) = lastThreeCrossing h3 i)
  (hR' : ∀ c, R'.crossing (e c) = Fin.cast hn
    (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (R.crossing c)))
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)

/-- The named slots of the move in standard position. -/
theorem named_standardData :
    let M := T.standardData hover R R' hn h3 hR hR' π hsign
    (M.crossingA, M.s) = Prod.map R.crossing id (T.leave 0) ∧
      (M.crossingB, M.t) = Prod.map R.crossing id (D.edge (T.leave 0)) ∧
      (M.crossingB, M.t + cornerTurn M.s) = Prod.map R.crossing id (T.leave 1) ∧
      (M.crossingC, M.u) = Prod.map R.crossing id (D.edge (T.leave 1)) ∧
      (M.crossingC, M.u + cornerTurn M.s) = Prod.map R.crossing id (T.leave 2) ∧
      (M.crossingA, M.s - cornerTurn M.s) = Prod.map R.crossing id (D.edge (T.leave 2)) ∧
      cornerTurn M.s = T.step :=
  ⟨Prod.ext (hR 0).symm rfl,
    Prod.ext ((hR 1).symm.trans (congrArg R.crossing (T.edge_leave_fst 0).symm)) rfl,
    Prod.ext (hR 1).symm ((congrArg (_ + ·) hover.step.symm).trans (T.edge_leave_snd 0)),
    Prod.ext ((hR 2).symm.trans (congrArg R.crossing (T.edge_leave_fst 1).symm)) rfl,
    Prod.ext (hR 2).symm ((congrArg (_ + ·) hover.step.symm).trans (T.edge_leave_snd 1)),
    Prod.ext ((hR 0).symm.trans (congrArg R.crossing (T.edge_leave_fst 2).symm))
      ((congrArg (_ - ·) hover.step.symm).trans (congrArg Prod.snd (T.edge_leave 2)).symm),
    hover.step.symm⟩

/-- The slide of the move in standard position. -/
theorem slidPoint_standardData (x : Fin D.numCrossings × Fin 4) :
    (T.standardData hover R R' hn h3 hR hR' π hsign).slidPoint
        (.inl (Prod.map R.crossing id x)) =
      R'.point (.inl (Prod.map e id (D.slideMove T.leave x))) :=
  congrArg Sum.inl (T.slidSlot_relabelled hover R R' hn h3 hR hR' x)

/-- The first corner of the first side goes where the slide puts it. -/
theorem slidPoint_crossingB_standardData :
    let M := T.standardData hover R R' hn h3 hR hR' π hsign
    M.slidPoint (.inl (M.crossingB, M.t)) =
      R'.point (.inl (Prod.map e id (D.slideMove T.leave (D.edge (T.leave 0))))) :=
  (congrArg (fun z => (T.standardData hover R R' hn h3 hR hR' π hsign).slidPoint (.inl z))
    (T.named_standardData hover R R' hn h3 hR hR' π hsign).2.1).trans
      (T.slidPoint_standardData hover R R' hn h3 hR hR' π hsign _)

variable (hπ : ∀ k, Fin.cast (T.standardData hover R R' hn h3 hR hR' π hsign).numFreeCircles_eq
  (R.circle k) = R'.circle (π k))

include hπ in
/-- The points at the smoothing with the bigon. -/
theorem bigonPoint_standardData (p : MarkedPoint D.toUnorientedDiagram) :
    (T.standardData hover R R' hn h3 hR hR' π hsign).bigonPoint (R.point p) =
      R'.point (Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.bigonSlot x))) π p) := by
  rcases p with x | k
  · have hs := T.slidPoint_standardData hover R R' hn h3 hR hR' π hsign (T.bigonSlot x)
    have hnamed := T.named_standardData hover R R' hn h3 hR hR' π hsign
    dsimp only at hnamed
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hnamed
    generalize T.standardData hover R R' hn h3 hR hR' π hsign = M at *
    simp only [ReidemeisterThreeData.bigonPoint, Relabelling.point, Sum.map_inl, Sum.elim_inl]
    refine (congrArg (fun z => M.slidPoint (.inl z)) ?_).trans hs
    rw [h₂, h₄, h₅]
    simp only [bigonSlot, List.mem_cons, List.not_mem_nil, or_false, h₀, h₁, h₃, h₆,
      (R.crossing.injective.prodMap Function.injective_id).eq_iff]
    split_ifs
    exacts [Prod.ext (congrArg Prod.fst h₀ :) (congrArg (· + T.step) (congrArg Prod.snd h₀) :),
      Prod.ext (congrArg Prod.fst h₀ :) (congrArg (· + 2) (congrArg Prod.snd h₀) :), rfl]
  · exact congrArg Sum.inr (hπ k)

include hπ in
/-- The points where the last corner has the smoothing `1`. -/
theorem isotopyPoint_standardData (p : MarkedPoint D.toUnorientedDiagram) :
    (T.standardData hover R R' hn h3 hR hR' π hsign).isotopyPoint (R.point p) =
      R'.point (Sum.map (fun x => Prod.map e id (D.slideMove T.leave (T.isotopySlot x))) π p) := by
  rcases p with x | k
  · have hs := T.slidPoint_standardData hover R R' hn h3 hR hR' π hsign (T.isotopySlot x)
    have hnamed := T.named_standardData hover R R' hn h3 hR hR' π hsign
    dsimp only at hnamed
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hnamed
    generalize T.standardData hover R R' hn h3 hR hR' π hsign = M at *
    simp only [ReidemeisterThreeData.isotopyPoint, Relabelling.point, Sum.map_inl, Sum.elim_inl]
    refine (congrArg (fun z => M.slidPoint (.inl z)) ?_).trans hs
    rw [h₂, h₄, h₅]
    simp only [isotopySlot, List.mem_cons, List.not_mem_nil, or_false, h₃, h₆,
      (R.crossing.injective.prodMap Function.injective_id).eq_iff]
    split_ifs
    exacts [Prod.ext (congrArg Prod.fst h₃ :) (congrArg (· - T.step) (congrArg Prod.snd h₃) :),
      Prod.ext (congrArg Prod.fst h₃ :) (congrArg (· + 2) (congrArg Prod.snd h₃) :), rfl]
  · exact congrArg Sum.inr (hπ k)

end Standard

end Canon.LinkDiagram.SlidTriangle

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1))
    (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle h a b c) T) J)
  {m' : ℕ}
  (J' : D.PieceRegion (withActive (OrientedTangleDiagram.triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle' h a b c) T) J')

open OrientedTangleDiagram (triangle triangle' frameLeave frameEnd frameStep bigonDart isotopyDart
  triangleFlip triangleTransfer)

/-- The slot of a turned dart. -/
theorem slotOf_turn {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
    (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
    (i : Fin d) (c : Fin (T i).numCrossings) (p q : Fin 4) :
    D.slotOf T J ν hJ ⟨i, c, p + q⟩ =
      ((D.slotOf T J ν hJ ⟨i, c, p⟩).1, (D.slotOf T J ν hJ ⟨i, c, p⟩).2 + q) := by
  erw [slotOf_eq, slotOf_eq]
  exact Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm

/-- The slot of a dart turned back. -/
theorem slotOf_turnBack {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss [])
    (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
    (i : Fin d) (c : Fin (T i).numCrossings) (p q : Fin 4) :
    D.slotOf T J ν hJ ⟨i, c, p - q⟩ =
      ((D.slotOf T J ν hJ ⟨i, c, p⟩).1, (D.slotOf T J ν hJ ⟨i, c, p⟩).2 - q) := by
  erw [slotOf_eq, slotOf_eq]
  exact Prod.ext rfl (sub_right_comm _ _ _)

/-- The sides end where the next begins, turned back. -/
theorem edge_leave_frameTriangle (i : Fin 3) :
    (firstRecord D T J ν hJ).linkCode.edge ((frameTriangle D T J ν hJ J' ν' hJ').leave i) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameEnd (heightBits h) (i + 1)⟩ :=
  edge_frameSlot D T J ν hJ i

/-- The slide of the named triangle moves each dart to the one that takes its place. -/
theorem slideMove_frameTriangle (i : Fin (d + 1))
    (w : Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings, Fin 4) :
    Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, w⟩)) =
      D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ'
        ⟨i, pieceTransfer (triangleTransfer h a b c) T i w⟩ := by
  rw [Canon.LinkDiagram.slideMove_congr (D := (firstRecord D T J ν hJ).linkCode)
      (z := sideSlot D T J ν hJ) (z' := (frameTriangle D T J ν hJ J' ν' hJ').leave)
      (frameTriangle_isSide_iff D T J ν hJ J' ν' hJ'), pieceTransfer_eq]
  exact (congrArg (Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id)
    (slideMove_slotOf D T J ν hJ i w)).trans
      (map_slotOf D T J ν hJ J' ν' hJ' i (slidDart T i w))

/-- The table with the bigon on the darts of the pieces. -/
theorem slide_bigonSlot (i : Fin (d + 1))
    (w : Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings, Fin 4) :
    Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          ((frameTriangle D T J ν hJ J' ν' hJ').bigonSlot
            (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, w⟩))) =
      D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ'
        ⟨i, pieceDart (L := triangle h a b c) (L' := triangle' h a b c)
          (bigonDart (heightBits h)) T i w⟩ := by
  have hl : ∀ k, (frameTriangle D T J ν hJ J' ν' hJ').leave k =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameLeave (heightBits h) k⟩ :=
    fun _ => rfl
  have hst : (frameTriangle D T J ν hJ J' ν' hJ').step = frameStep (heightBits h) := rfl
  have he : ∀ k, (firstRecord D T J ν hJ).linkCode.edge
      (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameLeave (heightBits h) k⟩) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameEnd (heightBits h) (k + 1)⟩ :=
    edge_leave_frameTriangle D T J ν hJ J' ν' hJ'
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  have hff : ∀ v, triangleFlip (triangleFlip v) = v := OrientedTangleDiagram.flipTable_involutive
  cases i using Fin.cases with
  | zero =>
    have hs : ((frameTriangle D T J ν hJ J' ν' hJ').bigonSlot
        (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, w⟩)) =
        D.slotOf (withActive (triangle h a b c) T) J ν hJ
          ⟨0, triangleFlip (bigonDart (heightBits h) w)⟩ := by
      rw [Canon.LinkDiagram.SlidTriangle.bigonSlot, hst]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hl, he, zero_add, h₁, h₂, hff,
        (D.slotOf_injective _ J ν hJ).eq_iff, Sigma.mk.injEq, heq_eq_eq, true_and,
        OrientedTangleDiagram.bigonDart]
      split_ifs
      exacts [(slotOf_turn D _ J ν hJ 0 _ _ _).symm, (slotOf_turn D _ J ν hJ 0 _ _ _).symm, rfl]
    rw [hs, slideMove_frameTriangle]
    refine congrArg (fun z => D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨0, z⟩) ?_
    exact (OrientedTangleDiagram.triangleTransfer_dart h a b c _).trans
      (OrientedTangleDiagram.flipTable_involutive _)
  | succ j =>
    have hn : ∀ v, D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨j.succ, w⟩ ≠
        D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, v⟩ := fun v e =>
      j.succ_ne_zero (congrArg Sigma.fst (D.slotOf_injective _ J ν hJ e))
    rw [Canon.LinkDiagram.SlidTriangle.bigonSlot]
    simp only [List.mem_cons, List.not_mem_nil, or_false, hl, he, hn, if_false]
    exact slideMove_frameTriangle D T J ν hJ J' ν' hJ' j.succ w

/-- The table where the apex has the smoothing `1` on the darts of the pieces. -/
theorem slide_isotopySlot (i : Fin (d + 1))
    (w : Σ _ : Fin ((withActive (triangle h a b c) T) i).numCrossings, Fin 4) :
    Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          ((frameTriangle D T J ν hJ J' ν' hJ').isotopySlot
            (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨i, w⟩))) =
      D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ'
        ⟨i, pieceDart (L := triangle h a b c) (L' := triangle' h a b c)
          (isotopyDart (heightBits h)) T i w⟩ := by
  have hl : ∀ k, (frameTriangle D T J ν hJ J' ν' hJ').leave k =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameLeave (heightBits h) k⟩ :=
    fun _ => rfl
  have hst : (frameTriangle D T J ν hJ J' ν' hJ').step = frameStep (heightBits h) := rfl
  have he : ∀ k, (firstRecord D T J ν hJ).linkCode.edge
      (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameLeave (heightBits h) k⟩) =
      D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, frameEnd (heightBits h) (k + 1)⟩ :=
    edge_leave_frameTriangle D T J ν hJ J' ν' hJ'
  have h₁ : (1 : Fin 3) + 1 = 2 := rfl
  have h₂ : (2 : Fin 3) + 1 = 0 := rfl
  have hff : ∀ v, triangleFlip (triangleFlip v) = v := OrientedTangleDiagram.flipTable_involutive
  cases i using Fin.cases with
  | zero =>
    have hs : ((frameTriangle D T J ν hJ J' ν' hJ').isotopySlot
        (D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, w⟩)) =
        D.slotOf (withActive (triangle h a b c) T) J ν hJ
          ⟨0, triangleFlip (isotopyDart (heightBits h) w)⟩ := by
      rw [Canon.LinkDiagram.SlidTriangle.isotopySlot, hst]
      simp only [List.mem_cons, List.not_mem_nil, or_false, hl, he, h₁, h₂, hff,
        (D.slotOf_injective _ J ν hJ).eq_iff, Sigma.mk.injEq, heq_eq_eq, true_and,
        OrientedTangleDiagram.isotopyDart]
      split_ifs
      exacts [(slotOf_turnBack D _ J ν hJ 0 _ _ _).symm, (slotOf_turn D _ J ν hJ 0 _ _ _).symm, rfl]
    rw [hs, slideMove_frameTriangle]
    refine congrArg (fun z => D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨0, z⟩) ?_
    exact (OrientedTangleDiagram.triangleTransfer_dart h a b c _).trans
      (OrientedTangleDiagram.flipTable_involutive _)
  | succ j =>
    have hn : ∀ v, D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨j.succ, w⟩ ≠
        D.slotOf (withActive (triangle h a b c) T) J ν hJ ⟨0, v⟩ := fun v e =>
      j.succ_ne_zero (congrArg Sigma.fst (D.slotOf_injective _ J ν hJ e))
    rw [Canon.LinkDiagram.SlidTriangle.isotopySlot]
    simp only [List.mem_cons, List.not_mem_nil, or_false, hl, he, hn, if_false]
    exact slideMove_frameTriangle D T J ν hJ J' ν' hJ' j.succ w

open Canon.LinkHomology (MarkedPoint)

/-- **The table with the bigon as a map of marked points.** -/
theorem map_bigonSlot_eq_actPoint
    (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    Sum.map (fun x => Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          ((frameTriangle D T J ν hJ J' ν' hJ').bigonSlot x)))
      (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') p =
    D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
      (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p := by
  rcases p with x | k
  · obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
    exact (congrArg Sum.inl (slide_bigonSlot D T J ν hJ J' ν' hJ' i w)).trans
      (D.actPoint_dartSlot (triangleTransfer h a b c) _ T J ν hJ J' ν' hJ' i w.1 w.2).symm
  · rfl

/-- **The table where the apex has the smoothing `1` as a map of marked points.** -/
theorem map_isotopySlot_eq_actPoint
    (p : MarkedPoint (firstRecord D T J ν hJ).linkCode.toUnorientedDiagram) :
    Sum.map (fun x => Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          ((frameTriangle D T J ν hJ J' ν' hJ').isotopySlot x)))
      (MovieStep.thirdCircle D T J ν hJ J' ν' hJ') p =
    D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
      (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p := by
  rcases p with x | k
  · obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive (triangle h a b c) T) J ν hJ x
    exact (congrArg Sum.inl (slide_isotopySlot D T J ν hJ J' ν' hJ' i w)).trans
      (D.actPoint_dartSlot (triangleTransfer h a b c) _ T J ν hJ J' ν' hJ' i w.1 w.2).symm
  · rfl

/-- The slide of the end of the first side. -/
theorem slide_edge_leave_zero :
    (Sum.inl (Prod.map (triangleCrossing D T J ν hJ J' ν' hJ') id
        ((firstRecord D T J ν hJ).linkCode.slideMove (frameTriangle D T J ν hJ J' ν' hJ').leave
          ((firstRecord D T J ν hJ).linkCode.edge
            ((frameTriangle D T J ν hJ J' ν' hJ').leave 0)))) :
      MarkedPoint (secondRecord D T J' ν' hJ').linkCode.toUnorientedDiagram) =
    D.holePoint (L := triangle' h a b c) T J' ν' hJ'
      (triangleFlip (frameEnd (heightBits h) 1)) := by
  rw [edge_leave_frameTriangle]
  refine congrArg Sum.inl ((slideMove_frameTriangle D T J ν hJ J' ν' hJ' 0 _).trans ?_)
  exact congrArg (fun z => D.slotOf (withActive (triangle' h a b c) T) J' ν' hJ' ⟨0, z⟩)
    (OrientedTangleDiagram.triangleTransfer_dart h a b c _)

end BarNatan.OrientedPlanarArcCode
