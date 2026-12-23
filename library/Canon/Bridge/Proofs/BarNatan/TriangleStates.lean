/-
The states of the standard form of a third move, read in the hole.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleSigns

/-!
# The states of a third move in a hole

A set of crossings of the renumbered codes of a third move that agrees with a state off the last
three crossings is the renamed set of a state exactly when this one agrees with the first outside
the hole and has the given smoothings at the corners.

## Main results

* `BarNatan.OrientedPlanarArcCode.agreeOutside_iff`, `eq_of_agreeOutside`: agreeing states;
* `BarNatan.OrientedPlanarArcCode.mem_image_numbering`, `mem_image_secondNumbering`: the corners;
* `BarNatan.OrientedPlanarArcCode.image_numbering_eq_iff`, `image_secondNumbering_eq_iff`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (triangle triangle' numCrossings_triangle frameCorner cornerPlace
  slidPlace place_facts)
open Canon.LinkHomology (lastThreeCrossing)

section Agree

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Agreement outside the hole, by the numbers of the crossings. -/
theorem agreeOutside_iff (hn : L.numCrossings = L'.numCrossings)
    (s : (D.composite (withActive L T) J ν hJ).State)
    (s' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.AgreeOutside T J ν hJ J' ν' hJ' s s' ↔
      ∀ (o : Fin (D.composite (withActive L T) J ν hJ).numCrossings)
        (o' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings),
        L.numCrossings ≤ (o : ℕ) → (o' : ℕ) = o → s o = s' o' := by
  constructor
  · intro hs o o' ho he
    obtain ⟨⟨i, c⟩, rfl⟩ :=
      (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings)).surjective o
    cases i using Fin.cases with
    | zero => exact absurd ho (Nat.not_le.2 ((D.val_holeCrossing T J ν hJ c).trans_lt c.isLt))
    | succ j =>
      have : o' = finSigmaFinEquiv (n := fun i => (withActive L' T i).numCrossings) ⟨j.succ, c⟩ :=
        Fin.ext (he.trans ((val_outside (L := L) T j c).trans
          ((congrArg (· + _) hn).trans (val_outside (L := L') T j c).symm)))
      subst this
      exact congrFun (hs j) c
  · intro hs j
    funext c
    exact hs _ _ ((Nat.le_add_right _ _).trans (val_outside (L := L) T j c).ge)
      ((val_outside (L := L') T j c).trans
        ((congrArg (· + _) hn.symm).trans (val_outside (L := L) T j c).symm))

/-- States of one composite that agree outside the hole and in it are equal. -/
theorem eq_of_agreeOutside {s u : (D.composite (withActive L T) J ν hJ).State}
    (h : D.AgreeOutside T J ν hJ J ν hJ s u)
    (h0 : pieceState (withActive L T) s 0 = pieceState (withActive L T) u 0) : s = u := by
  funext o
  obtain ⟨⟨i, c⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings)).surjective o
  cases i using Fin.cases with
  | zero => exact congrFun h0 c
  | succ j => exact congrFun (h j) c

end Agree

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
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

include hσ in
/-- The corners in the renamed set of a state of the first composite. -/
theorem mem_image_numbering (s : (firstRecord D T J ν hJ).State) (i : Fin 3) :
    lastThreeCrossing h3 i ∈ ((firstRecord D T J ν hJ).stateSet s).image σ ↔
      pieceState (withActive (triangle h a b c) T) s 0 (frameCorner (heightBits h) i) = true := by
  have e := numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ (frameCorner (heightBits h) i)
  rw [(place_facts _ (TriangleEntryValues.oddOver_cases h)).1 i] at e
  rw [← e]
  exact σ.injective.mem_finset_image.trans
    ((firstRecord D T J ν hJ).mem_stateSet (s := s)
      (c := D.holeCrossing (L := triangle h a b c) T J ν hJ (frameCorner (heightBits h) i)))

include hσ in
/-- The corners in the renamed set of a state of the second composite. -/
theorem mem_image_secondNumbering (t : (secondRecord D T J' ν' hJ').State) (i : Fin 3) :
    lastThreeCrossing h3 i ∈ ((secondRecord D T J' ν' hJ').stateSet t).image
        (secondNumbering D T J ν hJ J' ν' hJ' σ h3) ↔
      pieceState (withActive (triangle' h a b c) T) t 0
        (frameCorner (heightBits h) (Equiv.swap 0 1 i)) = true := by
  have e := slidNumbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
    (frameCorner (heightBits h) (Equiv.swap 0 1 i))
  rw [OrientedTangleDiagram.slidPlace,
    (place_facts _ (TriangleEntryValues.oddOver_cases h)).1, Equiv.swap_apply_self] at e
  rw [← e]
  exact (secondNumbering D T J ν hJ J' ν' hJ' σ h3).injective.mem_finset_image.trans
    ((secondRecord D T J' ν' hJ').mem_stateSet (s := t)
      (c := D.holeCrossing (L := triangle' h a b c) T J' ν' hJ'
        (frameCorner (heightBits h) (Equiv.swap 0 1 i))))

include hσ in
/-- Off the last three crossings stand those outside the hole. -/
theorem exists_outside_of_ne (z : Fin (firstRecord D T J ν hJ).linkCode.numCrossings)
    (hz : ∀ i, z ≠ lastThreeCrossing h3 i) :
    ∃ o : Fin (firstRecord D T J ν hJ).numCrossings, 3 ≤ (o : ℕ) ∧ σ o = z := by
  refine ⟨σ.symm z, Nat.not_lt.1 fun hlt => ?_, σ.apply_symm_apply z⟩
  have e : σ.symm z = D.holeCrossing (L := triangle h a b c) T J ν hJ ⟨_, hlt⟩ :=
    Fin.ext (D.val_holeCrossing (L := triangle h a b c) T J ν hJ ⟨_, hlt⟩).symm
  exact hz _ ((σ.apply_symm_apply z).symm.trans ((congrArg σ e).trans
    (numbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ _)))

include hσ in
/-- **A renamed set of a state of the first composite.** -/
theorem image_numbering_eq_iff (s u : (firstRecord D T J ν hJ).State)
    (S : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
    (hS : ∀ z, (∀ i, z ≠ lastThreeCrossing h3 i) →
      (z ∈ S ↔ z ∈ ((firstRecord D T J ν hJ).stateSet s).image σ)) :
    ((firstRecord D T J ν hJ).stateSet u).image σ = S ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        ∀ i, (pieceState (withActive (triangle h a b c) T) u 0 (frameCorner (heightBits h) i) =
          true ↔ lastThreeCrossing h3 i ∈ S) := by
  rw [D.agreeOutside_iff (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ rfl]
  have key : ∀ (v : (firstRecord D T J ν hJ).State)
      (o : Fin (firstRecord D T J ν hJ).numCrossings),
      σ o ∈ ((firstRecord D T J ν hJ).stateSet v).image σ ↔ v o = true := fun v o =>
    σ.injective.mem_finset_image.trans ((firstRecord D T J ν hJ).mem_stateSet (s := v) (c := o))
  constructor
  · rintro rfl
    refine ⟨fun o o' ho he => ?_, fun i =>
      (mem_image_numbering D T J ν hJ J' ν' hJ' σ h3 hσ u i).symm⟩
    obtain rfl : o' = o := Fin.ext he
    exact (Bool.eq_iff_iff.2 (((key u o').symm.trans (hS (σ o') fun i =>
      (numbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ o' ho i).ne)).trans (key s o'))).symm
  · rintro ⟨hout, hin⟩
    ext z
    by_cases hz : ∀ i, z ≠ lastThreeCrossing h3 i
    · obtain ⟨o, ho, rfl⟩ := exists_outside_of_ne D T J ν hJ J' ν' hJ' σ h3 hσ z hz
      exact (key u o).trans (((iff_of_eq (congrArg (· = true) (hout o o ho rfl))).symm.trans
        (key s o).symm).trans (hS _ hz).symm)
    · obtain ⟨i, rfl⟩ := not_forall.1 hz |>.imp fun _ => not_not.1
      exact (mem_image_numbering D T J ν hJ J' ν' hJ' σ h3 hσ u i).trans (hin i)

include hσ in
/-- **A renamed set of a state of the second composite.** -/
theorem image_secondNumbering_eq_iff (s : (firstRecord D T J ν hJ).State)
    (t : (secondRecord D T J' ν' hJ').State)
    (S : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
    (hS : ∀ z, (∀ i, z ≠ lastThreeCrossing h3 i) →
      (z ∈ S ↔ z ∈ ((firstRecord D T J ν hJ).stateSet s).image σ)) :
    ((secondRecord D T J' ν' hJ').stateSet t).image (secondNumbering D T J ν hJ J' ν' hJ' σ h3) =
        S ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        ∀ i, (pieceState (withActive (triangle' h a b c) T) t 0
          (frameCorner (heightBits h) (Equiv.swap 0 1 i)) = true ↔
            lastThreeCrossing h3 i ∈ S) := by
  rw [D.agreeOutside_iff (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
    (numCrossings_triangle h a b c)]
  have key : ∀ (o : Fin (firstRecord D T J ν hJ).numCrossings)
      (o' : Fin (secondRecord D T J' ν' hJ').numCrossings), 3 ≤ (o : ℕ) → (o' : ℕ) = o →
      (σ o ∈ ((firstRecord D T J ν hJ).stateSet s).image σ ↔ s o = true) ∧
      (σ o ∈ ((secondRecord D T J' ν' hJ').stateSet t).image
          (secondNumbering D T J ν hJ J' ν' hJ' σ h3) ↔ t o' = true) := fun o o' ho he => by
    refine ⟨σ.injective.mem_finset_image.trans
      ((firstRecord D T J ν hJ).mem_stateSet (s := s) (c := o)), ?_⟩
    rw [← show secondNumbering D T J ν hJ J' ν' hJ' σ h3 o' = σ o from
      Fin.ext (slidNumbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ o o' ho he)]
    exact (secondNumbering D T J ν hJ J' ν' hJ' σ h3).injective.mem_finset_image.trans
      ((secondRecord D T J' ν' hJ').mem_stateSet (s := t) (c := o'))
  constructor
  · rintro rfl
    refine ⟨fun o o' ho he => ?_, fun i =>
      (mem_image_secondNumbering D T J ν hJ J' ν' hJ' σ h3 hσ t i).symm⟩
    exact (Bool.eq_iff_iff.2 (((key o o' ho he).2.symm.trans (hS (σ o) fun i =>
      (numbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ o ho i).ne)).trans (key o o' ho he).1)).symm
  · rintro ⟨hout, hin⟩
    ext z
    by_cases hz : ∀ i, z ≠ lastThreeCrossing h3 i
    · obtain ⟨o, ho, rfl⟩ := exists_outside_of_ne D T J ν hJ J' ν' hJ' σ h3 hσ z hz
      have k := key o (triangleCrossing D T J ν hJ J' ν' hJ' o) ho
        (val_triangleCrossing D T J ν hJ J' ν' hJ' o ho)
      have e := hout o (triangleCrossing D T J ν hJ J' ν' hJ' o) ho
        (val_triangleCrossing D T J ν hJ J' ν' hJ' o ho)
      exact k.2.trans (((iff_of_eq (congrArg (· = true) e)).symm.trans k.1.symm).trans
        (hS _ hz).symm)
    · obtain ⟨i, rfl⟩ := not_forall.1 hz |>.imp fun _ => not_not.1
      exact (mem_image_secondNumbering D T J ν hJ J' ν' hJ' σ h3 hσ t i).trans (hin i)

end BarNatan.OrientedPlanarArcCode

end
