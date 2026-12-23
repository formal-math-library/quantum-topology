/-
The triangle at the apex in standard position as a triangle in the hole.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleLinks
import Canon.Bridge.Proofs.BarNatan.TriangleMirrorLinks
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexStates

/-!
# The named triangle in standard position

In either configuration the triangle named at the apex, brought into standard position, is a
triangle in the hole, so its states are those of the local states.  The states into which a state
of the retract is included are those of the inclusions in the hole.

## Main results

* `ClarkMorrisonWalker.isHoleTriangle_three`, `isHoleTriangle_mirrorThree`;
* `ClarkMorrisonWalker.IsHoleTriangle.includesTo_iff`, `.slidesTo_iff`: the targets.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (lastThreeCrossing)
open Triangle (corner apex heights)

namespace Triangle

variable (h : Equiv.Perm (Fin 3))

/-- A state of the retract changed at the two corners on the sliding strand. -/
theorem eq_straight_toggle {v w : Fin 3 → Bool} (hv : v = straightState h) :
    (∀ x, w x = if x = apex h then v x else !v x) ↔ w = triangleCircle (heights h) := by
  subst hv
  refine ⟨fun e => funext fun x => ?_, fun e x => ?_⟩
  · rw [e x]
    unfold straightState
    split_ifs <;> simp
  · rw [e]
    unfold straightState
    split_ifs <;> simp

/-- Changing both corners of the sliding strand leads out of the retract only from the straight
state, to the state with the circle. -/
theorem includesTo_iff (v w : Fin 3 → Bool) :
    IncludesTo h v w ↔
      w = v ∨ (v = straightState h ∧ ∀ x, w x = if x = apex h then v x else !v x) :=
  or_congr Iff.rfl (and_congr_right fun hv => (eq_straight_toggle h hv).symm)

/-- At the straight state exchanging the corners of the sliding strand gives the state with the
circle. -/
theorem straightState_comp_swap :
    straightState h ∘ Equiv.swap (corner h 0) (corner h 1) = triangleCircle (heights h) ∧
      triangleCircle (heights h) ∘ Equiv.swap (corner h 0) (corner h 1) = straightState h := by
  revert h
  decide

/-- The targets of the inclusion after the slide, by exchanging the corners. -/
theorem slidesTo_iff {v : Fin 3 → Bool} (hv : IsRetractState h v) (w : Fin 3 → Bool) :
    SlidesTo h v w ↔
      (∀ x, w x = v (Equiv.swap (corner h 0) (corner h 1) x)) ∨
        (v = straightState h ∧ ∀ x, w x =
          (fun y => if y = apex h then v y else !v y)
            (Equiv.swap (corner h 0) (corner h 1) x)) := by
  obtain ⟨e₁, e₂⟩ := straightState_comp_swap h
  unfold SlidesTo slideState
  rcases hv with hv | rfl
  · have hne : v ≠ straightState h := fun e => hv (by rw [e]; simp [straightState])
    rw [if_neg hv, swap_corner]
    simp only [hne, false_and, or_false, funext_iff, Function.comp_apply]
  · have ht : (fun y => if y = apex h then straightState h y else !straightState h y) =
        triangleCircle (heights h) := funext fun y => by
      unfold straightState
      split_ifs <;> simp
    rw [if_pos (by simp [straightState]), ht]
    simp only [true_and]
    rw [← funext_iff, ← funext_iff]
    exact or_comm.trans (or_congr (Eq.congr_right e₁.symm) (Eq.congr_right e₂.symm))

end Triangle

section General

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  (s : (D.composite (withActive L T) J ν hJ).State)

/-- A state changed at some crossings of the hole. -/
theorem exists_state_changed (p : Fin L.numCrossings → Bool) :
    ∃ u : (D.composite (withActive L T) J ν hJ).State, D.AgreeOutside T J ν hJ J ν hJ s u ∧
      ∀ x, pieceState (withActive L T) u 0 x =
        if p x then !pieceState (withActive L T) s 0 x else pieceState (withActive L T) s 0 x := by
  refine ⟨fun k => Sum.elim (fun x => if p x then !s k else s k) (fun _ => s k)
    (holeCrossing L T k), (agreeOutside_iff_forall D T J ν hJ J ν hJ s _).2 fun j y => ?_,
    fun x => ?_⟩
  · rw [holeCrossing_outsideIndex]
    rfl
  · show Sum.elim _ _ (holeCrossing L T (holeIndex D T J ν hJ x)) = _
    rw [holeCrossing_holeIndex]
    rfl

variable {L' : OrientedTangleDiagram s₀} {m' : ℕ}
  {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- States agreeing outside the hole with one state agree there with the same others. -/
theorem agreeOutside_congr_left {u : (D.composite (withActive L T) J ν hJ).State}
    (hsu : D.AgreeOutside T J ν hJ J ν hJ s u)
    (t : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.AgreeOutside T J ν hJ J' ν' hJ' u t ↔ D.AgreeOutside T J ν hJ J' ν' hJ' s t :=
  ⟨fun h j => (hsu j).trans (h j), fun h j => (hsu j).symm.trans (h j)⟩

end General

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
  (hσ : ∀ i, σ ((apexTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

include hσ in
theorem lastThreeCrossing_eq (i : Fin 3) :
    lastThreeCrossing h3 i = σ (holeCorner D T J ν hJ i) :=
  (hσ i).symm

/-- Positions against renumberings with the first two corners exchanged. -/
theorem val_slid_eq {n : ℕ} {α : Type*} [DecidableEq α] (f : α → Fin n) (hf : Function.Injective f)
    (g : α → Fin n) (w₀ w₁ : α) (hg : ∀ x, g x = Equiv.swap (f w₀) (f w₁) (f x)) (x : α) :
    (g (Equiv.swap w₀ w₁ x) : ℕ) = f x := by
  rw [hg, hf.swap_apply, Equiv.swap_apply_self]

include hσ in
theorem val_position (x : Fin (firstRecord D T J ν hJ).numCrossings) :
    (SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
      (D' := (secondRecord D T J' ν' hJ').linkCode) (e := triangleCrossing D T J ν hJ J' ν' hJ')
      σ h3 (triangleCrossing D T J ν hJ J' ν' hJ'
        (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) x)) : ℕ) = σ x :=
  val_slid_eq (fun y : Fin (firstRecord D T J ν hJ).numCrossings => σ y) σ.injective
    (fun y => SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
      (D' := (secondRecord D T J' ν' hJ').linkCode) (e := triangleCrossing D T J ν hJ J' ν' hJ')
      σ h3 (triangleCrossing D T J ν hJ J' ν' hJ' y))
    (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1)
    (fun y => (SlidTriangle.slidNumbering_apply σ h3 y).trans (by
      rw [lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ,
        lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ])) x

include hσ in
/-- **The first configuration.** -/
theorem isHoleTriangle_three (ha : triangleCircle (heights h) (apex h) = false) :
    IsHoleTriangle D T J ν hJ J' ν' hJ' σ
      (SlidTriangle.slidNumbering (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3)
      (Canon.ClarkMorrisonWalker.Triangle.ofThree
        ((apexTriangle D T J ν hJ J' ν' hJ').renumberedData (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_apexTriangle D T J ν hJ J' ν' hJ' ha))) where
  a_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 0
  b_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 1
  c_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 2
  isotopyAt_eq := by rw [ha]; rfl
  position_eq x := Fin.ext (val_position D T J ν hJ J' ν' hJ' σ h3 hσ x).symm

include hσ in
/-- **The second configuration.** -/
theorem isHoleTriangle_mirrorThree (ha : triangleCircle (heights h) (apex h) = true) :
    IsHoleTriangle D T J ν hJ J' ν' hJ' σ
      (SlidTriangle.slidNumbering (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3)
      (Canon.ClarkMorrisonWalker.Triangle.ofMirrorThree
        ((apexTriangle D T J ν hJ J' ν' hJ').mirrorThreeData (thirdCircle D T J ν hJ J' ν' hJ')
          (isPositive_triangleCrossing D T J ν hJ J' ν' hJ') σ h3 hσ
          (startsStandard_mirror_apexTriangle D T J ν hJ J' ν' hJ' ha))) where
  a_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 0
  b_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 1
  c_eq := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ 2
  isotopyAt_eq := by rw [ha]; rfl
  position_eq x := Fin.ext (val_position D T J ν hJ J' ν' hJ' σ h3 hσ x).symm

variable {D T J ν hJ J' ν' hJ'}
  {τ : Fin (secondRecord D T J' ν' hJ').linkCode.numCrossings ≃
    Fin (firstRecord D T J ν hJ).linkCode.numCrossings}
  {U : Canon.ClarkMorrisonWalker.Triangle ((firstRecord D T J ν hJ).linkCode.renumber σ)
    ((secondRecord D T J' ν' hJ').linkCode.renumber τ)}

/-- **The targets of the inclusion on the own side.** -/
theorem IsHoleTriangle.includesTo_iff (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ τ U)
    (s u : (firstRecord D T J ν hJ).State) :
    (u = s ∨ (U.IsStraight (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ)
        s)) ∧ (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) u)) =
        U.toggle (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)))) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        Triangle.IncludesTo h (pieceState (withActive (triangle h a b c) T) s 0) (pieceState
            (withActive (triangle h a b c) T) u 0) := by
  rw [hU.isStraight_iff, hU.eq_toggle_iff, Triangle.includesTo_iff]
  constructor
  · rintro (rfl | ⟨hs, hag, hx⟩)
    exacts [⟨fun _ => rfl, .inl rfl⟩, ⟨hag, .inr ⟨hs, hx⟩⟩]
  · rintro ⟨hag, he | ⟨hs, hx⟩⟩
    exacts [.inl (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ hag he.symm).symm,
      .inr ⟨hs, hag, hx⟩]

/-- The state with both corners of the sliding strand changed. -/
theorem exists_toggled (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ τ U)
    (s : (firstRecord D T J ν hJ).State) :
    ∃ u, D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
      (∀ x : Fin 3, (pieceState (withActive (triangle h a b c) T) u 0) x = if x = apex h then
          (pieceState (withActive (triangle h a b c) T) s 0) x else !(pieceState (withActive
          (triangle h a b c) T) s 0) x) ∧
      (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) u)) = U.toggle
          (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) := by
  obtain ⟨u, h₁, h₂⟩ := exists_state_changed D (L := triangle h a b c) T J ν hJ s
    (fun x : Fin 3 => decide (x ≠ apex h))
  have h₂' : ∀ x : Fin 3, (pieceState (withActive (triangle h a b c) T) u 0) x = if x = apex h then
      (pieceState (withActive (triangle h a b c) T) s 0) x else !(pieceState (withActive (triangle
      h a b c) T) s 0) x := fun x =>
    (h₂ x).trans (by by_cases e : x = apex h <;> simp [e])
  exact ⟨u, h₁, h₂', (hU.eq_toggle_iff s u).2 ⟨h₁, h₂'⟩⟩

/-- **The targets of the inclusion after the slide.** -/
theorem IsHoleTriangle.slidesTo_iff (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ τ U)
    (s : (firstRecord D T J ν hJ).State) (t : (secondRecord D T J' ν' hJ').State)
    (hs : U.InSummand (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)))
        :
    (((secondRecord D T J' ν' hJ').stateSet t).image τ = (Finset.image σ
        (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)).image U.position ∨
      (U.IsStraight (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) ∧
          ((secondRecord D T J' ν' hJ').stateSet t).image τ =
        (U.toggle (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ)
            s))).image U.position)) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        Triangle.SlidesTo h (pieceState (withActive (triangle h a b c) T) s 0) (pieceState
            (withActive (triangle' h a b c) T) t 0) := by
  obtain ⟨u, hsu, hx, hu⟩ := exists_toggled σ hU s
  rw [Triangle.slidesTo_iff h ((hU.inSummand_iff s).1 hs), hU.isStraight_iff,
    hU.eq_image_position_iff, ← hu, hU.eq_image_position_iff]
  constructor
  · rintro (⟨hag, hy⟩ | ⟨hst, hag, hy⟩)
    · exact ⟨hag, .inl hy⟩
    · exact ⟨(agreeOutside_congr_left D T J ν hJ s hsu t).1 hag,
        .inr ⟨hst, fun x => (hy x).trans (hx _)⟩⟩
  · rintro ⟨hag, hy | ⟨hst, hy⟩⟩
    · exact .inl ⟨hag, hy⟩
    · exact .inr ⟨hst, (agreeOutside_congr_left D T J ν hJ s hsu t).2 hag,
        fun x => (hy x).trans (hx _).symm⟩

end ClarkMorrisonWalker
