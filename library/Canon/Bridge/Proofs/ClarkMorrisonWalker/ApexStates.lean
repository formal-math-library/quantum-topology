/-
The states of a third move in standard position, read in the hole.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexFrame
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.OutsideMarks
import Canon.Bridge.Proofs.BarNatan.TriangleStates
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractForm
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# The states of a third move, in both forms

A triangle on renumbered codes of the two diagrams of a third move in a hole, with the apex as its
corner off the sliding strand, has as its states of the retract, its straight states, its normal
states and the targets of its inclusions those of the local states in the hole.

## Main definitions and results

* `ClarkMorrisonWalker.IsHoleTriangle`: such a triangle;
* `ClarkMorrisonWalker.IsHoleTriangle.inSummand_iff`, `.isStraight_iff`, `.isNormalState_iff`;
* `ClarkMorrisonWalker.IsHoleTriangle.eq_toggle_iff`, `.eq_image_position_iff`: the targets.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle')
open Triangle (corner apex heights)

namespace Triangle

variable (h : Equiv.Perm (Fin 3))

theorem corner_injective : Function.Injective (corner h) :=
  (frame_facts h).1

/-- The first corner is smoothed like the apex in the state with the circle, the second not. -/
theorem triangleCircle_corner :
    triangleCircle (heights h) (corner h 0) = triangleCircle (heights h) (apex h) ∧
      triangleCircle (heights h) (corner h 1) = !triangleCircle (heights h) (apex h) := by
  revert h
  decide

/-- The corners on the sliding strand are those next to the apex. -/
theorem swap_corner :
    Equiv.swap (apex h + 1) (apex h + 2) = Equiv.swap (corner h 0) (corner h 1) := by
  revert h
  decide

/-- A crossing is the apex or one of the other two corners. -/
theorem corner_cases (k : Fin 3) : k = apex h ∨ k = corner h 0 ∨ k = corner h 1 := by
  revert k h
  decide

/-- The states of the triangle are fixed by their values at the corners. -/
theorem funext_corner {v w : Fin 3 → Bool} (h₀ : v (corner h 0) = w (corner h 0))
    (h₁ : v (corner h 1) = w (corner h 1)) (h₂ : v (apex h) = w (apex h)) : v = w := by
  funext k
  rcases corner_cases h k with rfl | rfl | rfl
  exacts [h₂, h₀, h₁]

theorem apex_ne_corner : apex h ≠ corner h 0 ∧ apex h ≠ corner h 1 := by
  rw [← corner_two]
  exact ⟨fun e => absurd (corner_injective h e) (by decide),
    fun e => absurd (corner_injective h e) (by decide)⟩

end Triangle

section General

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (s : (D.composite (withActive L T) J ν hJ).State)
  (t : (D.composite (withActive L' T) J' ν' hJ').State)

/-- Agreement outside the hole, crossing by crossing. -/
theorem agreeOutside_iff_forall :
    D.AgreeOutside T J ν hJ J' ν' hJ' s t ↔
      ∀ j y, s (outsideIndex D T J ν hJ j y) = t (outsideIndex D T J' ν' hJ' j y) :=
  ⟨fun hs j y => congrFun (hs j) y, fun hs j => funext fun y => hs j y⟩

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
  (τ : Fin (secondRecord D T J' ν' hJ').linkCode.numCrossings ≃
    Fin (firstRecord D T J ν hJ).linkCode.numCrossings)

/-- The crossing in the hole before the move. -/
abbrev holeCorner (i : Fin 3) : Fin (firstRecord D T J ν hJ).numCrossings :=
  holeIndex D (L := triangle h a b c) T J ν hJ (corner h i)

/-- A triangle on the renumbered codes with the corners of the hole, the apex off the sliding
strand, that identifies crossings by position as the renumberings do up to exchanging the others. -/
structure IsHoleTriangle
    (U : Canon.ClarkMorrisonWalker.Triangle ((firstRecord D T J ν hJ).linkCode.renumber σ)
      ((secondRecord D T J' ν' hJ').linkCode.renumber τ)) : Prop where
  a_eq : U.a = σ (holeCorner D T J ν hJ 0)
  b_eq : U.b = σ (holeCorner D T J ν hJ 1)
  c_eq : U.c = σ (holeCorner D T J ν hJ 2)
  isotopyAt_eq : U.isotopyAt = !triangleCircle (heights h) (apex h)
  position_eq : ∀ x, U.position (σ x) = τ (triangleCrossing D T J ν hJ J' ν' hJ'
    (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) x))

variable {D T J ν hJ J' ν' hJ' σ τ}

theorem decide_mem_image_stateSet (s : (firstRecord D T J ν hJ).State)
    (k : Fin (firstRecord D T J ν hJ).numCrossings) :
    decide (σ k ∈ ((firstRecord D T J ν hJ).stateSet s).image σ) = s k := by
  rw [← congrFun ((firstRecord D T J ν hJ).decide_mem_stateSet s) k]
  exact decide_eq_decide.2 σ.injective.mem_finset_image

/-- The apex has the bit of a positive crossing at a crossing of sign one. -/
theorem isPositive_holeIndex (x : Fin 3) :
    (firstRecord D T J ν hJ).linkCode.isPositive (holeIndex D (L := triangle h a b c) T J ν hJ x) =
      decide ((triangle h a b c).sign x = 1) := by
  have hiff : ∀ s : (firstRecord D T J ν hJ).State,
      s (holeIndex D (L := triangle h a b c) T J ν hJ x) =
          (firstRecord D T J ν hJ).linkCode.isPositive
            (holeIndex D (L := triangle h a b c) T J ν hJ x) ↔
        s (holeIndex D (L := triangle h a b c) T J ν hJ x) =
          decide ((triangle h a b c).sign x = 1) := fun s => by
    refine Iff.trans ?_ (isDisorientedAt_hole_iff D (L := triangle h a b c) T J ν hJ s x)
    exact Iff.of_eq (congrArg (· = _)
      (congrFun ((firstRecord D T J ν hJ).decide_mem_stateSet s) _).symm)
  exact (hiff fun _ => (firstRecord D T J ν hJ).linkCode.isPositive _).1 rfl

variable {U : Canon.ClarkMorrisonWalker.Triangle ((firstRecord D T J ν hJ).linkCode.renumber σ)
  ((secondRecord D T J' ν' hJ').linkCode.renumber τ)}
  (hU : IsHoleTriangle D T J ν hJ J' ν' hJ' σ τ U)
  (s : (firstRecord D T J ν hJ).State)

include hU in
theorem IsHoleTriangle.bits :
    decide (U.a ∈ (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s))) =
        (pieceState (withActive (triangle h a b c) T) s 0) (corner h 0) ∧ decide (U.b ∈
        (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s))) = (pieceState
        (withActive (triangle h a b c) T) s 0) (corner h 1) ∧
      decide (U.c ∈ (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s))) =
          (pieceState (withActive (triangle h a b c) T) s 0) (apex h) := by
  rw [hU.a_eq, hU.b_eq, hU.c_eq, ← Triangle.corner_two h]
  exact ⟨decide_mem_image_stateSet s _, decide_mem_image_stateSet s _,
    decide_mem_image_stateSet s _⟩

include hU in
/-- The isotopy layer. -/
theorem IsHoleTriangle.inIsotopyLayer_iff :
    U.InIsotopyLayer (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) ↔
        Triangle.IsOrthogonal h (pieceState (withActive (triangle h a b c) T) s 0) := by
  unfold Canon.ClarkMorrisonWalker.Triangle.InIsotopyLayer Triangle.IsOrthogonal
  rw [(hU.bits s).2.2, hU.isotopyAt_eq]
  exact Bool.eq_not

include hU in
/-- The straight states. -/
theorem IsHoleTriangle.isStraight_iff : U.IsStraight (Finset.image σ
    (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) ↔ (pieceState (withActive
    (triangle h a b c) T) s 0) = Triangle.straightState h := by
  obtain ⟨h₀, h₁, h₂⟩ := hU.bits s
  obtain ⟨c₀, c₁⟩ := Triangle.triangleCircle_corner h
  obtain ⟨n₀, n₁⟩ := Triangle.apex_ne_corner h
  unfold Canon.ClarkMorrisonWalker.Triangle.IsStraight
  rw [h₀, h₁, h₂, hU.isotopyAt_eq, Bool.not_not]
  constructor
  · rintro ⟨e₂, e₀, e₁⟩
    refine Triangle.funext_corner h ?_ ?_ ?_ <;> unfold Triangle.straightState
    · rw [if_neg n₀.symm, e₀, c₀]
    · rw [if_neg n₁.symm, e₁, c₁, Bool.not_not]
    · rw [if_pos rfl, e₂]
  · intro e
    rw [e]
    unfold Triangle.straightState
    rw [if_pos rfl, if_neg n₀.symm, if_neg n₁.symm, c₀, c₁, Bool.not_not]
    exact ⟨rfl, rfl, rfl⟩

include hU in
/-- The states of the retract. -/
theorem IsHoleTriangle.inSummand_iff : U.InSummand (Finset.image σ (OrientedTangleDiagram.stateSet
    (firstRecord D T J ν hJ) s)) ↔ Triangle.IsRetractState h (pieceState (withActive (triangle h a
    b c) T) s 0) :=
  or_congr (hU.inIsotopyLayer_iff s) (hU.isStraight_iff s)

include hU in
/-- The sign at the corners off and on the sliding strand. -/
theorem IsHoleTriangle.isDisorientedLayer_iff :
    ((firstRecord D T J ν hJ).linkCode.renumber σ).isPositive U.c = U.isotopyAt ↔
      Triangle.IsDisorientedLayer h a b c := by
  rw [hU.c_eq, hU.isotopyAt_eq,
    show ((firstRecord D T J ν hJ).linkCode.renumber σ).isPositive
      (σ (holeCorner D T J ν hJ 2)) =
        (firstRecord D T J ν hJ).linkCode.isPositive (holeCorner D T J ν hJ 2) from
      ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ).isPositive_eq _,
    isPositive_holeIndex, Triangle.corner_two]
  exact eq_comm

/-- A corner is disoriented on the renumbered code as in the hole. -/
theorem isDisorientedAt_holeCorner_iff (i : Fin 3) :
    Canon.ClarkMorrisonWalker.IsDisorientedAt ((firstRecord D T J ν hJ).linkCode.renumber σ)
        (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) (σ (holeCorner
            D T J ν hJ i)) ↔
      (pieceState (withActive (triangle h a b c) T) s 0) (corner h i) = decide ((triangle h a b
          c).sign (corner h i) = 1) := by
  refine Iff.trans ?_ (isDisorientedAt_hole_iff D (L := triangle h a b c) T J ν hJ s _)
  exact Canon.ClarkMorrisonWalker.isDisorientedAt_crossing
    ((firstRecord D T J ν hJ).linkCode.renumberRelabelling σ)
    (fun _ => σ.injective.mem_finset_image) _

include hU in
/-- **The normal states.** -/
theorem IsHoleTriangle.isNormalState_iff :
    U.IsNormalState (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) ↔
        (pieceState (withActive (triangle h a b c) T) s 0) = Triangle.normalState h a b c := by
  obtain ⟨h₀, h₁, h₂⟩ := hU.bits s
  obtain ⟨n₀, n₁⟩ := Triangle.apex_ne_corner h
  have d₀ := isDisorientedAt_holeCorner_iff (σ := σ) s 0
  have d₁ := isDisorientedAt_holeCorner_iff (σ := σ) s 1
  rw [← hU.a_eq] at d₀
  rw [← hU.b_eq] at d₁
  have flip : ∀ (x : Fin 3), (¬(pieceState (withActive (triangle h a b c) T) s 0) x = decide
      ((triangle h a b c).sign x = 1)) ↔
      (pieceState (withActive (triangle h a b c) T) s 0) x = decide ((triangle h a b c).sign x ≠ 1)
          := fun x => by
    by_cases e : (triangle h a b c).sign x = 1 <;> simp [e]
  unfold Canon.ClarkMorrisonWalker.Triangle.IsNormalState
  rw [hU.inIsotopyLayer_iff, h₀, h₁, hU.isotopyAt_eq, Bool.not_not]
  simp only [← hU.isotopyAt_eq, hU.isDisorientedLayer_iff, d₀, d₁, flip]
  unfold Triangle.IsOrthogonal
  constructor
  · rintro ⟨e₂, hrest⟩
    refine Triangle.funext_corner h ?_ ?_ ?_ <;> unfold Triangle.normalState
    · rw [if_neg n₀.symm]
      split_ifs at hrest ⊢ <;> exact hrest.1
    · rw [if_neg n₁.symm]
      split_ifs at hrest ⊢ <;> exact hrest.2
    · rw [if_pos rfl]
      exact Bool.eq_not.2 e₂
  · intro e
    rw [e]
    unfold Triangle.normalState
    rw [if_pos rfl, if_neg n₀.symm, if_neg n₁.symm]
    exact ⟨Bool.eq_not.1 rfl, by split_ifs <;> exact ⟨rfl, rfl⟩⟩

/-- Equal renamed sets, crossing by crossing. -/
theorem image_eq_iff_forall {α β : Type*} [DecidableEq β] (f : α ≃ β) (A : Finset α)
    (C : Finset β) : C = A.image f ↔ ∀ x, f x ∈ C ↔ x ∈ A := by
  constructor
  · rintro rfl x
    exact f.injective.mem_finset_image
  · intro hx
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    exact (hx x).trans f.injective.mem_finset_image.symm

/-- Renamed sets after an exchange, crossing by crossing. -/
theorem image_image_eq_iff {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] (f : α ≃ β) (P : β ≃ γ)
    (g : δ ≃ γ) (e : α ≃ δ) (w : Equiv.Perm α) (hw : ∀ x, w (w x) = x)
    (hP : ∀ x, P (f x) = g (e (w x))) (A : Finset α) (C : Finset δ) :
    C.image g = (A.image f).image P ↔ ∀ k, e k ∈ C ↔ w k ∈ A := by
  rw [Finset.image_image]
  refine (image_eq_iff_forall (f.trans P) A _).trans ⟨fun hx k => ?_, fun hx x => ?_⟩
  · rw [← hx (w k), Equiv.trans_apply, hP, hw, g.injective.mem_finset_image]
  · rw [Equiv.trans_apply, hP, g.injective.mem_finset_image, hx, hw]

variable (u : (firstRecord D T J ν hJ).State) (t : (secondRecord D T J' ν' hJ').State)

theorem outsideIndex_ne_holeCorner (j : Fin d) (x : Fin (T j).numCrossings) (i : Fin 3) :
    outsideIndex D (L := triangle h a b c) T J ν hJ j x ≠ holeCorner D T J ν hJ i := fun e =>
  Fin.succ_ne_zero j (congrArg Sigma.fst (finSigmaFinEquiv.injective e))

/-- A crossing is in the hole or outside it. -/
theorem forall_crossing {P : Fin (firstRecord D T J ν hJ).numCrossings → Prop} :
    (∀ k, P k) ↔ (∀ x : Fin 3, P (holeIndex D (L := triangle h a b c) T J ν hJ x)) ∧
      ∀ j y, P (outsideIndex D (L := triangle h a b c) T J ν hJ j y) := by
  refine ⟨fun hP => ⟨fun _ => hP _, fun _ _ => hP _⟩, fun ⟨hh, ho⟩ k => ?_⟩
  obtain ⟨⟨i, x⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun i => (withActive (triangle h a b c) T i).numCrossings)).surjective k
  cases i using Fin.cases with
  | zero => exact hh x
  | succ j => exact ho j x

include hU in
/-- **The toggled state**: outside the same, at the two other corners changed. -/
theorem IsHoleTriangle.eq_toggle_iff :
    (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) u)) = U.toggle
        (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)) ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        ∀ x : Fin 3, (pieceState (withActive (triangle h a b c) T) u 0) x = if x = apex h then
            (pieceState (withActive (triangle h a b c) T) s 0) x else !(pieceState (withActive
            (triangle h a b c) T) s 0) x := by
  have key : ∀ k, σ k ∈ U.toggle (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J
      ν hJ) s)) ↔
      (if k = holeCorner D T J ν hJ 0 ∨ k = holeCorner D T J ν hJ 1 then !s k else s k) = true := by
    intro k
    unfold Canon.ClarkMorrisonWalker.Triangle.toggle
    rw [hU.a_eq, hU.b_eq, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
      σ.injective.eq_iff, σ.injective.eq_iff, σ.injective.mem_finset_image,
      OrientedTangleDiagram.mem_stateSet]
    split_ifs with hk <;> simp [hk]
  refine eq_comm.trans ((image_eq_iff_forall σ _ _).trans ?_)
  refine (forall_congr' fun k : Fin (firstRecord D T J ν hJ).numCrossings => (iff_congr (key k)
    ((firstRecord D T J ν hJ).mem_stateSet (s := u) (c := k))).trans
      Bool.eq_iff_iff.symm).trans ?_
  refine (forall_crossing (hJ := hJ)).trans
    (and_comm.trans (and_congr ?_ (forall_congr' fun x => ?_)))
  · refine ⟨fun hj j => funext fun y => ?_, fun hs j y => ?_⟩
    · refine Eq.trans ?_ (hj j y)
      rw [if_neg]
      · rfl
      · rintro (e | e) <;> exact outsideIndex_ne_holeCorner j y _ e
    · rw [if_neg]
      · exact congrFun (hs j) y
      · rintro (e | e) <;> exact outsideIndex_ne_holeCorner j y _ e
  · obtain ⟨n₀, n₁⟩ := Triangle.apex_ne_corner h
    have hc : ∀ i, holeIndex D (L := triangle h a b c) T J ν hJ x = holeCorner D T J ν hJ i ↔
        x = corner h i := fun i =>
      ⟨fun e => eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2, fun e => e ▸ rfl⟩
    simp only [hc]
    rcases Triangle.corner_cases h x with rfl | rfl | rfl
    · rw [if_neg (by rintro (e | e) <;> [exact n₀ e; exact n₁ e]), if_pos rfl]
      exact eq_comm
    · rw [if_pos (Or.inl rfl), if_neg n₀.symm]
      exact eq_comm
    · rw [if_pos (Or.inr rfl), if_neg n₁.symm]
      exact eq_comm

theorem triangleCrossing_outsideIndex (j : Fin d) (y : Fin (T j).numCrossings) :
    triangleCrossing D T J ν hJ J' ν' hJ'
        (outsideIndex D (L := triangle h a b c) T J ν hJ j y) =
      outsideIndex D (L := triangle' h a b c) T J' ν' hJ' j y :=
  actCrossingEquiv_apply T (OrientedTangleDiagram.numCrossings_triangle h a b c) j.succ y

theorem swap_holeCorner_outsideIndex (j : Fin d) (y : Fin (T j).numCrossings) :
    Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1)
        (outsideIndex D (L := triangle h a b c) T J ν hJ j y) =
      outsideIndex D (L := triangle h a b c) T J ν hJ j y :=
  Equiv.swap_apply_of_ne_of_ne (outsideIndex_ne_holeCorner j y 0)
    (outsideIndex_ne_holeCorner j y 1)

include hU in
/-- **The state at the positions**: outside the same, the two other corners exchanged. -/
theorem IsHoleTriangle.eq_image_position_iff :
    ((secondRecord D T J' ν' hJ').stateSet t).image τ =
        (Finset.image σ (OrientedTangleDiagram.stateSet (firstRecord D T J ν hJ) s)).image
            U.position ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        ∀ x : Fin 3, pieceState (withActive (triangle' h a b c) T) t 0 x =
          (pieceState (withActive (triangle h a b c) T) s 0) (Equiv.swap (corner h 0) (corner h 1)
              x) := by
  refine Iff.trans (image_image_eq_iff
    (α := Fin (firstRecord D T J ν hJ).linkCode.numCrossings)
    (β := Fin (firstRecord D T J ν hJ).linkCode.numCrossings)
    (γ := Fin (firstRecord D T J ν hJ).linkCode.numCrossings)
    (δ := Fin (secondRecord D T J' ν' hJ').linkCode.numCrossings) σ U.position τ
    (triangleCrossing D T J ν hJ J' ν' hJ')
    (Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1))
    (fun x => Equiv.swap_apply_self _ _ x) hU.position_eq
    ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)) ?_
  refine (forall_congr' fun k : Fin (firstRecord D T J ν hJ).numCrossings => (iff_congr
    ((secondRecord D T J' ν' hJ').mem_stateSet (s := t)
      (c := triangleCrossing D T J ν hJ J' ν' hJ' k))
    ((firstRecord D T J ν hJ).mem_stateSet (s := s)
      (c := Equiv.swap (holeCorner D T J ν hJ 0) (holeCorner D T J ν hJ 1) k))).trans
        Bool.eq_iff_iff.symm).trans ?_
  refine (forall_crossing (hJ := hJ)).trans
    (and_comm.trans (and_congr ?_ (forall_congr' fun x => ?_)))
  · exact (forall₂_congr fun j y => by
      rw [swap_holeCorner_outsideIndex, triangleCrossing_outsideIndex]
      exact eq_comm).trans (agreeOutside_iff_forall D T J ν hJ J' ν' hJ' s t).symm
  · rw [triangleCrossing_holeCrossing]
    refine Iff.of_eq (congrArg _ ?_)
    refine congrArg s ?_
    exact Function.Injective.swap_apply
      (f := fun y : Fin 3 => holeIndex D (L := triangle h a b c) T J ν hJ y)
      (fun i j e => eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective e)).2) _ _ x

end ClarkMorrisonWalker
