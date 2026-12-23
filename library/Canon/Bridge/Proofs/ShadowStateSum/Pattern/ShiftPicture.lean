/-
The shift of the four strands of a bundle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.CrossMove.Twist

/-!
# The shift

Two letters `H` on one bundle of four agree on the pairs of strands at their nodes.  The shift
between them moves the order on by one: the strand of the last column passes below the other three
to the first.  It is four nested arcs with the columns of the finger `1` exchanged three times, so
a picture in the used part of the nested arcs gives one in that of the shift.

The slots are numbered as in `Shapes`: the shift is `(3,5) (2,6) (1,7) (0,4)`, the nested arcs are
`(3,4) (2,5) (1,6) (0,7)`.

## Main definitions

* `Geometry.SimplicialComplex.ShadowPicture.shiftPattern`, `unshiftedPattern`: the two patterns;
* `Canon.CraneYetter.shiftTwist`: what the shift does to the coordinates at the finger `1`.

## Main results

* `Geometry.SimplicialComplex.ShadowPicture.exists_usedPicture_shift`: the picture;
* `Canon.CraneYetter.shiftTwist_slot`, `shiftTwist_of_ne`: the twist on the slots and off the
  bottom.
-/

open Set Function
open Canon.CraneYetter

noncomputable section

namespace Canon.CraneYetter

/-- The layers of the columns as the strand below has passed none, one or two of the others. -/
def shiftLayer : Fin 3 → Fin 4 → ℤ :=
  ![![2, -1, 1, 0], ![2, 1, -1, 0], ![2, 1, 0, -1]]

theorem isSplitPair_shiftLayer (p : Fin 3) : IsSplitPair p (shiftLayer p) := by
  revert p; decide

/-- The shift as three exchanges. -/
def shiftMove : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (crossMove (isSplitPair_shiftLayer 2)).trans
    ((crossMove (isSplitPair_shiftLayer 1)).trans (crossMove (isSplitPair_shiftLayer 0)))

/-- The shift in the coordinates along the finger `1`. -/
def shiftTwist : ℂ × ℝ → ℂ × ℝ :=
  pairTwist (isSplitPair_shiftLayer 0) ∘ pairTwist (isSplitPair_shiftLayer 1) ∘
    pairTwist (isSplitPair_shiftLayer 2)

theorem continuous_shiftTwist : Continuous shiftTwist :=
  (continuous_pairTwist _).comp ((continuous_pairTwist _).comp (continuous_pairTwist _))

/-- The twist is a bijection of the boundary of the cone. -/
theorem bijOn_shiftTwist :
    BijOn shiftTwist (coneBoundaryModel false) (coneBoundaryModel false) :=
  (bijOn_pairTwist _).comp ((bijOn_pairTwist _).comp (bijOn_pairTwist _))

/-- Off the bottom of the cone the twist fixes its boundary. -/
theorem shiftTwist_of_ne {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) (h : x.2 ≠ -1) :
    shiftTwist x = x := by
  simp only [shiftTwist, comp_apply, pairTwist_of_ne _ hx h]

private theorem swaps_eq_add_one (m : Fin 4) :
    Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ (0 : Fin 3))
      (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ (1 : Fin 3))
        (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) m)) = m + 1 := by
  revert m; decide

/-- The twist translates the disc of a slot onto that of the next one, of the last onto the
first. -/
theorem shiftTwist_slot (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    shiftTwist (⟨40 / 3 * ((strandPlace m).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace m).2 + tubeRadius * e.im)⟩, -1) =
      (⟨40 / 3 * ((strandPlace (m + 1)).1 + tubeRadius * e.re),
        40 / 3 * ((strandPlace (m + 1)).2 + tubeRadius * e.im)⟩, -1) := by
  simp only [shiftTwist, comp_apply]
  rw [pairTwist_slot _ _ he, pairTwist_slot _ _ he, pairTwist_slot _ _ he, swaps_eq_add_one]

/-- A staple from the left of the finger `1` into one of its columns. -/
def Staple.intoColumn (S : Staple) (hS : S.start ≤ 1) (m : Fin 4) : Staple where
  start := S.start
  right := true
  width := 16 + (strandPlace m).1 - S.start
  depth := S.depth
  first := S.first
  last := (strandPlace m).2
  layer := S.layer
  two_le_width := by linarith [(abs_le.1 (abs_strandPlace_le m).1).1]
  three_le_depth := S.three_le_depth

theorem Staple.endsInColumn_intoColumn (S : Staple) (hS : S.start ≤ 1) (m : Fin 4) :
    (S.intoColumn hS m).EndsInColumn m S.layer :=
  ⟨rfl, hS, by simp [Staple.intoColumn, Staple.finish, sideSign], rfl, rfl⟩

end Canon.CraneYetter

namespace Geometry.SimplicialComplex.ShadowPicture

/-- The shift: the strand of the last column passes below the other three to the first. -/
def shiftPattern : BlockPattern where
  endAt j e := slotAt (cond e (![5, 6, 7, 4, 19, 18, 13, 12, 17, 16] j)
    (![3, 2, 1, 0, 8, 9, 10, 11, 14, 15] j))
  rank := ![0, 1, 2, 3, 3, 2, 1, 0, 1, 0]
  layer := ![2, 1, 0, -1, 0, 0, 0, 0, 0, 0]
  bijective_endAt := by decide
  finger_ne := by decide
  rank_le := by decide
  abs_layer_le := by decide
  apart := by decide

/-- Four nested arcs in the layers of the shift. -/
def unshiftedPattern : BlockPattern where
  endAt j e := slotAt (cond e (![4, 5, 6, 7, 19, 18, 13, 12, 17, 16] j)
    (![3, 2, 1, 0, 8, 9, 10, 11, 14, 15] j))
  rank := shiftPattern.rank
  layer := shiftPattern.layer
  bijective_endAt := by decide
  finger_ne := by decide
  rank_le := by decide
  abs_layer_le := by decide
  apart := by decide

theorem isPlanarOn_unshiftedPattern : unshiftedPattern.IsPlanarOn {j | j < 4} := by
  simp only [BlockPattern.IsPlanarOn, Set.mem_ofPred_eq]; decide

private theorem shift_table (j : Fin 10) (hj : j < 4) :
    ∃ m : Fin 4, (unshiftedPattern.endAt j true = (1, m) ∧ shiftPattern.endAt j true = (1, m + 1)) ∧
      (shiftPattern.endAt j false = unshiftedPattern.endAt j false ∧
        (unshiftedPattern.endAt j false).1 = 0) ∧
      (unshiftedPattern.layer j = shiftLayer 2 m ∧
        shiftLayer 1 (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) m) =
          shiftLayer 2 m ∧
        shiftLayer 0 (Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ (1 : Fin 3))
          (Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) m)) = shiftLayer 2 m) := by
  revert hj j; decide

/-- **The picture of a shift**: from one of four nested arcs in its layers, whatever the
directions, by a motion of the sphere fixed far from the finger `1` and above the cones. -/
theorem exists_usedPicture_shift {b : Fin 10 → Bool} {K : Set (Fin 5)} {J : Set (Fin 10)}
    (hJ : ∀ j ∈ J, j < 4) {X : Type*} [TopologicalSpace X] {R : Set X}
    {face : Fin 5 → Set X} {faceCoord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle}
    (P : UsedPicture (unshiftedPattern.turn b).arcs K J R face faceCoord rim angle) :
    ∃ (P' : UsedPicture (shiftPattern.turn b).arcs K J R face
        (Function.update faceCoord 1 fun y => shiftTwist (faceCoord 1 y)) rim angle)
      (T : Canon.SphereThree ≃ₜ Canon.SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧
      T Canon.SphereThree.northPole = Canon.SphereThree.northPole ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), 9 ≤ |q 2| ∨ 24 ≤ q 1 →
          T (Canon.toSphereThree q) = Canon.toSphereThree q) ∧
        ∀ j ∈ J, ∃ σ : ℝ → ℝ, ∀ s e, ‖e‖ ≤ 1 →
          ribbonTube ((unshiftedPattern.turn b).arcs.arc j) (s, e) 1 ≤ 383 / 16 →
            T (Canon.toSphereThree (ribbonTube ((unshiftedPattern.turn b).arcs.arc j) (s, e))) =
              Canon.toSphereThree (ribbonTube ((shiftPattern.turn b).arcs.arc j) (σ s, e)) := by
  refine exists_usedPicture_move shiftMove (fun w hw => ?_) (fun k => ?_) (fun x => ?_)
    (fun j hj => ?_) P
  · simp only [shiftMove, Homeomorph.trans_apply, (crossMove_keeps _).1 w hw]
  · have h := fun p => (crossMove_keeps (isSplitPair_shiftLayer p)).2 k
    have e : ∀ U, shiftMove '' U = crossMove (isSplitPair_shiftLayer 0) ''
        (crossMove (isSplitPair_shiftLayer 1) '' (crossMove (isSplitPair_shiftLayer 2) '' U)) :=
      fun U => by simp only [image_image]; rfl
    rw [e, e, (h 2).1, (h 1).1, (h 0).1, (h 2).2, (h 1).2, (h 0).2]
    exact ⟨rfl, rfl⟩
  · simp only [shiftTwist, comp_apply, fingerPoint_pairTwist, shiftMove, Homeomorph.trans_apply]
  obtain ⟨m, ⟨hu1, hs1⟩, ⟨hs0, hu0⟩, hl2, hl1, hl0⟩ := shift_table j (hJ j hj)
  set S := unshiftedPattern.staple j with hS
  have hU := endsInColumn_staple _ hu0 hu1
  have hT := endsInColumn_staple shiftPattern (j := j) (by rw [hs0, hu0]) hs1
  rw [show shiftPattern.layer j = unshiftedPattern.layer j from rfl, hl2] at hT
  rw [hl2] at hU
  have hlay : S.layer = shiftLayer 2 m := hU.layer_eq
  set m₁ := Equiv.swap (Fin.castSucc (2 : Fin 3)) (Fin.succ (2 : Fin 3)) m with hm₁
  set m₂ := Equiv.swap (Fin.castSucc (1 : Fin 3)) (Fin.succ (1 : Fin 3)) m₁ with hm₂
  have h₁ := S.endsInColumn_intoColumn hU.start_le m₁
  have h₂ := S.endsInColumn_intoColumn hU.start_le m₂
  rw [hlay] at h₁ h₂
  have s₁ := shiftsOnto_crossMove (isSplitPair_shiftLayer 2) hU h₁ rfl rfl rfl
  have s₂ := shiftsOnto_crossMove (isSplitPair_shiftLayer 1) (S := S.intoColumn hU.start_le m₁)
    (S' := S.intoColumn hU.start_le m₂) (m := m₁) (by rw [hl1]; exact h₁) (by rw [hl1]; exact h₂)
    rfl rfl rfl
  have hm₃ : Equiv.swap (Fin.castSucc (0 : Fin 3)) (Fin.succ (0 : Fin 3)) m₂ = m + 1 := by
    rw [hm₂, hm₁]; exact swaps_eq_add_one m
  have s₃ := shiftsOnto_crossMove (isSplitPair_shiftLayer 0) (S := S.intoColumn hU.start_le m₂)
    (S' := shiftPattern.staple j) (m := m₂) (by rw [hl0]; exact h₂)
    (by rw [hl0, hm₃]; exact hT) (by simp [S, BlockPattern.staple, Staple.intoColumn, hs0]) rfl
    (by simp [S, BlockPattern.staple, Staple.intoColumn, hs0])
  exact (s₁.comp s₂).comp s₃

end Geometry.SimplicialComplex.ShadowPicture

end
