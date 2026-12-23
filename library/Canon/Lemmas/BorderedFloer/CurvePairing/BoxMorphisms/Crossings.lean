/-
The crossings and the inner places of the subdivision.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Generators

/-!
# Crossings in the subdivision

The places of the subdivision are the crossings and the inner places, which the differential joins
in pairs.  The three partial maps below form a contraction of the differential onto the crossings.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.toPlace`: the place of a crossing.
* `BorderedFloer.CurvePairing.ArcSystem.ofPlace`: the crossing of a place.
* `BorderedFloer.CurvePairing.ArcSystem.pointLift`: the inverse of the differential.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The middle side of a crossing. -/
def middleSide (i : B.Pos) : Fin 4 :=
  if B.idem i = 0 then 2 else 1

/-- The end of an arc at the middle side of a crossing. -/
def middleEnd (i : B.Pos) : B.Arc × Bool :=
  B.endpoint.symm (B.endWith i (B.middleSide i))

/-- The middle end lies at the middle side. -/
theorem endSideAt_middleEnd (i : B.Pos) : B.endSideAt (B.middleEnd i) = B.middleSide i := by
  rw [middleEnd, endSideAt, Equiv.apply_symm_apply]
  refine B.side_endWith ?_
  rw [middleSide]
  generalize B.idem i = z
  revert z; decide

/-- The middle side is one of the two middle sides. -/
theorem middleSide_cases (i : B.Pos) : B.middleSide i = 1 ∨ B.middleSide i = 2 := by
  rw [middleSide]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The place of a crossing. -/
def toPlace (i : B.Pos) : Edge B.Cut n :=
  B.pointEdge (B.middleEnd i).1 (B.endWeight (B.middleEnd i)) 1

/-- The end of an arc at the middle side of the crossing at a place, if there is one. -/
def placeEnd (x : B.Cut) : Option (B.Arc × Bool) :=
  if x.1.2 = 0 then if B.endSideAt (x.1.1, false) = 2 then some (x.1.1, false) else none
  else if x.1.2 = 1 then if B.endSideAt (x.1.1, false) = 1 then some (x.1.1, false) else none
  else if x.1.2 = 2 then if B.endSideAt (x.1.1, true) = 2 then some (x.1.1, true) else none
  else if B.endSideAt (x.1.1, true) = 1 then some (x.1.1, true) else none

/-- The crossing of a place. -/
def ofPlace (x : B.Cut) : Edge B.Pos n :=
  (B.placeEnd x).map fun e => ((B.endpoint e).1, 1)

/-- The inverse of the differential. -/
def pointLift (x : B.Cut) : Edge B.Cut n :=
  if 2 ≤ x.1.2 then B.pointEdge x.1.1 (x.1.2 + 2) 1 else none

/-- A crossing has a place, which leads back to it. -/
theorem toPlace_ofPlace (i : B.Pos) :
    ∃ x : B.Cut, B.toPlace i = some (x, 1) ∧ B.ofPlace x = some (i, 1) := by
  have hs := B.endSideAt_middleEnd i
  have hi : (B.endpoint (B.middleEnd i)).1 = i := by rw [middleEnd, Equiv.apply_symm_apply]; rfl
  rcases hm : B.middleEnd i with ⟨p, y⟩
  rw [hm] at hs hi
  rw [toPlace, hm]
  have hlt := B.endSideAt_lt p
  have hp : B.IsPoint p (B.endWeight (p, y)) := by
    rcases B.middleSide_cases i with hk | hk <;> rw [hk] at hs <;> cases y <;>
      rw [hs] at hlt <;> simp only [IsPoint, endWeight, hs, Bool.false_eq_true, if_false, if_true]
    · revert hlt; generalize B.endSideAt (p, true) = b; revert b; decide
    · revert hlt; generalize B.endSideAt (p, false) = a; revert a; decide
    · revert hlt; generalize B.endSideAt (p, true) = b; revert b; decide
    · revert hlt; generalize B.endSideAt (p, false) = a; revert a; decide
  refine ⟨⟨(p, B.endWeight (p, y)), hp⟩, B.pointEdge_of_isPoint hp 1, ?_⟩
  rcases B.middleSide_cases i with hk | hk <;> rw [hk] at hs <;> cases y
  · have hw : B.endWeight (p, false) = 1 := by simp only [endWeight, hs]; decide
    simp only [ofPlace, placeEnd, hw, hs]
    simp [hi]
  · have hw : B.endWeight (p, true) = 3 := by simp only [endWeight, hs]; decide
    simp only [ofPlace, placeEnd, hw, hs]
    simp [hi]
  · have hw : B.endWeight (p, false) = 0 := by simp only [endWeight, hs]; decide
    simp only [ofPlace, placeEnd, hw, hs]
    simp [hi]
  · have hw : B.endWeight (p, true) = 2 := by simp only [endWeight, hs]; decide
    simp only [ofPlace, placeEnd, hw, hs]
    simp [hi]

set_option synthInstance.maxSize 256 in
/-- The three cases of a place: an inner place before an arrow, one after an arrow, a crossing. -/
theorem place_cases (x : B.Cut) :
    (∃ y, B.pointStep x = some (y, 1) ∧ B.pointLift y = some (x, 1) ∧ B.pointLift x = none ∧
        B.ofPlace x = none) ∨
      (∃ y, B.pointLift x = some (y, 1) ∧ B.pointStep y = some (x, 1) ∧ B.pointStep x = none ∧
        B.ofPlace x = none) ∨
      (∃ i, B.ofPlace x = some (i, 1) ∧ B.toPlace i = some (x, 1) ∧ B.pointStep x = none ∧
        B.pointLift x = none) := by
  obtain ⟨⟨p, w⟩, hw⟩ := x
  replace hw : B.IsPoint p w := hw
  have hlt := B.endSideAt_lt p
  have mid : ∀ (y : Bool), B.endSideAt (p, y) = 1 ∨ B.endSideAt (p, y) = 2 →
      B.middleEnd (B.endpoint (p, y)).1 = (p, y) := fun y hy => by
    have hk : B.middleSide (B.endpoint (p, y)).1 = B.endSideAt (p, y) := by
      rw [middleSide, ← B.sideIdem_side _ (B.endpoint (p, y)).2, Prod.mk.eta]
      show (if sideIdem (B.endSideAt (p, y)) = 0 then (2 : Fin 4) else 1) = _
      rcases hy with h | h <;> rw [h] <;> decide
    rw [middleEnd, hk]
    exact B.hop_self rfl
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hcases w with rfl | rfl | rfl | rfl
  · have hb : B.endSideAt (p, true) = 3 := by
      have : weightSegment 0 < B.endSideAt (p, true) := hw.2
      revert this; generalize B.endSideAt (p, true) = b; revert b; decide
    by_cases ha : B.endSideAt (p, false) = 2
    · refine Or.inr (Or.inr ⟨(B.endpoint (p, false)).1, ?_, ?_, ?_, ?_⟩)
      · simp [ofPlace, placeEnd, ha]
      · rw [toPlace, mid false (Or.inr ha)]
        simp [endWeight, ha, B.pointEdge_of_isPoint hw]
      · simp [pointStep, pointEdge, IsPoint, ha, weightSegment]
      · simp [pointLift]
    · have h2 : B.IsPoint p 2 := (by
        simp only [IsPoint]
        rw [hb] at hlt ⊢; revert hlt ha; generalize B.endSideAt (p, false) = a; revert a; decide)
      refine Or.inl ⟨⟨(p, 2), h2⟩, ?_, ?_, ?_, ?_⟩
      · simp [pointStep, B.pointEdge_of_isPoint h2]
      · simp [pointLift, B.pointEdge_of_isPoint hw]
      · simp [pointLift]
      · simp [ofPlace, placeEnd, ha]
  · by_cases ha : B.endSideAt (p, false) = 1
    · refine Or.inr (Or.inr ⟨(B.endpoint (p, false)).1, ?_, ?_, ?_, ?_⟩)
      · simp [ofPlace, placeEnd, ha]
      · rw [toPlace, mid false (Or.inl ha)]
        simp [endWeight, ha, B.pointEdge_of_isPoint hw]
      · simp [pointStep, pointEdge, IsPoint, ha, weightSegment]
      · simp [pointLift]
    · have h3 : B.IsPoint p 3 := (by
        simp only [IsPoint]
        obtain ⟨h₁, h₂⟩ := hw
        revert hlt ha h₁ h₂
        generalize B.endSideAt (p, false) = a
        generalize B.endSideAt (p, true) = b
        revert a b; decide)
      refine Or.inl ⟨⟨(p, 3), h3⟩, ?_, ?_, ?_, ?_⟩
      · simp [pointStep, B.pointEdge_of_isPoint h3]
      · simp [pointLift, B.pointEdge_of_isPoint hw]
      · simp [pointLift]
      · simp [ofPlace, placeEnd, ha]
  · by_cases hb : B.endSideAt (p, true) = 2
    · refine Or.inr (Or.inr ⟨(B.endpoint (p, true)).1, ?_, ?_, ?_, ?_⟩)
      · simp [ofPlace, placeEnd, hb]
      · rw [toPlace, mid true (Or.inr hb),
          show B.endWeight (p, true) = 2 by simp only [endWeight, hb]; decide]
        exact B.pointEdge_of_isPoint hw 1
      · simp [pointStep]
      · simp [pointLift, pointEdge, IsPoint, hb, weightSegment]
    · have h0 : B.IsPoint p 0 := (by
        simp only [IsPoint]
        obtain ⟨h₁, h₂⟩ := hw
        revert hlt hb h₁ h₂
        generalize B.endSideAt (p, false) = a
        generalize B.endSideAt (p, true) = b
        revert a b; decide)
      refine Or.inr (Or.inl ⟨⟨(p, 0), h0⟩, ?_, ?_, ?_, ?_⟩)
      · simp [pointLift, B.pointEdge_of_isPoint h0]
      · simp [pointStep, B.pointEdge_of_isPoint hw]
      · simp [pointStep]
      · simp [ofPlace, placeEnd, hb]
  · by_cases hb : B.endSideAt (p, true) = 1
    · refine Or.inr (Or.inr ⟨(B.endpoint (p, true)).1, ?_, ?_, ?_, ?_⟩)
      · simp [ofPlace, placeEnd, hb]
      · rw [toPlace, mid true (Or.inl hb),
          show B.endWeight (p, true) = 3 by simp only [endWeight, hb]; decide]
        exact B.pointEdge_of_isPoint hw 1
      · simp [pointStep]
      · simp [pointLift, pointEdge, IsPoint, hb, weightSegment]
    · have h1 : B.IsPoint p 1 := (by
        simp only [IsPoint]
        obtain ⟨h₁, h₂⟩ := hw
        revert hlt hb h₁ h₂
        generalize B.endSideAt (p, false) = a
        generalize B.endSideAt (p, true) = b
        revert a b; decide)
      refine Or.inr (Or.inl ⟨⟨(p, 1), h1⟩, ?_, ?_, ?_, ?_⟩)
      · simp [pointLift, B.pointEdge_of_isPoint h1]
      · simp [pointStep, B.pointEdge_of_isPoint hw]
      · simp [pointStep]
      · simp [ofPlace, placeEnd, hb]

/-- The matrix of the identity. -/
theorem edgeMatrix_some {X : Type*} [DecidableEq X] :
    edgeMatrix (n := n) (fun x : X => some (x, 1)) = 1 := by
  ext ⟨x, c⟩ ⟨y, c'⟩
  rw [edgeMatrix_apply, Edge.row_some]
  by_cases h : y = x
  · subst h; simp [Matrix.one_apply]
  · simp [h, Ne.symm h]

/-- The crossings are a retract of the places. -/
theorem toPlace_mul_ofPlace : edgeMatrix B.toPlace * edgeMatrix B.ofPlace = 1 := by
  rw [edgeMatrix_mul, ← edgeMatrix_some]
  congr 1
  funext i
  obtain ⟨x, h₁, h₂⟩ := B.toPlace_ofPlace i
  simp [h₁, h₂]

/-- The inverse of the differential contracts the inner places. -/
theorem ofPlace_mul_toPlace :
    edgeMatrix B.ofPlace * edgeMatrix B.toPlace =
      1 + edgeMatrix B.pointStep * edgeMatrix B.pointLift +
        edgeMatrix B.pointLift * edgeMatrix B.pointStep := by
  rw [edgeMatrix_mul, edgeMatrix_mul, edgeMatrix_mul, ← edgeMatrix_some]
  ext ⟨x, c⟩ y
  simp only [Matrix.add_apply, edgeMatrix_apply]
  rcases B.place_cases x with ⟨z, h₁, h₂, h₃, h₄⟩ | ⟨z, h₁, h₂, h₃, h₄⟩ | ⟨z, h₁, h₂, h₃, h₄⟩
  · simp [h₁, h₂, h₃, h₄, CharTwo.add_self_eq_zero]
  · simp [h₁, h₂, h₃, h₄, CharTwo.add_self_eq_zero]
  · simp [h₁, h₂, h₃, h₄]

/-- The products of the contraction that vanish. -/
theorem contraction_zero :
    edgeMatrix B.toPlace * edgeMatrix B.pointStep = 0 ∧
      edgeMatrix B.toPlace * edgeMatrix B.pointLift = 0 ∧
      edgeMatrix B.pointStep * edgeMatrix B.ofPlace = 0 ∧
      edgeMatrix B.pointLift * edgeMatrix B.ofPlace = 0 ∧
      edgeMatrix B.pointLift * edgeMatrix B.pointLift = 0 := by
  refine ⟨edgeMatrix_mul_eq_zero ?_, edgeMatrix_mul_eq_zero ?_, edgeMatrix_mul_eq_zero ?_,
    edgeMatrix_mul_eq_zero ?_, edgeMatrix_mul_eq_zero ?_⟩ <;> intro x y M h
  · obtain ⟨z, h₁, h₂⟩ := B.toPlace_ofPlace x
    obtain rfl : z = y := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h))
    rcases B.place_cases z with ⟨u, _, _, _, h₄⟩ | ⟨u, _, _, h₃, _⟩ | ⟨u, _, _, h₃, _⟩
    exacts [absurd (h₄.symm.trans h₂) (by simp), h₃, h₃]
  · obtain ⟨z, h₁, h₂⟩ := B.toPlace_ofPlace x
    obtain rfl : z = y := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h))
    rcases B.place_cases z with ⟨u, _, _, h₃, _⟩ | ⟨u, _, _, _, h₄⟩ | ⟨u, _, _, _, h₄⟩
    exacts [h₃, absurd (h₄.symm.trans h₂) (by simp), h₄]
  · rcases B.place_cases x with ⟨u, h₁, h₂, _, _⟩ | ⟨u, _, _, h₃, _⟩ | ⟨u, _, _, h₃, _⟩
    · obtain rfl : u = y := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h))
      rcases B.place_cases u with ⟨v, _, _, _, h₄⟩ | ⟨v, _, _, _, h₄⟩ | ⟨v, _, _, _, h₄⟩
      exacts [h₄, h₄, absurd (h₄.symm.trans h₂) (by simp)]
    all_goals exact absurd (h₃.symm.trans h) (by simp)
  · rcases B.place_cases x with ⟨u, _, _, h₃, _⟩ | ⟨u, h₁, h₂, _, _⟩ | ⟨u, _, _, _, h₄⟩
    · exact absurd (h₃.symm.trans h) (by simp)
    · obtain rfl : u = y := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h))
      rcases B.place_cases u with ⟨v, _, _, _, h₄⟩ | ⟨v, _, _, _, h₄⟩ | ⟨v, _, _, h₃, _⟩
      exacts [h₄, h₄, absurd (h₃.symm.trans h₂) (by simp)]
    · exact absurd (h₄.symm.trans h) (by simp)
  · rcases B.place_cases x with ⟨u, _, _, h₃, _⟩ | ⟨u, h₁, h₂, _, _⟩ | ⟨u, _, _, _, h₄⟩
    · exact absurd (h₃.symm.trans h) (by simp)
    · obtain rfl : u = y := congrArg Prod.fst (Option.some.inj (h₁.symm.trans h))
      rcases B.place_cases u with ⟨v, _, _, h₃, _⟩ | ⟨v, _, _, h₃, _⟩ | ⟨v, _, _, _, h₄⟩
      exacts [h₃, absurd (h₃.symm.trans h₂) (by simp), h₄]
    · exact absurd (h₄.symm.trans h) (by simp)

/-- The contraction and the chords. -/
theorem contraction_act :
    edgeMatrix B.pointStep₁ * edgeMatrix B.pointLift = 0 ∧
      edgeMatrix B.pointLift * edgeMatrix B.pointStep₃ = 0 ∧
      edgeMatrix B.pointStep₁ * (edgeMatrix B.ofPlace * edgeMatrix B.toPlace) =
        edgeMatrix B.pointStep₁ ∧
      edgeMatrix B.ofPlace * edgeMatrix B.toPlace * edgeMatrix B.pointStep₃ =
        edgeMatrix B.pointStep₃ := by
  have h₁ : edgeMatrix B.pointStep₁ * edgeMatrix B.pointLift = 0 :=
    edgeMatrix_mul_eq_zero fun x y M h => by
      obtain ⟨-, hy⟩ := B.pointStep₁_eq_some h
      rw [pointLift]
      rcases hy with ⟨hy, -⟩ | ⟨hy, hs⟩
      · rw [if_neg (by rw [hy]; decide)]
      · rw [if_pos (by rw [hy]; decide), pointEdge, dif_neg]
        rintro ⟨-, h'⟩
        rw [hy, hs] at h'
        revert h'; decide
  have h₃ : edgeMatrix B.pointLift * edgeMatrix B.pointStep₃ = 0 :=
    edgeMatrix_mul_eq_zero fun x y M h => by
      rcases hs : B.pointStep₃ y with - | ⟨z, N⟩
      · rfl
      exfalso
      rw [pointLift] at h
      split_ifs at h with hx
      have hy := (B.pointEdge_eq_some h).1
      obtain ⟨-, hsrc⟩ := B.pointStep₃_eq_some hs
      have hp := x.2
      simp only [IsPoint] at hp
      simp only [hy] at hsrc
      revert hsrc hx hp
      generalize x.1.2 = w
      generalize B.endSideAt (x.1.1, false) = a
      generalize B.endSideAt (x.1.1, true) = b
      revert w a b
      decide
  exact ⟨h₁, h₃, by
    rw [ofPlace_mul_toPlace, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h₁, Matrix.zero_mul, add_zero,
      B.pointStep₁_mul_pointStep, Matrix.zero_mul, add_zero], by
    rw [ofPlace_mul_toPlace, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h₃, Matrix.mul_zero, add_zero,
      B.pointStep_mul_pointStep₃,
      Matrix.mul_zero, add_zero]⟩

end ArcSystem

end BorderedFloer.CurvePairing
