import Canon.CobordismProgram.Wall.Proofs.Base.Products
import Canon.CobordismProgram.Wall.Proofs.Halves.Cover
import Canon.CobordismProgram.Wall.Proofs.Overlap.Equivalence

/-!
# The two parts of the bordisms with regular walls

The lower part asks at the wall that the last times, but the transverse one, are off the upper
ray of the height; nothing more is asked off the wall.  The upper part has no critical points of
the last time and lies in the upper half.  The two cover the bordisms with regular walls locally,
and where they meet there are no critical points and both halves hold on the wall.

## Main definitions

* `CobordismProgram.Walls.lowerBase k`, `upperBase k`, `overlapBase k`: the parts.
* `CobordismProgram.Walls.lowerProduct k`, `overlapProduct k`: the products of sliced walls of the
  lower half and of both halves into them; for the upper half it is `wallProduct`.

## Main results

* `CobordismProgram.Walls.inter_lowerBase_upperBase`: the overlap is where they meet.
* `CobordismProgram.Walls.isLocal_union_lowerBase_upperBase`: they cover locally.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.IsLocal Opens.fieldBord)
open CobordismGeneral.Slices (lastTimes forgetLast)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

/-- Frames of regular walls whose last times, but the transverse one, are on the wall off the
upper ray of the height. -/
def lowerPlace (z : Ambient (k + 1 + 1) × (frameType (k + 1 + 1) (k + 1 + 1)).Value) : Prop :=
  basePlace z ∧ (wallCoord z.1 ≠ 0 ∨ InWallHalf (-1) (wallCoord z.1) (lastTimes z.2))

/-- The conditions of both parts on the first coordinate and the last times. -/
def InBothHalves (x : ℝ) (b : Fin (k + 1 + 1) → ℝ) : Prop :=
  InWallHalf 1 x b ∧ (x ≠ 0 ∨ InWallHalf (-1) x b)

variable (k) in
/-- **The lower part of the regular walls.** -/
abbrev lowerBase : Local.Sub (Opens.fieldBord (frameType (k + 1 + 1) (k + 1 + 1))) :=
  placeSub (frameType (k + 1 + 1) (k + 1 + 1)) isShapeProperty_isTransverse lowerPlace

variable (k) in
/-- **The upper part of the regular walls.** -/
abbrev upperBase : Local.Sub (Opens.fieldBord (frameType (k + 1 + 1) (k + 1 + 1))) :=
  regularClass (InWallHalf 1)

variable (k) in
/-- **The overlap of the two parts.** -/
abbrev overlapBase : Local.Sub (Opens.fieldBord (frameType (k + 1 + 1) (k + 1 + 1))) :=
  regularClass InBothHalves

/-- The lower part is among the regular walls. -/
theorem lowerBase_le_baseSub : lowerBase k ≤ baseSub (k + 1) :=
  placeSub_mono _ fun _ h ↦ h.1

/-- The overlap is in the lower part. -/
theorem overlapBase_le_lowerBase : overlapBase k ≤ lowerBase k :=
  placeSub_mono _ fun _ h ↦ ⟨h.1, h.2.2.2⟩

/-- The overlap is in the upper part. -/
theorem overlapBase_le_upperBase : overlapBase k ≤ upperBase k :=
  placeSub_mono _ fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The overlap is where the two parts meet.** -/
theorem inter_lowerBase_upperBase :
    Local.Sub.inter (lowerBase k) (upperBase k) = overlapBase k := by
  refine (inter_placeSub _ _).trans ?_
  exact Local.Sub.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1, fun p ↦ ⟨(h.2 p).1.1, (h.2 p).2.2.1, (h.2 p).2.2.2, (h.2 p).1.2⟩⟩,
      fun h ↦ ⟨h.1, fun p ↦ ⟨⟨(h.2 p).1, (h.2 p).2.2.2⟩, (h.2 p).1, (h.2 p).2.1, (h.2 p).2.2.1⟩⟩⟩

/-- The lower condition is open. -/
theorem isOpen_lowerPlace : IsOpen (Set.ofPred (lowerPlace (k := k))) := by
  have hb : Continuous fun z : Ambient (k + 1 + 1) ×
      (frameType (k + 1 + 1) (k + 1 + 1)).Value ↦ lastTimes z.2 :=
    continuous_pi fun i ↦ (continuous_apply (Fin.last (k + 1))).comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  have hx : Continuous fun z : Ambient (k + 1 + 1) ×
      (frameType (k + 1 + 1) (k + 1 + 1)).Value ↦ wallCoord z.1 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
  exact isOpen_basePlace.inter ((isOpen_ne_fun hx continuous_const).union
    ((isOpen_inWallHalf (-1)).preimage (hx.prodMk hb)))

/-- On the wall regular walls lie in one of the halves. -/
theorem IsRegularPair.inWallHalf_or {b d : Fin (k + 1 + 1) → ℝ} (h : IsRegularPair b d) :
    InWallHalf (-1) 0 b ∨ InWallHalf 1 0 b := by
  obtain ⟨-, hs⟩ := isRegularPair_iff.1 h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
  have hb : b i.castSucc ≠ 0 := fun e ↦ hi (by rw [e, zero_mul])
  simp only [inWallHalf_iff]
  induction i using Fin.lastCases with
  | last =>
    rcases lt_or_gt_of_ne hb with h' | h'
    · exact Or.inl (Or.inl (mul_pos_of_neg_of_neg (by norm_num) h'))
    · exact Or.inr (Or.inl (by simpa using h'))
  | cast a => exact Or.inl (Or.inr (Or.inl ⟨a, hb⟩))

/-- The two parts are among the regular walls. -/
theorem union_lowerBase_upperBase_le :
    Local.Sub.union (lowerBase k) (upperBase k) ≤ baseSub (k + 1) :=
  fun _ _ _ h ↦ h.elim (fun h ↦ lowerBase_le_baseSub _ h) fun h ↦ regularClass_le_baseSub _ _ h

/-- **The two parts cover the regular walls locally.** -/
theorem isLocal_union_lowerBase_upperBase :
    Local.IsLocal (Local.Sub.homOfLE (union_lowerBase_upperBase_le (k := k))) := by
  refine isLocal_union_placeSub isOpen_lowerPlace
    (isOpen_regularPlace _ (isOpen_inWallHalf 1)) isOpen_basePlace crossesWall_basePlace _
    fun σ p hp ↦ ?_
  rcases eq_or_ne (wallCoord p.1.1) 0 with h0 | h0
  · have hq := hp h0
    rcases hq.inWallHalf_or with h | h
    · exact Or.inl ⟨hp, Or.inr (by rw [show wallCoord (atPlace σ p).1 = 0 from h0]; exact h)⟩
    · exact Or.inr ⟨hp, hq.ne_zero, by rw [show wallCoord (atPlace σ p).1 = 0 from h0]; exact h⟩
  · exact Or.inl ⟨hp, Or.inl h0⟩

/-- Regular walls in the lower half are in the lower part. -/
theorem regularClass_le_lowerBase : regularClass (InWallHalf (-1)) ≤ lowerBase k :=
  placeSub_mono _ fun _ h ↦ ⟨h.1, Or.inr h.2.2⟩

/-- Regular walls in both halves are in the overlap. -/
theorem regularClass_le_overlapBase :
    regularClass (fun x b ↦ InWallHalf (-1) x b ∧ InWallHalf 1 x b) ≤ overlapBase k :=
  placeSub_mono _ fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2, Or.inr h.2.2.1⟩

variable (k) in
/-- **The products of sliced walls of the lower half**, in the lower part. -/
def lowerProduct : forgetLast (k + 1) ⋙ (slicedWallSubOn (InWallHalf (-1))).toDiagram ⟶
    (lowerBase k).toDiagram :=
  wallProduct (InWallHalf (-1)) ≫ Local.Sub.homOfLE regularClass_le_lowerBase

variable (k) in
/-- **The products of sliced walls in both halves**, in the overlap. -/
def overlapProduct :
    forgetLast (k + 1) ⋙ (halvesOverlap k).toDiagram ⟶ (overlapBase k).toDiagram :=
  wallProduct (fun x b ↦ InWallHalf (-1) x b ∧ InWallHalf 1 x b) ≫
    Local.Sub.homOfLE regularClass_le_overlapBase

end CobordismProgram.Walls
