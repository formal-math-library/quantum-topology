/-
Type D structures of arcs between the ends of pieces with a local system of fixed rank.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Box

/-!
# Arcs with a local system

A finite set of pieces, each passing through one of the two handles, with the ends matched by arcs
in the square and an invertible matrix along each arc, gives a type D structure: two of its arrows
never compose.

## Main definitions

* `BorderedFloer.CurveTwist.Arcs`: the data.
* `BorderedFloer.CurveTwist.Arcs.typeD`: its type D structure.
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification

/-- Whether a side is one of the last two. -/
def isHigh (k : Fin 4) : Bool :=
  decide (2 ≤ k)

/-- The side of an end of a piece with the idempotent `z`. -/
def endSide (z : ZMod 2) (b : Bool) : Fin 4 :=
  if z = 0 then (if b then 2 else 0) else (if b then 3 else 1)

/-- The end on a side of the right parity. -/
theorem endSide_eq_iff (z : ZMod 2) (b : Bool) (k : Fin 4) :
    endSide z b = k ↔ z = sideIdem k ∧ b = isHigh k := by
  revert z b k; decide

/-- Pieces with matched ends on different sides and an invertible matrix along every arc. -/
structure Arcs (X : Type*) (n : ℕ) where
  /-- The handle of a piece. -/
  idem : X → ZMod 2
  /-- The matching of the ends. -/
  arc : X × Bool → X × Bool
  /-- The matrix along the arc that starts at an end. -/
  glue : X × Bool → GL (Fin n) (ZMod 2)
  /-- The matching is an involution. -/
  arc_arc : ∀ e, arc (arc e) = e
  /-- Going back undoes the matrix. -/
  glue_arc : ∀ e, glue (arc e) = (glue e)⁻¹
  /-- An arc joins two different sides. -/
  side_arc_ne : ∀ e, endSide (idem (arc e).1) (arc e).2 ≠ endSide (idem e.1) e.2

/-- A matrix with blocks of size `n` as one matrix. -/
def unblock {X Y : Type*} {n : ℕ} (F : X → Y → Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (X × Fin n) (Y × Fin n) (ZMod 2) :=
  Matrix.of fun a b => F a.1 b.1 a.2 b.2

/-- Matrices with blocks multiply by blocks. -/
theorem unblock_mul {X Y Z : Type*} [Fintype Y] {n : ℕ}
    (F : X → Y → Matrix (Fin n) (Fin n) (ZMod 2)) (F' : Y → Z → Matrix (Fin n) (Fin n) (ZMod 2)) :
    unblock F * unblock F' = unblock fun x z => ∑ y, F x y * F' y z := by
  ext a b
  simp [unblock, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

namespace Arcs

variable {X : Type*} {n : ℕ} (P : Arcs X n)

/-- The side of an end. -/
def side (e : X × Bool) : Fin 4 :=
  endSide (P.idem e.1) e.2

variable [DecidableEq X]

/-- The matrix from one end to another: that of the arc, if they are joined. -/
def endMatrix (e e' : X × Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if P.arc e = e' then (P.glue e : Matrix (Fin n) (Fin n) (ZMod 2)) else 0

/-- The blocks between the ends on two sides. -/
def partBlock (k l : Fin 4) (x y : X) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if P.idem x = sideIdem k ∧ P.idem y = sideIdem l then P.endMatrix (x, isHigh k) (y, isHigh l)
  else 0

/-- The coefficient matrix between two sides. -/
def part (k l : Fin 4) : Matrix (X × Fin n) (X × Fin n) (ZMod 2) :=
  unblock (P.partBlock k l)

/-- A nonzero block says that an arc joins the two ends. -/
theorem of_partBlock_ne_zero {k l : Fin 4} {x y : X} (h : P.partBlock k l x y ≠ 0) :
    P.side (x, isHigh k) = k ∧ P.side (y, isHigh l) = l ∧
      P.arc (x, isHigh k) = (y, isHigh l) := by
  by_cases hi : P.idem x = sideIdem k ∧ P.idem y = sideIdem l
  · rw [partBlock, if_pos hi] at h
    refine ⟨(endSide_eq_iff _ _ _).2 ⟨hi.1, rfl⟩, (endSide_eq_iff _ _ _).2 ⟨hi.2, rfl⟩, ?_⟩
    by_contra hn
    exact h (if_neg hn)
  · exact absurd (if_neg hi) h

/-- The entries lie between the idempotents of their sides. -/
theorem isSupported_part (k l : Fin 4) :
    IsSupported (fun a : X × Fin n => P.idem a.1) (fun a => P.idem a.1) (sideIdem k) (sideIdem l)
      (P.part k l) := fun a b h => by
  by_contra hn
  exact h (by simp [part, unblock, partBlock, if_neg hn])

variable [Fintype X]

/-- Two arcs that meet on a side run back to where they started. -/
theorem part_mul_part (k m l : Fin 4) :
    P.part k m * P.part m l = unblock fun x z =>
      if k = l ∧ x = z ∧ P.idem x = sideIdem k ∧ P.side (P.arc (x, isHigh k)) = m then 1 else 0 := by
  rw [part, part, unblock_mul]
  congr 1
  funext x z
  split_ifs with h
  · obtain ⟨rfl, rfl, hx, hm⟩ := h
    obtain ⟨hy, hb⟩ := (endSide_eq_iff _ _ _).1 hm
    have hy' : P.arc (x, isHigh k) = ((P.arc (x, isHigh k)).1, isHigh m) := Prod.ext rfl hb
    rw [Finset.sum_eq_single (P.arc (x, isHigh k)).1 (fun y _ hne => ?_) (by simp)]
    · have hback := P.arc_arc (x, isHigh k)
      rw [hy'] at hback
      simp only [partBlock, hx, hy, and_self, if_true, endMatrix]
      rw [if_pos hy', if_pos hback, ← hy', P.glue_arc]
      exact Units.mul_inv _
    · rw [show P.partBlock k m x y = 0 from not_not.1 fun hn =>
        hne (congrArg Prod.fst (P.of_partBlock_ne_zero hn).2.2).symm, Matrix.zero_mul]
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    obtain ⟨s₁, s₂, a₁⟩ := P.of_partBlock_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨-, t₂, a₂⟩ := P.of_partBlock_ne_zero (right_ne_zero_of_mul hne)
    have e : (z, isHigh l) = (x, isHigh k) := by rw [← a₂, ← a₁, P.arc_arc]
    refine h ⟨?_, (congrArg Prod.fst e).symm, ((endSide_eq_iff _ _ _).1 s₁).1, a₁.symm ▸ s₂⟩
    rw [← s₁, ← e, t₂]

/-- Two arcs never compose upwards. -/
theorem part_mul_part_eq_zero {k m l : Fin 4} (h : k ≠ l) : P.part k m * P.part m l = 0 := by
  rw [part_mul_part]
  ext a b
  simp [unblock, h]

/-- The matrix of the arcs. -/
def δ : Matrix (X × Fin n) (X × Fin n) TorusAlgebra :=
  ofParts 0 0 (P.part 0 1) (P.part 1 2) (P.part 2 3) (P.part 0 2) (P.part 1 3) (P.part 0 3)

/-- The type D structure of the arcs. -/
def typeD : TypeD (X × Fin n) where
  idem a := P.idem a.1
  δ := P.δ
  idem_mul_δ_mul_idem := ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts .zero .zero
    (P.isSupported_part 0 1) (P.isSupported_part 1 2) (P.isSupported_part 2 3)
    (P.isSupported_part 0 2) (P.isSupported_part 1 3) (P.isSupported_part 0 3))
  δ_mul_δ := by
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp (disch := decide) [block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
        block_mul_02, block_mul_13, block_mul_03, δ, P.part_mul_part_eq_zero]

end Arcs

end BorderedFloer.CurveTwist
