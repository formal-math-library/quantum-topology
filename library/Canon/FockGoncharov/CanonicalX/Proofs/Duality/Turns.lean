import Canon.FockGoncharov.CanonicalA
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# Turns and the matrices of paths

The left and right turns at a vertex, paths without backtracking, and the elementary properties
of the matrices of paths that the canonical functions of `A`- and of `X`-laminations share.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Turns

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- Turning right, coming back along the same edge and turning left leads back to the first
edge, run in the opposite direction. -/
theorem left_otherEnd_right (d : E × Bool) : Γ.left (otherEnd (Γ.right d)) = otherEnd d := by
  simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, otherEnd_otherEnd_eq]

/-- Turning right, coming back along the same edge and turning right again leads to the edge
reached from the first one by a left turn: the three edges at a vertex. -/
theorem right_otherEnd_right (d : E × Bool) : Γ.right (otherEnd (Γ.right d)) = Γ.left d := by
  have h := Γ.rot_rot_rot (Γ.left d)
  rw [rot_left] at h
  simp only [TrivalentRibbonGraph.right, Equiv.Perm.coe_mul, Function.comp_apply,
    otherEnd_otherEnd_eq]
  exact h

/-- Turning left, coming back along the same edge and turning right leads back to the first
edge, run in the opposite direction. -/
theorem right_otherEnd_left (d : E × Bool) : Γ.right (otherEnd (Γ.left d)) = otherEnd d := by
  simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, otherEnd_otherEnd_eq]

/-- The oriented edge `d'` is reached from the oriented edge `d` by a left or a right turn: the
steps of a path on the graph without backtracking. -/
def IsTurn (Γ : TrivalentRibbonGraph E) (d d' : E × Bool) : Prop :=
  d' = Γ.left d ∨ d' = Γ.right d

variable (Γ)

/-- The turns at a vertex: an oriented edge that arrives at the end `y`, which lies between the
ends `x` and `z` at its vertex, turns left to `x` and right to `z`. -/
theorem turns_of_rot {x y z : E × Bool} (hx : Γ.rot x = y) (hz : Γ.rot y = z) :
    Γ.left (otherEnd y) = x ∧ Γ.right (otherEnd y) = z := by
  subst hx hz
  simp [TrivalentRibbonGraph.left, TrivalentRibbonGraph.right, Equiv.Perm.mul_apply,
    otherEnd_otherEnd_eq]

/-- The left turn and the right turn lead to different oriented edges. -/
theorem left_ne_right (d : E × Bool) : Γ.left d ≠ Γ.right d := fun e => by
  have h := rot_left Γ d
  rw [e, right_apply] at h
  exact rot_rot_ne Γ _ h

/-- A left turn run backwards is not a left turn. -/
theorem otherEnd_ne_left_otherEnd_left (a : E × Bool) :
    otherEnd a ≠ Γ.left (otherEnd (Γ.left a)) := by
  intro h
  have h1 : Γ.rot (Γ.left (otherEnd (Γ.left a))) = otherEnd (otherEnd (Γ.left a)) :=
    rot_left Γ _
  rw [← h, otherEnd_otherEnd_eq] at h1
  have h2 : Γ.rot (Γ.left a) = otherEnd a := rot_left Γ a
  rw [← h1] at h2
  exact rot_rot_ne Γ (otherEnd a) h2

end Turns

section Paths

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E)
  (L R : E × Bool → Matrix (Fin 2) (Fin 2) K)

/-- The matrix of a path is the product of the matrices of its two parts. -/
theorem pathMatrix_append (r₁ : List (E × Bool)) (d : E × Bool) (r₂ : List (E × Bool)) :
    pathMatrix Γ L R (r₁ ++ d :: r₂) =
      pathMatrix Γ L R (r₁ ++ [d]) * pathMatrix Γ L R (d :: r₂) := by
  induction r₁ with
  | nil => simp [pathMatrix]
  | cons a r₁ ih =>
    cases r₁ with
    | nil => simp [pathMatrix]
    | cons b r₁ =>
      simp only [List.cons_append, pathMatrix] at ih ⊢
      rw [ih, mul_assoc]

/-- The traces of the powers of a product of two matrices do not depend on the order of the
factors. -/
theorem trace_mul_pow_comm (A B : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    Matrix.trace ((A * B) ^ n) = Matrix.trace ((B * A) ^ n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

/-- The traces of the powers of the matrix of a closed path do not change when the path is read
from its second oriented edge. -/
theorem trace_loopMatrix_rotate_one (r : List (E × Bool)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ L R (r.rotate 1) ^ n) = Matrix.trace (loopMatrix Γ L R r ^ n) := by
  match r with
  | [] => rfl
  | [d] => simp
  | d :: d' :: r =>
    have h1 : loopMatrix Γ L R (d :: d' :: r) =
        (if d' = Γ.left d then L d else R d) * pathMatrix Γ L R (d' :: r ++ [d]) := by
      simp [loopMatrix, pathMatrix]
    have h2 : loopMatrix Γ L R ((d :: d' :: r).rotate 1) =
        pathMatrix Γ L R (d' :: r ++ [d]) * (if d' = Γ.left d then L d else R d) := by
      have h3 : (d :: d' :: r).rotate 1 = d' :: r ++ [d] := by simp [List.rotate_cons_succ]
      have h4 : (d' :: r ++ [d]) ++ (d' :: r ++ [d]).take 1 = (d' :: r) ++ d :: [d'] := by simp
      rw [h3, loopMatrix, h4, pathMatrix_append]
      simp [pathMatrix]
    rw [h1, h2, trace_mul_pow_comm]

/-- The traces of the powers of the matrix of a closed path do not depend on the oriented edge
from which the path is read. -/
theorem trace_loopMatrix_of_isRotated {r r' : List (E × Bool)} (h : r ~r r') (n : ℕ) :
    Matrix.trace (loopMatrix Γ L R r' ^ n) = Matrix.trace (loopMatrix Γ L R r ^ n) := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, trace_loopMatrix_rotate_one, ih]

end Paths

section Entries

variable {K : Type*} [Field K]

/-- A matrix with two rows and two columns whose four entries belong to a semiring. -/
theorem mem_matrix_of (S : Subsemiring K) {a b c d : K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : !![a, b; c, d] ∈ S.matrix := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The trace of a matrix with entries in a semiring belongs to the semiring. -/
theorem trace_mem (S : Subsemiring K) {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ S.matrix) :
    M.trace ∈ S :=
  sum_mem fun i _ => hM i i

end Entries

end ConjectureProofs.FGDuality
