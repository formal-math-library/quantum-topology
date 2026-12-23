import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normalised transport along the leaves of a point of the `X`-space

The step along a piece of a leaf is, up to a monomial and up to a change of frames at its two
ends, the matrix of two states: the main state keeps the weight one, a state may leave the main
state after a piece that turns right, gathers the monomial of the projection of the coordinate of
each piece that it runs along, and may return after a piece that turns left.

## Main results

* `stepMatrix_mul_frame`: the step in the frames.
* `transport_mul_frame`: the transport along a segment of a leaf in the frames.
-/

namespace ConjectureProofs.FGDuality.IXStates

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)
  {K : Type*} [Field K] (a : E → K)

/-- The monomial of the projection of the coordinate of the edge `e` of the `X`-space. -/
def shearTerm (Γ : TrivalentRibbonGraph E) (a : E → K) (e : E) : K :=
  a (Γ.rot (e, false)).1 * a (Γ.rot (e, true)).1 /
    (a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1)

omit [DecidableEq E] in
/-- The monomial of an edge read from either of its oriented edges. -/
theorem shearTerm_eq (d : E × Bool) :
    shearTerm Γ a d.1 = a (Γ.rot d).1 * a (Γ.right d).1 /
      (a (Γ.rot (Γ.rot d)).1 * a (Γ.left d).1) := by
  have hl : Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := by
    rw [← Γ.rot_rot_rot (Γ.left d), rot_left]
  obtain ⟨e, b⟩ := d
  cases b <;> simp [shearTerm, hl, right_apply, otherEnd, mul_comm]

/-- The monomial of the main state along a piece. -/
def mainCoef (v : (E × Bool) × ℤ) : K :=
  if l.IsSwitch v then (if 0 ≤ v.2 then a v.1.1 else (a v.1.1)⁻¹) else 1

/-- The weight of the second state relative to the main one at the start of a piece. -/
def devTerm (v : (E × Bool) × ℤ) : K :=
  if v.2 < l.coord v.1.1 then a (Γ.rot (Γ.rot v.1)).1 / (a v.1.1 * a (Γ.rot v.1).1)
  else a (Γ.rot (Γ.rot v.1)).1 * a v.1.1 / a (Γ.rot v.1).1

/-- The frame of the two states at the start of a piece. -/
def frame (v : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if v.2 < l.coord v.1.1 then !![1, 0; 0, devTerm l a v] else !![0, devTerm l a v; 1, 0]

/-- The matrix of the two states along a piece, with the values `X` of the edges. -/
def stateStep {R : Type*} [CommSemiring R] (X : E → R) (v : (E × Bool) × ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  !![1, if 0 ≤ v.2 then 1 else 0; if v.2 < 0 then X v.1.1 else 0, X v.1.1]

/-- The product of the matrices of the two states along `n` pieces of a leaf. -/
def stateTransport {R : Type*} [CommSemiring R] (X : E → R) (s : (E × Bool) × ℤ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  ((List.range n).map fun i => stateStep X (l.next^[i] s)).prod

/-- The states along no piece. -/
theorem stateTransport_zero {R : Type*} [CommSemiring R] (X : E → R) (s : (E × Bool) × ℤ) :
    stateTransport l X s 0 = 1 :=
  rfl

/-- The states along one more piece at the end. -/
theorem stateTransport_succ {R : Type*} [CommSemiring R] (X : E → R) (s : (E × Bool) × ℤ)
    (n : ℕ) :
    stateTransport l X s (n + 1) =
      stateTransport l X s n * stateStep X (l.next^[n] s) := by
  unfold stateTransport
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- The matrices of the two states are carried along by ring homomorphisms. -/
theorem stateTransport_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (X : E → R) (s : (E × Bool) × ℤ) (n : ℕ) :
    (stateTransport l X s n).map f = stateTransport l (fun e => f (X e)) s n := by
  induction n with
  | zero => simp [stateTransport_zero]
  | succ n ih =>
    rw [stateTransport_succ, stateTransport_succ, Matrix.map_mul, ih]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stateStep, apply_ite f]

omit [Field K] in
/-- A leaf that leaves a piece to the right enters the next piece by a right turn. -/
theorem coord_le_next {v : (E × Bool) × ℤ} (h : 0 ≤ v.2) :
    l.coord (l.next v).1.1 ≤ (l.next v).2 := by
  simp only [XTropicalPoint.next, if_neg (not_lt.2 h)]
  omega

/-- **The step of a leaf in the frames of its two states.** -/
theorem stepMatrix_mul_frame (ha : ∀ e, a e ≠ 0) (v : (E × Bool) × ℤ) :
    l.stepMatrix a v * frame l a (l.next v) =
      mainCoef l a v • (frame l a v * stateStep (shearTerm Γ a) v) := by
  obtain ⟨d, j⟩ := v
  have hX := shearTerm_eq (Γ := Γ) a d
  have h1 := ha d.1
  have h2 := ha (Γ.rot d).1
  have h3 := ha (Γ.rot (Γ.rot d)).1
  have h4 := ha (Γ.left d).1
  have h5 := ha (Γ.right d).1
  by_cases hj : j < 0
  · have hn : l.next (d, j) = (Γ.left d, j + l.coord (Γ.left d).1) := if_pos hj
    have ho : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
    have hlt : j + l.coord (Γ.left d).1 < l.coord (Γ.left d).1 := by omega
    simp only [frame, devTerm, mainCoef, stateStep, stepMatrix, cornerTerm, hn,
      if_pos hlt, rot_left, ← right_apply, ho, if_pos hj, if_neg (not_le.2 hj)]
    rw [hX]
    by_cases hx : j < l.coord d.1
    · have hs : ¬ l.IsSwitch (d, j) := by simp only [IsSwitch]; omega
      simp only [if_pos hx, if_neg hs, one_smul]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · have hs : l.IsSwitch (d, j) := by simp only [IsSwitch]; omega
      simp only [if_neg hx, if_pos hs]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, aCross, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · have hr' : Γ.rot (Γ.right d) = Γ.left d := by
      rw [← Γ.rot_rot_rot (Γ.left d), rot_left, right_apply]
    have hn : l.next (d, j) = (Γ.right d, j + l.coord (Γ.right d).1) := if_neg hj
    have hlt : ¬ (j + l.coord (Γ.right d).1 < l.coord (Γ.right d).1) := by omega
    have ho : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
    simp only [frame, devTerm, mainCoef, stateStep, stepMatrix, cornerTerm, hn,
      if_neg hlt, hr', rot_left, ho, if_neg hj, if_pos (not_lt.1 hj)]
    rw [hX]
    by_cases hx : j < l.coord d.1
    · have hs : l.IsSwitch (d, j) := by simp only [IsSwitch]; omega
      simp only [if_pos hx, if_pos hs]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, aCross, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · have hs : ¬ l.IsSwitch (d, j) := by simp only [IsSwitch]; omega
      simp only [if_neg hx, if_neg hs, one_smul]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [aCorner, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- **The transport along pieces of a leaf in the frames of the two states.** -/
theorem transport_mul_frame (ha : ∀ e, a e ≠ 0) (s : (E × Bool) × ℤ) (n : ℕ) :
    l.transport a s n * frame l a (l.next^[n] s) =
      (∏ i ∈ Finset.range n, mainCoef l a (l.next^[i] s)) •
        (frame l a s * stateTransport l (shearTerm Γ a) s n) := by
  induction n with
  | zero => simp [transport_zero, stateTransport_zero]
  | succ n ih =>
    rw [transport_succ, stateTransport_succ, Finset.prod_range_succ,
      Function.iterate_succ_apply', mul_assoc, stepMatrix_mul_frame l a ha, Matrix.mul_smul,
      ← mul_assoc, ih, Matrix.smul_mul, smul_smul, mul_comm (mainCoef l a _), mul_assoc]

end ConjectureProofs.FGDuality.IXStates
