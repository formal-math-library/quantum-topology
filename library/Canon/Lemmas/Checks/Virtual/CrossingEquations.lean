/-
The generalised Alexander polynomial as the determinant of the equations at the crossings.
-/
import Canon.Lemmas.Checks.Virtual.ShortArcs
import Canon.Lemmas.Virtual.Alexander.Sawollek

/-!
# The crossing equations of a virtual link diagram

A diagram is cut at its classical crossings into short arcs, each of which gets a label.  At a
crossing turned so that both strands run up let `a`, `b` be the labels at the lower left and lower
right end and `c`, `d` those at the upper left and upper right end.  The equations are `c = s b` and
`d = t a + (1 - s t) b` if the over strand runs from the lower right to the upper left, and
`a = s d` and `b = t c + (1 - s t) d` if it runs from the lower left to the upper right.  Their
determinant is the generalised Alexander polynomial up to a power of `s t`.

## Main results

* `Checks.ShortArcs.det_crossingEquations`: the determinant of the equations.
* `Checks.ShortArcs.generalizedAlexanderPolynomial_eq_det_crossingEquations`: the polynomial.
-/

open Diagram Matrix Reidemeister StandardForms.VirtualAlexander Virtual Virtual.Alexander

namespace Checks.ShortArcs

variable (X : OrientedDiagram) {R : Type*} [CommRing R]

/-- The coefficient matrix of the crossing equations, with a row for each equation and a column for
each short arc, named by the passage at which it arrives: a lower end of a crossing belongs to the
short arc that arrives there, an upper end to the one that starts there. -/
def crossingEquations (s t : R) : Matrix X.Passage X.Passage R := fun r e =>
  let lower (left : Bool) : R := if inDart X e = X.halfEdge r.1.1 false left then 1 else 0
  let upper (left : Bool) : R :=
    if inDart X e = X.code.straightened X.virtualCrossings (X.halfEdge r.1.1 true left) then 1
    else 0
  let a := lower false
  let b := lower true
  let c := upper false
  let d := upper true
  if X.code.isOver (X.halfEdge r.1.1 false true) then
    if r.2 then c - s * b else d - t * a - (1 - s * t) * b
  else if r.2 then a - s * d else b - t * c - (1 - s * t) * d

variable {X}

/-- The short arc at an end where a strand arrives. -/
theorem inDart_eq_halfEdge (e : X.Passage) (c : X.ClassicalCrossing) (l : Bool) :
    inDart X e = X.halfEdge c.1 false l ↔ (c, l != (Arrow.diagramCode X).sgn c) = e := by
  rw [(halfEdge_eq X c.1 l).1]
  constructor
  · intro h
    have h1 := congrArg (pdPassage X.code) h
    rw [inDart, pdPassage_pdInDart, pdPassage_pdInDart] at h1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1).symm) (congrArg Prod.snd h1 :).symm
  · rintro rfl
    rfl

/-- The short arc at an end where a strand leaves. -/
theorem inDart_eq_straightened_halfEdge (e : X.Passage) (c : X.ClassicalCrossing) (l : Bool) :
    inDart X e = X.code.straightened X.virtualCrossings (X.halfEdge c.1 true l) ↔
      X.JoinedTo (c, l == (Arrow.diagramCode X).sgn c) e := by
  rw [(halfEdge_eq X c.1 l).2, OrientedDiagram.JoinedTo, eq_comm]
  rfl

/-- **The determinant of the crossing equations** is that of `M - P` times `s t` for every positive
crossing. -/
theorem det_crossingEquations (s t : Rˣ) :
    (crossingEquations X (s : R) t).det =
      (((s * t) ^ numPositive X : Rˣ) : R) * (X.squareMatrix s t).det := by
  have hs : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  let A : Matrix Bool Bool R := Matrix.of fun α β =>
    if α then (if β then (s : R) else 0) else if β then 1 - (s : R) * t else t
  let B (c : X.ClassicalCrossing) : Matrix Bool Bool R :=
    if X.code.sign X.orientation c = 1 then A else -1
  have h : crossingEquations X (s : R) t =
      Matrix.of fun r e => ∑ β, B r.1 r.2 β * X.squareMatrix s t (r.1, β) e := by
    ext ⟨c, o⟩ e
    have ho : X.code.isOver (X.halfEdge c.1 false true) = !(Arrow.diagramCode X).sgn c := by
      rw [(halfEdge_eq X c.1 true).1]
      have := congrArg Prod.snd (pdPassage_pdInDart X.code X.orientation
        (c.1, true != (gaussOfPD X.code X.orientation).sgn c.1))
      exact this.trans (Bool.true_bne _)
    simp only [crossingEquations, inDart_eq_halfEdge, inDart_eq_straightened_halfEdge, ho,
      of_apply, Fintype.sum_bool, OrientedDiagram.squareMatrix, OrientedDiagram.relationMatrix,
      submatrix_apply, id_eq, Virtual.Alexander.sign_eq_one_iff, B, A]
    obtain ⟨d, o'⟩ := e
    generalize (Arrow.diagramCode X).sgn c = σ
    rcases eq_or_ne c d with rfl | hd
    · cases σ <;> cases o <;> cases o' <;> simp <;> grind
    · cases σ <;> cases o <;> cases o' <;> simp [hd] <;> grind
  rw [h, det_crossingwise_mul B]
  have hB (c) : (B c).det = if X.code.sign X.orientation c = 1 then (s : R) * t else 1 := by
    rw [← det_reindex_self finTwoEquiv.symm, det_fin_two]
    by_cases h : X.code.sign X.orientation c = 1 <;> simp [B, A, h, finTwoEquiv, mul_comm]
  simp [hB, Finset.prod_ite, numPositive]

/-- **The generalised Alexander polynomial** is, up to a power of `s t`, the determinant of the
crossing equations, when every component meets a classical crossing. -/
theorem generalizedAlexanderPolynomial_eq_det_crossingEquations
    (hm : X.numCrossingFreeComponents = 0) (s t : Rˣ) :
    (((s * t) ^ numPositive X : Rˣ) : R) * X.generalizedAlexanderPolynomial s t =
      (crossingEquations X (s : R) t).det := by
  rw [det_crossingEquations, OrientedDiagram.generalizedAlexanderPolynomial, if_pos hm]

end Checks.ShortArcs
