/-
The arc system with the two pairs of opposite sides exchanged.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.WordArcs
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Free

/-!
# Exchanged arc systems

The exchange of the sides `0` and `1` and of `2` and `3` carries opposite sides to opposite sides,
reverses the arcs between exchanged sides, and turns the local systems into their contragredients.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.endSideAt`: the side of an end of an arc.
* `BorderedFloer.CurvePairing.ArcSystem.hop`: the end of an arc at a side of the crossing of
  another end.
* `BorderedFloer.CurvePairing.ArcSystem.exchange`: the exchanged arc system.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification

/-- The exchange of the sides. -/
def exchangeSide (s : Fin 4) : Fin 4 :=
  ![1, 0, 3, 2] s

/-- The exchange is an involution. -/
theorem exchangeSide_exchangeSide : ∀ s, exchangeSide (exchangeSide s) = s := by decide

/-- The exchange changes the idempotent. -/
theorem sideIdem_exchangeSide : ∀ s, sideIdem (exchangeSide s) = sideIdem s + 1 := by decide

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The side of an end of an arc. -/
def endSideAt (e : B.Arc × Bool) : Fin 4 :=
  B.side (B.endpoint e)

/-- The lower end is below the upper one. -/
theorem endSideAt_lt (p : B.Arc) : B.endSideAt (p, false) < B.endSideAt (p, true) :=
  B.side_lt p

/-- The sides of the two ends of an arc with their idempotents. -/
theorem endSideAt_cases (p : B.Arc) :
    (B.endSideAt (p, false), B.endSideAt (p, true)) ∈
      ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)) := by
  have h := B.endSideAt_lt p
  revert h
  generalize B.endSideAt (p, false) = a
  generalize B.endSideAt (p, true) = b
  revert a b
  decide

/-- The end at the given side of the crossing of an end. -/
def hop (k : Fin 4) (e : B.Arc × Bool) : B.Arc × Bool :=
  B.endpoint.symm (B.endWith (B.endpoint e).1 k)

/-- Hops only depend on the crossing. -/
theorem hop_hop (k j : Fin 4) (e : B.Arc × Bool) : B.hop k (B.hop j e) = B.hop k e := by
  simp [hop, endWith]

/-- The end at the side of an end is that end. -/
theorem hop_self {k : Fin 4} {e : B.Arc × Bool} (h : B.endSideAt e = k) : B.hop k e = e := by
  rw [hop, ← h, endSideAt, B.endWith_side, Equiv.symm_apply_apply]

/-- A hop to a side of the right parity lands there. -/
theorem endSideAt_hop {k : Fin 4} {e : B.Arc × Bool}
    (h : sideIdem (B.endSideAt e) = sideIdem k) : B.endSideAt (B.hop k e) = k := by
  rw [hop, endSideAt, Equiv.apply_symm_apply]
  exact B.side_endWith ((B.sideIdem_side _ _).symm.trans h)

/-- An end at the lowest side is a lower end. -/
theorem eq_false_of_endSideAt_eq_zero {e : B.Arc × Bool} (h : B.endSideAt e = 0) : e.2 = false := by
  obtain ⟨p, _ | _⟩ := e
  · rfl
  · exact absurd (h ▸ B.endSideAt_lt p) (Fin.not_lt_zero _)

/-- An end at the highest side is an upper end. -/
theorem eq_true_of_endSideAt_eq_three {e : B.Arc × Bool} (h : B.endSideAt e = 3) : e.2 = true := by
  obtain ⟨p, _ | _⟩ := e
  · exact absurd (h ▸ B.endSideAt_lt p) (by
      generalize B.endSideAt (p, true) = b
      revert b; decide)
  · rfl

/-- The arc runs downwards after the exchange. -/
def flips (p : B.Arc) : Bool :=
  decide (exchangeSide (B.endSideAt (p, true)) < exchangeSide (B.endSideAt (p, false)))

/-- The end becomes the upper end of its arc. -/
def isUp (e : B.Arc × Bool) : Bool :=
  e.2 != B.flips e.1

/-- The matrix from an end to the other end of its arc. -/
def transport (e : B.Arc × Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if e.2 then ((B.link e.1)⁻¹).1 else (B.link e.1).1

/-- There and back. -/
theorem transport_mul_transport (p : B.Arc) (x : Bool) :
    B.transport (p, x) * B.transport (p, !x) = 1 := by
  cases x <;> simp [transport]

/-- The exchanged arc system. -/
def exchange : ArcSystem n where
  Pos := B.Pos
  Arc := B.Arc
  endpoint :=
    { toFun := fun e => B.endpoint (e.1, e.2 != B.flips e.1)
      invFun := fun z => ((B.endpoint.symm z).1,
        (B.endpoint.symm z).2 != B.flips (B.endpoint.symm z).1)
      left_inv := fun e => by simp
      right_inv := fun z => by simp }
  endpoint_snd p x := by
    cases B.flips p <;> simpa using B.endpoint_snd p _
  side z := exchangeSide (B.side z)
  side_not i b := by
    rw [B.side_not]
    generalize B.side (i, b) = s
    revert s; decide
  side_lt p := by
    show exchangeSide (B.endSideAt (p, false != B.flips p)) <
      exchangeSide (B.endSideAt (p, true != B.flips p))
    have key : ∀ a b : Fin 4, a < b → exchangeSide a ≠ exchangeSide b := by decide
    by_cases h : exchangeSide (B.endSideAt (p, true)) < exchangeSide (B.endSideAt (p, false))
    · simp [flips, h]
    · simpa [flips, h] using lt_of_le_of_ne (not_lt.1 h) (key _ _ (B.endSideAt_lt p))
  link p := transposeUnit (if B.flips p then B.link p else (B.link p)⁻¹)

/-- The exchanged idempotents. -/
theorem idem_exchange (i : B.Pos) : B.exchange.idem i = B.idem i + 1 :=
  sideIdem_exchangeSide _

/-- The sum over the arcs into a crossing is one over its ends. -/
theorem sum_ite_upper {M : Type*} [AddCommMonoid M] (A : ArcSystem n) (i : A.Pos) (F : A.Arc → M) :
    (∑ p, if (A.endpoint (p, true)).1 = i then F p else 0) =
      ∑ b, if (A.endpoint.symm (i, b)).2 then F (A.endpoint.symm (i, b)).1 else 0 := by
  have h : (∑ e : A.Arc × Bool, if (A.endpoint e).1 = i ∧ e.2 then F e.1 else 0) =
      ∑ p, if (A.endpoint (p, true)).1 = i then F p else 0 := by
    simp [Fintype.sum_prod_type]
  rw [← h, ← A.endpoint.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Finset.sum_ite_eq', ite_and]

/-- The coefficient matrix of a defined structure is a sum over the arcs. -/
theorem δ_eq_sum_elem {A : ArcSystem n} {N : TypeD (A.Pos × Fin n)} (hN : A.IsDefined N)
    (z w : A.Pos × Fin n) : N.δ z w = ∑ p,
      (if z.1 = (A.endpoint (p, false)).1 ∧ w.1 = (A.endpoint (p, true)).1 then
        (A.link p).1 z.2 w.2 else 0) •
      Path.elem ⟨(A.side (A.endpoint (p, false)), A.side (A.endpoint (p, true))),
        Or.inl (A.side_lt p)⟩ := by
  have key : ∀ q : Path, q.1.1 < q.1.2 → ∀ s t : Fin 4,
      q.elem.1 s t = if s = q.1.1 ∧ t = q.1.2 then (1 : ZMod 2) else 0 := by
    rintro ⟨⟨a, b⟩, hab⟩ hlt s t
    fin_cases a <;> fin_cases b <;> first
      | (simp at hlt; done)
      | (fin_cases s <;> fin_cases t <;> simp [Path.elem, TorusAlgebra.ofCoeffs])
  refine Subtype.ext (Matrix.ext fun s t => ?_)
  rw [hN.2]
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, SetLike.val_smul,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [key _ (A.side_lt p)]
  split_ifs <;> simp_all

end ArcSystem

end BorderedFloer.CurvePairing
