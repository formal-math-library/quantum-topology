/-
A polydifferential operator whose order grows towards infinity.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An operator whose order grows towards infinity

On the line the locally finite sum of the derivatives `χ_i(x) s^(i)(x)`, where `χ_i` vanishes for
`x ≤ i`, is a polydifferential operator.  It does not have finite order.

## Main definitions

* `BVTheory.GrowingOrder.op`: the operator.

## Main results

* `BVTheory.GrowingOrder.isPolyDifferentialOperator_op`
* `BVTheory.GrowingOrder.not_hasFiniteOrder_op`
-/

open scoped Manifold ContDiff Topology
open FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory.GrowingOrder

/-- The line. -/
abbrev Line := EuclideanSpace ℝ (Fin 1)

/-- Functions on the line, in degree zero. -/
@[reducible]
def functions : FieldBundle 1 Line where
  size := 1
  degree _ := 0
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := one_mul _
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ _ _ h := absurd rfl h

/-- The derivative of an array of one argument. -/
def d : Kernel functions 1 → Kernel functions 1 := slotDeriv 0 (EuclideanSpace.single 0 1)

/-- The derivatives have finite order. -/
theorem isDiffOpOfOrder_iterate : ∀ i : ℕ, IsDiffOpOfOrder (powModel 1 1) i fun u => d^[i] u
  | 0 => ⟨fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun fs hl _ u _ => by
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hl
      exact sub_self _⟩
  | i + 1 => (isDiffOpOfOrder_iterate i).comp (isDiffOpOfOrder_slotDeriv 0 _)

/-- The term of order `i`, which vanishes for `x ≤ i`. -/
def term (i : ℕ) : MultiOp functions 1 := fun s x a =>
  Real.smoothTransition (x 0 - i) * d^[i] s (fun _ => x) fun _ => a

/-- Each term has finite order. -/
theorem hasFiniteOrder_term (i : ℕ) : HasFiniteOrder (term i) := by
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x : Line => Real.smoothTransition (x 0 - i) :=
    contMDiff_iff_contDiff.2 (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact (hasFiniteOrder_of_linear (isDiffOpOfOrder_iterate i)
    (LinearMap.funLeft ℝ ℝ fun (a : Fin 1) (_ : Fin 1) => a)).fun_smul hf

/-- The locally finite sum of the terms. -/
def op : MultiOp functions 1 := fun s x => ∑ i ∈ Finset.range ⌈x 0⌉₊, term i s x

/-- **It is a polydifferential operator**: near a point it is a finite sum. -/
theorem isPolyDifferentialOperator_op : IsPolyDifferentialOperator op := by
  refine isPolyDifferentialOperator_iff_exists_hasFiniteOrder.2 fun x => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (x 0)
  have hc : Continuous fun z : Line => z 0 := by fun_prop
  refine ⟨_, HasFiniteOrder.sum (Finset.range N) fun i _ => hasFiniteOrder_term i, ?_⟩
  filter_upwards [hc.continuousAt.eventually_lt_const hN] with z hz s _
  rw [Finset.sum_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.ceil_le.2 hz.le)) fun i _ hi => ?_
  have h0 : z 0 ≤ i := Nat.ceil_le.1 (by simpa using hi)
  funext a
  simp [term, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h0)]

/-- The coordinate less a constant. -/
def coord (c : ℝ) : (Fin 1 → Line) → ℝ := fun y => y 0 0 - c

/-- It is smooth. -/
theorem contDiff_coord (c : ℝ) : ContDiff ℝ ∞ (coord c) := by
  unfold coord
  fun_prop

/-- The derivatives of its powers. -/
theorem iterate_pow (c : ℝ) (m i : ℕ) :
    d^[i] (fun y _ => coord c y ^ m) =
      fun y _ => (m.descFactorial i : ℝ) * coord c y ^ (m - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext y α
    let L : (Fin 1 → Line) →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.proj 0)
    have h : HasFDerivAt (coord c) L y := L.hasFDerivAt.sub_const c
    have h1 := hasFDerivAt_pi.2 fun _ : Fin 1 → Fin 1 =>
      (h.pow (m - i)).const_mul (m.descFactorial i : ℝ)
    have h2 := congrArg (fun T => T (Pi.single 0 (EuclideanSpace.single 0 1)) α) h1.fderiv
    refine h2.trans ?_
    simp [L, Nat.descFactorial_succ, Nat.sub_sub]
    ring

/-- **It does not have finite order.** -/
theorem not_hasFiniteOrder_op : ¬HasFiniteOrder op := by
  intro h
  obtain ⟨r, hr⟩ := exists_order h
  set c : ℝ := ((r + 2 : ℕ) : ℝ) with hc
  let x : Line := EuclideanSpace.single 0 c
  have hx : x 0 = c := by simp [x]
  have h0 := hr (List.replicate (r + 1) (coord c)) (fun _ _ => 1) x (by simp) (fun f hf => by
    rw [List.eq_of_mem_replicate hf]
    exact ⟨contMDiff_pow_iff_contDiff.2 (contDiff_coord c), by simp [coord, hx]⟩) contMDiff_const
  have e : (List.replicate (r + 1) (coord c)).prod • (fun _ _ => 1 : Kernel functions 1) =
      fun y _ => coord c y ^ (r + 1) := by
    funext y α
    simp
  have hterm (i : ℕ) : term i (fun y _ => coord c y ^ (r + 1)) x 0 =
      Real.smoothTransition (c - i) * ((r + 1).descFactorial i * 0 ^ (r + 1 - i)) := by
    rw [term, iterate_pow, hx]
    simp [coord, hx]
  have h1 := congrFun h0 (0 : Fin 1)
  rw [e, op, hx, hc, Nat.ceil_natCast, Finset.sum_apply] at h1
  refine (Finset.sum_pos' (fun i _ => ?_) ⟨r + 1, by simp, ?_⟩).ne' h1
  · rw [hterm]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  · rw [hterm]
    refine mul_pos (Real.smoothTransition.pos_of_pos (by simp [hc])) ?_
    rw [Nat.descFactorial_self]
    simp [Nat.factorial_pos]

end BVTheory.GrowingOrder
