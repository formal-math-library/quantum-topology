import Canon.Lemmas.ComplementaryLemmas.NStepFlag.Cup
import Canon.Lemmas.ComplementaryLemmas.NStepFlag.EqCrossingDegree

/-!
# The cups between the equivariant bimodules of partial flag varieties
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag
open scoped TensorProduct

variable {r : ℕ}

/-- An equivariant diagram of two strands with dots on the first line and a bubble on the right. -/
theorem eqStrandDiagram_bubble (k : DimSeq r) (s s' : ℤˣ × Fin r) (a α : ℕ) (b : Fin (r + 1)) :
    eqStrandDiagram k [s, s'] [(a, 1), (0, X (b, α, false))] =
      eqStrandDiagram k [s, s'] [(a, 1), (0, 1)] * (eqIterated k [s, s']).2.2 (eqGen k b α) := by
  let _ := (eqTwoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (eqIterated k [s']).2.1.toAlgebra
  have h : eqLetterDiagram s' (some k) (0, X (b, α, false)) =
      eqLetterDiagram s' (some k) (0, 1) * (eqTwoStep s' (some k)).2.2 (eqGen k b α) := by
    rw [eqLetterDiagram_eq, eqLetterDiagram, eqBubbleEval, aeval_X]
    rfl
  change eqLetterDiagram s (signedAction [s'] k) (a, 1) ⊗ₜ[EqRingOf (signedAction [s'] k)]
    (show (eqIterated k [s']).1 from eqLetterDiagram s' (some k) (0, X (b, α, false))) =
      eqLetterDiagram s (signedAction [s'] k) (a, 1) ⊗ₜ[EqRingOf (signedAction [s'] k)]
        (show (eqIterated k [s']).1 from eqLetterDiagram s' (some k) (0, 1)) *
          (1 : (eqTwoStep s (signedAction [s'] k)).1) ⊗ₜ[EqRingOf (signedAction [s'] k)]
            ((eqIterated k [s']).2.2 (eqGen k b α))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, h]
  rfl

/-- The generators of the equivariant ring of a flag are the coefficients of the total Chern
classes. -/
theorem coeff_series_eq_eqGen (k : DimSeq r) (b : Fin (r + 1)) (α : ℕ) :
    PowerSeries.coeff α (series (eqRelations k) b) = eqGen k b α := by
  rw [series, PowerSeries.coeff_mk, eqGen]

/-- Both actions agree on the element of an equivariant cup, for two letters that move a line to a
block `b` and back. -/
theorem left_mul_eqCup (k : DimSeq r) {s s' : ℤˣ × Fin r} {b : Fin (r + 1)} (h₁ : source s = b)
    (h₂ : target s' = b) (h₃ : source s' = target s) {x : (eqIterated k [s, s']).1}
    (hx : x = ∑ f ∈ Finset.range (blockSize k b + 1), (-1 : ℤ) ^ (blockSize k b - f) •
      eqStrandDiagram k [s, s'] [(f, 1), (0, X (b, blockSize k b - f, false))])
    (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) :
    (eqIterated k [s, s']).2.1 (Ideal.Quotient.mk _ p) * x =
      (eqIterated k [s, s']).2.2 (Ideal.Quotient.mk _ p) * x := by
  by_cases h : IsValid k ∧ (signedAction [s, s'] k).isSome
  · subst h₁
    have hS := isComposite_eqIterated h.1 h.2
    have := hS.mul_coeff_linInv ringHom_ext_polySeries h₂.symm h₃ (source_ne_target s)
      ((isFlagRing_eqCohomology k h.1).below _) (map_polySeries _) p
    have hx' : x = (-1) ^ blockSize k (source s) * PowerSeries.coeff (blockSize k (source s))
        ((series (eqRelations k) (source s)).map (eqIterated k [s, s']).2.2 *
          linInv (eqLine₁ k s s')) := by
      rw [hx, ← sum_neg_one_pow_smul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [eqStrandDiagram_bubble, eqStrandDiagram_eq, pow_zero, mul_one, PowerSeries.coeff_map,
        coeff_series_eq_eqGen]
    rw [hx', mul_left_comm, mul_left_comm ((eqIterated k [s, s']).2.2 _)]
    exact congrArg _ this
  · have := subsingleton_eqIterated (not_and_or.1 h)
    exact Subsingleton.elim _ _

/-- The generators of the equivariant ring of a flag are homogeneous. -/
theorem eqGen_mem_eqCohomDeg (k : DimSeq r) (b : Fin (r + 1)) (α : ℕ) :
    eqGen k b α ∈ eqCohomDeg k (2 * α) := by
  rw [← coeff_series_eq_eqGen]
  exact isHomogeneous_series b α

/-- The element of an equivariant cup is homogeneous. -/
theorem sum_eqStrandDiagram_bubble_mem (k : DimSeq r) (s s' : ℤˣ × Fin r) (m : ℕ)
    (b : Fin (r + 1)) :
    ∑ f ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - f) •
        eqStrandDiagram k [s, s'] [(f, 1), (0, X (b, m - f, false))] ∈
      eqIteratedDeg k [s, s'] (2 * m) := by
  by_cases h : IsValid k ∧ (signedAction [s, s'] k).isSome
  · refine sum_mem fun f hf => zsmul_mem ?_ _
    rw [Finset.mem_range] at hf
    have := SetLike.mul_mem_graded (eqStrandDiagram_mem_eqIteratedDeg k s s' f 0)
      (right_mem_eqIteratedDeg h.1 h.2 (eqGen_mem_eqCohomDeg k b (m - f)))
    rw [eqStrandDiagram_bubble]
    convert this using 2
    push_cast [Nat.le_of_lt_succ hf]
    ring
  · have := subsingleton_eqIterated (not_and_or.1 h)
    rw [Subsingleton.elim (∑ f ∈ Finset.range (m + 1), _) (0 : (eqIterated k [s, s']).1)]
    exact zero_mem _

/-- **The element of the equivariant cup** is homogeneous of twice the size of its block. -/
theorem eqCupElement_mem_eqIteratedDeg (k : DimSeq r) (i : Fin r) (cw : Bool) :
    eqCupElement k i cw ∈ eqIteratedDeg k (cupWord i cw) (2 * blockSize k (cupBlock i cw)) := by
  cases cw
  · exact sum_eqStrandDiagram_bubble_mem k (1, i) (-1, i) _ _
  · exact sum_eqStrandDiagram_bubble_mem k (-1, i) (1, i) _ _

/-- The equivariant cup raises degrees by twice the size of its block. -/
theorem eqCup_mem_eqIteratedDeg (k : DimSeq r) (i : Fin r) (cw : Bool) {d : ℤ} {x : EqCohomology k}
    (hx : x ∈ eqCohomDeg k d) :
    eqCup k i cw x ∈ eqIteratedDeg k (cupWord i cw) (d + 2 * blockSize k (cupBlock i cw)) := by
  have h {s s' : ℤˣ × Fin r} {e : ℤ} {y : (eqIterated k [s, s']).1}
      (hy : y ∈ eqIteratedDeg k [s, s'] e) :
      (eqIterated k [s, s']).2.2 x * y ∈ eqIteratedDeg k [s, s'] (d + e) := by
    by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
    · exact SetLike.mul_mem_graded (right_mem_eqIteratedDeg hs.1 hs.2 hx) hy
    · have := subsingleton_eqIterated (not_and_or.1 hs)
      rw [Subsingleton.elim (_ * y) 0]
      exact zero_mem _
  cases cw
  · exact h (eqCupElement_mem_eqIteratedDeg k i false)
  · exact h (eqCupElement_mem_eqIteratedDeg k i true)

/-- Both actions of the equivariant ring of the flag agree on the element of the cup. -/
theorem left_mul_eqCupElement (k : DimSeq r) (i : Fin r) (cw : Bool)
    (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) :
    (eqIterated k (cupWord i cw)).2.1 (Ideal.Quotient.mk _ p) * eqCupElement k i cw =
      (eqIterated k (cupWord i cw)).2.2 (Ideal.Quotient.mk _ p) * eqCupElement k i cw := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  cases cw
  · exact left_mul_eqCup k (s := (1, i)) (s' := (-1, i)) (if_pos rfl) (if_neg h)
      ((if_neg h).trans (if_pos rfl).symm) rfl p
  · exact left_mul_eqCup k (s := (-1, i)) (s' := (1, i)) (if_neg h) (if_pos rfl)
      ((if_pos rfl).trans (if_neg h).symm) rfl p

/-- **The equivariant cup is a map of bimodules.** -/
theorem isEqBimodHom_eqCup (k : DimSeq r) (i : Fin r) (cw : Bool) :
    IsEqBimodHom k (i := []) (eqCup k i cw) := by
  have h (b x : EqCohomology k) : eqCup k i cw (b * x) =
      (eqIterated k (cupWord i cw)).2.2 b * eqCup k i cw x := by
    change (eqIterated k (cupWord i cw)).2.2 (b * x) * eqCupElement k i cw =
      _ * ((eqIterated k (cupWord i cw)).2.2 x * eqCupElement k i cw)
    rw [map_mul, mul_assoc]
  refine ⟨fun p x => (h _ x).trans ?_, h⟩
  change _ * ((eqIterated k (cupWord i cw)).2.2 x * eqCupElement k i cw) =
    _ * ((eqIterated k (cupWord i cw)).2.2 x * eqCupElement k i cw)
  rw [mul_left_comm, mul_left_comm ((eqIterated k (cupWord i cw)).2.1 _), left_mul_eqCupElement]
  rfl

end ComplementaryLemmas.NStepFlag
