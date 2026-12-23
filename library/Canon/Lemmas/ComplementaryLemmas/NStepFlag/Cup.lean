import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CrossingDegree

/-!
# The cups between the bimodules of partial flag varieties

A line moves from one block to another and back.  Its two classes agree on the element that gives
the cup, and so do the left and the right action of the ring of the flag.
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open MvPolynomial _root_.NStepFlag
open scoped TensorProduct

section Composite

variable {β : Type*} [DecidableEq β] {B S P : Type} [CommRing B] [CommRing S] [CommRing P]
  {v : β → PowerSeries P} {n : β → ℕ} {u : β → PowerSeries B} {f₁ t₁ f₂ t₂ : β} {l : P →+* S}
  {r : B →+* S} {x₁ x₂ : S}

/-- A line that moves to another block and back: the left action agrees with the right one on the
last class of the block to which the line first moves. -/
theorem IsComposite.mul_coeff_linInv
    (hP : ∀ {R : Type} [CommRing R] (φ ψ : P →+* R), (∀ b, (v b).map φ = (v b).map ψ) → φ = ψ)
    (hS : IsComposite v n u f₁ t₁ f₂ t₂ l r x₁ x₂) (h₁ : f₁ = t₂) (h₂ : f₂ = t₁) (h : f₁ ≠ t₁)
    (hu : Below (n f₁ + 1) (u f₁)) {q : P →+* B} (hq : ∀ b, (v b).map q = u b) (p : P) :
    l p * PowerSeries.coeff (n f₁) ((u f₁).map r * linInv x₁) =
      r (q p) * PowerSeries.coeff (n f₁) ((u f₁).map r * linInv x₁) := by
  subst h₁ h₂
  set d := (u f₁).map r * linInv x₁ with hd
  have hx : (x₁ - x₂) * PowerSeries.coeff (n f₁) d = 0 := by
    have c₁ : PowerSeries.coeff (n f₁ + 1) (d * lin x₁) = 0 := by
      rw [hd, mul_assoc, mul_comm (linInv x₁), lin_mul_linInv, mul_one]
      exact (hu.map r) _ le_rfl
    have c₂ : PowerSeries.coeff (n f₁ + 1) (d * lin x₂) = 0 := by
      have := hS.root₁ (n f₁ + 1)
      rw [if_pos rfl, factor, if_pos rfl, mul_right_comm] at this
      exact this le_rfl
    rw [coeff_mul_lin] at c₁ c₂
    linear_combination c₁ - c₂
  let J : Ideal S := Ideal.torsionOf S S (PowerSeries.coeff (n f₁) d)
  let π : S →+* S ⧸ J := Ideal.Quotient.mk J
  have hπ : π x₁ = π x₂ := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_torsionOf_iff,
      smul_eq_mul, hx]
  have hf (y : S ⧸ J) (b : β) : factor f₂ f₁ y b * factor f₁ f₂ y b = 1 := by
    unfold factor
    by_cases hb : b = f₁
    · rw [if_pos hb, if_neg (fun e => h (hb.symm.trans e)), if_pos hb, lin_mul_linInv]
    · rw [if_neg hb, if_neg hb]
      split_ifs
      · rw [mul_comm, lin_mul_linInv]
      · rw [mul_one]
  have hl : π.comp l = (π.comp r).comp q := hP _ _ fun b => by
    rw [PowerSeries.map_comp, RingHom.comp_apply, hS.left, map_mul, map_mul, map_factor, map_factor,
      PowerSeries.map_comp, RingHom.comp_apply, hq, PowerSeries.map_comp, RingHom.comp_apply,
      mul_assoc, hπ, hf, mul_one]
  have hJ : l p - r (q p) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hl p
  rwa [Ideal.mem_torsionOf_iff, smul_eq_mul, sub_mul, sub_eq_zero] at hJ

end Composite

variable {r : ℕ}

/-- A diagram of two strands with dots on the first line and a bubble on the right. -/
theorem strandDiagram_bubble (k : DimSeq r) (s s' : ℤˣ × Fin r) (a α : ℕ) (b : Fin (r + 1)) :
    strandDiagram k [s, s'] [(a, 1), (0, X (b, α, false))] =
      strandDiagram k [s, s'] [(a, 1), (0, 1)] * (iterated k [s, s']).2.2 (gen k b α) := by
  let _ := (twoStep s (signedAction [s'] k)).2.2.toAlgebra
  let _ := (iterated k [s']).2.1.toAlgebra
  have h : letterDiagram s' (some k) (0, X (b, α, false)) =
      letterDiagram s' (some k) (0, 1) * (twoStep s' (some k)).2.2 (gen k b α) := by
    rw [letterDiagram_eq, letterDiagram, bubbleEval, aeval_X]
    rfl
  change letterDiagram s (signedAction [s'] k) (a, 1) ⊗ₜ[RingOf (signedAction [s'] k)]
    (show (iterated k [s']).1 from letterDiagram s' (some k) (0, X (b, α, false))) =
      letterDiagram s (signedAction [s'] k) (a, 1) ⊗ₜ[RingOf (signedAction [s'] k)]
        (show (iterated k [s']).1 from letterDiagram s' (some k) (0, 1)) *
          (1 : (twoStep s (signedAction [s'] k)).1) ⊗ₜ[RingOf (signedAction [s'] k)]
            ((iterated k [s']).2.2 (gen k b α))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, h]
  rfl

/-- The generators of the ring of a flag are the coefficients of the total Chern classes. -/
theorem coeff_series_eq_gen (k : DimSeq r) (b : Fin (r + 1)) (α : ℕ) :
    PowerSeries.coeff α (series (relations k) b) = gen k b α := by
  rw [series, PowerSeries.coeff_mk, gen]

/-- An alternating sum of a cup as a coefficient of a power series. -/
theorem sum_neg_one_pow_smul {S : Type*} [CommRing S] (x : S) (c : PowerSeries S) (m : ℕ) :
    ∑ f ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - f) • (x ^ f * PowerSeries.coeff (m - f) c) =
      (-1) ^ m * PowerSeries.coeff m (c * linInv x) := by
  rw [mul_comm c, PowerSeries.coeff_mul, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hf))
  have h : ((-1) ^ f * (-1) ^ f : S) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [linInv, PowerSeries.coeff_mk, neg_pow x, Nat.add_sub_cancel_left, pow_add, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination -(-1) ^ g * x ^ f * PowerSeries.coeff g c * h

/-- The element of a cup, for two letters that move a line to a block `b` and back. -/
theorem left_mul_cup (k : DimSeq r) {s s' : ℤˣ × Fin r} {b : Fin (r + 1)} (h₁ : source s = b)
    (h₂ : target s' = b) (h₃ : source s' = target s) {x : (iterated k [s, s']).1}
    (hx : x = ∑ f ∈ Finset.range (blockSize k b + 1), (-1 : ℤ) ^ (blockSize k b - f) •
      strandDiagram k [s, s'] [(f, 1), (0, X (b, blockSize k b - f, false))])
    (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) :
    (iterated k [s, s']).2.1 (Ideal.Quotient.mk _ p) * x =
      (iterated k [s, s']).2.2 (Ideal.Quotient.mk _ p) * x := by
  by_cases h : IsValid k ∧ (signedAction [s, s'] k).isSome
  · subst h₁
    have hS := isComposite_iterated h.1 h.2
    have := hS.mul_coeff_linInv ringHom_ext_polySeries h₂.symm h₃ (source_ne_target s)
      ((isFlagRing_cohomology k h.1).below _) (map_polySeries _) p
    have hx' : x = (-1) ^ blockSize k (source s) * PowerSeries.coeff (blockSize k (source s))
        ((series (relations k) (source s)).map (iterated k [s, s']).2.2 *
          linInv (line₁ k s s')) := by
      rw [hx, ← sum_neg_one_pow_smul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [strandDiagram_bubble, strandDiagram_eq, pow_zero, mul_one, PowerSeries.coeff_map,
        coeff_series_eq_gen]
    rw [hx', mul_left_comm, mul_left_comm ((iterated k [s, s']).2.2 _)]
    exact congrArg _ this
  · have := subsingleton_iterated (not_and_or.1 h)
    exact Subsingleton.elim _ _

/-- The generators of the ring of a flag are homogeneous. -/
theorem gen_mem_cohomDeg (k : DimSeq r) (b : Fin (r + 1)) (α : ℕ) :
    gen k b α ∈ cohomDeg k (2 * α) := by
  rw [← coeff_series_eq_gen]
  exact isHomogeneous_series b α

/-- The element of a cup is homogeneous. -/
theorem sum_strandDiagram_bubble_mem (k : DimSeq r) (s s' : ℤˣ × Fin r) (m : ℕ) (b : Fin (r + 1)) :
    ∑ f ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - f) •
        strandDiagram k [s, s'] [(f, 1), (0, X (b, m - f, false))] ∈
      iteratedDeg k [s, s'] (2 * m) := by
  by_cases h : IsValid k ∧ (signedAction [s, s'] k).isSome
  · refine sum_mem fun f hf => zsmul_mem ?_ _
    rw [Finset.mem_range] at hf
    have := SetLike.mul_mem_graded (strandDiagram_mem_iteratedDeg k s s' f 0)
      (right_mem_iteratedDeg h.1 h.2 (gen_mem_cohomDeg k b (m - f)))
    rw [strandDiagram_bubble]
    convert this using 2
    push_cast [Nat.le_of_lt_succ hf]
    ring
  · have := subsingleton_iterated (not_and_or.1 h)
    rw [Subsingleton.elim (∑ f ∈ Finset.range (m + 1), _) (0 : (iterated k [s, s']).1)]
    exact zero_mem _

/-- **The element of the cup** is homogeneous of twice the size of its block. -/
theorem cupElement_mem_iteratedDeg (k : DimSeq r) (i : Fin r) (cw : Bool) :
    cupElement k i cw ∈ iteratedDeg k (cupWord i cw) (2 * blockSize k (cupBlock i cw)) := by
  cases cw
  · exact sum_strandDiagram_bubble_mem k (1, i) (-1, i) _ _
  · exact sum_strandDiagram_bubble_mem k (-1, i) (1, i) _ _

/-- The cup raises degrees by twice the size of its block. -/
theorem cup_mem_iteratedDeg (k : DimSeq r) (i : Fin r) (cw : Bool) {d : ℤ} {x : Cohomology k}
    (hx : x ∈ cohomDeg k d) : NStepFlag.cup k i cw x ∈
      iteratedDeg k (cupWord i cw) (d + 2 * blockSize k (cupBlock i cw)) := by
  have h {s s' : ℤˣ × Fin r} {e : ℤ} {y : (iterated k [s, s']).1}
      (hy : y ∈ iteratedDeg k [s, s'] e) :
      (iterated k [s, s']).2.2 x * y ∈ iteratedDeg k [s, s'] (d + e) := by
    by_cases hs : IsValid k ∧ (signedAction [s, s'] k).isSome
    · exact SetLike.mul_mem_graded (right_mem_iteratedDeg hs.1 hs.2 hx) hy
    · have := subsingleton_iterated (not_and_or.1 hs)
      rw [Subsingleton.elim (_ * y) 0]
      exact zero_mem _
  cases cw
  · exact h (cupElement_mem_iteratedDeg k i false)
  · exact h (cupElement_mem_iteratedDeg k i true)

/-- Both actions of the ring of the flag agree on the element of the cup. -/
theorem left_mul_cupElement (k : DimSeq r) (i : Fin r) (cw : Bool)
    (p : MvPolynomial (Fin (r + 1) × ℕ) ℚ) :
    (iterated k (cupWord i cw)).2.1 (Ideal.Quotient.mk _ p) * cupElement k i cw =
      (iterated k (cupWord i cw)).2.2 (Ideal.Quotient.mk _ p) * cupElement k i cw := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  cases cw
  · exact left_mul_cup k (s := (1, i)) (s' := (-1, i)) (if_pos rfl) (if_neg h)
      ((if_neg h).trans (if_pos rfl).symm) rfl p
  · exact left_mul_cup k (s := (-1, i)) (s' := (1, i)) (if_neg h) (if_pos rfl)
      ((if_pos rfl).trans (if_neg h).symm) rfl p

/-- **The cup is a map of bimodules.** -/
theorem isBimodHom_cup (k : DimSeq r) (i : Fin r) (cw : Bool) :
    IsBimodHom k (i := []) (NStepFlag.cup k i cw) := by
  have h (b x : Cohomology k) : NStepFlag.cup k i cw (b * x) =
      (iterated k (cupWord i cw)).2.2 b * NStepFlag.cup k i cw x := by
    change (iterated k (cupWord i cw)).2.2 (b * x) * cupElement k i cw =
      _ * ((iterated k (cupWord i cw)).2.2 x * cupElement k i cw)
    rw [map_mul, mul_assoc]
  refine ⟨fun p x => (h _ x).trans ?_, h⟩
  change _ * ((iterated k (cupWord i cw)).2.2 x * cupElement k i cw) =
    _ * ((iterated k (cupWord i cw)).2.2 x * cupElement k i cw)
  rw [mul_left_comm, mul_left_comm ((iterated k (cupWord i cw)).2.1 _), left_mul_cupElement]
  rfl

end ComplementaryLemmas.NStepFlag
