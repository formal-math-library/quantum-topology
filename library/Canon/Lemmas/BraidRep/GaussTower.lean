/-
The Gaussian operators in the tower of the functions on `(ℤ/p)ⁿ`: traces and the added site.
-/
import Canon.Lemmas.BraidRep.GaussOp

/-!
# The tower of the Gaussian operators

The functions on `(ℤ/p)ⁿ⁺¹` contain the operators on the functions on `(ℤ/p)ⁿ` through
`BraidRep.addSite`.  This file computes the traces of the Weyl operators, shows that `addSite`
keeps the Weyl operators, the powers of the operators of the generators, the Gaussian operators
and the sums of powers, multiplies the trace by `p`, and has the Markov property: an operator on
the first `n + 1` sites times a nontrivial power of the operator of the last generator has trace
zero.

## Main results

* `BraidRep.sum_char_dotProduct`: the orthogonality of the characters of `(ℤ/p)ⁿ`.
* `BraidRep.trace_weyl`: the trace of a Weyl operator.
* `BraidRep.addSite_weyl`, `BraidRep.addSite_shiftClock`, `BraidRep.addSite_gaussOp`,
  `BraidRep.addSite_sumPow`: adding a site to the operators.
* `BraidRep.trace_addSite`: the trace after adding a site.
* `BraidRep.trace_addSite_mul_shiftClock`: the Markov property.
-/

namespace BraidRep

open Finset

variable {p : ℕ} {n : ℕ}

/-- The trace of an operator on the functions on a finite type is the sum of its diagonal
coefficients in the basis of the delta functions. -/
private theorem trace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Module.End ℂ (ι → ℂ)) :
    LinearMap.trace ℂ _ X = ∑ v, X (Pi.single v 1) v := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix'_apply]

/-- The sum of the values of a primitive character of `ℤ/p` on the multiples of `k ≠ 0` is
zero. -/
private theorem sum_char_mul_eq_zero [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    {k : ZMod p} (hk : k ≠ 0) : ∑ c : ZMod p, χ (k * c) = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (hχ hk)
  simpa [AddChar.mulShift_apply] using h

/-- The sum over `(ℤ/p)ⁿ` of the values of a primitive character at the dot products with a
vector `b ≠ 0` is zero. -/
private theorem sum_char_dotProduct_eq_zero [NeZero p] (χ : AddChar (ZMod p) ℂ)
    (hχ : χ.IsPrimitive) {b : Fin n → ZMod p} (hb : b ≠ 0) :
    ∑ v : Fin n → ZMod p, χ (b ⬝ᵥ v) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hb (funext h)
  obtain ⟨x, hx⟩ : ∃ x, χ (b j * x) ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    refine hχ hj ?_
    ext y
    simpa [AddChar.mulShift_apply] using h y
  have hshift : ∑ v : Fin n → ZMod p, χ (b ⬝ᵥ v) =
      χ (b j * x) * ∑ v : Fin n → ZMod p, χ (b ⬝ᵥ v) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j x : Fin n → ZMod p))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.coe_addRight, dotProduct_add, dotProduct_single, AddChar.map_add_eq_mul, mul_comm]
  have h0 : (1 - χ (b j * x)) * ∑ v : Fin n → ZMod p, χ (b ⬝ᵥ v) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hx
  · exact h

/-- The orthogonality of the characters of `(ℤ/p)ⁿ`: for a primitive character `χ` of `ℤ/p`,
the sum over `v` of the values `χ (b ⬝ᵥ v)` is `p ^ n` if `b = 0` and zero otherwise. -/
theorem sum_char_dotProduct [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (b : Fin n → ZMod p) :
    ∑ v : Fin n → ZMod p, χ (b ⬝ᵥ v) = if b = 0 then (p : ℂ) ^ n else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [ZMod.card]
  · rw [if_neg hb, sum_char_dotProduct_eq_zero χ hχ hb]

/-- The orthogonality of the characters of `(ℤ/p)ⁿ`, summed over the first vector: for a
primitive character `χ` of `ℤ/p`, the sum over `b` of the values `χ (b ⬝ᵥ y)` is `p ^ n` if
`y = 0` and zero otherwise. -/
theorem sum_char_dotProduct' [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (y : Fin n → ZMod p) :
    ∑ b : Fin n → ZMod p, χ (b ⬝ᵥ y) = if y = 0 then (p : ℂ) ^ n else 0 := by
  rw [← sum_char_dotProduct χ hχ y]
  exact Finset.sum_congr rfl fun b _ => by rw [dotProduct_comm]

/-- The trace of a Weyl operator. -/
theorem trace_weyl [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (a b : Fin n → ZMod p) :
    LinearMap.trace ℂ _ (weyl χ a b) = if a = 0 ∧ b = 0 then (p : ℂ) ^ n else 0 := by
  rw [trace_eq_sum_single]
  simp only [weyl_apply]
  by_cases ha : a = 0
  · subst ha
    simpa using sum_char_dotProduct χ hχ b
  · rw [if_neg (fun h => ha h.1)]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h
    exact ha (by simpa using h)

/-- The dot product with a vector extended by zero at the last site. -/
private theorem snoc_zero_dotProduct (b : Fin n → ZMod p) (v : Fin (n + 1) → ZMod p) :
    (Fin.snoc b 0 : Fin (n + 1) → ZMod p) ⬝ᵥ v = b ⬝ᵥ Fin.init v := by
  simp [dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- Subtracting a vector extended by zero at the last site. -/
private theorem sub_snoc_zero (a : Fin n → ZMod p) (v : Fin (n + 1) → ZMod p) :
    v - (Fin.snoc a 0 : Fin (n + 1) → ZMod p) = Fin.snoc (Fin.init v - a) (v (Fin.last n)) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.init]

/-- Adding a site to a Weyl operator. -/
theorem addSite_weyl (χ : AddChar (ZMod p) ℂ) (a b : Fin n → ZMod p) :
    addSite (weyl χ a b) = weyl χ (Fin.snoc a 0 : Fin (n + 1) → ZMod p) (Fin.snoc b 0) := by
  refine LinearMap.ext fun f => funext fun v => ?_
  rw [weyl_apply, snoc_zero_dotProduct, sub_snoc_zero]
  rfl

/-- A multiple of a basis vector extended by zero at the last site. -/
private theorem snoc_smul_single_zero (k : ZMod p) (j : Fin n) :
    (Fin.snoc (k • Pi.single j 1 : Fin n → ZMod p) 0 : Fin (n + 1) → ZMod p) =
      k • Pi.single j.castSucc 1 := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp [Fin.ext_iff, (Fin.is_lt j).ne']
  · simp [Pi.single_apply]

/-- Adding a site to a power of the operator of a generator. -/
theorem addSite_shiftClock (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k : ZMod p) :
    addSite (shiftClock χ i k) =
      shiftClock χ (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) k := by
  rw [shiftClock, addSite_weyl, snoc_smul_single_zero, snoc_smul_single_zero]
  rfl

/-- Adding a site to a Gaussian operator. -/
theorem addSite_gaussOp [NeZero p] (χ : AddChar (ZMod p) ℂ) (q : ZMod p) (i : Fin (n - 1)) :
    addSite (gaussOp χ q i) =
      gaussOp χ q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
  rw [gaussOp, gaussOp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, addSite_shiftClock]

/-- Adding a site to a sum of powers. -/
theorem addSite_sumPow [NeZero p] (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) :
    addSite (sumPow χ i) = sumPow χ (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) := by
  rw [sumPow, sumPow, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [addSite_shiftClock]

/-- The trace of an operator on the first `n` sites times a power of the clock at the added
site: the sum of the values of the character times the trace. -/
private theorem trace_addSite_mul_clock [NeZero p] (χ : AddChar (ZMod p) ℂ)
    (X : Module.End ℂ ((Fin n → ZMod p) → ℂ)) (k : ZMod p) :
    LinearMap.trace ℂ _
        (addSite X * weyl χ 0 (k • Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod p)) =
      (∑ c : ZMod p, χ (k * c)) * LinearMap.trace ℂ _ X := by
  rw [trace_eq_sum_single, trace_eq_sum_single, Finset.mul_sum]
  have hterm : ∀ v : Fin (n + 1) → ZMod p,
      (addSite X * weyl χ 0 (k • Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod p))
          (Pi.single v 1) v =
        χ (k * v (Fin.last n)) * X (Pi.single (Fin.init v) 1) (Fin.init v) := by
    intro v
    have hfun : (fun v' : Fin n → ZMod p =>
        weyl χ 0 (k • Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod p) (Pi.single v 1)
          (Fin.snoc v' (v (Fin.last n)))) =
        χ (k * v (Fin.last n)) • Pi.single (Fin.init v) (1 : ℂ) := by
      funext v'
      rw [weyl_apply, sub_zero, smul_dotProduct, single_dotProduct, one_mul, Fin.snoc_last,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.single_apply, Pi.single_apply]
      congr 1
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [← h, Fin.init_snoc]
      · rw [h, Fin.snoc_init_self]
    change X (fun v' : Fin n → ZMod p =>
        weyl χ 0 (k • Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod p) (Pi.single v 1)
          (Fin.snoc v' (v (Fin.last n)))) (Fin.init v) = _
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hterm]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => ZMod p).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Fin.snocEquiv]

/-- The trace after adding a site. -/
theorem trace_addSite [NeZero p] (X : Module.End ℂ ((Fin n → ZMod p) → ℂ)) :
    LinearMap.trace ℂ _ (addSite X) = (p : ℂ) * LinearMap.trace ℂ _ X := by
  have h := trace_addSite_mul_clock (1 : AddChar (ZMod p) ℂ) X 0
  rw [zero_smul, weyl_zero_zero, mul_one] at h
  rw [h]
  simp [ZMod.card]

/-- The Markov property: an operator on the first `n + 1` sites times a nontrivial power of
the operator of the last generator has trace zero. -/
theorem trace_addSite_mul_shiftClock [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (X : Module.End ℂ ((Fin (n + 1) → ZMod p) → ℂ)) {k : ZMod p} (hk : k ≠ 0) :
    LinearMap.trace ℂ _ (addSite X * shiftClock χ (Fin.last n : Fin (n + 1 + 1 - 1)) k) = 0 := by
  have hsplit : shiftClock χ (Fin.last n : Fin (n + 1 + 1 - 1)) k =
      addSite (weyl χ (k • Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod p) 0) *
        weyl χ 0 (k • Pi.single (Fin.last (n + 1)) 1 : Fin (n + 1 + 1) → ZMod p) := by
    have h0 : (Fin.snoc (0 : Fin (n + 1) → ZMod p) 0 : Fin (n + 1 + 1) → ZMod p) = 0 := by
      funext l
      refine Fin.lastCases ?_ (fun l => ?_) l <;> simp
    have hdot : (k • Pi.single (Fin.last (n + 1)) 1 : Fin (n + 1 + 1) → ZMod p) ⬝ᵥ
        (k • Pi.single (Fin.last n).castSucc 1) = 0 := by
      rw [smul_dotProduct, single_dotProduct, one_mul, Pi.smul_apply, Pi.single_apply,
        if_neg (Fin.castSucc_lt_last _).ne', smul_zero, smul_zero]
    rw [addSite_weyl, weyl_mul, snoc_smul_single_zero, hdot, neg_zero,
      AddChar.map_zero_eq_one, one_smul, add_zero, h0, zero_add]
    rfl
  rw [hsplit, ← mul_assoc, ← map_mul, trace_addSite_mul_clock, sum_char_mul_eq_zero χ hχ hk,
    zero_mul]

end BraidRep
