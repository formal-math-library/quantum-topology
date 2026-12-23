/-
Averaging over the Weyl operators, and the operator of the inverse of a braid word.
-/
import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.BraidRep.GaussTower

/-!
# Averaging over the Weyl operators and inverse braid words

The Weyl operators `BraidRep.weyl χ a b` on the functions on `(ℤ/p)ⁿ`, for a primitive character
`χ` of `ℤ/p`, act irreducibly: the sum of the conjugates of an operator by all of them is `pⁿ`
times its trace.  The operator `BraidRep.gaussWord χ w` of a braid word has, in the basis of the
delta functions, the conjugate transpose of the matrix of the operator of the inverse word, and
the product of the two operators is `p ^ L` for the length `L` of the word; so the operator of a
word is unitary up to the factor `p ^ (L / 2)`.

## Main definitions

* `BraidRep.invWord w`: the inverse of a braid word.

## Main results

* `BraidRep.sum_addChar_dotProduct`: orthogonality of the characters of `(ℤ/p)ⁿ`.
* `BraidRep.sum_weyl_mul_mul_weyl`: the average of the conjugates of an operator by the Weyl
  operators.
* `BraidRep.trace_gaussWord_invWord`: the trace of the operator of the inverse word is the
  conjugate of the trace of the operator of the word.
* `BraidRep.gaussWord_mul_gaussWord_invWord`: the operator of a word times the operator of the
  inverse word.
-/

namespace BraidRep

open Finset Matrix

variable {p : ℕ} {n : ℕ}

/-! ### Averaging over the Weyl operators -/

/-- The trace of an operator on the functions on a finite type is the sum of its diagonal
entries. -/
theorem trace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Module.End ℂ (ι → ℂ)) :
    LinearMap.trace ℂ (ι → ℂ) A = ∑ v, A (Pi.single v 1) v := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), Matrix.trace]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

/-- A character carries a finite sum to the product of the values. -/
theorem addChar_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (χ : AddChar A M)
    (f : ι → A) (s : Finset ι) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Orthogonality of the characters of `(ℤ/p)ⁿ`. -/
theorem sum_addChar_dotProduct [NeZero p] {χ : AddChar (ZMod p) ℂ} (hχ : χ.IsPrimitive)
    (z : Fin n → ZMod p) :
    ∑ b : Fin n → ZMod p, χ (b ⬝ᵥ z) = if z = 0 then (p : ℂ) ^ n else 0 := by
  have h1 : ∀ b : Fin n → ZMod p, χ (b ⬝ᵥ z) = ∏ i, χ (b i * z i) := fun b => by
    rw [dotProduct, addChar_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum fun i t => χ (t * z i)]
  simp_rw [AddChar.sum_mulShift _ hχ, ZMod.card, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.prod_ite_zero]
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [if_neg hz, if_neg]
    intro h
    exact hz (funext fun i => h i (mem_univ i))

/-- An operator on the functions on a finite type through its values on the indicator
functions. -/
theorem apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.End ℂ (ι → ℂ))
    (h : ι → ℂ) (u : ι) : B h u = ∑ v, h v * B (Pi.single v 1) u := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ B h]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : (fun j => if v = j then (1 : ℂ) else 0) = Pi.single v 1 := by
    funext j
    rw [Pi.single_apply]
    simp [eq_comm]
  rw [Pi.smul_apply, smul_eq_mul, e]

/-- The average of the conjugates of an operator by the Weyl operators is its trace. -/
theorem sum_weyl_mul_mul_weyl [NeZero p] {χ : AddChar (ZMod p) ℂ} (hχ : χ.IsPrimitive)
    (B : Module.End ℂ ((Fin n → ZMod p) → ℂ)) :
    ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
        χ (-(b ⬝ᵥ a)) • (weyl χ a b * B * weyl χ (-a) (-b)) =
      ((p : ℂ) ^ n * LinearMap.trace ℂ _ B) • 1 := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, weyl_apply, Module.End.one_apply]
  have key : ∀ a b : Fin n → ZMod p,
      χ (-(b ⬝ᵥ a)) * (χ (b ⬝ᵥ u) * B (weyl χ (-a) (-b) f) (u - a)) =
        ∑ v, χ (b ⬝ᵥ (u - a - v)) * (f (v + a) * B (Pi.single v 1) (u - a)) := by
    intro a b
    rw [apply_eq_sum_single B, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : χ (b ⬝ᵥ (u - a - v)) = χ (-(b ⬝ᵥ a)) * χ (b ⬝ᵥ u) * χ (-b ⬝ᵥ v) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [dotProduct_sub, neg_dotProduct]
      ring
    rw [e, weyl_apply, sub_neg_eq_add]
    ring
  simp_rw [key]
  have key2 : ∀ a : Fin n → ZMod p,
      ∑ b, ∑ v, χ (b ⬝ᵥ (u - a - v)) * (f (v + a) * B (Pi.single v 1) (u - a)) =
        (p : ℂ) ^ n * (f u * B (Pi.single (u - a) 1) (u - a)) := by
    intro a
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_addChar_dotProduct hχ]
    rw [Finset.sum_eq_single (u - a)]
    · simp
    · intro v _ hv
      rw [if_neg, zero_mul]
      intro h
      exact hv (sub_eq_zero.mp h).symm
    · intro h
      exact absurd (mem_univ _) h
  simp_rw [key2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, trace_eq_sum_single,
    ← Equiv.sum_comp (Equiv.subLeft u) fun v => B (Pi.single v 1) v]
  simp only [Equiv.subLeft_apply]
  ring

/-! ### The inverse of a braid word -/

/-- The inverse of a braid word: the letters in the opposite order, with the signs changed. -/
def invWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  (w.map fun a => (a.1, !a.2)).reverse

/-- The inverse of a word with a first letter. -/
theorem invWord_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    invWord (a :: w) = invWord w ++ [(a.1, !a.2)] := by
  simp [invWord]

/-- The operator of a concatenation of braid words is the product of the operators. -/
theorem gaussWord_append [NeZero p] (χ : AddChar (ZMod p) ℂ) (u v : List (Fin (n - 1) × Bool)) :
    gaussWord χ (u ++ v) = gaussWord χ u * gaussWord χ v := by
  induction u with
  | nil => simp [gaussWord]
  | cons a u ih => rw [List.cons_append, gaussWord, gaussWord, ih, mul_assoc]

/-- The conjugate transpose of the matrix of a Weyl operator `W a b` with `b · a = 0` is the
matrix of `W (-a) (-b)`. -/
theorem conjTranspose_toMatrix'_weyl [NeZero p] (χ : AddChar (ZMod p) ℂ) {a b : Fin n → ZMod p}
    (hab : b ⬝ᵥ a = 0) :
    (LinearMap.toMatrix' (weyl χ a b))ᴴ = LinearMap.toMatrix' (weyl χ (-a) (-b)) := by
  ext u v
  rw [conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, weyl_apply,
    weyl_apply, sub_neg_eq_add]
  by_cases h : u + a = v
  · subst h
    rw [add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one,
      Complex.star_def, ← AddChar.map_neg_eq_conj, dotProduct_add, hab, add_zero, neg_dotProduct]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by rw [← e, sub_add_cancel]),
      mul_zero, mul_zero, star_zero]

/-- The matrix of the Gaussian operator with parameter `-q` is the conjugate transpose of the
matrix of the Gaussian operator with parameter `q`. -/
theorem toMatrix'_gaussOp_neg [NeZero p] (χ : AddChar (ZMod p) ℂ) (q : ZMod p)
    (i : Fin (n - 1)) :
    LinearMap.toMatrix' (gaussOp χ (-q) i) = (LinearMap.toMatrix' (gaussOp χ q i))ᴴ := by
  have h0 : ∀ k : ZMod p, (k • (Pi.single (Burau.hi i) 1 : Fin n → ZMod p)) ⬝ᵥ
      (k • (Pi.single (Burau.lo i) 1 : Fin n → ZMod p)) = 0 := fun k => by
    simp [Burau.hi_ne_lo]
  have h1 : ∀ k : ZMod p, (LinearMap.toMatrix' (shiftClock χ i k))ᴴ =
      LinearMap.toMatrix' (shiftClock χ i (-k)) := fun k => by
    rw [shiftClock, conjTranspose_toMatrix'_weyl χ (h0 k), shiftClock, neg_smul, neg_smul]
  simp only [gaussOp, map_sum, map_smul, conjTranspose_sum, conjTranspose_smul, h1,
    Complex.star_def, ← AddChar.map_neg_eq_conj]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply]
  congr 2
  ring

/-- The matrix of the operator of the inverse word is the conjugate transpose of the matrix of
the operator of the word. -/
theorem toMatrix'_gaussWord_invWord [NeZero p] (χ : AddChar (ZMod p) ℂ)
    (w : List (Fin (n - 1) × Bool)) :
    LinearMap.toMatrix' (gaussWord χ (invWord w)) = (LinearMap.toMatrix' (gaussWord χ w))ᴴ := by
  induction w with
  | nil => simp [invWord, gaussWord]
  | cons a w ih =>
    have ha : (bif !a.2 then (2⁻¹ : ZMod p) else -2⁻¹) = -(bif a.2 then 2⁻¹ else -2⁻¹) := by
      rcases a with ⟨i, _ | _⟩ <;> simp
    rw [invWord_cons, gaussWord_append, gaussWord, gaussWord, gaussWord, mul_one,
      LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, conjTranspose_mul, ih, ha,
      toMatrix'_gaussOp_neg]

/-- The trace of the operator of the inverse word is the conjugate of the trace. -/
theorem trace_gaussWord_invWord [NeZero p] (χ : AddChar (ZMod p) ℂ)
    (w : List (Fin (n - 1) × Bool)) :
    LinearMap.trace ℂ _ (gaussWord χ (invWord w)) =
      (starRingEnd ℂ) (LinearMap.trace ℂ _ (gaussWord χ w)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n → ZMod p)),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n → ZMod p)),
    LinearMap.toMatrix_eq_toMatrix', toMatrix'_gaussWord_invWord, trace_conjTranspose]
  rfl

/-- The operator of a word times the operator of the inverse word. -/
theorem gaussWord_mul_gaussWord_invWord [Fact p.Prime] (hp : p ≠ 2) (χ : AddChar (ZMod p) ℂ)
    (hχ : χ.IsPrimitive) (w : List (Fin (n - 1) × Bool)) :
    gaussWord χ w * gaussWord χ (invWord w) = ((p : ℂ) ^ w.length) • 1 := by
  have h2 : (2⁻¹ : ZMod p) ≠ 0 := by
    refine inv_ne_zero fun h => hp ?_
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2
  induction w with
  | nil => simp [invWord, gaussWord]
  | cons a w ih =>
    have ha : (bif !a.2 then (2⁻¹ : ZMod p) else -2⁻¹) = -(bif a.2 then 2⁻¹ else -2⁻¹) := by
      rcases a with ⟨i, _ | _⟩ <;> simp
    have hq : (bif a.2 then (2⁻¹ : ZMod p) else -2⁻¹) ≠ 0 := by
      rcases a with ⟨i, _ | _⟩
      · simpa using h2
      · simpa using h2
    rw [invWord_cons, gaussWord_append, gaussWord, gaussWord, gaussWord, mul_one,
      mul_assoc, ← mul_assoc (gaussWord χ w), ih, smul_mul_assoc, one_mul, mul_smul_comm, ha,
      gaussOp_mul_gaussOp_neg hp χ hχ hq, smul_smul, List.length_cons, pow_succ]

end BraidRep
