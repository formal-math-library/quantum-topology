/-
The algebra of the circles of a smoothing: polynomials modulo the differences of the squares.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The algebra of the circles of a smoothing

For a finite type `C` of circles and a field `K` let `Dowlin.squareIdeal K C` be the ideal of
`K[X_a : a ∈ C]` spanned by the differences `X_a ^ 2 - X_b ^ 2`.  The quotient by it is the minus
Khovanov algebra of `C`.  We show that every variable is a non-zero-divisor on it, that killing
one variable `X_a₀` leaves the square-free monomials without `X_a₀`, and we determine its
elements of degree zero and one that are killed by a difference of two variables.

## Main results

* `Dowlin.mem_squareIdeal_of_X_mul_mem`: a variable is a non-zero-divisor on the quotient.
* `Dowlin.mem_sup_span_X_iff`: the quotient with one variable killed has the square-free
  monomials without this variable as a basis.
* `Dowlin.exists_eq_smul_add_of_sub_mul_mem`: a linear form killed by `X_b - X_c` is a multiple
  of `X_b + X_c`.
-/

open MvPolynomial

namespace Dowlin

variable (K : Type*) [Field K] (C : Type*)

/-- The ideal spanned by the differences of the squares of the variables. -/
noncomputable def squareIdeal : Ideal (MvPolynomial C K) :=
  Ideal.span (Set.range fun ab : C × C => X ab.1 ^ 2 - X ab.2 ^ 2)

variable {K C}

/-- The squares of two variables are congruent. -/
theorem sq_sub_sq_mem (a b : C) : (X a ^ 2 - X b ^ 2 : MvPolynomial C K) ∈ squareIdeal K C :=
  Ideal.subset_span ⟨(a, b), rfl⟩

/-- The ideal of the squares vanishes at every vector of signs. -/
theorem eval_eq_zero_of_mem {f : MvPolynomial C K} (hf : f ∈ squareIdeal K C) {v : C → K}
    (hv : ∀ a, v a ^ 2 = 1) : eval v f = 0 := by
  have h : squareIdeal K C ≤ RingHom.ker (eval v) := by
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp [hv a, hv b]
  exact h hf

/-- A nonzero constant is not in the ideal of the squares. -/
theorem eq_zero_of_C_mem {r : K} (h : MvPolynomial.C r ∈ squareIdeal K C) : r = 0 := by
  simpa using eval_eq_zero_of_mem h (v := fun _ => 1) fun _ => one_pow 2

section Linear

variable [Fintype C]

/-- A linear form is the sum of its coefficients times the variables. -/
theorem eq_sum_of_isHomogeneous_one {f : MvPolynomial C K} (hf : f.IsHomogeneous 1) :
    f = ∑ a, coeff (Finsupp.single a 1) f • X a := by
  classical
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X,
    Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [coeff_X, Finsupp.single_left_inj, hb]
  · simp

/-- Flipping one sign changes the value of a linear form by twice its coefficient. -/
theorem eval_sub_eval_update [DecidableEq C] {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    (v : C → K) (a : C) :
    eval v f - eval (Function.update v a (-v a)) f = 2 * (coeff (Finsupp.single a 1) f * v a) := by
  have h := eq_sum_of_isHomogeneous_one hf
  conv_lhs => rw [h]
  simp only [map_sum, smul_eval, eval_X, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a]
  · rw [Function.update_self]
    ring
  · intro b _ hb
    rw [Function.update_of_ne hb, sub_self]
  · simp

variable [CharZero K]

/-- A linear form in the ideal of the squares is zero. -/
theorem eq_zero_of_isHomogeneous_one_of_mem {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    (hmem : f ∈ squareIdeal K C) : f = 0 := by
  classical
  rw [eq_sum_of_isHomogeneous_one hf]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h := eval_sub_eval_update hf (fun _ => (1 : K)) a
  rw [eval_eq_zero_of_mem hmem fun _ => one_pow 2, eval_eq_zero_of_mem hmem] at h
  · have h0 : coeff (Finsupp.single a 1) f = 0 := by simpa using h.symm
    rw [h0, zero_smul]
  · intro b
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Function.update_of_ne hb]

/-- **The linear forms killed by a difference of two variables.** -/
theorem exists_eq_smul_add_of_sub_mul_mem {f : MvPolynomial C K} (hf : f.IsHomogeneous 1)
    {b c : C} (hbc : b ≠ c) (hmem : (X b - X c) * f ∈ squareIdeal K C) :
    ∃ r : K, f = r • (X b + X c) := by
  classical
  -- the values at the sign vectors that separate `b` from `c` vanish
  have key : ∀ v : C → K, (∀ a, v a ^ 2 = 1) → v b = 1 → v c = -1 → eval v f = 0 := by
    intro v hv hb hc
    have h := eval_eq_zero_of_mem hmem hv
    rw [map_mul, map_sub, eval_X, eval_X, hb, hc, mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hv₀ : ∀ a, (Function.update (fun _ => (1 : K)) c (-1)) a ^ 2 = 1 := by
    intro a
    rcases eq_or_ne a c with rfl | ha
    · simp
    · simp [Function.update_of_ne ha]
  have hb₀ : Function.update (fun _ => (1 : K)) c (-1) b = 1 := by
    rw [Function.update_of_ne hbc]
  have hc₀ : Function.update (fun _ => (1 : K)) c (-1) c = -1 := Function.update_self ..
  have hoff : ∀ a, a ≠ b → a ≠ c → coeff (Finsupp.single a 1) f = 0 := by
    intro a hab hac
    have h := eval_sub_eval_update hf (Function.update (fun _ => (1 : K)) c (-1)) a
    rw [key _ hv₀ hb₀ hc₀, key] at h
    · simpa [Function.update_of_ne hac] using h.symm
    · intro x
      rcases eq_or_ne x a with rfl | hx
      · simpa using hv₀ x
      · simpa [Function.update_of_ne hx] using hv₀ x
    · rwa [Function.update_of_ne hab.symm]
    · rwa [Function.update_of_ne hac.symm]
  have hsum : f = coeff (Finsupp.single b 1) f • X b + coeff (Finsupp.single c 1) f • X c := by
    conv_lhs => rw [eq_sum_of_isHomogeneous_one hf]
    exact Fintype.sum_eq_add b c hbc fun a ha => by rw [hoff a ha.1 ha.2, zero_smul]
  refine ⟨coeff (Finsupp.single b 1) f, ?_⟩
  have h := key _ hv₀ hb₀ hc₀
  rw [hsum, map_add, smul_eval, smul_eval, eval_X, eval_X, hb₀, hc₀] at h
  have hcb : coeff (Finsupp.single c 1) f = coeff (Finsupp.single b 1) f := by
    linear_combination -h
  rw [smul_add]
  conv_lhs => rw [hsum, hcb]

end Linear

section NormalForm

variable [Fintype C] [DecidableEq C]

/-- The parities of an exponent. -/
def parity (m : C →₀ ℕ) : C → Bool := fun a => decide (m a % 2 = 1)

/-- The normal form modulo the differences of squares: a monomial goes to the power of one new
variable that counts the squares, at the label of its parities. -/
noncomputable def normalForm : MvPolynomial C K →ₗ[K] ((C → Bool) → Polynomial K) :=
  (basisMonomials C K).constr K fun m => Pi.single (parity m) (Polynomial.X ^ ∑ a, m a / 2)

omit [Fintype C] in
/-- Adding one to an exponent flips its parity. -/
theorem parity_add_single (m : C →₀ ℕ) (a : C) :
    parity (m + Finsupp.single a 1) = Function.update (parity m) a (!parity m a) := by
  funext b
  rcases eq_or_ne b a with rfl | hb
  · simp only [parity, Function.update_self, Finsupp.add_apply, Finsupp.single_eq_same]
    rcases Nat.mod_two_eq_zero_or_one (m b) with h | h <;> simp [Nat.add_mod, h]
  · simp [parity, hb]

omit [DecidableEq C] in
/-- The value of the normal form on a monomial. -/
theorem normalForm_monomial (m : C →₀ ℕ) (r : K) :
    normalForm (monomial m r) =
      r • Pi.single (parity m) (Polynomial.X ^ (∑ a, m a / 2) : Polynomial K) := by
  have h : monomial m r = r • basisMonomials C K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, normalForm, Module.Basis.constr_basis]

/-- Multiplication by a variable, in normal form. -/
theorem normalForm_X_mul (a : C) (f : MvPolynomial C K) (ℓ : C → Bool) :
    normalForm (X a * f) ℓ =
      if ℓ a then normalForm f (Function.update ℓ a false)
      else Polynomial.X * normalForm f (Function.update ℓ a true) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X, monomial_mul, one_mul, add_comm, normalForm_monomial, normalForm_monomial,
      parity_add_single, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    have hhalf : ∑ b, (m + Finsupp.single a 1 : C →₀ ℕ) b / 2 =
        ∑ b, m b / 2 + if parity m a then 1 else 0 := by
      have h1 : ∀ b, (m + Finsupp.single a 1 : C →₀ ℕ) b / 2 =
          m b / 2 + if b = a then (if parity m a then 1 else 0) else 0 := by
        intro b
        rcases eq_or_ne b a with rfl | hb
        · rw [if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same]
          simp only [parity, decide_eq_true_eq]
          split_ifs <;> omega
        · simp [hb]
      rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hhalf]
    rcases hpa : parity m a with _ | _
    · simp only [Bool.not_false, Bool.false_eq_true, if_false, add_zero]
      rcases hla : ℓ a with _ | _
      · rw [if_neg Bool.false_ne_true, Pi.single_eq_of_ne, Pi.single_eq_of_ne, smul_zero, mul_zero]
        · exact fun h => by simpa [hpa] using congrFun h a
        · exact fun h => by simpa [hla] using congrFun h a
      · rw [if_pos rfl]
        congr 1
        simp only [Pi.single_apply]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · rw [h, Function.update_idem, ← hpa, Function.update_eq_self]
        · rw [← h, Function.update_idem, ← hla, Function.update_eq_self]
    · simp only [Bool.not_true, if_true]
      rcases hla : ℓ a with _ | _
      · rw [if_neg Bool.false_ne_true, mul_smul_comm]
        congr 1
        simp only [Pi.single_apply]
        split_ifs with h h' h'
        · rw [pow_succ']
        · exact absurd (by rw [h, Function.update_idem, ← hpa, Function.update_eq_self]) h'
        · exact absurd (by rw [← h', Function.update_idem, ← hla, Function.update_eq_self]) h
        · rw [mul_zero]
      · rw [if_pos rfl, Pi.single_eq_of_ne, Pi.single_eq_of_ne, smul_zero]
        · exact fun h => by simpa [hpa] using congrFun h a
        · exact fun h => by simpa [hla] using congrFun h a
  | add f g hf hg =>
    simp only [mul_add, map_add, Pi.add_apply, hf, hg]
    split_ifs <;> simp

/-- Multiplication by a square, in normal form. -/
theorem normalForm_sq_mul (a : C) (f : MvPolynomial C K) (ℓ : C → Bool) :
    normalForm (X a ^ 2 * f) ℓ = Polynomial.X * normalForm f ℓ := by
  rw [sq, mul_assoc, normalForm_X_mul, normalForm_X_mul, normalForm_X_mul]
  rcases h : ℓ a with _ | _ <;>
    simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, if_true, if_false]
  · rw [← h, Function.update_eq_self]
  · rw [← h, Function.update_eq_self]

/-- The normal form vanishes on the ideal of the squares. -/
theorem normalForm_eq_zero_of_mem {f : MvPolynomial C K} (hf : f ∈ squareIdeal K C) :
    normalForm f = 0 := by
  suffices h : ∀ g, normalForm (g * f) = 0 by simpa using h 1
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    intro g
    funext ℓ
    simp [mul_comm g, sub_mul, normalForm_sq_mul]
  | zero => simp
  | add x y _ _ hx hy => intro g; rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => intro g; rw [smul_eq_mul, ← mul_assoc]; exact hx _

omit [DecidableEq C] in
/-- A monomial is congruent to a power of the square of one variable times its square-free
part. -/
theorem monomial_sub_mem (a₀ : C) (m : C →₀ ℕ) :
    (monomial m 1 - (X a₀ ^ 2) ^ (∑ a, m a / 2) * ∏ a, X a ^ (parity m a).toNat :
      MvPolynomial C K) ∈ squareIdeal K C := by
  rw [← Ideal.Quotient.eq]
  have hsq : ∀ a, Ideal.Quotient.mk (squareIdeal K C) (X a ^ 2) =
      Ideal.Quotient.mk (squareIdeal K C) (X a₀ ^ 2) :=
    fun a => Ideal.Quotient.eq.2 (sq_sub_sq_mem a a₀)
  have hm : (monomial m 1 : MvPolynomial C K) =
      ∏ a, ((X a ^ 2) ^ (m a / 2) * X a ^ (parity m a).toNat) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    simp only [parity]
    rcases Nat.mod_two_eq_zero_or_one (m a) with h | h <;> simp [h] <;> omega
  simp only [hm, map_mul, map_prod, map_pow] at hsq ⊢
  simp only [hsq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **The kernel of the normal form** is the ideal of the squares. -/
theorem mem_squareIdeal_iff [Nonempty C] (f : MvPolynomial C K) :
    f ∈ squareIdeal K C ↔ normalForm f = 0 := by
  refine ⟨normalForm_eq_zero_of_mem, fun h => ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty C›
  -- a linear section of the normal form, up to the ideal
  let back : ((C → Bool) → Polynomial K) →ₗ[K] MvPolynomial C K :=
    ∑ ℓ, LinearMap.mulRight K (∏ a, X a ^ (ℓ a).toNat : MvPolynomial C K) ∘ₗ
      (Polynomial.aeval (X a₀ ^ 2 : MvPolynomial C K)).toLinearMap ∘ₗ LinearMap.proj ℓ
  suffices h' : ∀ g : MvPolynomial C K, g - back (normalForm g) ∈ squareIdeal K C by
    simpa [h] using h' f
  intro g
  induction g using MvPolynomial.induction_on' with
  | monomial m r =>
    have hr : (monomial m r : MvPolynomial C K) = r • monomial m 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, ← smul_sub, normalForm_monomial, one_smul, smul_eq_C_mul]
    refine Ideal.mul_mem_left _ _ ?_
    convert monomial_sub_mem a₀ m using 2
    simp only [back, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
    rw [Finset.sum_eq_single (parity m)]
    · rw [Pi.single_eq_same, map_pow, Polynomial.aeval_X]
    · intro ℓ _ hℓ
      rw [Pi.single_eq_of_ne hℓ, map_zero, zero_mul]
    · simp
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy

/-- **A variable is a non-zero-divisor** modulo the differences of the squares. -/
theorem mem_squareIdeal_of_X_mul_mem {a : C} {f : MvPolynomial C K}
    (h : X a * f ∈ squareIdeal K C) : f ∈ squareIdeal K C := by
  have : Nonempty C := ⟨a⟩
  rw [mem_squareIdeal_iff] at h ⊢
  funext ℓ
  rcases hla : ℓ a with _ | _
  · have h' := congrFun h (Function.update ℓ a true)
    rw [normalForm_X_mul, Function.update_self, if_pos rfl, Function.update_idem, ← hla,
      Function.update_eq_self] at h'
    exact h'
  · have h' := congrFun h (Function.update ℓ a false)
    rw [normalForm_X_mul, Function.update_self, if_neg Bool.false_ne_true, Function.update_idem,
      ← hla, Function.update_eq_self, Pi.zero_apply, mul_eq_zero] at h'
    exact h'.resolve_left Polynomial.X_ne_zero

end NormalForm

section Labels

variable [Fintype C]

/-- The exponent of the square-free monomial of a label. -/
noncomputable def labelExp (ℓ : C → Bool) : C →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => (ℓ a).toNat

/-- The value of the exponent of a label. -/
@[simp]
theorem labelExp_apply (ℓ : C → Bool) (a : C) : labelExp ℓ a = (ℓ a).toNat := rfl

/-- Different labels have different exponents. -/
theorem labelExp_injective : Function.Injective (labelExp : (C → Bool) → C →₀ ℕ) := by
  intro ℓ ℓ' h
  funext a
  have h' := DFunLike.congr_fun h a
  cases hl : ℓ a <;> cases hl' : ℓ' a <;> simp [hl, hl'] at h' ⊢

/-- The square-free monomial of a label as a product of variables. -/
theorem monomial_labelExp (ℓ : C → Bool) :
    (monomial (labelExp ℓ) 1 : MvPolynomial C K) = ∏ a, X a ^ (ℓ a).toNat := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- **The quotient by the squares and one variable**: a polynomial lies in this ideal exactly
when it has no square-free monomial without that variable. -/
theorem mem_sup_span_X_iff (a₀ : C) (f : MvPolynomial C K) :
    f ∈ squareIdeal K C ⊔ Ideal.span {X a₀} ↔
      ∀ ℓ : C → Bool, ℓ a₀ = false → coeff (labelExp ℓ) f = 0 := by
  classical
  constructor
  · intro hf ℓ hℓ
    -- the coefficient vanishes on the multiples of a square and of the killed variable
    have hsq : ∀ (a : C) (q : MvPolynomial C K), coeff (labelExp ℓ) (X a ^ 2 * q) = 0 := by
      intro a q
      rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
      intro h
      have h' := h a
      rw [Finsupp.single_eq_same, labelExp_apply] at h'
      have := Bool.toNat_le (ℓ a)
      omega
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    rw [coeff_add, mul_comm q, coeff_X_mul', if_neg (by simp [hℓ]), add_zero]
    suffices h : ∀ g, coeff (labelExp ℓ) (g * i) = 0 by simpa using h 1
    clear hf
    induction hi using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      intro g
      rw [mul_comm g, sub_mul, coeff_sub, hsq, hsq, sub_zero]
    | zero => simp
    | add x y _ _ hx hy => intro g; rw [mul_add, coeff_add, hx, hy, add_zero]
    | smul r x _ hx => intro g; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  · intro h
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hX : (X a₀ : MvPolynomial C K) ∈ squareIdeal K C ⊔ Ideal.span {X a₀} :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    by_cases h₀ : Finsupp.single a₀ 1 ≤ m
    · obtain ⟨t, rfl⟩ := le_iff_exists_add.1 h₀
      have he : monomial (Finsupp.single a₀ 1 + t) (coeff (Finsupp.single a₀ 1 + t) f) =
          X a₀ * monomial t (coeff (Finsupp.single a₀ 1 + t) f) := by
        rw [X, monomial_mul, one_mul]
      rw [he]
      exact Ideal.mul_mem_right _ _ hX
    · obtain ⟨a, ha⟩ : ∃ a, Finsupp.single a 2 ≤ m := by
        by_contra hno
        simp only [not_exists, Finsupp.single_le_iff, not_le] at hno
        have h₀' : m a₀ = 0 := by
          rw [Finsupp.single_le_iff] at h₀
          omega
        have hm' : labelExp (fun a => decide (m a = 1)) = m := by
          ext a
          have := hno a
          rcases (show m a = 0 ∨ m a = 1 by omega) with h' | h' <;> simp [h']
        have := h (fun a => decide (m a = 1)) (by simp [h₀'])
        rw [hm'] at this
        exact (mem_support_iff.1 hm) this
      obtain ⟨t, rfl⟩ := le_iff_exists_add.1 ha
      have he : monomial (Finsupp.single a 2 + t) (coeff (Finsupp.single a 2 + t) f) =
          X a ^ 2 * monomial t (coeff (Finsupp.single a 2 + t) f) := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul]
      rw [he]
      refine Ideal.mul_mem_right _ _ ?_
      have h2 : (X a ^ 2 : MvPolynomial C K) = (X a ^ 2 - X a₀ ^ 2) + X a₀ * X a₀ := by ring
      rw [h2]
      exact add_mem (Ideal.mem_sup_left (sq_sub_sq_mem a a₀)) (Ideal.mul_mem_right _ _ hX)

/-- A homogeneous polynomial has only square-free monomials of its degree. -/
theorem coeff_labelExp_eq_zero {f : MvPolynomial C K} {k : ℕ} (hf : f.IsHomogeneous k)
    {ℓ : C → Bool} (hk : ∑ a, (ℓ a).toNat ≠ k) : coeff (labelExp ℓ) f = 0 := by
  refine hf.coeff_eq_zero ?_
  rw [Finsupp.degree_eq_sum]
  simpa using hk

end Labels

end Dowlin
