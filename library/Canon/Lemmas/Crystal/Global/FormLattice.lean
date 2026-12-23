/-
Lusztig's form on the crystal lattice of the negative part, and the anti-involution.
-/
import Canon.Lemmas.Crystal.Global.Star
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.Crystal.Loop.SelfDual
import Canon.Lemmas.Crystal.Loop.Uniqueness
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystal lattice `L(∞)` and Lusztig's form

Let `h : QuantumGroup.IntegrableModule.RootForm.LoopOutput C` hold the results of the grand loop, so that
`(L(∞), B(∞))` is a crystal basis of the negative part `f`.  This file shows that Lusztig's form
is regular at `q = 0` on `L(∞)`, that `f̃_i` and `ẽ_i` are adjoint for it at `q = 0`, that the
monomials outside `q L(∞)` are orthonormal at `q = 0`, and that `L(∞)` is the set of the elements
of `f` whose square length is regular at `q = 0`.  Since the anti-involution `*` of `f` preserves
the form, it preserves `L(∞)`.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.stringComponent C i a x`: the component `u_a` of `x` in its
  string decomposition `x = ∑ a, θ_i^(a) u_a`, `e'_i u_a = 0`.

## Main results

* `form_dividedPower_mul_dividedPower_mul`: for `e'_i u = e'_i u' = 0`,
  `(θ_i^(a) u, θ_i^(b) u') = δ_ab (θ_i^(a), θ_i^(a)) (u, u')`.
* `eq_sum_kashiwaraF_pow_stringComponent`, `form_eq_sum_stringComponent`: the string
  decomposition with its components, and the form in terms of them.
* `LoopOutput.form_mem_regularAtZero`: `(L(∞), L(∞)) ⊆ A₀`.
* `LoopOutput.evalZero_form_kashiwaraF`: `(f̃_i x, y) = (x, ẽ_i y)` at `q = 0`, on `L(∞)`.
* `LoopOutput.evalZero_form_mono`: the monomials are orthonormal at `q = 0`.
* `LoopOutput.mem_crystalLattice_iff_form_mem`: `z ∈ L(∞)` if and only if `(z, z) ∈ A₀`.
* `LoopOutput.star_mem_crystalLattice`, `LoopOutput.star_mem_X_smul_crystalLattice`: the
  anti-involution preserves `L(∞)` and `q L(∞)`.
-/

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero evalZero)

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-! ### The form on strings -/

/-- `θ_i^(a+1) = [a+1]⁻¹ θ_i θ_i^(a)`. -/
theorem dividedPower_theta_succ (i : I) (a : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        (a + 1) =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((a : ℤ) + 1))⁻¹ •
        (theta C i *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) a) := by
  rw [mul_dividedPower (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (theta C i) (qFactorial_X_pow_ne_zero (C.d_pos i) (a + 1)), smul_smul,
    inv_mul_cancel₀ (qInt_X_pow_ne_zero (C.d_pos i) a), one_smul]

/-- `(θ_i^(a+1) u, y) = [a+1]⁻¹ (1 - q_i²)⁻¹ (θ_i^(a) u, e'_i y)`. -/
theorem form_dividedPower_succ_mul (i : I) (a : ℕ) (u y : LusztigAlgebraB C) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (a + 1) * u) y =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((a : ℤ) + 1))⁻¹ *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
          form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) a * u) (der C i y)) := by
  rw [dividedPower_theta_succ, smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_assoc, form_theta_mul]

/-- Strings of different lengths are orthogonal, and on strings of the same length the form is
the form of the heads times the square length of the divided power: for `e'_i u = e'_i u' = 0`,
`(θ_i^(a) u, θ_i^(b) u') = δ_ab (θ_i^(a), θ_i^(a)) (u, u')`. -/
theorem form_dividedPower_mul_dividedPower_mul (i : I) (a b : ℕ) {u u' : LusztigAlgebraB C}
    (hu : der C i u = 0) (hu' : der C i u' = 0) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) a * u)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) b * u') =
      if a = b then
        form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) a)
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) a) * form C u u'
      else 0 := by
  have hZ : ∀ (a : ℕ) (u u' : LusztigAlgebraB C), der C i u' = 0 →
      form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) (a + 1) * u) u' = 0 := by
    intro a u u' hu'
    rw [form_dividedPower_succ_mul, hu', map_zero, mul_zero, mul_zero]
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · rw [if_pos rfl, dividedPower_theta_zero, one_mul, one_mul, form_one_one, one_mul]
    · rw [if_neg (by omega), dividedPower_theta_zero, one_mul, form_symm]
      exact hZ b u' u hu
  | succ a ih =>
    rcases b with _ | b
    · rw [if_neg (by omega), dividedPower_theta_zero, one_mul]
      exact hZ a u u' hu'
    · have h1 := ih b
      have h2 := form_dividedPower_succ_mul C i a 1
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) (a + 1))
      have h3 := der_dividedPower_succ_mul C i a (der_one C i)
      rw [mul_one, mul_one] at h2 h3
      rw [form_dividedPower_succ_mul, der_dividedPower_succ_mul C i b hu', map_smul, smul_eq_mul,
        h1]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, if_pos rfl, h2, h3, map_smul, smul_eq_mul]
        ring
      · rw [if_neg hab, if_neg (by omega), mul_zero, mul_zero, mul_zero]

/-- For `e'_i u = e'_i u' = 0`: `(f̃_i^a u, f̃_i^b u') = δ_ab (f̃_i^a 1, f̃_i^a 1) (u, u')`. -/
theorem form_kashiwaraF_pow_kashiwaraF_pow (i : I) (a b : ℕ) {u u' : LusztigAlgebraB C}
    (hu : der C i u = 0) (hu' : der C i u' = 0) :
    form C ((kashiwaraF C i ^ a) u) ((kashiwaraF C i ^ b) u') =
      if a = b then
        form C ((kashiwaraF C i ^ a) 1) ((kashiwaraF C i ^ a) 1) * form C u u'
      else 0 := by
  rw [kashiwaraF_pow_apply_of_der_eq_zero C i a hu, kashiwaraF_pow_apply_of_der_eq_zero C i b hu',
    kashiwaraF_pow_one, form_dividedPower_mul_dividedPower_mul C i a b hu hu']

/-- The square length `(f̃_i^a 1, f̃_i^a 1)` of the divided power `θ_i^(a)` has value `1` at
`q = 0`. -/
theorem evalZero_form_kashiwaraF_pow_one (i : I) (a : ℕ) :
    evalZero (form C ((kashiwaraF C i ^ a) 1) ((kashiwaraF C i ^ a) 1)) = 1 := by
  rw [kashiwaraF_pow_one]
  induction a with
  | zero => rw [dividedPower_theta_zero, form_one_one, Crystal.evalZero_one]
  | succ a ih =>
    rw [form_dividedPower_theta_succ, ← pow_mul]
    refine Crystal.evalZero_mul_eq_one (Crystal.evalZero_inv_eq_one ?_) ih
    rw [Crystal.evalZero_sub (one_mem _) (pow_mem Crystal.X_mem_regularAtZero _),
      Crystal.evalZero_one, Crystal.evalZero_X_pow
        (Nat.mul_ne_zero (C.d_pos i).ne' (by omega)), sub_zero]

/-- The square length `(f̃_i^a 1, f̃_i^a 1)` of the divided power `θ_i^(a)` is regular at
`q = 0`. -/
theorem form_kashiwaraF_pow_one_mem (i : I) (a : ℕ) :
    form C ((kashiwaraF C i ^ a) 1) ((kashiwaraF C i ^ a) 1) ∈ regularAtZero :=
  Crystal.mem_regularAtZero_of_evalZero_eq_one (evalZero_form_kashiwaraF_pow_one C i a)

/-! ### String components -/

/-- The component of string length `a` of `x` along `θ_i`: if `x = ∑ a, θ_i^(a) u_a` with
`e'_i u_a = 0`, this is `u_a = ẽ_i^a x - f̃_i ẽ_i^(a+1) x`. -/
noncomputable def stringComponent (i : I) (a : ℕ) (x : LusztigAlgebraB C) : LusztigAlgebraB C :=
  (kashiwaraE C i ^ a) x - kashiwaraF C i ((kashiwaraE C i ^ (a + 1)) x)

/-- The string components are killed by `e'_i`. -/
theorem der_stringComponent (i : I) (a : ℕ) (x : LusztigAlgebraB C) :
    der C i (stringComponent C i a x) = 0 := by
  unfold stringComponent
  rw [pow_succ', Module.End.mul_apply]
  exact der_sub_kashiwaraF_kashiwaraE C i ((kashiwaraE C i ^ a) x)

/-- The component of length `a` of `ẽ_i x` is the component of length `a + 1` of `x`. -/
theorem stringComponent_kashiwaraE (i : I) (a : ℕ) (x : LusztigAlgebraB C) :
    stringComponent C i a (kashiwaraE C i x) = stringComponent C i (a + 1) x := by
  simp only [stringComponent, pow_succ, Module.End.mul_apply]

/-- `f̃_i x` has no component of length `0`. -/
theorem stringComponent_zero_kashiwaraF (i : I) (x : LusztigAlgebraB C) :
    stringComponent C i 0 (kashiwaraF C i x) = 0 := by
  unfold stringComponent
  rw [pow_zero, Module.End.one_apply, zero_add, pow_one, kashiwaraE_kashiwaraF_apply, sub_self]

/-- The component of length `a + 1` of `f̃_i x` is the component of length `a` of `x`. -/
theorem stringComponent_succ_kashiwaraF (i : I) (a : ℕ) (x : LusztigAlgebraB C) :
    stringComponent C i (a + 1) (kashiwaraF C i x) = stringComponent C i a x := by
  rw [← stringComponent_kashiwaraE, kashiwaraE_kashiwaraF_apply]

/-- `ẽ_i` is locally nilpotent on `f`. -/
theorem exists_kashiwaraE_pow_eq_zero (i : I) (x : LusztigAlgebraB C) :
    ∃ M : ℕ, ∀ k, M ≤ k → (kashiwaraE C i ^ k) x = 0 := by
  refine kashiwara_induction C i
    (P := fun x => ∃ M : ℕ, ∀ k, M ≤ k → (kashiwaraE C i ^ k) x = 0) ?_ ?_ ?_ x
  · exact ⟨0, fun k _ => map_zero _⟩
  · rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun k hk => by
      rw [map_add, hM k (le_of_max_le_left hk), hN k (le_of_max_le_right hk), add_zero]⟩
  · intro n u hu
    refine ⟨n + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← kashiwaraF_pow_apply_of_der_eq_zero C i n hu, add_comm (n + 1) j, pow_add,
      Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      kashiwaraE_pow_kashiwaraF_pow_apply, kashiwaraE_apply_of_der_eq_zero C i hu, map_zero]

/-- The string decomposition of `x` along `θ_i`, with its components:
`x = ∑ a < M, f̃_i^a u_a` as soon as `ẽ_i^M x = 0`. -/
theorem eq_sum_kashiwaraF_pow_stringComponent (i : I) {M : ℕ} {x : LusztigAlgebraB C}
    (hM : (kashiwaraE C i ^ M) x = 0) :
    x = ∑ a ∈ Finset.range M, (kashiwaraF C i ^ a) (stringComponent C i a x) := by
  induction M generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hM
    rw [hM, Finset.range_zero, Finset.sum_empty]
  | succ M ih =>
    have h1 : (kashiwaraE C i ^ M) (kashiwaraE C i x) = 0 := by
      rwa [← Module.End.mul_apply, ← pow_succ]
    have h2 := ih h1
    have h3 : ∑ a ∈ Finset.range M,
        (kashiwaraF C i ^ (a + 1)) (stringComponent C i (a + 1) x) =
          kashiwaraF C i (kashiwaraE C i x) := by
      conv_rhs => rw [h2, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pow_succ', Module.End.mul_apply, stringComponent_kashiwaraE]
    rw [Finset.sum_range_succ', h3]
    unfold stringComponent
    rw [pow_zero, Module.End.one_apply, zero_add, pow_one]
    abel

/-- The form in terms of string components: `(x, y) = ∑ a, (θ_i^(a), θ_i^(a)) (u_a, u'_a)`. -/
theorem form_eq_sum_stringComponent (i : I) {M : ℕ} {x y : LusztigAlgebraB C}
    (hx : (kashiwaraE C i ^ M) x = 0) (hy : (kashiwaraE C i ^ M) y = 0) :
    form C x y = ∑ a ∈ Finset.range M,
      form C ((kashiwaraF C i ^ a) 1) ((kashiwaraF C i ^ a) 1) *
        form C (stringComponent C i a x) (stringComponent C i a y) := by
  conv_lhs =>
    rw [eq_sum_kashiwaraF_pow_stringComponent C i hx,
      eq_sum_kashiwaraF_pow_stringComponent C i hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ =>
    form_kashiwaraF_pow_kashiwaraF_pow C i a b (der_stringComponent C i a x)
      (der_stringComponent C i b y), Finset.sum_ite_eq', if_pos hb]

/-- `(f̃_i x, y) = ∑ a, (θ_i^(a+1), θ_i^(a+1)) (u_a, u'_(a+1))`. -/
theorem form_kashiwaraF_eq_sum (i : I) {M : ℕ} {x y : LusztigAlgebraB C}
    (hx : (kashiwaraE C i ^ M) x = 0) (hy : (kashiwaraE C i ^ M) y = 0) :
    form C (kashiwaraF C i x) y = ∑ a ∈ Finset.range M,
      form C ((kashiwaraF C i ^ (a + 1)) 1) ((kashiwaraF C i ^ (a + 1)) 1) *
        form C (stringComponent C i a x) (stringComponent C i (a + 1) y) := by
  have hx' : (kashiwaraE C i ^ (M + 1)) (kashiwaraF C i x) = 0 := by
    rw [pow_succ, Module.End.mul_apply, kashiwaraE_kashiwaraF_apply, hx]
  have hy' : (kashiwaraE C i ^ (M + 1)) y = 0 := by
    rw [pow_succ', Module.End.mul_apply, hy, map_zero]
  rw [form_eq_sum_stringComponent C i hx' hy', Finset.sum_range_succ',
    stringComponent_zero_kashiwaraF, map_zero, LinearMap.zero_apply, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [stringComponent_succ_kashiwaraF]

/-- `(x, ẽ_i y) = ∑ a, (θ_i^(a), θ_i^(a)) (u_a, u'_(a+1))`. -/
theorem form_kashiwaraE_eq_sum (i : I) {M : ℕ} {x y : LusztigAlgebraB C}
    (hx : (kashiwaraE C i ^ M) x = 0) (hy : (kashiwaraE C i ^ M) y = 0) :
    form C x (kashiwaraE C i y) = ∑ a ∈ Finset.range M,
      form C ((kashiwaraF C i ^ a) 1) ((kashiwaraF C i ^ a) 1) *
        form C (stringComponent C i a x) (stringComponent C i (a + 1) y) := by
  have hy' : (kashiwaraE C i ^ M) (kashiwaraE C i y) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hy, map_zero]
  rw [form_eq_sum_stringComponent C i hx hy']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [stringComponent_kashiwaraE]

/-- `ẽ_i^a` maps `f_ξ` into `f_(ξ - a α_i)`. -/
theorem kashiwaraE_pow_mem_weightSpace (i : I) (a : ℕ) {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ξ) :
    (kashiwaraE C i ^ a) x ∈ weightSpace C (ξ - Finsupp.single i a) := by
  induction a with
  | zero => rwa [pow_zero, Module.End.one_apply, Finsupp.single_zero, tsub_zero]
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, Finsupp.single_add, ← tsub_tsub]
    exact kashiwaraE_mem_weightSpace_sub C i ih

/-- The component of length `a` of an element of `f_ξ` lies in `f_(ξ - a α_i)`. -/
theorem stringComponent_mem_weightSpace (i : I) (a : ℕ) {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ξ) :
    stringComponent C i a x ∈ weightSpace C (ξ - Finsupp.single i a) := by
  have h1 := kashiwaraE_pow_mem_weightSpace C i a hx
  refine sub_mem h1 ?_
  rw [pow_succ', Module.End.mul_apply]
  rcases Nat.eq_zero_or_pos ((ξ - Finsupp.single i a) i) with h0 | h0
  · rw [kashiwaraE_eq_zero_of_mem_weightSpace C i h1 h0, map_zero]
    exact zero_mem _
  · have h2 := kashiwaraF_mem_weightSpace C i (kashiwaraE_mem_weightSpace_sub C i h1)
    rwa [Finsupp.sub_add_single_one_cancel (by omega)] at h2

/-- The form of two `A₀`-combinations is regular at `q = 0` if it is so on the generators. -/
theorem form_mem_of_mem_span {S T : Set (LusztigAlgebraB C)}
    (hST : ∀ s ∈ S, ∀ t ∈ T, form C s t ∈ regularAtZero) {x y : LusztigAlgebraB C}
    (hx : x ∈ Submodule.span regularAtZero S) (hy : y ∈ Submodule.span regularAtZero T) :
    form C x y ∈ regularAtZero := by
  refine Submodule.span_induction (p := fun x _ => form C x y ∈ regularAtZero) ?_ ?_ ?_ ?_ hx
  · intro s hs
    refine Submodule.span_induction (p := fun y _ => form C s y ∈ regularAtZero) ?_ ?_ ?_ ?_ hy
    · exact fun t ht => hST s hs t ht
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro a b _ hb
      change form C s ((a : RatFunc ℚ) • b) ∈ regularAtZero
      rw [map_smul, smul_eq_mul]
      exact mul_mem a.2 hb
  · rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  · intro a b _ hb
    change form C ((a : RatFunc ℚ) • b) y ∈ regularAtZero
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hb

end LusztigAlgebraB


namespace IntegrableModule.RootForm

open LusztigAlgebraB (form stringComponent)

variable {I : Type*} {C : CartanDatum I}

/-! ### The form on the crystal lattice -/

/-- A member of `L(∞)` of weight `ξ` is an `A₀`-combination of monomials of weight `ξ`. -/
theorem LoopOutput.mem_latticePart_of_mem (h : LoopOutput C) {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C) (hξ : x ∈ LusztigAlgebraB.weightSpace C ξ) :
    x ∈ LusztigAlgebraB.latticePart C ξ :=
  h.mem_latticePart_of_smul_vector_mem hξ (n := fun j => ξ j) (fun _ => le_rfl)
    (h.smul_vector_mem hx _)

/-- The string components of a member of `L(∞)` lie in `L(∞)`. -/
theorem LoopOutput.stringComponent_mem_crystalLattice (h : LoopOutput C) (i : I) (a : ℕ)
    {x : LusztigAlgebraB C} (hx : x ∈ LusztigAlgebraB.crystalLattice C) :
    stringComponent C i a x ∈ LusztigAlgebraB.crystalLattice C := by
  have hpow : ∀ k : ℕ, (LusztigAlgebraB.kashiwaraE C i ^ k) x ∈ LusztigAlgebraB.crystalLattice C := by
    intro k
    induction k with
    | zero => rwa [pow_zero, Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact h.kashiwaraE_mem_crystalLattice i ih
  exact sub_mem (hpow a) (LusztigAlgebraB.kashiwaraF_mem_crystalLattice C i (hpow (a + 1)))

/-- Lusztig's form of two monomials is regular at `q = 0`. -/
theorem LoopOutput.form_mono_mem (h : LoopOutput C) (w w' : List I) :
    form C (LusztigAlgebraB.mono C w) (LusztigAlgebraB.mono C w') ∈ regularAtZero := by
  suffices key : ∀ (r : ℕ) (w w' : List I), w.length ≤ r →
      form C (LusztigAlgebraB.mono C w) (LusztigAlgebraB.mono C w') ∈ regularAtZero from
    key w.length w w' le_rfl
  intro r
  induction r with
  | zero =>
    intro w w' hw
    classical
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw), LusztigAlgebraB.mono_nil,
      LusztigAlgebraB.mono, LusztigAlgebraB.form_one_kashiwaraF_monomial]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ r ih =>
    intro w w' hw
    rcases w with _ | ⟨i, w₀⟩
    · exact ih [] w' (Nat.zero_le _)
    · have hw₀ : w₀.length ≤ r := by
        rw [List.length_cons] at hw
        omega
      rw [LusztigAlgebraB.mono_cons]
      obtain ⟨M₁, hM₁⟩ := LusztigAlgebraB.exists_kashiwaraE_pow_eq_zero C i
        (LusztigAlgebraB.mono C w₀)
      obtain ⟨M₂, hM₂⟩ := LusztigAlgebraB.exists_kashiwaraE_pow_eq_zero C i
        (LusztigAlgebraB.mono C w')
      rw [LusztigAlgebraB.form_kashiwaraF_eq_sum C i (hM₁ _ (le_max_left M₁ M₂))
        (hM₂ _ (le_max_right M₁ M₂))]
      refine sum_mem fun a _ => mul_mem (LusztigAlgebraB.form_kashiwaraF_pow_one_mem C i _) ?_
      have h1 := h.mem_latticePart_of_mem
        (h.stringComponent_mem_crystalLattice i a (LusztigAlgebraB.mono_mem_crystalLattice C w₀))
        (LusztigAlgebraB.stringComponent_mem_weightSpace C i a
          (LusztigAlgebraB.mono_mem_weightSpace C w₀))
      have h2 := h.stringComponent_mem_crystalLattice i (a + 1)
        (LusztigAlgebraB.mono_mem_crystalLattice C w')
      refine LusztigAlgebraB.form_mem_of_mem_span C ?_ h1 h2
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', rfl⟩
      refine ih v v' ?_
      have hv' : LusztigFree.weight v = LusztigFree.weight w₀ - Finsupp.single i a := hv
      rw [← degree_weight v, hv']
      exact (degree_sub_single_le _ i a).trans (by rw [degree_weight]; exact hw₀)

/-- Lusztig's form is regular at `q = 0` on `L(∞)`. -/
theorem LoopOutput.form_mem_regularAtZero (h : LoopOutput C) {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C) (hy : y ∈ LusztigAlgebraB.crystalLattice C) :
    form C x y ∈ regularAtZero := by
  refine LusztigAlgebraB.form_mem_of_mem_span C ?_ hx hy
  rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩
  exact h.form_mono_mem v v'

/-- At `q = 0`, Lusztig's form of a member of `L(∞)` and a member of `q L(∞)` vanishes. -/
theorem LoopOutput.evalZero_form_of_mem_X_smul (h : LoopOutput C) {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C)
    (hy : y ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    evalZero (form C x y) = 0 := by
  rw [Crystal.mem_X_smul_iff] at hy
  have h1 : form C x y = RatFunc.X * form C x ((RatFunc.X : RatFunc ℚ)⁻¹ • y) := by
    rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ RatFunc.X_ne_zero]
  rw [h1]
  exact Crystal.evalZero_X_mul (h.form_mem_regularAtZero hx hy)

/-- At `q = 0`, Lusztig's form on `L(∞)` depends on the second argument modulo `q L(∞)`
only. -/
theorem LoopOutput.evalZero_form_congr (h : LoopOutput C) {x y y' : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C) (hy' : y' ∈ LusztigAlgebraB.crystalLattice C)
    (hyy' : y - y' ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    evalZero (form C x y) = evalZero (form C x y') := by
  have h1 : form C x y = form C x y' + form C x (y - y') := by
    rw [map_sub]
    ring
  rw [h1, Crystal.evalZero_add (h.form_mem_regularAtZero hx hy')
    (h.form_mem_regularAtZero hx (Crystal.X_smul_le _ hyy')),
    h.evalZero_form_of_mem_X_smul hx hyy', add_zero]

/-- At `q = 0`, `f̃_i` and `ẽ_i` are adjoint for Lusztig's form on `L(∞)`. -/
theorem LoopOutput.evalZero_form_kashiwaraF (h : LoopOutput C) (i : I) {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C) (hy : y ∈ LusztigAlgebraB.crystalLattice C) :
    evalZero (form C (LusztigAlgebraB.kashiwaraF C i x) y) =
      evalZero (form C x (LusztigAlgebraB.kashiwaraE C i y)) := by
  obtain ⟨M₁, hM₁⟩ := LusztigAlgebraB.exists_kashiwaraE_pow_eq_zero C i x
  obtain ⟨M₂, hM₂⟩ := LusztigAlgebraB.exists_kashiwaraE_pow_eq_zero C i y
  have hx' := hM₁ _ (le_max_left M₁ M₂)
  have hy' := hM₂ _ (le_max_right M₁ M₂)
  have hmem : ∀ a : ℕ, form C (stringComponent C i a x) (stringComponent C i (a + 1) y) ∈
      regularAtZero := fun a =>
    h.form_mem_regularAtZero (h.stringComponent_mem_crystalLattice i a hx)
      (h.stringComponent_mem_crystalLattice i (a + 1) hy)
  rw [LusztigAlgebraB.form_kashiwaraF_eq_sum C i hx' hy',
    LusztigAlgebraB.form_kashiwaraE_eq_sum C i hx' hy',
    Crystal.evalZero_sum _ _ fun a _ =>
      mul_mem (LusztigAlgebraB.form_kashiwaraF_pow_one_mem C i (a + 1)) (hmem a),
    Crystal.evalZero_sum _ _ fun a _ =>
      mul_mem (LusztigAlgebraB.form_kashiwaraF_pow_one_mem C i a) (hmem a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Crystal.evalZero_mul (LusztigAlgebraB.form_kashiwaraF_pow_one_mem C i (a + 1)) (hmem a),
    Crystal.evalZero_mul (LusztigAlgebraB.form_kashiwaraF_pow_one_mem C i a) (hmem a),
    LusztigAlgebraB.evalZero_form_kashiwaraF_pow_one,
    LusztigAlgebraB.evalZero_form_kashiwaraF_pow_one]

open Classical in
/-- The monomials outside `q L(∞)` are orthonormal at `q = 0` for Lusztig's form: the value at
`q = 0` of the form of two of them is `1` if they have the same class modulo `q L(∞)` and `0`
otherwise. -/
theorem LoopOutput.evalZero_form_mono (h : LoopOutput C) (w w' : List I)
    (hw : LusztigAlgebraB.mono C w ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
    (hw' : LusztigAlgebraB.mono C w' ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    evalZero (form C (LusztigAlgebraB.mono C w) (LusztigAlgebraB.mono C w')) =
      if (Submodule.Quotient.mk (LusztigAlgebraB.mono C w) : LusztigAlgebraB C ⧸
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
        Submodule.Quotient.mk (LusztigAlgebraB.mono C w') then 1 else 0 := by
  induction w generalizing w' with
  | nil =>
    rw [LusztigAlgebraB.mono_nil]
    rcases w' with _ | ⟨j, v⟩
    · rw [LusztigAlgebraB.mono_nil, LusztigAlgebraB.form_one_one, Crystal.evalZero_one, if_pos rfl]
    · have h0 : form C 1 (LusztigAlgebraB.mono C (j :: v)) = 0 := by
        rw [LusztigAlgebraB.mono, LusztigAlgebraB.form_one_kashiwaraF_monomial, if_neg (by simp)]
      rw [h0, Crystal.evalZero_zero, if_neg]
      intro hc
      rw [Submodule.Quotient.eq] at hc
      have h1 := h.evalZero_form_of_mem_X_smul (LusztigAlgebraB.mono_mem_crystalLattice C []) hc
      rw [LusztigAlgebraB.mono_nil, map_sub, LusztigAlgebraB.form_one_one, h0, sub_zero,
        Crystal.evalZero_one] at h1
      exact one_ne_zero h1
  | cons i w₀ ih =>
    rw [LusztigAlgebraB.mono_cons] at hw ⊢
    have hw₀ : LusztigAlgebraB.mono C w₀ ∉
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C :=
      fun hc => hw (LusztigAlgebraB.kashiwaraF_mem_X_smul C i hc)
    have hx₀ := LusztigAlgebraB.mono_mem_crystalLattice C w₀
    have hbx : (Submodule.Quotient.mk (LusztigAlgebraB.mono C w₀) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
          LusztigAlgebraB.crystalImage C :=
      (LusztigAlgebraB.mk_mem_crystalImage_iff C).mpr
        ⟨hw₀, w₀, by rw [sub_self]; exact zero_mem _⟩
    have hby : (Submodule.Quotient.mk (LusztigAlgebraB.mono C w') : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
          LusztigAlgebraB.crystalImage C :=
      (LusztigAlgebraB.mk_mem_crystalImage_iff C).mpr
        ⟨hw', w', by rw [sub_self]; exact zero_mem _⟩
    have hiff := h.f_eq_iff i hbx hby
    rw [h.evalZero_form_kashiwaraF i hx₀ (LusztigAlgebraB.mono_mem_crystalLattice C w')]
    by_cases hE : LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w') ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C
    · rw [h.evalZero_form_of_mem_X_smul hx₀ hE, if_neg]
      intro hc
      have h1 := hiff.mp hc
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hE] at h1
      exact hw₀ ((Submodule.Quotient.mk_eq_zero _).mp h1.symm)
    · obtain ⟨w'', hE'⟩ := (h.kashiwaraE_mono i w').resolve_left hE
      have hw'' : LusztigAlgebraB.mono C w'' ∉
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
        intro hc
        have h1 := add_mem hE' hc
        rw [sub_add_cancel] at h1
        exact hE h1
      have hmk : (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i
          (LusztigAlgebraB.mono C w')) : LusztigAlgebraB C ⧸
            (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
          Submodule.Quotient.mk (LusztigAlgebraB.mono C w'') :=
        (Submodule.Quotient.eq _).mpr hE'
      rw [hmk] at hiff
      rw [h.evalZero_form_congr hx₀ (LusztigAlgebraB.mono_mem_crystalLattice C w'') hE',
        ih w'' hw₀ hw'']
      by_cases hc : (Submodule.Quotient.mk (LusztigAlgebraB.mono C w₀) : LusztigAlgebraB C ⧸
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
            Submodule.Quotient.mk (LusztigAlgebraB.mono C w'')
      · rw [if_pos hc, if_pos (hiff.mpr hc.symm)]
      · rw [if_neg hc, if_neg fun h' => hc (hiff.mp h').symm]

/-- Lusztig's form is positive at `q = 0` on `L(∞)` outside `q L(∞)`. -/
theorem LoopOutput.evalZero_form_self_pos (h : LoopOutput C) {y : LusztigAlgebraB C}
    (hy : y ∈ LusztigAlgebraB.crystalLattice C)
    (hy' : y ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    0 < evalZero (form C y y) := by
  classical
  obtain ⟨c, t, htB, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp
    (h.isCrystalBasis.basis_span y hy)
  -- one monomial in each class
  have hex : ∀ b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C,
      ∃ w : List I, b ∈ LusztigAlgebraB.crystalImage C →
        b = Submodule.Quotient.mk (LusztigAlgebraB.mono C w) := by
    intro b
    by_cases hb : b ∈ LusztigAlgebraB.crystalImage C
    · obtain ⟨w, hw⟩ := hb.2
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun hb' => absurd hb' hb⟩
  choose W hW using hex
  have hWq : ∀ b ∈ t, LusztigAlgebraB.mono C (W b) ∉
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
    intro b hb hc
    exact (htB hb).1 ((hW b (htB hb)).trans ((Submodule.Quotient.mk_eq_zero _).mpr hc))
  have hB : ∀ j ∈ t, ∀ k ∈ t, form C (LusztigAlgebraB.mono C (W j)) (LusztigAlgebraB.mono C (W k)) ∈
      regularAtZero := fun j _ k _ => h.form_mono_mem _ _
  have hB0 : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
      evalZero (form C (LusztigAlgebraB.mono C (W j)) (LusztigAlgebraB.mono C (W k))) = 0 := by
    intro j hj k hk hjk
    rw [h.evalZero_form_mono _ _ (hWq j hj) (hWq k hk), if_neg]
    rw [← hW j (htB hj), ← hW k (htB hk)]
    exact hjk
  have hB1 : ∀ j ∈ t,
      evalZero (form C (LusztigAlgebraB.mono C (W j)) (LusztigAlgebraB.mono C (W j))) = 1 := by
    intro j hj
    rw [h.evalZero_form_mono _ _ (hWq j hj) (hWq j hj), if_pos rfl]
  -- the combination of monomials congruent to `y`
  set y' : LusztigAlgebraB C :=
    ∑ b ∈ t, algebraMap ℚ (RatFunc ℚ) (c b) • LusztigAlgebraB.mono C (W b) with hy'_def
  have hc : ∀ b ∈ t, algebraMap ℚ (RatFunc ℚ) (c b) ∈ regularAtZero :=
    fun b _ => Subalgebra.algebraMap_mem _ _
  have hy'L : y' ∈ LusztigAlgebraB.crystalLattice C :=
    sum_mem fun b hb => (LusztigAlgebraB.crystalLattice C).smul_mem ⟨_, hc b hb⟩
      (LusztigAlgebraB.mono_mem_crystalLattice C (W b))
  have hyy' : y - y' ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
    rw [← Submodule.Quotient.eq, ← hsum, hy'_def, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Submodule.mkQ_apply, algebraMap_smul, Submodule.Quotient.mk_smul, ← hW b (htB hb)]
  have hpair : ∀ k ∈ t, form C y' (LusztigAlgebraB.mono C (W k)) ∈ regularAtZero ∧
      evalZero (form C y' (LusztigAlgebraB.mono C (W k))) = c k := by
    intro k hk
    have h1 := Crystal.evalZero_bilin_sum_smul t (form C)
      (fun b => LusztigAlgebraB.mono C (W b)) hB hB0 hB1 hc hk
    rw [Crystal.evalZero_algebraMap] at h1
    exact h1
  have hself : evalZero (form C y' y') = ∑ k ∈ t, c k * c k := by
    have h1 : form C y' y' = ∑ k ∈ t, algebraMap ℚ (RatFunc ℚ) (c k) *
        form C y' (LusztigAlgebraB.mono C (W k)) := by
      conv_lhs => rw [hy'_def, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [h1, Crystal.evalZero_sum _ _ fun k hk => mul_mem (hc k hk) (hpair k hk).1]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Crystal.evalZero_mul (hc k hk) (hpair k hk).1, Crystal.evalZero_algebraMap,
      (hpair k hk).2]
  have heq : evalZero (form C y y) = evalZero (form C y' y') := by
    rw [h.evalZero_form_congr hy hy'L hyy', LusztigAlgebraB.form_symm,
      h.evalZero_form_congr hy'L hy'L hyy']
  rw [heq, hself]
  -- some coefficient is not zero
  have hne : ∃ k ∈ t, c k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hy'
    rw [← Submodule.Quotient.mk_eq_zero, ← hsum]
    exact Finset.sum_eq_zero fun k hk => by rw [hcon k hk, zero_smul]
  obtain ⟨k, hk, hck⟩ := hne
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, hk, mul_self_pos.mpr hck⟩

/-- **The crystal lattice `L(∞)` by Lusztig's form**: an element `z` of `f` whose square length
`(z, z)` is regular at `q = 0` lies in `L(∞)`. -/
theorem LoopOutput.mem_crystalLattice_of_form_mem (h : LoopOutput C) {z : LusztigAlgebraB C}
    (hz : form C z z ∈ regularAtZero) : z ∈ LusztigAlgebraB.crystalLattice C := by
  classical
  obtain ⟨S, -, hspan, hL⟩ := h.lattice
  have hex : ∃ N : ℕ, (RatFunc.X : RatFunc ℚ) ^ N • z ∈ LusztigAlgebraB.crystalLattice C := by
    obtain ⟨N, hN⟩ := Crystal.exists_X_pow_smul_mem_span hspan z
    exact ⟨N, hL ▸ hN⟩
  cases hm : Nat.find hex with
  | zero =>
    have h1 := Nat.find_spec hex
    rwa [hm, pow_zero, one_smul] at h1
  | succ k =>
    exfalso
    have h1 := Nat.find_spec hex
    rw [hm] at h1
    have h2 : (RatFunc.X : RatFunc ℚ) ^ k • z ∉ LusztigAlgebraB.crystalLattice C :=
      Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self k)
    have h3 : (RatFunc.X : RatFunc ℚ) ^ (k + 1) • z ∉
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
      rw [Crystal.mem_X_smul_iff, pow_succ', mul_smul, inv_smul_smul₀ RatFunc.X_ne_zero]
      exact h2
    have h4 := h.evalZero_form_self_pos h1 h3
    have h5 : form C ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • z)
        ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • z) =
          RatFunc.X * (RatFunc.X ^ (2 * k + 1) * form C z z) := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h5, Crystal.evalZero_X_mul (mul_mem (pow_mem Crystal.X_mem_regularAtZero _) hz)] at h4
    exact lt_irrefl _ h4

/-- `L(∞)` is the set of the elements of `f` whose square length for Lusztig's form is regular
at `q = 0`. -/
theorem LoopOutput.mem_crystalLattice_iff_form_mem (h : LoopOutput C) (z : LusztigAlgebraB C) :
    z ∈ LusztigAlgebraB.crystalLattice C ↔ form C z z ∈ regularAtZero :=
  ⟨fun hz => h.form_mem_regularAtZero hz hz, fun hz => h.mem_crystalLattice_of_form_mem hz⟩

/-! ### The anti-involution and the crystal lattice -/

/-- The anti-involution `*` of `f` preserves the crystal lattice `L(∞)`. -/
theorem LoopOutput.star_mem_crystalLattice (h : LoopOutput C) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.crystalLattice C) :
    LusztigAlgebraB.star C x ∈ LusztigAlgebraB.crystalLattice C := by
  rw [h.mem_crystalLattice_iff_form_mem, LusztigAlgebraB.form_star]
  exact (h.mem_crystalLattice_iff_form_mem x).mp hx

/-- The anti-involution `*` of `f` preserves `q L(∞)`. -/
theorem LoopOutput.star_mem_X_smul_crystalLattice (h : LoopOutput C) {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    LusztigAlgebraB.star C x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  rw [← map_smul]
  exact h.star_mem_crystalLattice hx

end IntegrableModule.RootForm

end QuantumGroup
