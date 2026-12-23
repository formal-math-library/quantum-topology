/-
Tests of the square root `k` of the function `S` on labels.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.LabelSquareRoot
import Canon.AlgebraicTopology.TQFT.ModularFunctor.TangleFromTQFT
import Mathlib.Analysis.Complex.Basic
import Canon.CategoryTheory.Monoidal.Fusion.NormalizationScalars.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests of the square root `k` of `S`

* Values: for two labels with `S = 4` and `S = 9` the numbers `2` and `-3` give a choice, with
  the value `-6` on the sequence of the two labels; `S` itself is not a choice, and no choice has
  the value `S(x) = 36` on that sequence.
* The extension to sequences: the value is `1` on the empty sequence, multiplicative under
  concatenation and independent of the order of the terms, and `k(x) ^ 2 = S(x)`.
* The choice: one exists for every `S`, it is determined by its values on the labels, no value
  is zero, two choices differ by a sign at every label, and the sign may be changed at any set of
  labels.
* The links: the normalization scalars of a label set with quantum dimensions, among them those
  of the super lines, are a choice for `S(a) = dim_q(a) / X`, and the squares of its values are
  the weights of the sequences; a square root of the function `S` of a modular functor with duality with its
  product along sequences is a choice in the present sense.
-/

namespace LabelSquareRootSanity

variable {L : Type*} {S : L → ℂˣ}

/-! ### The choice made of the values on the labels -/

/-- The choice of `k` with the given square roots `f a` of the `S(a)` on the labels. -/
def ofFun (f : L → ℂ) (hf : ∀ a, f a * f a = S a) : LabelSquareRoot S where
  k x := (x.map f).prod
  k_mul_self a := by simpa using hf a
  k_eq_prod x := by simp

/-- The choice made of the square roots `f a` has the value `f a` on the label `a`. -/
theorem ofFun_k_singleton (f : L → ℂ) (hf : ∀ a, f a * f a = S a) (a : L) :
    (ofFun f hf).k [a] = f a := by
  simp [ofFun]

/-! ### Values -/

/-- Two labels with `S = 4` and `S = 9`: the numbers `2` and `-3` are a choice of `k` on the
labels, and `k` has the value `2 * (-3) = -6` on the sequence of the two labels. -/
theorem exists_two_neg_three :
    ∃ K : LabelSquareRoot (fun b : Bool =>
        if b then Units.mk0 (4 : ℂ) (by norm_num) else Units.mk0 (9 : ℂ) (by norm_num)),
      K.k [true] = 2 ∧ K.k [false] = -3 ∧ K.k [true, false] = -6 := by
  refine ⟨ofFun (fun b => if b then 2 else -3) fun b => ?_, ?_, ?_, ?_⟩
  · cases b <;> norm_num
  · simp [ofFun]
  · simp [ofFun]
  · simp only [ofFun, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, if_true,
      Bool.false_eq_true, if_false]
    norm_num

/-- The function `S` itself is not a choice of `k`: for a label with `S = 4` the number `k` is
not `4`. -/
theorem not_exists_k_eq_four :
    ¬ ∃ K : LabelSquareRoot (fun b : Bool =>
        if b then Units.mk0 (4 : ℂ) (by norm_num) else Units.mk0 (9 : ℂ) (by norm_num)),
      K.k [true] = 4 := by
  rintro ⟨K, h⟩
  have h1 := K.k_mul_self true
  rw [h] at h1
  norm_num at h1

/-! ### The extension to sequences -/

/-- The empty sequence has the value `1`. -/
theorem k_nil (K : LabelSquareRoot S) : K.k [] = 1 := by
  rw [K.k_eq_prod]
  rfl

/-- A sequence with a first term `a` has the value of the rest multiplied by `k(a)`. -/
theorem k_cons (K : LabelSquareRoot S) (a : L) (x : List L) :
    K.k (a :: x) = K.k [a] * K.k x := by
  rw [K.k_eq_prod (a :: x), K.k_eq_prod x, List.map_cons, List.prod_cons]

/-- The value is multiplicative under the concatenation of sequences. -/
theorem k_append (K : LabelSquareRoot S) (x y : List L) :
    K.k (x ++ y) = K.k x * K.k y := by
  rw [K.k_eq_prod (x ++ y), K.k_eq_prod x, K.k_eq_prod y, List.map_append, List.prod_append]

/-- The value does not depend on the order of the terms of the sequence. -/
theorem k_perm (K : LabelSquareRoot S) {x y : List L} (h : x.Perm y) : K.k x = K.k y := by
  rw [K.k_eq_prod x, K.k_eq_prod y]
  exact (h.map _).prod_eq

/-- The value on the sequence `a_1 … a_n` is the printed product `k(a_1) ⋯ k(a_n)`. -/
theorem k_ofFn (K : LabelSquareRoot S) {n : ℕ} (f : Fin n → L) :
    K.k (List.ofFn f) = ∏ i, K.k [f i] := by
  rw [K.k_eq_prod, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The square of `k(x)` is `S(x)`, the product of the `S(a)` along the sequence `x`. -/
theorem k_sq (K : LabelSquareRoot S) (x : List L) :
    K.k x ^ 2 = (x.map fun a => (S a : ℂ)).prod := by
  induction x with
  | nil => simp [k_nil]
  | cons a x ih => rw [k_cons, mul_pow, ih, sq, K.k_mul_self a, List.map_cons, List.prod_cons]

/-- No value of `k` is zero, as no `S(a)` is. -/
theorem k_ne_zero (K : LabelSquareRoot S) (x : List L) : K.k x ≠ 0 := by
  intro h
  have h1 := k_sq K x
  rw [h, zero_pow two_ne_zero] at h1
  have h2 : (x.map fun a => (S a : ℂ)).prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff, List.mem_map]
    rintro ⟨a, -, ha⟩
    exact (S a).ne_zero ha
  exact h2 h1.symm

/-- No choice has the value `S(x)` in place of a square root of it: with `S = 4` and `S = 9` on
two labels the value on the sequence of the two is not `36`. -/
theorem k_ne_thirty_six (K : LabelSquareRoot (fun b : Bool =>
      if b then Units.mk0 (4 : ℂ) (by norm_num) else Units.mk0 (9 : ℂ) (by norm_num))) :
    K.k [true, false] ≠ 36 := by
  intro h
  have h1 := k_sq K [true, false]
  rw [h] at h1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, if_true,
    Bool.false_eq_true, if_false, Units.val_mk0] at h1
  norm_num at h1

/-! ### The choice -/

/-- A choice of `k` is determined by its values on the labels. -/
theorem eq_of_singleton {K K' : LabelSquareRoot S} (h : ∀ a, K.k [a] = K'.k [a]) : K = K' := by
  have hk : K.k = K'.k := by
    funext x
    rw [K.k_eq_prod, K'.k_eq_prod]
    simp only [h]
  cases K
  cases K'
  cases hk
  rfl

/-- Every choice is the one made of its values on the labels. -/
theorem eq_ofFun (K : LabelSquareRoot S) : K = ofFun (fun a => K.k [a]) K.k_mul_self :=
  eq_of_singleton fun a => (ofFun_k_singleton (fun a => K.k [a]) K.k_mul_self a).symm

/-- A choice of `k` exists for every function `S` to the nonzero complex numbers. -/
theorem nonempty : Nonempty (LabelSquareRoot S) := by
  choose f hf using fun a => IsAlgClosed.exists_pow_nat_eq ((S a : ℂˣ) : ℂ) two_pos
  exact ⟨ofFun f fun a => by rw [← sq, hf a]⟩

/-- Two choices differ by a sign on every sequence; on a label, `k(a)` is one of the two square
roots of `S(a)`. -/
theorem eq_or_eq_neg (K K' : LabelSquareRoot S) (x : List L) :
    K'.k x = K.k x ∨ K'.k x = -K.k x := by
  have h : K'.k x ^ 2 = K.k x ^ 2 := (k_sq K' x).trans (k_sq K x).symm
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- The square root is chosen for every label on its own: changing the sign of `k(a)` at the
labels of any set gives a choice again. -/
theorem exists_neg_on (K : LabelSquareRoot S) (s : Set L) :
    ∃ K' : LabelSquareRoot S, (∀ a ∈ s, K'.k [a] = -K.k [a]) ∧ ∀ a ∉ s, K'.k [a] = K.k [a] := by
  classical
  refine ⟨ofFun (fun a => if a ∈ s then -K.k [a] else K.k [a]) fun a => ?_, fun a ha => ?_,
    fun a ha => ?_⟩
  · by_cases ha : a ∈ s
    · rw [if_pos ha, neg_mul_neg]
      exact K.k_mul_self a
    · rw [if_neg ha]
      exact K.k_mul_self a
  · rw [ofFun_k_singleton, if_pos ha]
  · rw [ofFun_k_singleton, if_neg ha]

/-- A choice of `k` is never the only one when there is a label: changing all the signs gives
another choice. -/
theorem exists_ne [Nonempty L] (K : LabelSquareRoot S) : ∃ K' : LabelSquareRoot S, K' ≠ K := by
  obtain ⟨K', h, -⟩ := exists_neg_on K Set.univ
  refine ⟨K', fun h' => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty L›
  have h1 := h a (Set.mem_univ a)
  rw [h'] at h1
  have h2 : (2 : ℂ) * K.k [a] = 0 := by linear_combination h1
  exact k_ne_zero K [a] (by simpa using h2)

/-! ### Normalization scalars and weights -/

/-- The normalization scalars of a label set with the quantum dimensions `d` and the total
quantum order `X` are a choice of `k` on the labels for `S(a) = dim_q(a) / X`. -/
theorem exists_of_normalizationScalars {d : L → ℂ} {X : ℂ} (N : NormalizationScalars d X) :
    ∃ K : LabelSquareRoot (fun a => N.k a * N.k a), (∀ a, K.k [a] = N.k a) ∧
      (∀ a, ((N.k a * N.k a : ℂˣ) : ℂ) = d a / X) ∧
        ∀ x, K.k x ^ 2 = (x.map fun a => d a / X).prod := by
  have hS : ∀ a, ((N.k a * N.k a : ℂˣ) : ℂ) = d a / X := fun a => by
    rw [Units.val_mul, ← sq, N.k_sq a]
  refine ⟨ofFun (fun a => (N.k a : ℂ)) fun a => by rw [Units.val_mul], ofFun_k_singleton _ _,
    hS, fun x => ?_⟩
  rw [k_sq]
  simp only [hS]

/-- The super lines, with the labels `0` and `1` of `ℤ/2`, the quantum dimensions `1` and `-1` and
`X = √2`: there are a function `S` with the values `1 / √2` and `-1 / √2` and a choice of `k` for
it with `k(0) = 2 ^ (-1/4)`, `k(1) = i * 2 ^ (-1/4)` and `k(0, 1) = i / √2`. -/
theorem exists_superLines :
    ∃ (S : ZMod 2 → ℂˣ) (K : LabelSquareRoot S),
      (S 0 : ℂ) = 1 / ((Real.sqrt 2 : ℝ) : ℂ) ∧ (S 1 : ℂ) = -1 / ((Real.sqrt 2 : ℝ) : ℂ) ∧
      K.k [0] = ((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) ∧
      K.k [1] = Complex.I * ((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) ∧
      K.k [0, 1] = Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) := by
  obtain ⟨N, h0, h1⟩ := NormalizationScalarsSanity.exists_superLines
  obtain ⟨K, hK, hS, -⟩ := exists_of_normalizationScalars N
  refine ⟨_, K, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS 0, if_pos rfl]
  · rw [hS 1, if_neg (by decide)]
  · rw [hK 0, h0]
  · rw [hK 1, h1]
  · rw [k_cons, hK 0, hK 1, h0, h1]
    have h2 : (((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) : ℂ) =
        1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← sq, ← Complex.ofReal_pow, NormalizationScalarsSanity.inv_sqrt_sqrt_sq,
        Complex.ofReal_inv, one_div]
    linear_combination Complex.I * h2

/-! ### Modular functors -/

section ModularFunctor

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] (V : ModularFunctor.WithDuality Λ)

/-- The function `S` on the labels of a modular functor with duality has a choice of `k`. -/
theorem nonempty_of_modularFunctor : Nonempty (LabelSquareRoot V.duality.S) :=
  nonempty

/-- A square root of the function `S` of a modular functor with duality on the labels, with its product along
the sequences of labels, is a choice of `k` in the present sense. -/
theorem exists_of_squareRootS (k : Λ → ℂ) (hk : ∀ a, k a ^ 2 = V.duality.S a) :
    ∃ K : LabelSquareRoot V.duality.S, ∀ x, K.k x = (x.map k).prod :=
  ⟨ofFun k fun a => by rw [← sq, hk a], fun _ => rfl⟩

/-- Every choice of `k` for the function `S` of a modular functor with duality is given by a square root of
`S` on the labels. -/
theorem exists_squareRootS (K : LabelSquareRoot V.duality.S) :
    ∃ k : Λ → ℂ, (∀ a, k a ^ 2 = V.duality.S a) ∧ ∀ x, (x.map k).prod = K.k x :=
  ⟨fun a => K.k [a], fun a => by rw [sq, K.k_mul_self a], fun x => (K.k_eq_prod x).symm⟩

end ModularFunctor

end LabelSquareRootSanity
