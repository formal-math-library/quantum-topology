/-
Families of polynomials spanned by binomial coefficients times powers of a base.
-/
import Canon.GukovManolescu.Proofs.ConjectureProofs.SechMoments
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Binomial families

A family of polynomials in `x` indexed by `b` is binomial with base `w` and weight `D` if it is a
combination of the families `b ↦ g(x) C(b, i) w^(b - i)` with `deg g ≤ D i`.  The sum over `b` of
such a family is a rational function with a power of `1 - w` as denominator.  These families, and
their analogues in two indices with the bases `-x` and `1 - x`, are stable under multiplication
by polynomials in the indices, under summation against a power of the base and under binomial
convolution.

* `ConjectureProofs.GukovManolescu.binomialFamily`, `pairFamily`, `polyPair`.
* `ConjectureProofs.GukovManolescu.exists_sum_of_mem_binomialFamily`: the sums.
-/

open Polynomial

namespace ConjectureProofs.GukovManolescu

/-- The family `b ↦ g C(b, i) w ^ (b - i)`. -/
noncomputable def binomialTerm (w g : ℚ[X]) (i b : ℕ) : ℚ[X] :=
  g * (b.choose i : ℚ[X]) * w ^ (b - i)

/-- The span of the families with `deg g ≤ D i`. -/
noncomputable def binomialFamily (w : ℚ[X]) (D : ℕ) : Submodule ℚ (ℕ → ℚ[X]) :=
  Submodule.span ℚ {f | ∃ i g, g.natDegree ≤ D * i ∧ f = binomialTerm w g i}

theorem binomialTerm_mem {w g : ℚ[X]} {D i : ℕ} (h : g.natDegree ≤ D * i) :
    binomialTerm w g i ∈ binomialFamily w D :=
  Submodule.subset_span ⟨i, g, h, rfl⟩

/-- A higher binomial coefficient takes one power of the base. -/
theorem choose_succ_mul_pow {R : Type*} [CommSemiring R] (w : R) (b i : ℕ) :
    (b.choose (i + 1) : R) * w ^ (b - i) = (b.choose (i + 1) : R) * (w * w ^ (b - (i + 1))) := by
  rcases Nat.lt_or_ge b (i + 1) with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  · rw [← pow_succ', show b - (i + 1) + 1 = b - i by omega]

/-- `b C(b, i) = i C(b, i) + (i + 1) C(b, i + 1)`. -/
theorem natCast_mul_choose (b i : ℕ) :
    (b : ℚ[X]) * (b.choose i : ℚ[X]) =
      (i : ℚ[X]) * b.choose i + (i + 1 : ℕ) * (b.choose (i + 1) : ℚ[X]) := by
  have h := Nat.choose_succ_right_eq b i
  rcases Nat.lt_or_ge b i with hb | hb
  · simp [Nat.choose_eq_zero_of_lt hb, Nat.choose_eq_zero_of_lt (hb.trans (Nat.lt_succ_self i))]
  · have h' : (b.choose (i + 1) : ℚ[X]) * ((i + 1 : ℕ) : ℚ[X]) =
        b.choose i * ((b : ℚ[X]) - i) := by
      rw [← Nat.cast_sub hb]
      exact_mod_cast h
    linear_combination -h'

theorem natDegree_natCast_mul_le (n : ℕ) (g : ℚ[X]) : ((n : ℚ[X]) * g).natDegree ≤ g.natDegree :=
  natDegree_mul_le.trans (by simp)

/-- The product with the index. -/
theorem natCast_mul_mem_binomialFamily {w : ℚ[X]} {D : ℕ} (hw : w.natDegree ≤ D) {F : ℕ → ℚ[X]}
    (hF : F ∈ binomialFamily w D) : (fun b : ℕ => (b : ℚ[X]) * F b) ∈ binomialFamily w D := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, g, hg, rfl⟩ := hF
    have h : (fun b : ℕ => (b : ℚ[X]) * binomialTerm w g i b) =
        binomialTerm w ((i : ℚ[X]) * g) i +
          binomialTerm w ((i + 1 : ℕ) * (w * g)) (i + 1) := by
      funext b
      simp only [Pi.add_apply, binomialTerm]
      linear_combination (g * w ^ (b - i)) * natCast_mul_choose b i +
        ((i + 1 : ℕ) * g) * choose_succ_mul_pow w b i
    rw [h]
    refine add_mem (binomialTerm_mem ((natDegree_natCast_mul_le _ _).trans hg))
      (binomialTerm_mem ((natDegree_natCast_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
    rw [Nat.mul_succ]
    omega
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F G _ _ hF hG => simp only [Pi.add_apply, mul_add]; exact add_mem hF hG
  | smul c F _ hF => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c hF

/-- The product with a polynomial in the index. -/
theorem eval_mul_mem_binomialFamily {w : ℚ[X]} {D : ℕ} (hw : w.natDegree ≤ D) (p : ℚ[X])
    {F : ℕ → ℚ[X]} (hF : F ∈ binomialFamily w D) :
    (fun b : ℕ => C (p.eval (b : ℚ)) * F b) ∈ binomialFamily w D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, map_add, add_mul]; exact add_mem hp hq
  | monomial n a =>
    have h : (fun b : ℕ => (b : ℚ[X]) ^ n * F b) ∈ binomialFamily w D := by
      clear a
      induction n with
      | zero => simpa using hF
      | succ n ih =>
        simp only [pow_succ', mul_assoc]
        exact natCast_mul_mem_binomialFamily hw ih
    convert Submodule.smul_mem _ a h using 1
    funext b
    rw [Pi.smul_apply, eval_monomial, map_mul, map_pow, map_natCast, smul_eq_C_mul, mul_assoc]

/-- A change of sign. -/
theorem negOnePow_mul_mem_binomialFamily {w : ℚ[X]} {D : ℕ} {F : ℕ → ℚ[X]}
    (hF : F ∈ binomialFamily w D) : (fun b : ℕ => (-1) ^ b * F b) ∈ binomialFamily (-w) D := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, g, hg, rfl⟩ := hF
    have h : (fun b : ℕ => (-1) ^ b * binomialTerm w g i b) =
        ((-1 : ℚ) ^ i) • binomialTerm (-w) g i := by
      funext b
      rw [Pi.smul_apply, smul_eq_C_mul, binomialTerm, binomialTerm, map_pow, map_neg, map_one,
        neg_pow w]
      rcases Nat.lt_or_ge b i with hb | hb
      · simp [Nat.choose_eq_zero_of_lt hb]
      · rw [show (-1 : ℚ[X]) ^ b = (-1) ^ i * (-1) ^ (b - i) by
          rw [← pow_add, Nat.add_sub_cancel' hb]]
        ring
    rw [h]
    exact Submodule.smul_mem _ _ (binomialTerm_mem hg)
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F G _ _ hF hG => simp only [Pi.add_apply, mul_add]; exact add_mem hF hG
  | smul c F _ hF => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c hF

/-- The product of two binomial coefficients in the binomial basis. -/
theorem choose_mul_choose_eq (b i l : ℕ) :
    b.choose i * b.choose l =
      ∑ p ∈ Finset.antidiagonal i,
        l.choose p.1 * ((l + p.2).choose l * b.choose (l + p.2)) := by
  rcases Nat.lt_or_ge b l with hb | hb
  · rw [Nat.choose_eq_zero_of_lt hb, mul_zero, Finset.sum_eq_zero fun p _ => ?_]
    rw [Nat.choose_eq_zero_of_lt (hb.trans_le (Nat.le_add_right l p.2))]
    simp
  · conv_lhs => rw [show b = l + (b - l) by omega, Nat.add_choose_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show l + (b - l) = b by omega]
    rcases Nat.lt_or_ge b (l + p.2) with hp | hp
    · rw [Nat.choose_eq_zero_of_lt (by omega : b - l < p.2),
        Nat.choose_eq_zero_of_lt hp]
      simp
    · have h := Nat.choose_mul (n := b) (k := l + p.2) (s := l) (Nat.le_add_right l p.2)
      rw [Nat.add_sub_cancel_left] at h
      rw [mul_assoc, mul_comm ((b - l).choose p.2), ← h, mul_comm (b.choose (l + p.2))]

/-- The product of two families. -/
theorem mul_mem_binomialFamily {w₁ w₂ : ℚ[X]} {D₁ D₂ : ℕ} (h₁ : w₁.natDegree ≤ D₁)
    (h₂ : w₂.natDegree ≤ D₂) {F G : ℕ → ℚ[X]} (hF : F ∈ binomialFamily w₁ D₁)
    (hG : G ∈ binomialFamily w₂ D₂) :
    (fun b : ℕ => F b * G b) ∈ binomialFamily (w₁ * w₂) (D₁ + D₂) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, g, hg, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨l, g', hg', rfl⟩ := hG
      have h : (fun b : ℕ => binomialTerm w₁ g i b * binomialTerm w₂ g' l b) =
          ∑ p ∈ Finset.antidiagonal i, binomialTerm (w₁ * w₂)
            ((l.choose p.1 : ℚ[X]) * ((l + p.2).choose l : ℚ[X]) *
              (g * g' * w₁ ^ (l + p.2 - i) * w₂ ^ p.2)) (l + p.2) := by
        funext b
        simp only [binomialTerm, Finset.sum_apply]
        have hc : ((b.choose i * b.choose l : ℕ) : ℚ[X]) = _ :=
          congrArg (fun n : ℕ => (n : ℚ[X])) (choose_mul_choose_eq b i l)
        simp only [Nat.cast_mul, Nat.cast_sum] at hc
        rw [show g * (b.choose i : ℚ[X]) * w₁ ^ (b - i) * (g' * (b.choose l : ℚ[X]) *
            w₂ ^ (b - l)) = ((b.choose i : ℚ[X]) * b.choose l) *
              (g * g' * (w₁ ^ (b - i) * w₂ ^ (b - l))) by ring, hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Nat.lt_or_ge b (l + p.2) with hb | hb
        · simp [Nat.choose_eq_zero_of_lt hb]
        · have hp' := Finset.mem_antidiagonal.1 hp
          rcases Nat.lt_or_ge l p.1 with hl | hl
          · simp [Nat.choose_eq_zero_of_lt hl]
          · rw [show b - i = (b - (l + p.2)) + (l + p.2 - i) by omega,
              show b - l = (b - (l + p.2)) + p.2 by omega, pow_add, pow_add, mul_pow]
            ring
      rw [h]
      refine Submodule.sum_mem _ fun p hp => ?_
      rcases Nat.lt_or_ge l p.1 with hl | hl
      · rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_mul, zero_mul]
        exact binomialTerm_mem (by simp)
      · refine binomialTerm_mem ?_
        rw [mul_assoc]
        refine (natDegree_natCast_mul_le _ _).trans ((natDegree_natCast_mul_le _ _).trans ?_)
        have hp' := Finset.mem_antidiagonal.1 hp
        have e1 : D₁ * (l + p.2) = D₁ * i + D₁ * (l + p.2 - i) := by
          rw [← Nat.mul_add]; congr 1; omega
        refine natDegree_mul_le.trans ?_
        have := natDegree_pow_le (p := w₂) (n := p.2)
        have := natDegree_pow_le (p := w₁) (n := l + p.2 - i)
        have := natDegree_mul_le (p := g * g') (q := w₁ ^ (l + p.2 - i))
        have := natDegree_mul_le (p := g) (q := g')
        have := Nat.mul_le_mul_left (l + p.2 - i) h₁
        have := Nat.mul_le_mul_left p.2 h₂
        rw [Nat.add_mul, e1, Nat.mul_add D₂]
        rw [mul_comm D₁ (l + p.2 - i), mul_comm D₂ p.2]
        omega
    | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
    | add F G _ _ hF hG => simp only [Pi.add_apply, mul_add]; exact add_mem hF hG
    | smul c F _ hF => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c hF
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add F G _ _ hF hG => simp only [Pi.add_apply, add_mul]; exact add_mem hF hG
  | smul c F _ hF => simp only [Pi.smul_apply, smul_mul_assoc]; exact Submodule.smul_mem _ c hF

/-! ### Two indices -/

/-- The family `(a, c) ↦ g C(a, i) (-x) ^ (a - i) C(c, l) (1 - x) ^ (c - l)`. -/
noncomputable def pairTerm (g : ℚ[X]) (i l a c : ℕ) : ℚ[X] :=
  g * (a.choose i : ℚ[X]) * (-X) ^ (a - i) * (c.choose l : ℚ[X]) * (1 - X) ^ (c - l)

/-- The span of the families with `deg g ≤ i + l`. -/
noncomputable def pairFamily : Submodule ℚ (ℕ → ℕ → ℚ[X]) :=
  Submodule.span ℚ {f | ∃ i l g, g.natDegree ≤ i + l ∧ f = pairTerm g i l}

/-- The span of the functions `(a, c) ↦ a ^ i C(c, j)`. -/
noncomputable def polyPair : Submodule ℚ (ℕ → ℕ → ℚ) :=
  Submodule.span ℚ {f | ∃ i j : ℕ, f = fun (a c : ℕ) => (a : ℚ) ^ i * c.choose j}

theorem pairTerm_mem {g : ℚ[X]} {i l : ℕ} (h : g.natDegree ≤ i + l) :
    pairTerm g i l ∈ pairFamily :=
  Submodule.subset_span ⟨i, l, g, h, rfl⟩

theorem monomial_mem_polyPair (i j : ℕ) :
    (fun (a c : ℕ) => (a : ℚ) ^ i * (c.choose j : ℚ)) ∈ polyPair :=
  Submodule.subset_span ⟨i, j, rfl⟩

theorem natDegree_one_sub_X_le : (1 - X : ℚ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

/-- The product with the first index. -/
theorem fst_mul_mem_pairFamily {F : ℕ → ℕ → ℚ[X]} (hF : F ∈ pairFamily) :
    (fun (a c : ℕ) => (a : ℚ[X]) * F a c) ∈ pairFamily := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, l, g, hg, rfl⟩ := hF
    have h : (fun (a c : ℕ) => (a : ℚ[X]) * pairTerm g i l a c) =
        pairTerm ((i : ℚ[X]) * g) i l + pairTerm (((i + 1 : ℕ) : ℚ[X]) * (-X * g)) (i + 1) l := by
      funext a c
      simp only [Pi.add_apply, pairTerm]
      linear_combination
        (g * (-X) ^ (a - i) * (c.choose l : ℚ[X]) * (1 - X) ^ (c - l)) * natCast_mul_choose a i +
        ((i + 1 : ℕ) * g * (c.choose l : ℚ[X]) * (1 - X) ^ (c - l)) *
          choose_succ_mul_pow (-X : ℚ[X]) a i
    rw [h]
    refine add_mem (pairTerm_mem ((natDegree_natCast_mul_le _ _).trans hg))
      (pairTerm_mem ((natDegree_natCast_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
    rw [natDegree_neg, natDegree_X]
    omega
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F G _ _ hF hG => simp only [Pi.add_apply, mul_add]; exact add_mem hF hG
  | smul c F _ hF => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c hF

/-- The product with the second index. -/
theorem snd_mul_mem_pairFamily {F : ℕ → ℕ → ℚ[X]} (hF : F ∈ pairFamily) :
    (fun (a c : ℕ) => (c : ℚ[X]) * F a c) ∈ pairFamily := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, l, g, hg, rfl⟩ := hF
    have h : (fun (a c : ℕ) => (c : ℚ[X]) * pairTerm g i l a c) =
        pairTerm ((l : ℚ[X]) * g) i l +
          pairTerm (((l + 1 : ℕ) : ℚ[X]) * ((1 - X) * g)) i (l + 1) := by
      funext a c
      simp only [Pi.add_apply, pairTerm]
      linear_combination
        (g * (a.choose i : ℚ[X]) * (-X) ^ (a - i) * (1 - X) ^ (c - l)) * natCast_mul_choose c l +
        ((l + 1 : ℕ) * g * (a.choose i : ℚ[X]) * (-X) ^ (a - i)) *
          choose_succ_mul_pow (1 - X : ℚ[X]) c l
    rw [h]
    refine add_mem (pairTerm_mem ((natDegree_natCast_mul_le _ _).trans hg))
      (pairTerm_mem ((natDegree_natCast_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
    have := natDegree_one_sub_X_le
    omega
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add F G _ _ hF hG => simp only [Pi.add_apply, mul_add]; exact add_mem hF hG
  | smul c F _ hF => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ c hF

/-- The product with a polynomial in the indices. -/
theorem poly_mul_mem_pairFamily {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) {F : ℕ → ℕ → ℚ[X]}
    (hF : F ∈ pairFamily) : (fun (a c : ℕ) => C (p a c) * F a c) ∈ pairFamily := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    have hj : (fun (a c : ℕ) => (c.choose j : ℚ[X]) * F a c) ∈ pairFamily := by
      induction j with
      | zero => simpa using hF
      | succ j ih =>
        have h := Submodule.smul_mem pairFamily ((1 : ℚ) / (j + 1 : ℕ))
          (sub_mem (snd_mul_mem_pairFamily ih) (Submodule.smul_mem _ (j : ℚ) ih))
        convert h using 1
        funext a c
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_C_mul, map_natCast]
        have h' := natCast_mul_choose c j
        have hinv : C ((1 : ℚ) / (j + 1 : ℕ)) * ((j + 1 : ℕ) : ℚ[X]) = 1 := by
          rw [← map_natCast (C : ℚ →+* ℚ[X]), ← map_mul, one_div,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero), map_one]
        linear_combination -(C ((1 : ℚ) / (j + 1 : ℕ)) * F a c) * h' -
          ((c.choose (j + 1) : ℚ[X]) * F a c) * hinv
    have h : (fun (a c : ℕ) => (a : ℚ[X]) ^ i * ((c.choose j : ℚ[X]) * F a c)) ∈ pairFamily := by
      induction i with
      | zero => simpa using hj
      | succ i ih =>
        simp only [pow_succ', mul_assoc]
        exact fst_mul_mem_pairFamily ih
    convert h using 1
    funext a c
    simp only [map_mul, map_pow, map_natCast, mul_assoc]
  | zero => simp only [Pi.zero_apply, map_zero, zero_mul]; exact zero_mem _
  | add p q _ _ hp hq => simp only [Pi.add_apply, map_add, add_mul]; exact add_mem hp hq
  | smul r p _ hp =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← smul_eq_C_mul r, smul_mul_assoc]
    exact Submodule.smul_mem _ r hp

/-- The product with the second index, for polynomials. -/
theorem snd_mul_mem_polyPair {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) :
    (fun (a c : ℕ) => (c : ℚ) * p a c) ∈ polyPair := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    have h : (fun (a c : ℕ) => (c : ℚ) * ((a : ℚ) ^ i * c.choose j)) =
        (j : ℚ) • (fun (a c : ℕ) => (a : ℚ) ^ i * (c.choose j : ℚ)) +
        ((j + 1 : ℕ) : ℚ) • fun (a c : ℕ) => (a : ℚ) ^ i * (c.choose (j + 1) : ℚ) := by
      funext a c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h := congrArg (Polynomial.eval 0) (natCast_mul_choose c j)
      simp only [eval_mul, eval_add, eval_natCast] at h
      linear_combination (a : ℚ) ^ i * h
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (monomial_mem_polyPair i j))
      (Submodule.smul_mem _ _ (monomial_mem_polyPair i (j + 1)))
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add p q _ _ hp hq => simp only [Pi.add_apply, mul_add]; exact add_mem hp hq
  | smul r p _ hp => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ r hp

/-- The product with the first index, for polynomials. -/
theorem fst_mul_mem_polyPair {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) :
    (fun (a c : ℕ) => (a : ℚ) * p a c) ∈ polyPair := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    convert monomial_mem_polyPair (i + 1) j using 1
    funext a c
    rw [pow_succ']
    ring
  | zero => simp only [Pi.zero_apply, mul_zero]; exact zero_mem _
  | add p q _ _ hp hq => simp only [Pi.add_apply, mul_add]; exact add_mem hp hq
  | smul r p _ hp => simp only [Pi.smul_apply, mul_smul_comm]; exact Submodule.smul_mem _ r hp

/-- A constant. -/
theorem const_mem_polyPair (r : ℚ) : (fun (_ _ : ℕ) => r) ∈ polyPair := by
  convert Submodule.smul_mem _ r (monomial_mem_polyPair 0 0) using 1
  funext a c
  simp

/-- The polynomials form a ring. -/
theorem mul_mem_polyPair {p q : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) (hq : q ∈ polyPair) :
    (fun (a c : ℕ) => p a c * q a c) ∈ polyPair := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    have hj : (fun (a c : ℕ) => (c.choose j : ℚ) * q a c) ∈ polyPair := by
      induction j with
      | zero => simpa using hq
      | succ j ih =>
        have h := Submodule.smul_mem polyPair ((1 : ℚ) / (j + 1 : ℕ))
          (sub_mem (snd_mul_mem_polyPair ih) (Submodule.smul_mem _ (j : ℚ) ih))
        convert h using 1
        funext a c
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h' := congrArg (Polynomial.eval 0) (natCast_mul_choose c j)
        simp only [eval_mul, eval_add, eval_natCast] at h'
        push_cast at h' ⊢
        field_simp
        linear_combination -(q a c) * h'
    have h : (fun (a c : ℕ) => (a : ℚ) ^ i * ((c.choose j : ℚ) * q a c)) ∈ polyPair := by
      induction i with
      | zero => simpa using hj
      | succ i ih =>
        simp only [pow_succ', mul_assoc]
        exact fst_mul_mem_polyPair ih
    convert h using 1
    funext a c
    ring
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add p q _ _ hp hq => simp only [Pi.add_apply, add_mul]; exact add_mem hp hq
  | smul r p _ hp => simp only [Pi.smul_apply, smul_mul_assoc]; exact Submodule.smul_mem _ r hp

/-- A power. -/
theorem pow_mem_polyPair {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) (n : ℕ) :
    (fun (a c : ℕ) => p a c ^ n) ∈ polyPair := by
  induction n with
  | zero => simpa using const_mem_polyPair 1
  | succ n ih =>
    simp only [pow_succ]
    exact mul_mem_polyPair ih hp

/-- The shift of the second index. -/
theorem shift_mem_polyPair {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) :
    (fun (a c : ℕ) => p a (c + 1)) ∈ polyPair := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    cases j with
    | zero => simpa using monomial_mem_polyPair i 0
    | succ j =>
      convert add_mem (monomial_mem_polyPair i j) (monomial_mem_polyPair i (j + 1)) using 1
      funext a c
      simp only [Pi.add_apply, Nat.choose_succ_succ, Nat.cast_add, mul_add]
  | zero => exact zero_mem _
  | add p q _ _ hp hq => exact add_mem hp hq
  | smul r p _ hp => exact Submodule.smul_mem _ r hp

/-- The sum over the second index. -/
theorem sum_mem_polyPair {p : ℕ → ℕ → ℚ} (hp : p ∈ polyPair) :
    (fun (a c : ℕ) => ∑ t ∈ Finset.range c, p a t) ∈ polyPair := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, j, rfl⟩ := hp
    convert monomial_mem_polyPair i (j + 1) using 1
    funext a c
    rw [← Finset.mul_sum]
    congr 1
    induction c with
    | zero => simp
    | succ c ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring
  | zero => simp only [Pi.zero_apply, Finset.sum_const_zero]; exact zero_mem _
  | add p q _ _ hp hq => simp only [Pi.add_apply, Finset.sum_add_distrib]; exact add_mem hp hq
  | smul r p _ hp =>
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r hp

/-- The sum against the powers of `1 - x`, times `x`. -/
theorem sum_mem_pairFamily {F : ℕ → ℕ → ℚ[X]} (hF : F ∈ pairFamily) :
    (fun (a c : ℕ) => X * ∑ t ∈ Finset.range c, (1 - X) ^ (c - 1 - t) * F a t) ∈ pairFamily := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, l, g, hg, rfl⟩ := hF
    have hid : ∀ c : ℕ, ∑ t ∈ Finset.range c,
        (1 - X : ℚ[X]) ^ (c - 1 - t) * ((t.choose l : ℚ[X]) * (1 - X) ^ (t - l)) =
          (c.choose (l + 1) : ℚ[X]) * (1 - X) ^ (c - (l + 1)) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        have hs : ∑ t ∈ Finset.range c,
            (1 - X : ℚ[X]) ^ (c + 1 - 1 - t) * ((t.choose l : ℚ[X]) * (1 - X) ^ (t - l)) =
            (1 - X) * ((c.choose (l + 1) : ℚ[X]) * (1 - X) ^ (c - (l + 1))) := by
          rw [← ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have := Finset.mem_range.1 ht
          rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← mul_assoc,
            show c - 1 - t + 1 = c + 1 - 1 - t by omega]
        rw [Finset.sum_range_succ, hs, Nat.choose_succ_succ, Nat.cast_add,
          show c + 1 - (l + 1) = c - l by omega, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
          one_mul, add_mul, mul_left_comm, ← choose_succ_mul_pow]
        ring
    convert pairTerm_mem (g := X * g) (i := i) (l := l + 1) ?_ using 1
    · funext a c
      rw [pairTerm, show X * g * (a.choose i : ℚ[X]) * (-X) ^ (a - i) *
          (c.choose (l + 1) : ℚ[X]) * (1 - X) ^ (c - (l + 1)) =
          X * (g * (a.choose i : ℚ[X]) * (-X) ^ (a - i) *
            ((c.choose (l + 1) : ℚ[X]) * (1 - X) ^ (c - (l + 1)))) by ring, ← hid]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pairTerm]
      ring
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  | zero =>
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact zero_mem _
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_mem hF hG
  | smul r F _ hF =>
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r hF

/-- The slice at the first index `0`. -/
theorem slice_mem_binomialFamily {F : ℕ → ℕ → ℚ[X]} (hF : F ∈ pairFamily) :
    (fun b : ℕ => F 0 b) ∈ binomialFamily (1 - X) 1 := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, l, g, hg, rfl⟩ := hF
    cases i with
    | zero =>
      convert binomialTerm_mem (w := 1 - X) (g := g) (D := 1) (i := l) (by omega) using 1
      funext b
      simp [pairTerm, binomialTerm]
    | succ i =>
      convert zero_mem (binomialFamily (1 - X) 1) using 1
      funext b
      simp [pairTerm]
  | zero => exact zero_mem _
  | add F G _ _ hF hG => exact add_mem hF hG
  | smul r F _ hF => exact Submodule.smul_mem _ r hF

/-- The binomial convolution. -/
theorem convolution_mem_binomialFamily {F : ℕ → ℕ → ℚ[X]} (hF : F ∈ pairFamily) :
    (fun b : ℕ => ∑ a ∈ Finset.range (b + 1), (b.choose a : ℚ[X]) * F a (b - a)) ∈
      binomialFamily (1 - C 2 * X) 1 := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, l, g, hg, rfl⟩ := hF
    convert binomialTerm_mem (w := 1 - C (2 : ℚ) * X) (g := ((i + l).choose i : ℚ[X]) * g)
      (D := 1) (i := i + l) ?_ using 1
    · funext b
      rw [binomialTerm]
      rcases Nat.lt_or_ge b (i + l) with hb | hb
      · rw [Nat.choose_eq_zero_of_lt hb, Nat.cast_zero, mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun a ha => ?_
        rcases Nat.lt_or_ge a i with h | h
        · simp [pairTerm, Nat.choose_eq_zero_of_lt h]
        · have := Finset.mem_range.1 ha
          simp [pairTerm, Nat.choose_eq_zero_of_lt (show b - a < l by omega)]
      · rw [show (1 - C (2 : ℚ) * X : ℚ[X]) = -X + (1 - X) by rw [map_ofNat]; ring, add_pow,
          Finset.mul_sum]
        symm
        refine Finset.sum_bij_ne_zero (fun j _ _ => i + j) (fun j hj _ => ?_)
          (fun a₁ _ _ a₂ _ _ h => by omega) (fun a ha hne => ?_) (fun j hj _ => ?_)
        · simp only [Finset.mem_range] at hj ⊢
          omega
        · have := Finset.mem_range.1 ha
          have h1 : i ≤ a := by
            by_contra h
            exact hne (by simp [pairTerm, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)])
          have h2 : l ≤ b - a := by
            by_contra h
            exact hne (by simp [pairTerm, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)])
          refine ⟨a - i, Finset.mem_range.2 (by omega), ?_, by omega⟩
          intro h0
          apply hne
          obtain ⟨j, rfl⟩ : ∃ j, a = i + j := ⟨a - i, by omega⟩
          rw [Nat.add_sub_cancel_left] at h0
          rw [← h0]
          exact term_eq g i l b j (by omega)
        · have := Finset.mem_range.1 hj
          exact (term_eq g i l b j (by omega)).symm
    · refine (natDegree_natCast_mul_le _ _).trans ?_
      omega
  | zero =>
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact zero_mem _
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_mem hF hG
  | smul r F _ hF =>
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    exact Submodule.smul_mem _ r hF
where
  term_eq (g : ℚ[X]) (i l b j : ℕ) (hj : j + (i + l) ≤ b) :
      (b.choose (i + j) : ℚ[X]) * pairTerm g i l (i + j) (b - (i + j)) =
        ((i + l).choose i : ℚ[X]) * g * (b.choose (i + l) : ℚ[X]) *
          ((-X) ^ j * (1 - X) ^ (b - (i + l) - j) * ((b - (i + l)).choose j : ℚ[X])) := by
    have h1 : b.choose (i + j) * ((i + j).choose i * (b - (i + j)).choose l) =
        (i + l).choose i * b.choose (i + l) * (b - (i + l)).choose j := by
      have e1 := Nat.choose_mul (n := b) (k := i + j) (s := i) (by omega)
      have e2 := Nat.choose_mul (n := b) (k := i + l) (s := i) (by omega)
      have e3 := Nat.choose_mul (n := b - i) (k := j + l) (s := j) (by omega)
      have e4 := Nat.choose_mul (n := b - i) (k := j + l) (s := l) (by omega)
      have e5 := Nat.choose_symm_add (a := j) (b := l)
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.sub_sub] at e1 e2 e3 e4
      calc b.choose (i + j) * ((i + j).choose i * (b - (i + j)).choose l)
          = b.choose i * ((b - i).choose j * (b - (i + j)).choose l) := by
            rw [← mul_assoc, e1, mul_assoc]
        _ = b.choose i * ((b - i).choose (j + l) * (j + l).choose j) := by rw [e3]
        _ = b.choose i * ((b - i).choose l * (b - (i + l)).choose j) := by rw [e5, e4]
        _ = (i + l).choose i * b.choose (i + l) * (b - (i + l)).choose j := by
            rw [← mul_assoc, ← e2, mul_comm (b.choose (i + l))]
    have h1' := congrArg (fun n : ℕ => (n : ℚ[X])) h1
    simp only [Nat.cast_mul] at h1'
    rw [pairTerm, Nat.add_sub_cancel_left, show b - (i + j) - l = b - (i + l) - j by omega]
    linear_combination (g * (-X) ^ j * (1 - X) ^ (b - (i + l) - j)) * h1'

end ConjectureProofs.GukovManolescu
