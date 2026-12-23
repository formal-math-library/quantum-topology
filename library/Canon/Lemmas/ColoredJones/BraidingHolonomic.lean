/-
The entries of the braiding operators of two colours are `q`-holonomic in all their arguments.
-/
import Canon.Lemmas.ColoredJones.QHolonomic
import Canon.Lemmas.QHolonomic.ProperSum

/-!
# The entries of the braiding operators are `q`-holonomic

The coefficients `f₊`, `f₋` of the braiding operators `B₊(n₁, n₂)`, `B₋(n₁, n₂)` of Garoufalidis
and Lê, and the entries of these operators, are `q`-holonomic functions of all their arguments:
the two colours and the labels, over all natural numbers and not only for the labels below the
colours.

For a label `a` below the colour `n₁` the falling product `{n₁ - 1 + k - a}_k` of `f₊` is the
quotient `{n₁ - 1 + k - a}! / {n₁ - 1 - a}!`. For `n₁ ≤ a < n₁ + k` it has the factor `{0}` and
vanishes, and for `a ≥ n₁ + k` all its factors are brackets of negative integers and it is
`(-1)^k {a - n₁}! / {a - n₁ - k}!`. With the `q`-factorials and their inverses extended by zero
to the negative integers, the falling product is therefore the sum of the two quotients for all
arguments, and `f₊`, read in a field in which the variable is not a root of unity, is the sum
of two `q`-proper functions. The same holds for `f₋` with the label `b` and the colour `n₂`.

## Main results

* `ColoredJones.prod_brc_eq_add`: the falling product of brackets for all integers.
* `ColoredJones.isQHolonomic_coeffPlus`, `ColoredJones.isQHolonomic_coeffMinus`: the
  coefficients `f₊` and `f₋` are `q`-holonomic functions of their five arguments.
* `ColoredJones.isQHolonomic_crossingPlus`, `ColoredJones.isQHolonomic_crossingMinus`: the
  entries of `B₊` and `B₋` are `q`-holonomic functions of their six arguments.
-/

open Finset LaurentPolynomial QHolonomic

noncomputable section

namespace ColoredJones

section Blocks

variable {K : Type*} [Field K] {s : Kˣ}

/-- The bracket of `-n` is the negative of the bracket of `n`. -/
theorem brc_neg (w : Kˣ) (n : ℤ) : brc w (-n) = -brc w n := by
  simp [brc]

/-- The rising product `{M + 1} {M + 2} ⋯ {M + k}` times `{M}!` is `{M + k}!`, for `M ≥ 0`. -/
theorem prod_brc_add_mul_qFact (w : Kˣ) {M : ℤ} (hM : 0 ≤ M) (k : ℕ) :
    (∏ i ∈ range k, brc w (M + 1 + i)) * qFact w M = qFact w (M + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := qFact_succ w (N := M + k) (by positivity)
    have e : M + ((k + 1 : ℕ) : ℤ) = M + k + 1 := by push_cast; ring
    have e' : M + 1 + (k : ℤ) = M + k + 1 := by ring
    rw [Finset.prod_range_succ, mul_right_comm, ih, e, h, e']
    ring

/-- **The falling product of brackets for all integers.**  For the base `s ^ 2`, with `s` not a
root of unity, and every integer `N` the product `{N} {N - 1} ⋯ {N - k + 1}` is the sum of
`{N}! / {N - k}!` and `(-1)^k {k - 1 - N}! / {-1 - N}!`, where the `q`-factorials and their
inverses are extended by zero to the negative integers: the first term is the product for
`N ≥ k`, the second for `N < 0`, and for `0 ≤ N < k` both terms and the product vanish. -/
theorem prod_brc_eq_add (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (N : ℤ) (k : ℕ) :
    ∏ i ∈ range k, brc (s ^ 2) (N - i) =
      qFact (s ^ 2) N * qFactInv (s ^ 2) (N - k) +
        sgn K k * qFact (s ^ 2) (k - 1 - N) * qFactInv (s ^ 2) (-1 - N) := by
  rcases lt_or_ge N 0 with hN | hN
  · have hM : 0 ≤ -1 - N := by linarith
    have h1 : ∏ i ∈ range k, brc (s ^ 2) (N - i) =
        (-1) ^ k * ∏ i ∈ range k, brc (s ^ 2) (-1 - N + 1 + i) := by
      have e : ∀ i ∈ range k, brc (s ^ 2) (N - (i : ℤ)) = -1 * brc (s ^ 2) (-1 - N + 1 + i) := by
        intro i _
        have e' : N - (i : ℤ) = -(-1 - N + 1 + i) := by ring
        rw [e', brc_neg]
        ring
      rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h2 := prod_brc_add_mul_qFact (s ^ 2) hM k
    have h3 := qFact_mul_qFactInv s hs (e := 2) (by norm_num) hM
    have h4 : -1 - N + (k : ℤ) = k - 1 - N := by ring
    rw [h4] at h2
    rw [qFact_of_neg _ hN, zero_mul, zero_add, h1, sgn_natCast, ← h2]
    linear_combination (-((-1) ^ k * ∏ i ∈ range k, brc (s ^ 2) (-1 - N + 1 + i))) * h3
  · rcases lt_or_ge N k with hk | hk
    · have h0 : ∏ i ∈ range k, brc (s ^ 2) (N - i) = 0 := by
        refine Finset.prod_eq_zero (i := N.toNat) (Finset.mem_range.2 (by omega)) ?_
        rw [Int.toNat_of_nonneg hN, sub_self, brc_zero]
      rw [h0, qFactInv_of_neg _ (by linarith), qFactInv_of_neg _ (by linarith), mul_zero,
        mul_zero, add_zero]
    · rw [prod_brc_eq hs N k hk, qFactInv_of_neg (s ^ 2) (by linarith : -1 - N < 0), mul_zero,
        add_zero]

/-- The second part of the extension of the coefficient `f₊` to integer arguments, which gives
its values for the labels `a ≥ n₁ + k`: the product of a sign, powers of `s` and `q`-factorials
in `K` in which the quotient `{n₁ - 1 + k - a}! / {n₁ - 1 - a}!` of `fPlusZ` is replaced by
`(-1)^k {a - n₁}! / {a - n₁ - k}!`. -/
def fPlusV (s : Kˣ) (n₁ n₂ a b k : ℤ) : K :=
  sgn K k * ((s ^ (-(n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) : Kˣ) : K) *
      ((s ^ (-k * (k - 1)) : Kˣ) : K) *
    (qFact (s ^ 2) (b + k) * qFactInv (s ^ 2) b * qFactInv (s ^ 2) k) *
    (sgn K k * qFact (s ^ 2) (a - n₁) * qFactInv (s ^ 2) (a - n₁ - k))

/-- The second part of the extension of the coefficient `f₋` to integer arguments, which gives
its values for the labels `b ≥ n₂ + k`: the product of powers of `s` and `q`-factorials in `K`
in which the quotient `{n₂ - 1 + k - b}! / {n₂ - 1 - b}!` of `fMinusZ` is replaced by
`(-1)^k {b - n₂}! / {b - n₂ - k}!`. -/
def fMinusV (s : Kˣ) (n₁ n₂ a b k : ℤ) : K :=
  ((s ^ ((n₁ - 1 - 2 * a - 2 * k) * (n₂ - 1 - 2 * b + 2 * k)) : Kˣ) : K) *
      ((s ^ (k * (k - 1)) : Kˣ) : K) *
    (qFact (s ^ 2) (a + k) * qFactInv (s ^ 2) a * qFactInv (s ^ 2) k) *
    (sgn K k * qFact (s ^ 2) (b - n₂) * qFactInv (s ^ 2) (b - n₂ - k))

variable (φ : LaurentPolynomial ℤ →+* K)

/-- The image of the coefficient `f₊` under a ring homomorphism sending `T` to `s`, not a root
of unity, is the sum of the two parts `fPlusZ` and `fPlusV` of its extension, for all natural
numbers as arguments. -/
theorem map_coeffPlus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b k : ℕ) :
    φ (coeffPlus n₁ n₂ a b k) = fPlusZ s n₁ n₂ a b k + fPlusV s n₁ n₂ a b k := by
  have h2 : (n₁ : ℤ) - 1 + k - a - k = (n₁ : ℤ) - 1 - a := by ring
  have h3 : (k : ℤ) - 1 - ((n₁ : ℤ) - 1 + k - a) = (a : ℤ) - n₁ := by ring
  have h4 : -1 - ((n₁ : ℤ) - 1 + k - a) = (a : ℤ) - n₁ - k := by ring
  rw [coeffPlus, fPlusZ, fPlusV, map_mul, map_mul, map_mul, map_pow, map_neg, map_one,
    map_T φ hφ, QuantumGroup.map_qBinomial, map_v φ hφ, map_braceProduct φ hφ,
    qBinomial_eq_qFact hs, prod_brc_eq_add hs, h2, h3, h4, sgn_natCast]
  have he : -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) =
      -((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + -(k : ℤ) * ((k : ℤ) - 1) := by
    ring
  rw [he, zpow_add, Units.val_mul]
  ring

/-- The image of the coefficient `f₋` under a ring homomorphism sending `T` to `s`, not a root
of unity, is the sum of the two parts `fMinusZ` and `fMinusV` of its extension, for all natural
numbers as arguments. -/
theorem map_coeffMinus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b k : ℕ) :
    φ (coeffMinus n₁ n₂ a b k) = fMinusZ s n₁ n₂ a b k + fMinusV s n₁ n₂ a b k := by
  have h2 : (n₂ : ℤ) - 1 + k - b - k = (n₂ : ℤ) - 1 - b := by ring
  have h3 : (k : ℤ) - 1 - ((n₂ : ℤ) - 1 + k - b) = (b : ℤ) - n₂ := by ring
  have h4 : -1 - ((n₂ : ℤ) - 1 + k - b) = (b : ℤ) - n₂ - k := by ring
  rw [coeffMinus, fMinusZ, fMinusV, map_mul, map_mul, map_T φ hφ, QuantumGroup.map_qBinomial,
    map_v φ hφ, map_braceProduct φ hφ, qBinomial_eq_qFact hs, prod_brc_eq_add hs, h2, h3, h4,
    zpow_add, Units.val_mul]
  ring

/-- The image of an entry of `B₊` under a ring homomorphism sending `T` to `s`, not a root of
unity, for all natural numbers as arguments: the Kronecker delta of `c + d - a - b` times the
sum of the two parts of the extension of `f₊` at `k = c - b`. -/
theorem map_crossingPlus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (n₁ n₂ a b c d : ℕ) :
    φ (crossingPlus n₁ n₂ a b c d) =
      kron K ((c : ℤ) + d - a - b) *
        (fPlusZ s n₁ n₂ a b ((c : ℤ) - b) + fPlusV s n₁ n₂ a b ((c : ℤ) - b)) := by
  rw [crossingPlus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : (c : ℤ) + d - a - b = 0 := by
      have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by rw [h2]
      push_cast at this
      linarith
    have h4 : (c : ℤ) - b = ((c - b : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1]
    rw [map_coeffPlus φ hφ hs, h3, h4]
    simp [kron]
  · rw [map_zero]
    by_cases h1 : b ≤ c
    · have h2 : (c : ℤ) + d - a - b ≠ 0 := by
        intro h3
        apply h
        refine ⟨h1, ?_⟩
        have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast this
      simp [kron, h2]
    · have h2 : (c : ℤ) - b < 0 := by
        have : (c : ℤ) < b := by exact_mod_cast not_le.1 h1
        linarith
      rw [fPlusZ, fPlusV, qFactInv_of_neg _ h2]
      ring

/-- The image of an entry of `B₋` under a ring homomorphism sending `T` to `s`, not a root of
unity, for all natural numbers as arguments: the Kronecker delta of `c + d - a - b` times the
sum of the two parts of the extension of `f₋` at `k = b - c`. -/
theorem map_crossingMinus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (n₁ n₂ a b c d : ℕ) :
    φ (crossingMinus n₁ n₂ a b c d) =
      kron K ((c : ℤ) + d - a - b) *
        (fMinusZ s n₁ n₂ a b ((b : ℤ) - c) + fMinusV s n₁ n₂ a b ((b : ℤ) - c)) := by
  rw [crossingMinus]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : (c : ℤ) + d - a - b = 0 := by
      have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by rw [h2]
      push_cast at this
      linarith
    have h4 : (b : ℤ) - c = ((b - c : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1]
    rw [map_coeffMinus φ hφ hs, h3, h4]
    simp [kron]
  · rw [map_zero]
    by_cases h1 : c ≤ b
    · have h2 : (c : ℤ) + d - a - b ≠ 0 := by
        intro h3
        apply h
        refine ⟨h1, ?_⟩
        have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast this
      simp [kron, h2]
    · have h2 : (b : ℤ) - c < 0 := by
        have : (b : ℤ) < c := by exact_mod_cast not_le.1 h1
        linarith
      rw [fMinusZ, fMinusV, qFactInv_of_neg _ h2]
      ring

section Proper

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The second part `fPlusV` of the extension of the coefficient `f₊`, with affine forms as
arguments, is `q`-proper. -/
theorem isQProper_fPlusV (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b k : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hk : IsAff k) :
    IsQProper s (fun x => fPlusV s (n₁ x) (n₂ x) (a x) (b x) (k x)) := by
  have e1 : IsQProper s (fun x => sgn K (k x)) := (isQProperOne_sgn s).comp_aff hk
  have e2 : IsQProper s
      (fun x => ((s ^ (-(n₁ x - 1 - 2 * a x) * (n₂ x - 1 - 2 * b x)) : Kˣ) : K)) :=
    isQProper_bilin_aff s (((h₁.sub (isAff_const 1)).sub (ha.const_mul 2)).neg)
      ((h₂.sub (isAff_const 1)).sub (hb.const_mul 2))
  have e3 : IsQProper s (fun x => ((s ^ (-k x * (k x - 1)) : Kˣ) : K)) :=
    isQProper_bilin_aff s hk.neg (hk.sub (isAff_const 1))
  have e4 : IsQProper s (fun x => qFact (s ^ 2) (b x + k x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (hb.add hk)
  have e5 : IsQProper s (fun x => qFactInv (s ^ 2) (b x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff hb
  have e6 : IsQProper s (fun x => qFactInv (s ^ 2) (k x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff hk
  have e7 : IsQProper s (fun x => qFact (s ^ 2) (a x - n₁ x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (ha.sub h₁)
  have e8 : IsQProper s (fun x => qFactInv (s ^ 2) (a x - n₁ x - k x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff ((ha.sub h₁).sub hk)
  exact (((e1.mul e2).mul e3).mul ((e4.mul e5).mul e6)).mul ((e1.mul e7).mul e8)

/-- The second part `fMinusV` of the extension of the coefficient `f₋`, with affine forms as
arguments, is `q`-proper. -/
theorem isQProper_fMinusV (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b k : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hk : IsAff k) :
    IsQProper s (fun x => fMinusV s (n₁ x) (n₂ x) (a x) (b x) (k x)) := by
  have e1 : IsQProper s (fun x => sgn K (k x)) := (isQProperOne_sgn s).comp_aff hk
  have e2 : IsQProper s (fun x =>
      ((s ^ ((n₁ x - 1 - 2 * a x - 2 * k x) * (n₂ x - 1 - 2 * b x + 2 * k x)) : Kˣ) : K)) :=
    isQProper_bilin_aff s (((h₁.sub (isAff_const 1)).sub (ha.const_mul 2)).sub (hk.const_mul 2))
      (((h₂.sub (isAff_const 1)).sub (hb.const_mul 2)).add (hk.const_mul 2))
  have e3 : IsQProper s (fun x => ((s ^ (k x * (k x - 1)) : Kˣ) : K)) :=
    isQProper_bilin_aff s hk (hk.sub (isAff_const 1))
  have e4 : IsQProper s (fun x => qFact (s ^ 2) (a x + k x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (ha.add hk)
  have e5 : IsQProper s (fun x => qFactInv (s ^ 2) (a x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff ha
  have e6 : IsQProper s (fun x => qFactInv (s ^ 2) (k x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff hk
  have e7 : IsQProper s (fun x => qFact (s ^ 2) (b x - n₂ x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (hb.sub h₂)
  have e8 : IsQProper s (fun x => qFactInv (s ^ 2) (b x - n₂ x - k x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff ((hb.sub h₂).sub hk)
  exact ((e2.mul e3).mul ((e4.mul e5).mul e6)).mul ((e1.mul e7).mul e8)

end Proper

end Blocks

/-- **From `q`-proper values in every field to `q`-holonomicity.**  Let `g` be a discrete
function with values in the Laurent polynomials in `T = q^(1/4)`. Suppose that for every ring
homomorphism `φ` to the field of fractions that sends `T` to a unit `u` which is not a root of
unity, the values of `φ ∘ g` are those of a function on the lattice whose spaces of shifts,
measured with `u`, grow at most like `(m + 1) ^ r`. Then for every `ℤ[q, q⁻¹]`-algebra `R` with
a unit `s` such that `s ^ 4 = q`, the function obtained from `g` by substituting `s⁻¹` for `T`
is `q`-holonomic. -/
theorem isQHolonomic_eval₂_inv_of_hasGrowth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (s : Rˣ)
    (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1)) (g : (ι → ℕ) → ℤ[T;T⁻¹])
    (hg : ∀ (u : (FractionRing ℤ[T;T⁻¹])ˣ) (φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]),
      φ (T 1) = u → (∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1) →
        ∃ F : (ι → ℤ) → FractionRing ℤ[T;T⁻¹], HasGrowth u (Fintype.card ι) F ∧
          ∀ n : ι → ℕ, φ (g n) = F fun i => (n i : ℤ)) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹ (g n) := by
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  obtain ⟨t, ht⟩ := isUnit_T (R := ℤ) 1
  set u : (FractionRing ℤ[T;T⁻¹])ˣ :=
    Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).toMonoidHom t with hudef
  have hu : (u : FractionRing ℤ[T;T⁻¹]) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) := by
    rw [hudef, Units.coe_map, ht]
    rfl
  have hzpow : ∀ n : ℤ, ((u ^ n : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n) := by
    intro n
    rw [hudef, ← map_zpow, Units.coe_map, val_zpow_of_val_eq_T ht]
    rfl
  have hroot : ∀ n : ℤ, n ≠ 0 → u⁻¹ ^ n ≠ 1 := by
    intro n hn h
    have h1 : ((u ^ (-n) : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) = 1 := by
      rw [zpow_neg, ← inv_zpow, h, Units.val_one]
    rw [hzpow] at h1
    have h2 : (T (-n) : ℤ[T;T⁻¹]) = 1 := hinj (by rw [map_one]; exact h1)
    exact T_ne_one (neg_ne_zero.2 hn) h2
  have hφ : ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp
      (invert (R := ℤ)).toAlgHom.toRingHom) (T 1) = ((u⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) :
        FractionRing ℤ[T;T⁻¹]) := by
    have h1 := hzpow (-1)
    rw [zpow_neg, zpow_one] at h1
    rw [h1]
    simp
  obtain ⟨F, hF, hFval⟩ := hg u⁻¹ _ hφ hroot
  have h := isQHolonomic_eval₂_of_hasGrowth s hs hu hF.inv
    (g := fun n : ι → ℕ => invert (g n)) hFval
  simpa only [eval₂_inv_eq_eval₂_invert] using h

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] (s : Rˣ)
  (hs : (s : R) ^ 4 = algebraMap ℤ[T;T⁻¹] R (T 1))

include hs in
/-- **The coefficient `f₊` is `q`-holonomic.**  The coefficient `f₊(n₁, n₂; a, b, k)` of the
braiding operator, as a function of its five arguments over all natural numbers, with its
values read in a commutative algebra `R` over `ℤ[q, q⁻¹]` with a fourth root `s` of `q` and
`T` sent to `s⁻¹`, is a `q`-holonomic function of five variables. -/
theorem isQHolonomic_coeffPlus :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 5 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (coeffPlus (x 0) (x 1) (x 2) (x 3) (x 4)) := by
  refine isQHolonomic_eval₂_inv_of_hasGrowth s hs _ fun u φ hφ hu => ?_
  exact ⟨_, ((isQProper_fPlusZ hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) (isAff_coord 4)).add
    (isQProper_fPlusV hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) (isAff_coord 4))).hasGrowth,
    fun n => map_coeffPlus φ hφ hu _ _ _ _ _⟩

include hs in
/-- **The coefficient `f₋` is `q`-holonomic.**  The coefficient `f₋(n₁, n₂; a, b, k)` of the
inverse braiding operator, as a function of its five arguments over all natural numbers, with
its values read in a commutative algebra `R` over `ℤ[q, q⁻¹]` with a fourth root `s` of `q` and
`T` sent to `s⁻¹`, is a `q`-holonomic function of five variables. -/
theorem isQHolonomic_coeffMinus :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 5 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (coeffMinus (x 0) (x 1) (x 2) (x 3) (x 4)) := by
  refine isQHolonomic_eval₂_inv_of_hasGrowth s hs _ fun u φ hφ hu => ?_
  exact ⟨_, ((isQProper_fMinusZ hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) (isAff_coord 4)).add
    (isQProper_fMinusV hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) (isAff_coord 4))).hasGrowth,
    fun n => map_coeffMinus φ hφ hu _ _ _ _ _⟩

include hs in
/-- **The entries of `B₊` are `q`-holonomic.**  The entry of the braiding operator
`B₊(n₁, n₂)` from `e_a ⊗ e_b` to `e_c ⊗ e_d`, as a function of the two colours and the four
labels over all natural numbers, with its values read in a commutative algebra `R` over
`ℤ[q, q⁻¹]` with a fourth root `s` of `q` and `T` sent to `s⁻¹`, is a `q`-holonomic function
of six variables. -/
theorem isQHolonomic_crossingPlus :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 6 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (crossingPlus (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  refine isQHolonomic_eval₂_inv_of_hasGrowth s hs _ fun u φ hφ hu => ?_
  have hk : IsAff fun x : Fin 6 → ℤ => x 4 - x 3 := (isAff_coord 4).sub (isAff_coord 3)
  have e1 : IsQProper u (fun x : Fin 6 → ℤ => kron _ (x 4 + x 5 - x 2 - x 3)) :=
    (isQProperOne_kron u hu).comp_aff
      ((((isAff_coord 4).add (isAff_coord 5)).sub (isAff_coord 2)).sub (isAff_coord 3))
  exact ⟨_, (e1.mul ((isQProper_fPlusZ hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) hk).add
    (isQProper_fPlusV hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) hk))).hasGrowth,
    fun n => map_crossingPlus φ hφ hu _ _ _ _ _ _⟩

include hs in
/-- **The entries of `B₋` are `q`-holonomic.**  The entry of the inverse braiding operator
`B₋(n₁, n₂)` from `e_a ⊗ e_b` to `e_c ⊗ e_d`, as a function of the two colours and the four
labels over all natural numbers, with its values read in a commutative algebra `R` over
`ℤ[q, q⁻¹]` with a fourth root `s` of `q` and `T` sent to `s⁻¹`, is a `q`-holonomic function
of six variables. -/
theorem isQHolonomic_crossingMinus :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun x : Fin 6 → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom R) s⁻¹
        (crossingMinus (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  refine isQHolonomic_eval₂_inv_of_hasGrowth s hs _ fun u φ hφ hu => ?_
  have hk : IsAff fun x : Fin 6 → ℤ => x 3 - x 4 := (isAff_coord 3).sub (isAff_coord 4)
  have e1 : IsQProper u (fun x : Fin 6 → ℤ => kron _ (x 4 + x 5 - x 2 - x 3)) :=
    (isQProperOne_kron u hu).comp_aff
      ((((isAff_coord 4).add (isAff_coord 5)).sub (isAff_coord 2)).sub (isAff_coord 3))
  exact ⟨_, (e1.mul ((isQProper_fMinusZ hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) hk).add
    (isQProper_fMinusV hu (isAff_coord 0) (isAff_coord 1) (isAff_coord 2)
      (isAff_coord 3) hk))).hasGrowth,
    fun n => map_crossingMinus φ hφ hu _ _ _ _ _ _⟩

end ColoredJones
