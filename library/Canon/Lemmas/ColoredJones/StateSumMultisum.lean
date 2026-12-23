import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.QHolonomic.Proper
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The quantum trace of a coloured braid word is a multisum of a `q`-proper function

Let `φ` be a ring homomorphism from `ℤ[T;T⁻¹]` to a field `K` such that `s = φ T` is not a root
of unity.  The entries of the braiding operators `B₊`, `B₋` of Garoufalidis and Lê, read in `K`,
are products of signs, of powers of `s` whose exponents are products of two affine forms in the
colours and labels, and of `q`-factorials and inverse `q`-factorials of affine forms: they are
`q`-proper functions of all their arguments.  The operator of a braid word is obtained from
these by summing over the labels of the intermediate states, and the quantum trace by one more
summation.  Hence the quantum trace of a braid word, as a function of the colours, agrees on the
natural numbers with a multisum of a `q`-proper function, and so has the growth that gives
`q`-holonomicity.

## Main results

* `ColoredJones.exists_isQMultisum_tau`: the entries of the operator of a braid word.
* `ColoredJones.exists_isQMultisum_quantumTrace`: the quantum trace.
* `ColoredJones.exists_hasGrowth_quantumTrace`: the growth bound for the quantum trace.
-/

open Finset LaurentPolynomial QHolonomic

noncomputable section

namespace ColoredJones

variable {K : Type*} [Field K]

section Blocks

/-- The extension of the building block `f₊` to integer arguments, as a product of a sign, powers
of `s` and `q`-factorials in `K`. -/
def fPlusZ (s : Kˣ) (n₁ n₂ a b k : ℤ) : K :=
  sgn K k * ((s ^ (-(n₁ - 1 - 2 * a) * (n₂ - 1 - 2 * b)) : Kˣ) : K) *
      ((s ^ (-k * (k - 1)) : Kˣ) : K) *
    (qFact (s ^ 2) (b + k) * qFactInv (s ^ 2) b * qFactInv (s ^ 2) k) *
    (qFact (s ^ 2) (n₁ - 1 + k - a) * qFactInv (s ^ 2) (n₁ - 1 - a))

/-- The extension of the building block `f₋` to integer arguments, as a product of powers of `s`
and `q`-factorials in `K`. -/
def fMinusZ (s : Kˣ) (n₁ n₂ a b k : ℤ) : K :=
  ((s ^ ((n₁ - 1 - 2 * a - 2 * k) * (n₂ - 1 - 2 * b + 2 * k)) : Kˣ) : K) *
      ((s ^ (k * (k - 1)) : Kˣ) : K) *
    (qFact (s ^ 2) (a + k) * qFactInv (s ^ 2) a * qFactInv (s ^ 2) k) *
    (qFact (s ^ 2) (n₂ - 1 + k - b) * qFactInv (s ^ 2) (n₂ - 1 - b))

/-- The extension of the entries of `B₊` to integer arguments. -/
def bPlusZ (s : Kˣ) (n₁ n₂ a b c d : ℤ) : K :=
  kron K (c + d - a - b) * fPlusZ s n₁ n₂ a b (c - b)

/-- The extension of the entries of `B₋` to integer arguments. -/
def bMinusZ (s : Kˣ) (n₁ n₂ a b c d : ℤ) : K :=
  kron K (c + d - a - b) * fMinusZ s n₁ n₂ a b (b - c)

variable {s : Kˣ}

/-- The `q`-factorial `{N}!` of a natural number is `(w - w⁻¹) ^ N` times the quantum factorial
`[N]!`. -/
theorem qFact_natCast (w : Kˣ) (N : ℕ) :
    qFact w (N : ℤ) = ((w : K) - ((w⁻¹ : Kˣ) : K)) ^ N * QuantumGroup.qFactorial w N := by
  induction N with
  | zero => simp [qFact_zero, QuantumGroup.qFactorial_zero]
  | succ N ih =>
    have h1 : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
    have h2 := QuantumGroup.sub_inv_mul_qInt w ((N : ℤ) + 1)
    rw [h1, qFact_succ w (Int.natCast_nonneg N), ih, QuantumGroup.qFactorial_succ, brc, ← h2]
    ring

/-- The falling product `{N} {N - 1} ⋯ {N - k + 1}` times `{N - k}!` is `{N}!`, for `k ≤ N`. -/
theorem prod_brc_mul_qFact (w : Kˣ) (k : ℕ) :
    ∀ N : ℤ, (k : ℤ) ≤ N → (∏ i ∈ range k, brc w (N - i)) * qFact w (N - k) = qFact w N := by
  induction k with
  | zero =>
    intro N _
    simp
  | succ k ih =>
    intro N hN
    have h1 := ih (N - 1) (by push_cast at hN; linarith)
    have h2 := qFact_succ w (N := N - 1) (by push_cast at hN; linarith)
    rw [sub_add_cancel] at h2
    rw [Finset.prod_range_succ', h2, ← h1]
    have h3 : ∀ i : ℕ, N - ((i + 1 : ℕ) : ℤ) = N - 1 - (i : ℤ) := by
      intro i
      push_cast
      ring
    simp only [h3, Nat.cast_zero, sub_zero]
    ring

/-- The falling product `{N} {N - 1} ⋯ {N - k + 1}` for the base `s ^ 2` is the quotient
`{N}! / {N - k}!`, for `k ≤ N` and `s` not a root of unity. -/
theorem prod_brc_eq (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (N : ℤ) (k : ℕ) (h : (k : ℤ) ≤ N) :
    ∏ i ∈ range k, brc (s ^ 2) (N - i) = qFact (s ^ 2) N * qFactInv (s ^ 2) (N - k) := by
  have h1 := prod_brc_mul_qFact (s ^ 2) k N h
  have h2 := qFact_mul_qFactInv s hs (e := 2) (by norm_num) (N := N - k) (by linarith)
  calc ∏ i ∈ range k, brc (s ^ 2) (N - i)
      = (∏ i ∈ range k, brc (s ^ 2) (N - i)) * (qFact (s ^ 2) (N - k) * qFactInv (s ^ 2) (N - k)) := by
        rw [h2, mul_one]
    _ = qFact (s ^ 2) N * qFactInv (s ^ 2) (N - k) := by
        rw [← mul_assoc, h1]

/-- The quantum binomial coefficient of `b + k` over `k` for the base `s ^ 2` is the quotient
`{b + k}! / ({b}! {k}!)`, for `s` not a root of unity. -/
theorem qBinomial_eq_qFact (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (b k : ℕ) :
    QuantumGroup.qBinomial (s ^ 2) (b + k) k =
      qFact (s ^ 2) ((b : ℤ) + k) * qFactInv (s ^ 2) b * qFactInv (s ^ 2) k := by
  have h1 := QuantumGroup.qBinomial_mul_qFactorial (s ^ 2) (Nat.le_add_left k b)
  rw [Nat.add_sub_cancel] at h1
  have h2 := qFact_mul_qFactInv s hs (e := 2) (by norm_num) (N := (b : ℤ)) (Int.natCast_nonneg b)
  have h3 := qFact_mul_qFactInv s hs (e := 2) (by norm_num) (N := (k : ℤ)) (Int.natCast_nonneg k)
  have h4 : ((b : ℤ) + k) = ((b + k : ℕ) : ℤ) := by push_cast; ring
  rw [h4]
  rw [qFact_natCast] at h2 h3 ⊢
  rw [← h1]
  set X := QuantumGroup.qBinomial (s ^ 2) (b + k) k
  set D := (((s ^ 2 : Kˣ) : K) - (((s ^ 2)⁻¹ : Kˣ) : K))
  linear_combination (-(X * (D ^ k * QuantumGroup.qFactorial (s ^ 2) k * qFactInv (s ^ 2) ↑k))) * h2
    - X * h3

variable (φ : LaurentPolynomial ℤ →+* K)

/-- A ring homomorphism from the Laurent polynomials that sends `T` to the unit `s` sends `T ^ n` to
`s ^ n`. -/
theorem map_T (hφ : φ (T 1) = s) (n : ℤ) : φ (T n) = ((s ^ n : Kˣ) : K) := by
  have hinv : φ (T (-1)) = ((s⁻¹ : Kˣ) : K) := by
    have h1 : φ (T 1) * φ (T (-1)) = 1 := by
      rw [← map_mul, ← T_add]
      simp
    rw [hφ] at h1
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [T_add, map_mul, ih, hφ, zpow_add, zpow_one, Units.val_mul]
  | pred n ih =>
    rw [sub_eq_add_neg, T_add, map_mul, ih, hinv, zpow_add, zpow_neg_one, Units.val_mul]

/-- A ring homomorphism that sends `T` to `s` sends the unit `v = T ^ 2` to `s ^ 2`. -/
theorem map_v (hφ : φ (T 1) = s) : Units.map (φ : LaurentPolynomial ℤ →* K) v = s ^ 2 := by
  apply Units.ext
  have h : φ (T 2) = ((s ^ (2 : ℤ) : Kˣ) : K) := map_T φ hφ 2
  simpa [v] using h

/-- A ring homomorphism that sends `T` to `s` sends the bracket `{n}` to the bracket for the base
`s ^ 2`. -/
theorem map_brace (hφ : φ (T 1) = s) (n : ℤ) : φ (brace n) = brc (s ^ 2) n := by
  rw [brace, map_sub, map_T φ hφ, map_T φ hφ, brc, ← zpow_natCast s 2, ← zpow_mul, ← zpow_mul]
  norm_num

/-- A ring homomorphism that sends `T` to `s` sends the falling product of brackets to the falling
product of the brackets for the base `s ^ 2`. -/
theorem map_braceFactorial (hφ : φ (T 1) = s) (N : ℤ) (k : ℕ) :
    φ (braceFactorial N k) = ∏ i ∈ range k, brc (s ^ 2) (N - i) := by
  rw [braceFactorial, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_brace φ hφ _

/-- A ring homomorphism that sends `T` to `s` sends the product `{N}_k` of the coefficients of the
braiding operators of two colours to the falling product of the brackets for the base `s ^ 2`. -/
theorem map_braceProduct (hφ : φ (T 1) = s) (N : ℤ) (k : ℕ) :
    φ (braceProduct N k) = ∏ i ∈ range k, brc (s ^ 2) (N - i) :=
  map_braceFactorial φ hφ N k

/-- The sign function at a natural number `k` is `(-1) ^ k`. -/
theorem sgn_natCast (k : ℕ) : sgn K (k : ℤ) = (-1) ^ k := by
  simp [sgn]

/-- The image of the building block `f₊` under a ring homomorphism sending `T` to `s`, not a root of
unity, is its extension `fPlusZ`, for a label `a` below the colour `n₁`. -/
theorem map_fPlus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b k : ℕ)
    (ha : a < n₁) : φ (fPlus n₁ n₂ a b k) = fPlusZ s n₁ n₂ a b k := by
  have h1 : ((k : ℤ)) ≤ (n₁ : ℤ) - 1 + k - a := by
    have : (a : ℤ) + 1 ≤ n₁ := by exact_mod_cast ha
    linarith
  have h2 : (n₁ : ℤ) - 1 + k - a - k = (n₁ : ℤ) - 1 - a := by ring
  rw [fPlus, fPlusZ, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_T φ hφ,
    QuantumGroup.map_qBinomial, map_v φ hφ, map_braceFactorial φ hφ, qBinomial_eq_qFact hs,
    prod_brc_eq hs _ _ h1, h2, sgn_natCast]
  have he : -(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) =
      -((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + -(k : ℤ) * ((k : ℤ) - 1) := by
    ring
  rw [he, zpow_add, Units.val_mul]
  ring

/-- The image of the building block `f₋` under a ring homomorphism sending `T` to `s`, not a root of
unity, is its extension `fMinusZ`, for a label `b` below the colour `n₂`. -/
theorem map_fMinus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b k : ℕ)
    (hb : b < n₂) : φ (fMinus n₁ n₂ a b k) = fMinusZ s n₁ n₂ a b k := by
  have h1 : ((k : ℤ)) ≤ (n₂ : ℤ) - 1 + k - b := by
    have : (b : ℤ) + 1 ≤ n₂ := by exact_mod_cast hb
    linarith
  have h2 : (n₂ : ℤ) - 1 + k - b - k = (n₂ : ℤ) - 1 - b := by ring
  rw [fMinus, fMinusZ, map_mul, map_mul, map_T φ hφ,
    QuantumGroup.map_qBinomial, map_v φ hφ, map_braceFactorial φ hφ, qBinomial_eq_qFact hs,
    prod_brc_eq hs _ _ h1, h2, ← Units.val_mul, ← zpow_add]

/-- The image of an entry of `B₊` under a ring homomorphism sending `T` to `s`, not a root of unity,
is the value of the extension `bPlusZ`, for a label `a` below the colour `n₁`. -/
theorem map_bPlus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b c d : ℕ)
    (ha : a < n₁) : φ (bPlus n₁ n₂ a b c d) = bPlusZ s n₁ n₂ a b c d := by
  rw [bPlus, bPlusZ]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : (c : ℤ) + d - a - b = 0 := by
      have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by rw [h2]
      push_cast at this
      linarith
    have h4 : (c : ℤ) - b = ((c - b : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1]
    rw [map_fPlus φ hφ hs _ _ _ _ _ ha, h3, h4]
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
      rw [fPlusZ, qFactInv_of_neg _ h2]
      ring

/-- The image of an entry of `B₋` under a ring homomorphism sending `T` to `s`, not a root of unity,
is the value of the extension `bMinusZ`, for a label `b` below the colour `n₂`. -/
theorem map_bMinus (hφ : φ (T 1) = s) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (n₁ n₂ a b c d : ℕ)
    (hb : b < n₂) : φ (bMinus n₁ n₂ a b c d) = bMinusZ s n₁ n₂ a b c d := by
  rw [bMinus, bMinusZ]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : (c : ℤ) + d - a - b = 0 := by
      have : ((c + d : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by rw [h2]
      push_cast at this
      linarith
    have h4 : (b : ℤ) - c = ((b - c : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1]
    rw [map_fMinus φ hφ hs _ _ _ _ _ hb, h3, h4]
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
      rw [fMinusZ, qFactInv_of_neg _ h2]
      ring

end Blocks

section Proper

variable {s : Kˣ} {X : Type*} [Fintype X] [DecidableEq X]

/-- The extension `fPlusZ` of the building block `f₊`, with affine forms as arguments, is
`q`-proper. -/
theorem isQProper_fPlusZ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b k : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hk : IsAff k) :
    IsQProper s (fun x => fPlusZ s (n₁ x) (n₂ x) (a x) (b x) (k x)) := by
  have e1 : IsQProper s (fun x => sgn K (k x)) := (isQProperOne_sgn s).comp_aff hk
  have e2 : IsQProper s (fun x => ((s ^ (-(n₁ x - 1 - 2 * a x) * (n₂ x - 1 - 2 * b x)) : Kˣ) : K)) :=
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
  have e7 : IsQProper s (fun x => qFact (s ^ 2) (n₁ x - 1 + k x - a x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (((h₁.sub (isAff_const 1)).add hk).sub ha)
  have e8 : IsQProper s (fun x => qFactInv (s ^ 2) (n₁ x - 1 - a x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff ((h₁.sub (isAff_const 1)).sub ha)
  exact (((e1.mul e2).mul e3).mul ((e4.mul e5).mul e6)).mul (e7.mul e8)

/-- The extension `fMinusZ` of the building block `f₋`, with affine forms as arguments, is
`q`-proper. -/
theorem isQProper_fMinusZ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b k : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hk : IsAff k) :
    IsQProper s (fun x => fMinusZ s (n₁ x) (n₂ x) (a x) (b x) (k x)) := by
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
  have e7 : IsQProper s (fun x => qFact (s ^ 2) (n₂ x - 1 + k x - b x)) :=
    (isQProperOne_qFact s hs 2).comp_aff (((h₂.sub (isAff_const 1)).add hk).sub hb)
  have e8 : IsQProper s (fun x => qFactInv (s ^ 2) (n₂ x - 1 - b x)) :=
    (isQProperOne_qFactInv s hs (by norm_num)).comp_aff ((h₂.sub (isAff_const 1)).sub hb)
  exact ((e2.mul e3).mul ((e4.mul e5).mul e6)).mul (e7.mul e8)

/-- The extension `bPlusZ` of the entries of `B₊`, with affine forms as arguments, is `q`-proper. -/
theorem isQProper_bPlusZ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b c d : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hc : IsAff c) (hd : IsAff d) :
    IsQProper s (fun x => bPlusZ s (n₁ x) (n₂ x) (a x) (b x) (c x) (d x)) := by
  have e1 : IsQProper s (fun x => kron K (c x + d x - a x - b x)) :=
    (isQProperOne_kron s hs).comp_aff (((hc.add hd).sub ha).sub hb)
  exact e1.mul (isQProper_fPlusZ hs h₁ h₂ ha hb (hc.sub hb))

/-- The extension `bMinusZ` of the entries of `B₋`, with affine forms as arguments, is
`q`-proper. -/
theorem isQProper_bMinusZ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {n₁ n₂ a b c d : (X → ℤ) → ℤ}
    (h₁ : IsAff n₁) (h₂ : IsAff n₂) (ha : IsAff a) (hb : IsAff b) (hc : IsAff c) (hd : IsAff d) :
    IsQProper s (fun x => bMinusZ s (n₁ x) (n₂ x) (a x) (b x) (c x) (d x)) := by
  have e1 : IsQProper s (fun x => kron K (c x + d x - a x - b x)) :=
    (isQProperOne_kron s hs).comp_aff (((hc.add hd).sub ha).sub hb)
  exact e1.mul (isQProper_fMinusZ hs h₁ h₂ ha hb (hb.sub hc))

end Proper

section Letter

variable {s : Kˣ} {m : ℕ}

/-- The extension of the entries of the operator of one letter to integer arguments. -/
def letterZ (s : Kˣ) (g : Fin (m - 1) × Bool) (ν a b : Fin m → ℤ) : K :=
  (∏ j : Fin m, if j = leftStrand g.1 ∨ j = rightStrand g.1 then 1 else kron K (b j - a j)) *
    (if g.2 then bPlusZ s else bMinusZ s) (ν (leftStrand g.1)) (ν (rightStrand g.1))
      (a (leftStrand g.1)) (a (rightStrand g.1)) (b (leftStrand g.1)) (b (rightStrand g.1))

/-- The cut-off of the labels to the range allowed by the colours: `1` if `0 ≤ a j < ν j` for
all `j`, and `0` otherwise. -/
def rangeCut (K : Type*) [Field K] (ν a : Fin m → ℤ) : K :=
  ∏ j : Fin m, heav K (a j) * heav K (ν j - 1 - a j)

/-- A label tuple is a state for the colours `n` exactly when each label is below its colour. -/
theorem mem_states {n a : Fin m → ℕ} : a ∈ states n ↔ ∀ j, a j < n j := by
  simp [states]

/-- The product of the Kronecker deltas of `b j - a j` over the strands `j` other than `l` and `r`
is `1` when the two label tuples agree away from `l` and `r`, and `0` otherwise. -/
theorem prod_kron_eq (l r : Fin m) (a b : Fin m → ℕ) :
    (∏ j : Fin m, if j = l ∨ j = r then (1 : K) else kron K ((b j : ℤ) - (a j : ℤ))) =
      if ∀ j : Fin m, j ≠ l → j ≠ r → b j = a j then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = l ∨ j = r
    · rw [if_pos hj]
    · rw [if_neg hj]
      push Not at hj
      simp [kron, h j hj.1 hj.2]
  · push Not at h
    obtain ⟨j, h1, h2, h3⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have h4 : ¬(j = l ∨ j = r) := by
      push Not
      exact ⟨h1, h2⟩
    have h5 : (b j : ℤ) - (a j : ℤ) ≠ 0 := by
      intro h6
      apply h3
      have : (b j : ℤ) = (a j : ℤ) := by linarith
      exact_mod_cast this
    simp [h4, kron, h5]

/-- The image of an entry of the operator of one letter under a ring homomorphism sending `T` to
`s`, not a root of unity, is the value of the extension `letterZ`, for a state `a` of the colours
`n`. -/
theorem map_letterEntry (φ : LaurentPolynomial ℤ →+* K) (hφ : φ (T 1) = s)
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) :
    φ (letterEntry g n a b) =
      letterZ s g (fun j => (n j : ℤ)) (fun j => (a j : ℤ)) (fun j => (b j : ℤ)) := by
  rw [mem_states] at ha
  rw [letterEntry, letterZ, prod_kron_eq]
  split_ifs with h1 h2
  · rw [one_mul]
    exact map_bPlus φ hφ hs _ _ _ _ _ _ (ha _)
  · rw [one_mul]
    exact map_bMinus φ hφ hs _ _ _ _ _ _ (ha _)
  · rw [map_zero, zero_mul]
  · rw [map_zero, zero_mul]

/-- The cut-off is `1` on the label tuples in the range allowed by the colours. -/
theorem rangeCut_eq_one {ν a : Fin m → ℤ} (h : ∀ j, 0 ≤ a j ∧ a j < ν j) : rangeCut K ν a = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  have h1 : 0 ≤ ν j - 1 - a j := by linarith [(h j).2]
  rw [heav, heav, if_pos (h j).1, if_pos h1, mul_one]

/-- The cut-off is `0` on the label tuples outside the range allowed by the colours. -/
theorem rangeCut_eq_zero {ν a : Fin m → ℤ} (h : ¬∀ j, 0 ≤ a j ∧ a j < ν j) :
    rangeCut K ν a = 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  by_cases h1 : 0 ≤ a j
  · have h2 : ¬(0 ≤ ν j - 1 - a j) := by linarith [hj h1]
    rw [heav, heav, if_neg h2, mul_zero]
  · rw [heav, if_neg h1, zero_mul]

/-- For fixed colours the cut-off has finite support. -/
theorem finite_support_rangeCut (ν : Fin m → ℤ) : (Function.support (rangeCut K ν)).Finite := by
  refine (Fintype.piFinset fun j => Finset.Ico 0 (ν j)).finite_toSet.subset fun a ha => ?_
  rw [Function.mem_support] at ha
  have h : ∀ j, 0 ≤ a j ∧ a j < ν j := by
    by_contra hcon
    exact ha (rangeCut_eq_zero hcon)
  simpa using h

/-- A sum over all integer label tuples of a function cut off to the range of the colours is the
sum over the states. -/
theorem finsum_mul_rangeCut (n : Fin m → ℕ) (G : (Fin m → ℤ) → K) :
    ∑ᶠ c : Fin m → ℤ, G c * rangeCut K (fun j => (n j : ℤ)) c =
      ∑ c ∈ states n, G (fun j => (c j : ℤ)) := by
  have hinj : Function.Injective (fun (c : Fin m → ℕ) (j : Fin m) => (c j : ℤ)) := by
    intro c c' h
    funext j
    have h2 : ((c j : ℕ) : ℤ) = (c' j : ℤ) := congrFun h j
    exact_mod_cast h2
  have hsub : (Function.support fun c : Fin m → ℤ => G c * rangeCut K (fun j => (n j : ℤ)) c) ⊆
      ↑((states n).map ⟨_, hinj⟩) := by
    intro c hc
    rw [Function.mem_support] at hc
    have h : ∀ j, 0 ≤ c j ∧ c j < (n j : ℤ) := by
      by_contra hcon
      exact hc (by rw [rangeCut_eq_zero hcon, mul_zero])
    rw [Finset.coe_map, Set.mem_image]
    refine ⟨fun j => (c j).toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_states]
      intro j
      have := h j
      omega
    · funext j
      exact Int.toNat_of_nonneg (h j).1
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [mem_states] at hc
  have h1 : rangeCut K (fun j => (n j : ℤ)) (fun j => (c j : ℤ)) = 1 :=
    rangeCut_eq_one fun j => ⟨Int.natCast_nonneg _, by exact_mod_cast hc j⟩
  simp [h1]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The extension `letterZ` of the entries of the operator of one letter, with affine forms as
colours and labels, is `q`-proper. -/
theorem isQProper_letterZ (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (g : Fin (m - 1) × Bool)
    {ν a b : (X → ℤ) → Fin m → ℤ} (hν : ∀ j, IsAff fun x => ν x j)
    (ha : ∀ j, IsAff fun x => a x j) (hb : ∀ j, IsAff fun x => b x j) :
    IsQProper s (fun x => letterZ s g (ν x) (a x) (b x)) := by
  have e1 : IsQProper s (∏ j : Fin m, fun x : X → ℤ =>
      if j = leftStrand g.1 ∨ j = rightStrand g.1 then (1 : K) else kron K (b x j - a x j)) := by
    refine isQProper_prod _ _ fun j _ => ?_
    by_cases hj : j = leftStrand g.1 ∨ j = rightStrand g.1
    · simp only [if_pos hj]
      exact isQProper_const s 1
    · simp only [if_neg hj]
      exact (isQProperOne_kron s hs).comp_aff ((hb j).sub (ha j))
  have e2 : IsQProper s (fun x => (if g.2 then bPlusZ s else bMinusZ s)
      (ν x (leftStrand g.1)) (ν x (rightStrand g.1)) (a x (leftStrand g.1))
      (a x (rightStrand g.1)) (b x (leftStrand g.1)) (b x (rightStrand g.1))) := by
    by_cases hg : g.2 = true
    · simp only [hg, if_true]
      exact isQProper_bPlusZ hs (hν _) (hν _) (ha _) (ha _) (hb _) (hb _)
    · simp only [hg]
      exact isQProper_bMinusZ hs (hν _) (hν _) (ha _) (ha _) (hb _) (hb _)
  have e3 := e1.mul e2
  have e4 : (fun x => letterZ s g (ν x) (a x) (b x)) =
      (∏ j : Fin m, fun x : X → ℤ =>
        if j = leftStrand g.1 ∨ j = rightStrand g.1 then (1 : K) else kron K (b x j - a x j)) *
      fun x => (if g.2 then bPlusZ s else bMinusZ s)
        (ν x (leftStrand g.1)) (ν x (rightStrand g.1)) (a x (leftStrand g.1))
        (a x (rightStrand g.1)) (b x (leftStrand g.1)) (b x (rightStrand g.1)) := by
    funext x
    simp [letterZ, Finset.prod_apply]
  rw [e4]
  exact e3

/-- The cut-off to the range allowed by the colours, with affine forms as colours and labels, is
`q`-proper. -/
theorem isQProper_rangeCut (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {ν a : (X → ℤ) → Fin m → ℤ} (hν : ∀ j, IsAff fun x => ν x j)
    (ha : ∀ j, IsAff fun x => a x j) :
    IsQProper s (fun x => rangeCut K (ν x) (a x)) := by
  have e1 : IsQProper s (∏ j : Fin m, fun x : X → ℤ =>
      heav K (a x j) * heav K (ν x j - 1 - a x j)) := by
    refine isQProper_prod _ _ fun j _ => ?_
    exact ((isQProperOne_heav s hs).comp_aff (ha j)).mul
      ((isQProperOne_heav s hs).comp_aff (((hν j).sub (isAff_const 1)).sub (ha j)))
  have e2 : (fun x => rangeCut K (ν x) (a x)) =
      ∏ j : Fin m, fun x : X → ℤ => heav K (a x j) * heav K (ν x j - 1 - a x j) := by
    funext x
    simp [rangeCut, Finset.prod_apply]
  rw [e2]
  exact e1

end Letter

section Word

variable {s : Kˣ} {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The colours at the end of a braid word commute with every map of the set of colours. -/
theorem colourAfter_comp {α β : Type*} (f : α → β) (w : List (Fin (m - 1) × Bool))
    (c : Fin m → α) : colourAfter w (f ∘ c) = f ∘ colourAfter w c := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [colourAfter, colourAfter, ih, Function.comp_assoc]

/-- The product over the strands of the Kronecker deltas of `b j - a j` is `1` when the two label
tuples are equal, and `0` otherwise. -/
theorem prod_kron_sub_eq (a b : Fin m → ℕ) :
    (∏ j : Fin m, kron K ((b j : ℤ) - (a j : ℤ))) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [kron]
  · have h1 : ∃ j, a j ≠ b j := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨j, hj⟩ := h1
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have h5 : (b j : ℤ) - (a j : ℤ) ≠ 0 := by
      intro h6
      apply hj
      have : (a j : ℤ) = (b j : ℤ) := by linarith
      exact_mod_cast this
    simp [kron, h5]

/-- The entries of the operator of a braid word whose strands are coloured through a map `col`
from the positions to a set of colour variables, read in a field `K` in which the image `s` of
`T` is not a root of unity, agree with a multisum of a `q`-proper function of the colour
variables and of the labels of the two states. -/
theorem exists_isQMultisum_tau (φ : LaurentPolynomial ℤ →+* K) (hφ : φ (T 1) = s)
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (col : Fin m → ι) (w : List (Fin (m - 1) × Bool)) :
    ∃ F : (ι ⊕ (Fin m ⊕ Fin m) → ℤ) → K, IsQMultisum s F ∧
      ∀ (n : ι → ℕ) (a b : Fin m → ℕ), φ (tau w (fun j => n (col j)) a b) =
        F (Sum.elim (fun i => (n i : ℤ)) (Sum.elim (fun j => (a j : ℤ)) (fun j => (b j : ℤ)))) := by
  induction w with
  | nil =>
    have e1 : IsQProper s (∏ j : Fin m, fun z : ι ⊕ (Fin m ⊕ Fin m) → ℤ =>
        kron K (z (Sum.inr (Sum.inr j)) - z (Sum.inr (Sum.inl j)))) :=
      isQProper_prod _ _ fun j _ =>
        (isQProperOne_kron s hs).comp_aff ((isAff_coord _).sub (isAff_coord _))
    refine ⟨_, e1.isQMultisum, fun n a b => ?_⟩
    rw [tau, Finset.prod_apply]
    simp only [Sum.elim_inr, Sum.elim_inl]
    rw [prod_kron_sub_eq, apply_ite φ, map_one, map_zero]
  | cons g w ih =>
    obtain ⟨F, hF, hFval⟩ := ih
    set χ : Fin m → ι := colourAfter w col with hχ
    set ρ : ι ⊕ (Fin m ⊕ Fin m) → (ι ⊕ (Fin m ⊕ Fin m)) ⊕ Fin m :=
      Sum.elim (fun i => Sum.inl (Sum.inl i))
        (Sum.elim (fun j => Sum.inl (Sum.inr (Sum.inl j))) Sum.inr) with hρ
    set C : ((ι ⊕ (Fin m ⊕ Fin m)) ⊕ Fin m → ℤ) → K := fun z =>
      letterZ s g (fun j => z (Sum.inl (Sum.inl (χ j)))) (fun j => z (Sum.inr j))
          (fun j => z (Sum.inl (Sum.inr (Sum.inr j)))) *
        rangeCut K (fun j => z (Sum.inl (Sum.inl (χ j)))) (fun j => z (Sum.inr j)) with hC
    have hCproper : IsQProper s C :=
      (isQProper_letterZ hs g (fun j => isAff_coord _) (fun j => isAff_coord _)
        (fun j => isAff_coord _)).mul
        (isQProper_rangeCut hs (fun j => isAff_coord _) (fun j => isAff_coord _))
    have hCfin : ∀ x : ι ⊕ (Fin m ⊕ Fin m) → ℤ,
        (Function.support fun y : Fin m → ℤ => C (Sum.elim x y)).Finite := by
      intro x
      refine (finite_support_rangeCut (K := K) (fun j => x (Sum.inl (χ j)))).subset fun y hy => ?_
      rw [Function.mem_support] at hy ⊢
      exact right_ne_zero_of_mul hy
    refine ⟨_, (hF.comp_reindex ρ).finsum_mul hCproper hCfin, fun n a b => ?_⟩
    have hcol : colourAfter w (fun j => n (col j)) = fun j => n (χ j) :=
      colourAfter_comp n w col
    have hρval : ∀ y : Fin m → ℤ,
        (Sum.elim (Sum.elim (fun i => (n i : ℤ))
          (Sum.elim (fun j => (a j : ℤ)) (fun j => (b j : ℤ)))) y :
            (ι ⊕ (Fin m ⊕ Fin m)) ⊕ Fin m → ℤ) ∘ ρ =
          Sum.elim (fun i => (n i : ℤ)) (Sum.elim (fun j => (a j : ℤ)) y) := by
      intro y
      funext i
      rcases i with i | i | i <;> rfl
    simp only [hρval, hC, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
    rw [finsum_mul_rangeCut (fun j => n (χ j))
      (fun y => F (Sum.elim (fun i => (n i : ℤ)) (Sum.elim (fun j => (a j : ℤ)) y)) *
        letterZ s g (fun j => (n (χ j) : ℤ)) y (fun j => (b j : ℤ)))]
    rw [tau, map_sum, hcol]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [map_mul, hFval, map_letterEntry φ hφ hs g _ _ _ hc]

/-- The quantum trace of a braid word whose strands are coloured through a map `col` from the
positions to a set of colour variables, with every variable back in its place at the end of the
word, read in a field `K` in which the image `s` of `T` is not a root of unity, agrees on the
natural numbers with a multisum of a `q`-proper function of the colour variables. -/
theorem exists_isQMultisum_quantumTrace (φ : LaurentPolynomial ℤ →+* K) (hφ : φ (T 1) = s)
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (col : Fin m → ι) (w : List (Fin (m - 1) × Bool))
    (hcol : colourAfter w col = col) :
    ∃ F : (ι → ℤ) → K, IsQMultisum s F ∧
      ∀ n : ι → ℕ, φ (quantumTraceB w (fun j => n (col j))) = F (fun i => (n i : ℤ)) := by
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_tau φ hφ hs col w
  set ρ : ι ⊕ (Fin m ⊕ Fin m) → ι ⊕ Fin m :=
    Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inr) with hρ
  set C : (ι ⊕ Fin m → ℤ) → K := fun z =>
    ((s ^ (-(2 * ∑ j : Fin m, (z (Sum.inl (col j)) - 1 - 2 * z (Sum.inr j)))) : Kˣ) : K) *
      rangeCut K (fun j => z (Sum.inl (col j))) (fun j => z (Sum.inr j)) with hC
  have hCproper : IsQProper s C := by
    refine (isQProper_exp_aff s ?_).mul
      (isQProper_rangeCut hs (fun j => isAff_coord _) (fun j => isAff_coord _))
    exact ((isAff_sum _ _ fun j _ =>
      ((isAff_coord _).sub (isAff_const 1)).sub ((isAff_coord _).const_mul 2)).const_mul 2).neg
  have hCfin : ∀ x : ι → ℤ, (Function.support fun y : Fin m → ℤ => C (Sum.elim x y)).Finite := by
    intro x
    refine (finite_support_rangeCut (K := K) (fun j => x (col j))).subset fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    exact right_ne_zero_of_mul hy
  refine ⟨_, (hF.comp_reindex ρ).finsum_mul hCproper hCfin, fun n => ?_⟩
  have hρval : ∀ y : Fin m → ℤ,
      (Sum.elim (fun i => (n i : ℤ)) y : ι ⊕ Fin m → ℤ) ∘ ρ =
        Sum.elim (fun i => (n i : ℤ)) (Sum.elim y y) := by
    intro y
    funext i
    rcases i with i | i | i <;> rfl
  simp only [hρval, hC, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
  rw [finsum_mul_rangeCut (fun j => n (col j))
    (fun y => F (Sum.elim (fun i => (n i : ℤ)) (Sum.elim y y)) *
      ((s ^ (-(2 * ∑ j : Fin m, ((n (col j) : ℤ) - 1 - 2 * y j))) : Kˣ) : K))]
  have hdiag : colourAfter w (fun j => n (col j)) = fun j => n (col j) := by
    rw [show (fun j => n (col j)) = n ∘ col from rfl, colourAfter_comp, hcol]
  rw [quantumTraceB, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hdiag, if_pos ha, map_mul, hFval, map_T φ hφ]

/-- The quantum trace of a coloured braid word whose colour variables come back to their places
at its end, read in a field `K` in which the image `s` of `T` is not a root of unity, agrees on the natural numbers with a function on the lattice of the
colour variables whose spaces of shifts grow at most like `(m + 1) ^ d`, where `d` is the number
of colour variables. -/
theorem exists_hasGrowth_quantumTrace (φ : LaurentPolynomial ℤ →+* K) (hφ : φ (T 1) = s)
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (col : Fin m → ι) (w : List (Fin (m - 1) × Bool))
    (hcol : colourAfter w col = col) :
    ∃ F : (ι → ℤ) → K, HasGrowth s (Fintype.card ι) F ∧
      ∀ n : ι → ℕ, φ (quantumTraceB w (fun j => n (col j))) = F (fun i => (n i : ℤ)) := by
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_quantumTrace φ hφ hs col w hcol
  exact ⟨F, hF.hasGrowth, hFval⟩

end Word

end ColoredJones

end
