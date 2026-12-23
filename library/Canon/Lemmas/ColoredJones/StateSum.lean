import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.BrokenTrace
import Canon.Lemmas.MelvinMorton.Truncation
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The coloured Jones polynomial of a braid word as a Verma-type state sum

The operator of a braid word in `Canon.ColoredJones.Braid` is a product of matrices on the
labellings with labels below `N`.  This file rewrites its entries as the amplitudes of
`Canon.Lemmas.MelvinMorton.StateSum`, specialised at `Q = T⁴` and `t = Q ^ N`, up to a
power of `T` that telescopes along a closed path.
-/

open LaurentPolynomial MelvinMorton

namespace ColoredJones

/-- Powers of the unit `v = T²` are the monomials `T^(2a)`. -/
theorem val_v_zpow (a : ℤ) :
    ((v ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (2 * a) := by
  have h : ∀ n : ℕ, ((v ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (2 * (n : ℤ)) := by
    intro n
    rw [Units.val_pow_eq_pow_val]
    change (T 2 : LaurentPolynomial ℤ) ^ n = _
    rw [T_pow]
    congr 1
    ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    have h1 : ((v ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * T (2 * -(n : ℤ)) = 1 := by
      rw [h, ← T_add]
      simp
    exact (Units.inv_eq_of_mul_eq_one_right h1)

/-- The balanced Gaussian binomial coefficient in `v = T²` is a power of `T` times the Gaussian
binomial coefficient in `Q = T⁴`. -/
theorem qBinomial_eq_gaussBinom (n k : ℕ) :
    QuantumGroup.qBinomial v n k =
      T (-(2 * ((k : ℤ) * ((n : ℤ) - k)))) * gaussBinom (T 4 : LaurentPolynomial ℤ) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussBinom]
    | succ k => simp [gaussBinom]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBinom]
    | succ k =>
      rw [QuantumGroup.qBinomial_succ_succ', ih, ih, val_v_zpow, val_v_zpow, gaussBinom, T_pow]
      simp only [mul_add, ← mul_assoc, ← T_add]
      push_cast
      rw [add_comm]
      congr 2 <;> congr 1 <;> ring

/-- The element `{x}` as a negative power of `T` times `1 - T^(4x)`. -/
theorem brace_eq_neg (x : ℤ) : brace x = -(T (-(2 * x)) * (1 - T (4 * x))) := by
  rw [brace, mul_sub, mul_one, ← T_add]
  have : -(2 * x) + 4 * x = 2 * x := by ring
  rw [this]
  ring

/-- The element `{x}` as a positive power of `T` times `1 - T^(-4x)`. -/
theorem brace_eq_pos (x : ℤ) : brace x = T (2 * x) * (1 - T (-(4 * x))) := by
  rw [brace, mul_sub, mul_one, ← T_add]
  have : 2 * x + -(4 * x) = -(2 * x) := by ring
  rw [this]

/-- The product `{c}_n` with the factors `1 - T^(4(c - i))` taken out. -/
theorem braceFactorial_eq_neg (c : ℤ) (n : ℕ) :
    braceFactorial c n = (-1) ^ n * T (-(2 * n * c - n * ((n : ℤ) - 1))) *
      ∏ i ∈ Finset.range n, (1 - T (4 * (c - i))) := by
  induction n with
  | zero => simp [braceFactorial]
  | succ n ih =>
    rw [braceFactorial, Finset.prod_range_succ, ← braceFactorial, ih, Finset.prod_range_succ,
      brace_eq_neg, pow_succ]
    have h : (-(2 * ((n + 1 : ℕ) : ℤ) * c - ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1))) =
        -(2 * (n : ℤ) * c - n * ((n : ℤ) - 1)) + -(2 * (c - n)) := by
      push_cast; ring
    rw [h, T_add]
    ring

/-- The product `{c}_n` with the factors `1 - T^(-4(c - i))` taken out. -/
theorem braceFactorial_eq_pos (c : ℤ) (n : ℕ) :
    braceFactorial c n = T (2 * n * c - n * ((n : ℤ) - 1)) *
      ∏ i ∈ Finset.range n, (1 - T (-(4 * (c - i)))) := by
  induction n with
  | zero => simp [braceFactorial]
  | succ n ih =>
    rw [braceFactorial, Finset.prod_range_succ, ← braceFactorial, ih, Finset.prod_range_succ,
      brace_eq_pos]
    have h : (2 * ((n + 1 : ℕ) : ℤ) * c - ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1)) =
        (2 * (n : ℤ) * c - n * ((n : ℤ) - 1)) + 2 * (c - n) := by
      push_cast; ring
    rw [h, T_add]
    ring

/-- The building block `f₊(N, N; a, b, n)` is a power of `T` times the weight of a positive
crossing of the Verma-type state sum at `Q = T⁴`, `t = Q ^ N`. -/
theorem fPlus_eq (N a b n : ℕ) (hn : n ≤ a) :
    fPlus N N a b n =
      T (-((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b - n) - 2 * n * ((n : ℤ) + b - a)) *
        (T (4 * (N : ℤ)) ^ b * T (-4) ^ (b * (a + 1)) *
          gaussBinom (T 4 : LaurentPolynomial ℤ) (b + n) n *
          ∏ j ∈ Finset.range n, (1 - T (4 * (N : ℤ)) * T (-4) ^ (a - j))) := by
  have hprod : ∏ i ∈ Finset.range n, (1 - T (4 * ((N : ℤ) - 1 + n - a - i)) : LaurentPolynomial ℤ) =
      ∏ j ∈ Finset.range n, (1 - T (4 * (N : ℤ)) * T (-4) ^ (a - j)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [T_pow, ← T_add]
    congr 2
    have h1 : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
    have h2 : ((a - j : ℕ) : ℤ) = (a : ℤ) - j := by omega
    rw [h1, h2]
    ring
  rw [fPlus, qBinomial_eq_gaussBinom, braceFactorial_eq_neg, hprod, T_pow, T_pow]
  have hsign : ((-1 : LaurentPolynomial ℤ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]; simp
  set G := gaussBinom (T 4 : LaurentPolynomial ℤ) (b + n) n
  set P := ∏ j ∈ Finset.range n, (1 - T (4 * (N : ℤ)) * T (-4) ^ (a - j) : LaurentPolynomial ℤ)
  calc (-1) ^ n * T (-(((N : ℤ) - 1 - 2 * a) * ((N : ℤ) - 1 - 2 * b) + n * ((n : ℤ) - 1))) *
        (T (-(2 * ((n : ℤ) * (((b + n : ℕ) : ℤ) - n)))) * G) *
        ((-1) ^ n * T (-(2 * n * ((N : ℤ) - 1 + n - a) - n * ((n : ℤ) - 1))) * P)
      = ((-1) ^ n * (-1) ^ n) * (T (-(((N : ℤ) - 1 - 2 * a) * ((N : ℤ) - 1 - 2 * b) + n * ((n : ℤ) - 1))) *
        T (-(2 * ((n : ℤ) * (((b + n : ℕ) : ℤ) - n)))) *
        T (-(2 * n * ((N : ℤ) - 1 + n - a) - n * ((n : ℤ) - 1)))) * (G * P) := by ring
    _ = T (-((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b - n) - 2 * n * ((n : ℤ) + b - a)) *
        (T (↑b * (4 * (N : ℤ))) * T (↑(b * (a + 1)) * -4) * G * P) := by
      rw [hsign, one_mul, ← T_add, ← T_add,
        show ∀ A B C : LaurentPolynomial ℤ, A * (B * C * G * P) = (A * B * C) * (G * P) from
          fun A B C => by ring, ← T_add, ← T_add]
      congr 2
      push_cast
      ring

/-- The building block `f₋(N, N; a, b, n)` is a power of `T` times the weight of a negative
crossing of the Verma-type state sum at `Q = T⁴`, `t = Q ^ N`. -/
theorem fMinus_eq (N a b n : ℕ) (hn : n ≤ b) :
    fMinus N N a b n =
      T (((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b + n) - 2 * n * ((n : ℤ) + a - b)) *
        (T (-(4 * (N : ℤ))) ^ a * T 4 ^ (a * (b - n + 1)) *
          gaussBinom (T 4 : LaurentPolynomial ℤ) (a + n) n *
          ∏ j ∈ Finset.range n, (1 - T (-(4 * (N : ℤ))) * T 4 ^ (b - j))) := by
  have hprod : ∏ i ∈ Finset.range n,
      (1 - T (-(4 * ((N : ℤ) - 1 + n - b - i))) : LaurentPolynomial ℤ) =
      ∏ j ∈ Finset.range n, (1 - T (-(4 * (N : ℤ))) * T 4 ^ (b - j)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [T_pow, ← T_add]
    congr 2
    have h1 : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
    have h2 : ((b - j : ℕ) : ℤ) = (b : ℤ) - j := by omega
    rw [h1, h2]
    ring
  rw [fMinus, qBinomial_eq_gaussBinom, braceFactorial_eq_pos, hprod, T_pow, T_pow]
  set G := gaussBinom (T 4 : LaurentPolynomial ℤ) (a + n) n
  set P := ∏ j ∈ Finset.range n, (1 - T (-(4 * (N : ℤ))) * T 4 ^ (b - j) : LaurentPolynomial ℤ)
  have h3 : ((b - n : ℕ) : ℤ) = (b : ℤ) - n := by omega
  calc T (((N : ℤ) - 1 - 2 * a - 2 * n) * ((N : ℤ) - 1 - 2 * b + 2 * n) + n * ((n : ℤ) - 1)) *
        (T (-(2 * ((n : ℤ) * (((a + n : ℕ) : ℤ) - n)))) * G) *
        (T (2 * n * ((N : ℤ) - 1 + n - b) - n * ((n : ℤ) - 1)) * P)
      = (T (((N : ℤ) - 1 - 2 * a - 2 * n) * ((N : ℤ) - 1 - 2 * b + 2 * n) + n * ((n : ℤ) - 1)) *
        T (-(2 * ((n : ℤ) * (((a + n : ℕ) : ℤ) - n)))) *
        T (2 * n * ((N : ℤ) - 1 + n - b) - n * ((n : ℤ) - 1))) * (G * P) := by ring
    _ = T (((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b + n) - 2 * n * ((n : ℤ) + a - b)) *
        (T (↑a * -(4 * (N : ℤ))) * T (↑(a * (b - n + 1)) * 4) * G * P) := by
      rw [← T_add, ← T_add,
        show ∀ A B C : LaurentPolynomial ℤ, A * (B * C * G * P) = (A * B * C) * (G * P) from
          fun A B C => by ring, ← T_add, ← T_add]
      congr 2
      push_cast
      rw [h3]
      ring

/-- The crossing of the Verma-type state sum given by a letter of a braid word: the letter
`(i, b)` exchanges the positions `i` and `i + 1`, with the sign `b`. -/
def toCrossing {m : ℕ} (x : Fin (m - 1) × Bool) : Crossing (Fin m) where
  left := ⟨x.1.val, by omega⟩
  right := ⟨x.1.val + 1, by omega⟩
  ne := by simp [Fin.ext_iff]
  pos := x.2

/-- A labelling with labels below `N`, as a labelling by natural numbers. -/
def lab {N m : ℕ} (a : Fin m → Fin N) : Fin m → ℕ := fun j => (a j).val

/-- The labelling by natural numbers determines the labelling. -/
theorem lab_injective {N m : ℕ} : Function.Injective (lab : (Fin m → Fin N) → Fin m → ℕ) := by
  intro a b h
  funext j
  exact Fin.ext (congrFun h j)

/-- The exponent of the power of `T` by which the basis vector of a labelling is rescaled. -/
def gauge (N : ℕ) {m : ℕ} (s : Fin m → ℕ) : ℤ :=
  ∑ j : Fin m, (2 * ((N : ℤ) - 1) * (j.val : ℤ) * (s j : ℤ) - (s j : ℤ) ^ 2)

/-- A sum over all positions after two labels have been changed. -/
theorem sum_update_update {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ℕ → ℤ) (s : ι → ℕ)
    {l r : ι} (h : l ≠ r) (x y : ℕ) :
    ∑ j, F j (Function.update (Function.update s l x) r y j) =
      ∑ j, F j (s j) + (F l x - F l (s l)) + (F r y - F r (s r)) := by
  have key : ∀ j, F j (Function.update (Function.update s l x) r y j) =
      F j (s j) + (if j = l then F l x - F l (s l) else 0) +
        (if j = r then F r y - F r (s r) else 0) := by
    intro j
    by_cases hr : j = r
    · subst hr
      simp [h.symm]
    · by_cases hl : j = l
      · subst hl
        simp [hr]
      · simp [hr, hl]
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The change of the gauge exponent at a positive crossing. -/
theorem gauge_move_pos (N : ℕ) {m : ℕ} (i : Fin (m - 1)) (s : Fin m → ℕ) (n : ℕ)
    (hn : n ≤ s (toCrossing (i, true)).left) :
    gauge N ((toCrossing (i, true)).move s n) - gauge N s =
      2 * ((N : ℤ) - 1) * ((s (toCrossing (i, true)).left : ℤ) - s (toCrossing (i, true)).right - n)
        - 2 * n * ((n : ℤ) + s (toCrossing (i, true)).right - s (toCrossing (i, true)).left) := by
  have hmove : (toCrossing (i, true)).move s n =
      Function.update (Function.update s (toCrossing (i, true)).left
        (s (toCrossing (i, true)).right + n)) (toCrossing (i, true)).right
        (s (toCrossing (i, true)).left - n) := by
    simp [Crossing.move, toCrossing]
  have key := sum_update_update
    (fun (j : Fin m) (x : ℕ) => 2 * ((N : ℤ) - 1) * (j.val : ℤ) * (x : ℤ) - (x : ℤ) ^ 2) s
    (toCrossing (i, true)).ne (s (toCrossing (i, true)).right + n)
    (s (toCrossing (i, true)).left - n)

  rw [hmove, gauge, gauge, key]
  have h1 : ((toCrossing (i, true)).left.val : ℤ) = i.val := rfl
  have h2 : ((toCrossing (i, true)).right.val : ℤ) = i.val + 1 := by
    simp [toCrossing]
  rw [h1, h2]
  push_cast [Nat.cast_sub hn]
  ring

/-- The change of the gauge exponent at a negative crossing. -/
theorem gauge_move_neg (N : ℕ) {m : ℕ} (i : Fin (m - 1)) (s : Fin m → ℕ) (n : ℕ)
    (hn : n ≤ s (toCrossing (i, false)).right) :
    gauge N ((toCrossing (i, false)).move s n) - gauge N s =
      2 * ((N : ℤ) - 1) * ((s (toCrossing (i, false)).left : ℤ) - s (toCrossing (i, false)).right + n)
        - 2 * n * ((n : ℤ) + s (toCrossing (i, false)).left - s (toCrossing (i, false)).right) := by
  have hmove : (toCrossing (i, false)).move s n =
      Function.update (Function.update s (toCrossing (i, false)).left
        (s (toCrossing (i, false)).right - n)) (toCrossing (i, false)).right
        (s (toCrossing (i, false)).left + n) := by
    simp [Crossing.move, toCrossing]
  have key := sum_update_update
    (fun (j : Fin m) (x : ℕ) => 2 * ((N : ℤ) - 1) * (j.val : ℤ) * (x : ℤ) - (x : ℤ) ^ 2) s
    (toCrossing (i, false)).ne (s (toCrossing (i, false)).right - n)
    (s (toCrossing (i, false)).left + n)

  rw [hmove, gauge, gauge, key]
  have h1 : ((toCrossing (i, false)).left.val : ℤ) = i.val := rfl
  have h2 : ((toCrossing (i, false)).right.val : ℤ) = i.val + 1 := by
    simp [toCrossing]
  rw [h1, h2]
  push_cast [Nat.cast_sub hn]
  ring

/-- The unit `Q = v²` is `T⁴`. -/
theorem val_Q : ((v ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 4 := by
  have := val_v_zpow 2
  simpa using this

/-- The inverse of the unit `Q = v²` is `T⁻⁴`. -/
theorem val_Q_inv : (((v ^ 2)⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-4) := by
  have := val_v_zpow (-2)
  simpa using this

/-- The unit `t = Q ^ N` as a power of `v`. -/
theorem t_eq_zpow (N : ℕ) : (v ^ 2) ^ N = v ^ (2 * (N : ℤ)) := by
  rw [← pow_mul]
  exact_mod_cast (zpow_natCast v (2 * N)).symm

/-- The unit `t = Q ^ N` is `T^(4N)`. -/
theorem val_t (N : ℕ) :
    (((v ^ 2) ^ N : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (4 * (N : ℤ)) := by
  rw [t_eq_zpow, val_v_zpow]
  congr 1
  ring

/-- The inverse of the unit `t = Q ^ N` is `T^(-4N)`. -/
theorem val_t_inv (N : ℕ) :
    ((((v ^ 2) ^ N)⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-(4 * (N : ℤ))) := by
  rw [t_eq_zpow, ← zpow_neg, val_v_zpow]
  congr 1
  ring

/-- The entries of the matrix of a positive letter are, up to the gauge, the weights of the
Verma-type state sum. -/
theorem letterMatrix_pos (N : ℕ) {m : ℕ} (i : Fin (m - 1)) (s a : Fin m → Fin N) :
    YangBaxter.letterMatrix (rPlus N) (rMinus N) m (i, true) s a =
      T (-((N : ℤ) - 1) ^ 2 + gauge N (lab s) - gauge N (lab a)) *
        ∑ n ∈ Finset.range ((toCrossing (i, true)).bound (lab a) + 1),
          if (toCrossing (i, true)).move (lab a) n = lab s then
            (toCrossing (i, true)).weight ((v ^ 2) ^ N) (v ^ 2) (lab a) n else 0 := by
  have hl : (toCrossing (i, true)).left = ⟨i.val, by omega⟩ := rfl
  have hr : (toCrossing (i, true)).right = ⟨i.val + 1, by omega⟩ := rfl
  have hbound : (toCrossing (i, true)).bound (lab a) = lab a (toCrossing (i, true)).left := by
    simp [Crossing.bound, toCrossing]
  have hmove : ∀ n, (toCrossing (i, true)).move (lab a) n =
      Function.update (Function.update (lab a) (toCrossing (i, true)).left
        (lab a (toCrossing (i, true)).right + n)) (toCrossing (i, true)).right
        (lab a (toCrossing (i, true)).left - n) := by
    intro n; simp [Crossing.move, toCrossing]
  have hchar : ∀ n, n ≤ lab a (toCrossing (i, true)).left →
      ((toCrossing (i, true)).move (lab a) n = lab s ↔
        (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j) ∧
          lab s (toCrossing (i, true)).left = lab a (toCrossing (i, true)).right + n ∧
          lab s (toCrossing (i, true)).right + n = lab a (toCrossing (i, true)).left) := by
    intro n hn
    rw [hmove]
    constructor
    · intro h
      refine ⟨fun j h1 h2 => ?_, ?_, ?_⟩
      · have := congrFun h j
        rw [Function.update_of_ne, Function.update_of_ne] at this
        · exact (Fin.ext this).symm
        · intro e; rw [e, hl] at h1; exact h1 rfl
        · intro e; rw [e, hr] at h2; exact h2 rfl
      · have := congrFun h (toCrossing (i, true)).left
        rw [Function.update_of_ne (toCrossing (i, true)).ne, Function.update_self] at this
        exact this.symm
      · have := congrFun h (toCrossing (i, true)).right
        rw [Function.update_self] at this
        omega
    · rintro ⟨h1, h2, h3⟩
      funext j
      by_cases hjr : j = (toCrossing (i, true)).right
      · subst hjr; rw [Function.update_self]; omega
      · by_cases hjl : j = (toCrossing (i, true)).left
        · subst hjl; rw [Function.update_of_ne hjr, Function.update_self]; exact h2.symm
        · rw [Function.update_of_ne hjr, Function.update_of_ne hjl]
          have : s j = a j := h1 j (fun e => hjl (Fin.ext e)) (fun e => hjr (Fin.ext e))
          simp [lab, this]
  have hLHS : YangBaxter.letterMatrix (rPlus N) (rMinus N) m (i, true) s a =
      if (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j) then
        (if lab a (toCrossing (i, true)).right ≤ lab s (toCrossing (i, true)).left ∧
            lab s (toCrossing (i, true)).left + lab s (toCrossing (i, true)).right =
              lab a (toCrossing (i, true)).left + lab a (toCrossing (i, true)).right then
          fPlus N N (lab a (toCrossing (i, true)).left) (lab a (toCrossing (i, true)).right)
            (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right) else 0)
      else 0 := by
    simp only [YangBaxter.letterMatrix, rPlus, bPlus, cond_true]; rfl
  rw [hLHS, hbound]
  by_cases hframe : (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j)
  · rw [if_pos hframe]
    by_cases hcond : lab a (toCrossing (i, true)).right ≤ lab s (toCrossing (i, true)).left ∧
        lab s (toCrossing (i, true)).left + lab s (toCrossing (i, true)).right =
          lab a (toCrossing (i, true)).left + lab a (toCrossing (i, true)).right
    · rw [if_pos hcond]
      have hn₀le : lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right ≤
          lab a (toCrossing (i, true)).left := by omega
      have hmv := (hchar _ hn₀le).2 ⟨hframe, by omega, by omega⟩
      rw [Finset.sum_eq_single
        (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right)]
      · rw [if_pos hmv, fPlus_eq N _ _ _ hn₀le]
        have hg := gauge_move_pos N i (lab a) _ hn₀le
        rw [hmv] at hg
        have hw : (toCrossing (i, true)).weight ((v ^ 2) ^ N) (v ^ 2) (lab a)
            (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right) =
            (T (4 * (N : ℤ)) ^ lab a (toCrossing (i, true)).right *
              T (-4) ^ (lab a (toCrossing (i, true)).right *
                (lab a (toCrossing (i, true)).left + 1)) *
              gaussBinom (T 4 : LaurentPolynomial ℤ) (lab a (toCrossing (i, true)).right +
                (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right))
                (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right) *
              ∏ j ∈ Finset.range
                (lab s (toCrossing (i, true)).left - lab a (toCrossing (i, true)).right),
                (1 - T (4 * (N : ℤ)) * T (-4) ^ (lab a (toCrossing (i, true)).left - j))) := by
          simp only [Crossing.weight, val_t, val_Q, val_Q_inv]
          rfl
        rw [hw]
        congr 2
        linarith
      · intro n hn hne
        rw [if_neg]
        intro h
        have := (hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h
        omega
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [if_neg hcond, Finset.sum_eq_zero, mul_zero]
      intro n hn
      rw [if_neg]
      intro h
      have := (hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h
      exact hcond ⟨by omega, by omega⟩
  · rw [if_neg hframe, Finset.sum_eq_zero, mul_zero]
    intro n hn
    rw [if_neg]
    intro h
    exact hframe ((hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h).1

/-- The entries of the matrix of a negative letter are, up to the gauge, the weights of the
Verma-type state sum. -/
theorem letterMatrix_neg (N : ℕ) {m : ℕ} (i : Fin (m - 1)) (s a : Fin m → Fin N) :
    YangBaxter.letterMatrix (rPlus N) (rMinus N) m (i, false) s a =
      T (((N : ℤ) - 1) ^ 2 + gauge N (lab s) - gauge N (lab a)) *
        ∑ n ∈ Finset.range ((toCrossing (i, false)).bound (lab a) + 1),
          if (toCrossing (i, false)).move (lab a) n = lab s then
            (toCrossing (i, false)).weight ((v ^ 2) ^ N) (v ^ 2) (lab a) n else 0 := by
  have hl : (toCrossing (i, false)).left = ⟨i.val, by omega⟩ := rfl
  have hr : (toCrossing (i, false)).right = ⟨i.val + 1, by omega⟩ := rfl
  have hbound : (toCrossing (i, false)).bound (lab a) = lab a (toCrossing (i, false)).right := by
    simp [Crossing.bound, toCrossing]
  have hmove : ∀ n, (toCrossing (i, false)).move (lab a) n =
      Function.update (Function.update (lab a) (toCrossing (i, false)).left
        (lab a (toCrossing (i, false)).right - n)) (toCrossing (i, false)).right
        (lab a (toCrossing (i, false)).left + n) := by
    intro n; simp [Crossing.move, toCrossing]
  have hchar : ∀ n, n ≤ lab a (toCrossing (i, false)).right →
      ((toCrossing (i, false)).move (lab a) n = lab s ↔
        (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j) ∧
          lab s (toCrossing (i, false)).left + n = lab a (toCrossing (i, false)).right ∧
          lab s (toCrossing (i, false)).right = lab a (toCrossing (i, false)).left + n) := by
    intro n hn
    rw [hmove]
    constructor
    · intro h
      refine ⟨fun j h1 h2 => ?_, ?_, ?_⟩
      · have := congrFun h j
        rw [Function.update_of_ne, Function.update_of_ne] at this
        · exact (Fin.ext this).symm
        · intro e; rw [e, hl] at h1; exact h1 rfl
        · intro e; rw [e, hr] at h2; exact h2 rfl
      · have := congrFun h (toCrossing (i, false)).left
        rw [Function.update_of_ne (toCrossing (i, false)).ne, Function.update_self] at this
        omega
      · have := congrFun h (toCrossing (i, false)).right
        rw [Function.update_self] at this
        exact this.symm
    · rintro ⟨h1, h2, h3⟩
      funext j
      by_cases hjr : j = (toCrossing (i, false)).right
      · subst hjr; rw [Function.update_self]; exact h3.symm
      · by_cases hjl : j = (toCrossing (i, false)).left
        · subst hjl; rw [Function.update_of_ne hjr, Function.update_self]; omega
        · rw [Function.update_of_ne hjr, Function.update_of_ne hjl]
          have : s j = a j := h1 j (fun e => hjl (Fin.ext e)) (fun e => hjr (Fin.ext e))
          simp [lab, this]
  have hLHS : YangBaxter.letterMatrix (rPlus N) (rMinus N) m (i, false) s a =
      if (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j) then
        (if lab s (toCrossing (i, false)).left ≤ lab a (toCrossing (i, false)).right ∧
            lab s (toCrossing (i, false)).left + lab s (toCrossing (i, false)).right =
              lab a (toCrossing (i, false)).left + lab a (toCrossing (i, false)).right then
          fMinus N N (lab a (toCrossing (i, false)).left) (lab a (toCrossing (i, false)).right)
            (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left) else 0)
      else 0 := by
    simp only [YangBaxter.letterMatrix, rMinus, bMinus, cond_false]; rfl
  rw [hLHS, hbound]
  by_cases hframe : (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → s j = a j)
  · rw [if_pos hframe]
    by_cases hcond : lab s (toCrossing (i, false)).left ≤ lab a (toCrossing (i, false)).right ∧
        lab s (toCrossing (i, false)).left + lab s (toCrossing (i, false)).right =
          lab a (toCrossing (i, false)).left + lab a (toCrossing (i, false)).right
    · rw [if_pos hcond]
      have hn₀le : lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left ≤
          lab a (toCrossing (i, false)).right := by omega
      have hmv := (hchar _ hn₀le).2 ⟨hframe, by omega, by omega⟩
      rw [Finset.sum_eq_single
        (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left)]
      · rw [if_pos hmv, fMinus_eq N _ _ _ hn₀le]
        have hg := gauge_move_neg N i (lab a) _ hn₀le
        rw [hmv] at hg
        have hw : (toCrossing (i, false)).weight ((v ^ 2) ^ N) (v ^ 2) (lab a)
            (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left) =
            (T (-(4 * (N : ℤ))) ^ lab a (toCrossing (i, false)).left *
              T 4 ^ (lab a (toCrossing (i, false)).left *
                (lab a (toCrossing (i, false)).right -
                  (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left) + 1)) *
              gaussBinom (T 4 : LaurentPolynomial ℤ) (lab a (toCrossing (i, false)).left +
                (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left))
                (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left) *
              ∏ j ∈ Finset.range
                (lab a (toCrossing (i, false)).right - lab s (toCrossing (i, false)).left),
                (1 - T (-(4 * (N : ℤ))) * T 4 ^ (lab a (toCrossing (i, false)).right - j))) := by
          simp only [Crossing.weight, val_t_inv, val_Q]
          rfl
        rw [hw]
        congr 2
        linarith
      · intro n hn hne
        rw [if_neg]
        intro h
        have := (hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h
        omega
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [if_neg hcond, Finset.sum_eq_zero, mul_zero]
      intro n hn
      rw [if_neg]
      intro h
      have := (hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h
      exact hcond ⟨by omega, by omega⟩
  · rw [if_neg hframe, Finset.sum_eq_zero, mul_zero]
    intro n hn
    rw [if_neg]
    intro h
    exact hframe ((hchar n (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)).1 h).1

/-- The sign of the crossing of a letter. -/
theorem toCrossing_sign {m : ℕ} (x : Fin (m - 1) × Bool) :
    (toCrossing x).sign = bif x.2 then 1 else -1 := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [Crossing.sign, toCrossing]

/-- The entries of the matrix of a letter are, up to the gauge, the weights of the Verma-type
state sum. -/
theorem letterMatrix_eq (N : ℕ) {m : ℕ} (x : Fin (m - 1) × Bool) (s a : Fin m → Fin N) :
    YangBaxter.letterMatrix (rPlus N) (rMinus N) m x s a =
      T (-((N : ℤ) - 1) ^ 2 * (toCrossing x).sign + gauge N (lab s) - gauge N (lab a)) *
        ∑ n ∈ Finset.range ((toCrossing x).bound (lab a) + 1),
          if (toCrossing x).move (lab a) n = lab s then
            (toCrossing x).weight ((v ^ 2) ^ N) (v ^ 2) (lab a) n else 0 := by
  obtain ⟨i, b⟩ := x
  cases b
  · rw [letterMatrix_neg]
    congr 2
    simp [Crossing.sign, toCrossing]
  · rw [letterMatrix_pos]
    congr 2
    simp [Crossing.sign, toCrossing]

/-- At `t = Q ^ N` an amplitude that ends in a labelling with labels below `N` can only start
in such a labelling. -/
theorem amp_eq_sum_lab (N : ℕ) {m : ℕ} (cw : List (Crossing (Fin m))) (s : Fin m → ℕ)
    (b : Fin m → Fin N) :
    amp ((v ^ 2) ^ N) (v ^ 2) cw s (lab b) =
      ∑ s' : Fin m → Fin N,
        if s = lab s' then amp ((v ^ 2) ^ N) (v ^ 2) cw (lab s') (lab b) else 0 := by
  by_cases h : ∀ j, s j < N
  · have hs : s = lab (fun j => (⟨s j, h j⟩ : Fin N)) := rfl
    rw [Finset.sum_eq_single (fun j => (⟨s j, h j⟩ : Fin N))]
    · rw [if_pos hs, ← hs]
    · intro s' _ hne
      rw [if_neg]
      intro e
      exact hne (lab_injective (e.symm.trans hs))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · simp only [not_forall, not_lt] at h
    obtain ⟨j, hj⟩ := h
    have h0 : amp ((v ^ 2) ^ N) (v ^ 2) cw s (lab b) = 0 := by
      by_contra hne
      have h1 := le_of_amp_ne_zero (v ^ 2) N cw s (lab b) hne j hj
      have h2 := (b (wordPerm cw j)).isLt
      simp only [lab] at h1
      omega
    rw [h0, Finset.sum_eq_zero]
    intro s' _
    rw [if_neg]
    intro e
    have h2 := (s' j).isLt
    rw [e] at hj
    simp only [lab] at hj
    omega

/-- The exponent sum of a word with one more letter in front. -/
theorem wordExponent_cons {m : ℕ} (x : Fin (m - 1) × Bool) (u : List (Fin (m - 1) × Bool)) :
    wordExponent (x :: u) = (toCrossing x).sign + wordExponent u := by
  simp [wordExponent, toCrossing_sign]

/-- The entries of the operator of a braid word are, up to the gauge, the amplitudes of the
Verma-type state sum of the reversed word at `Q = T⁴`, `t = Q ^ N`. -/
theorem braidMatrix_reverse (N : ℕ) {m : ℕ} (u : List (Fin (m - 1) × Bool))
    (a b : Fin m → Fin N) :
    braidMatrix N m u.reverse b a =
      T (-((N : ℤ) - 1) ^ 2 * wordExponent u + gauge N (lab b) - gauge N (lab a)) *
        amp ((v ^ 2) ^ N) (v ^ 2) (u.map toCrossing) (lab a) (lab b) := by
  induction u generalizing a with
  | nil =>
    simp only [List.reverse_nil, braidMatrix, YangBaxter.wordMatrix, List.map_nil, List.prod_nil,
      amp_nil, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      simp [wordExponent]
    · rw [if_neg h, if_neg (fun e => h (lab_injective e).symm), mul_zero]
  | cons x u ih =>
    have hmul : braidMatrix N m (x :: u).reverse =
        braidMatrix N m u.reverse * YangBaxter.letterMatrix (rPlus N) (rMinus N) m x := by
      simp [braidMatrix, YangBaxter.wordMatrix, List.prod_append]
    rw [hmul, Matrix.mul_apply]
    simp only [List.map_cons, amp_cons]
    have hR : ∀ n, (toCrossing x).weight ((v ^ 2) ^ N) (v ^ 2) (lab a) n *
        amp ((v ^ 2) ^ N) (v ^ 2) (u.map toCrossing) ((toCrossing x).move (lab a) n) (lab b) =
        ∑ s : Fin m → Fin N,
          (if (toCrossing x).move (lab a) n = lab s then
            (toCrossing x).weight ((v ^ 2) ^ N) (v ^ 2) (lab a) n else 0) *
            amp ((v ^ 2) ^ N) (v ^ 2) (u.map toCrossing) (lab s) (lab b) := by
      intro n
      rw [amp_eq_sum_lab, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    simp_rw [hR]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, letterMatrix_eq, ← Finset.sum_mul, wordExponent_cons]
    rw [show ∀ (A S X Y : LaurentPolynomial ℤ), X * A * (Y * S) = (X * Y) * (S * A) from
      fun A S X Y => by ring, ← T_add]
    congr 2
    ring

/-- The exponent sum of the crossings of a word. -/
theorem exponentSum_map_toCrossing {m : ℕ} (u : List (Fin (m - 1) × Bool)) :
    exponentSum (u.map toCrossing) = wordExponent u := by
  induction u with
  | nil => simp [exponentSum, wordExponent]
  | cons x u ih =>
    rw [wordExponent_cons, ← ih]
    simp [exponentSum]

/-- The exponent sum of the reversed word. -/
theorem wordExponent_reverse {m : ℕ} (u : List (Fin (m - 1) × Bool)) :
    wordExponent u.reverse = wordExponent u := by
  simp [wordExponent, List.sum_reverse]

/-- The broken quantum trace of a braid word is the normalised Verma-type state sum of the
reversed word at `Q = T⁴`, `t = Q ^ N`, summed over the labels below `N`, when the number of
strands minus one has the parity of the exponent sum. -/
theorem brokenTrace_eq_normalisedStateSum (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (he : Even ((m : ℤ) - 1 - wordExponent w)) :
    brokenTrace N m w =
      normalisedStateSum ((v ^ 2) ^ N) (v ^ 2) (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m)
        (N - 1) := by
  obtain ⟨k, hk⟩ := he
  have hk2 : ((Fintype.card (Fin m) : ℤ) - 1 - exponentSum (w.reverse.map toCrossing)) / 2 = k := by
    rw [exponentSum_map_toCrossing, wordExponent_reverse, Fintype.card_fin, hk]
    omega
  have hpre : (((v ^ 2 * ((v ^ 2) ^ N)⁻¹) ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T (4 * (1 - (N : ℤ)) * k) := by
    have h1 : v ^ 2 * ((v ^ 2) ^ N)⁻¹ = v ^ (2 - 2 * (N : ℤ)) := by
      rw [t_eq_zpow, zpow_sub]
      norm_cast
    rw [h1, ← zpow_mul, val_v_zpow]
    congr 1
    ring
  rw [normalisedStateSum, hk2, hpre, stateSum, brokenTrace]
  rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => lab a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun j => by have := (a j).isLt; simp only [lab]; omega, ha ⟨0, hm⟩ rfl⟩
  · intro a _ b _ h
    exact lab_injective h
  · intro s hs
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
    refine ⟨fun j => ⟨s j, by have := hs.1 j; omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have : j = ⟨0, hm⟩ := Fin.ext hj
    rw [this]
    exact hs.2
  · intro a _
    have hb := braidMatrix_reverse N w.reverse a a
    rw [List.reverse_reverse, wordExponent_reverse] at hb
    rw [hb, val_Q, T_pow]
    rw [show ∀ (A X Y Z : LaurentPolynomial ℤ), X * (Y * A * Z) = (X * Y * Z) * A from
      fun A X Y Z => by ring]
    rw [← mul_assoc, ← T_add, ← T_add, ← T_add]
    congr 2
    have hsum : ((∑ i, lab a i : ℕ) : ℤ) = ∑ j, ((a j : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hsum]
    have hk' : (m : ℤ) - 1 = wordExponent w + (k + k) := by linarith
    rw [hk']
    ring

end ColoredJones
