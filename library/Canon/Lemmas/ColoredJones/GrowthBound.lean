/-
Degree and coefficient bounds for the coloured Jones polynomials of a braid word closing to a knot.
-/
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.LaurentPolynomial.MonomialSum
import Canon.Lemmas.MelvinMorton.LabelSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Pow

/-!
# Growth of the coloured Jones polynomials of a knot

For a braid word on `m` strands whose closure is a knot, the normalised coloured Jones polynomial
of colour `N` is the normalised state sum over the labels below `N`.  Along a path of the state
sum the labels keep their sum, which is at most `m * N`; hence every weight is a sum of at most
exponentially many monomials of exponents at most quadratic in `N`, and so is the polynomial
(Garoufalidis and Lê's count of the states and of the weights).

* `ColoredJones.exists_isMonomialSum_normalized`: quadratic exponents and exponential length.
* `ColoredJones.exists_bound_normalized`: the exponents and the coefficients are at most `C ^ N`.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold

namespace MelvinMorton

open LaurentPolynomial

variable {ι : Type*}

/-- The Gaussian binomial coefficient at `Q = T ^ 4` is a sum of at most `2 ^ n` monomials of
exponents at most `4 * n * k`. -/
theorem isMonomialSum_gaussBinom (n k : ℕ) :
    IsMonomialSum (4 * n * k) (2 ^ n) (gaussBinom (T 4 : ℤ[T;T⁻¹]) n k) := by
  induction n generalizing k with
  | zero =>
    cases k
    · simpa [gaussBinom] using IsMonomialSum.one le_rfl
    · simpa [gaussBinom] using IsMonomialSum.zero 0 1
  | succ n ih =>
    cases k with
    | zero => simpa [gaussBinom] using IsMonomialSum.one (Nat.one_le_two_pow (n := n + 1))
    | succ k =>
      rw [gaussBinom, T_pow]
      have h1 := (ih k).mono (D' := 4 * (n + 1) * (k + 1)) (by gcongr <;> omega) le_rfl
      have h2 := ((IsMonomialSum.monomial (j := ((k + 1 : ℕ) : ℤ) * 4) (D := 4 * (k + 1))
        (by omega) le_rfl).mul (ih (k + 1))).mono (D' := 4 * (n + 1) * (k + 1))
          (le_of_eq (by ring)) (one_mul _).le
      exact (h1.add h2).mono le_rfl (by rw [pow_succ]; omega)

/-- The units `T ^ a` as powers of the unit `Q = T ^ 4`, by their values. -/
theorem val_pow_Q (Q : (ℤ[T;T⁻¹])ˣ) (hQ : (Q : ℤ[T;T⁻¹]) = T 4)
    (hQ' : ((Q⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-4)) (N : ℕ) :
    ((Q ^ N : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T ((N : ℤ) * 4) ∧
      (((Q ^ N)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T ((N : ℤ) * (-4)) := by
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hQ, hQ', T_pow, T_pow]
  exact ⟨rfl, rfl⟩

/-- The bounds of a weight of the shape `monomial * monomial * binomial * product`. -/
theorem isMonomialSum_weight_aux {S N n k l : ℕ} (a b : ℤ) (c : ℕ → ℤ) (hS : 1 ≤ S) (hN : N ≤ S)
    (hn : n ≤ S) (hk : k ≤ S) (hl : l ≤ S) (ha : a.natAbs = 4 * N * l)
    (hb : b.natAbs ≤ 4 * l * (k + 1)) (hc : ∀ i, (c i).natAbs ≤ 4 * N + 4 * k) :
    IsMonomialSum (32 * S ^ 2) (2 ^ (3 * S))
      (T a * T b * gaussBinom (T 4) (l + n) n * ∏ i ∈ Finset.range n, (1 - T (c i))) := by
  have hfac : ∀ i ∈ Finset.range n, IsMonomialSum (8 * S) 2 (1 - T (c i) : ℤ[T;T⁻¹]) := by
    intro i _
    have hci : (c i).natAbs ≤ 8 * S := (hc i).trans (by omega)
    simpa [sub_eq_add_neg] using
      (IsMonomialSum.one (D := 8 * S) le_rfl).add (IsMonomialSum.monomial hci le_rfl).neg
  have h := (((IsMonomialSum.monomial (ha.le.trans (by gcongr) : a.natAbs ≤ 4 * S * S) le_rfl).mul
    (IsMonomialSum.monomial (hb.trans (by gcongr) : b.natAbs ≤ 4 * S * (S + 1)) le_rfl)).mul
      (isMonomialSum_gaussBinom (l + n) n)).mul (IsMonomialSum.prod _ _ hfac)
  rw [Finset.card_range] at h
  refine h.mono ?_ ?_
  · have h1 : 4 * (l + n) * n ≤ 4 * (S + S) * S := by gcongr
    have h2 : n * (8 * S) ≤ S * (8 * S) := by gcongr
    nlinarith
  · rw [one_mul, one_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)

/-- The weight of a crossing at `Q = T ^ 4`, `t = Q ^ N`, with labels and moved units at most
`S`, is a sum of at most `2 ^ (3 * S)` monomials of exponents at most `32 * S ^ 2`. -/
theorem Crossing.isMonomialSum_weight (Q : (ℤ[T;T⁻¹])ˣ) (hQ : (Q : ℤ[T;T⁻¹]) = T 4)
    (hQ' : ((Q⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-4)) {S N n : ℕ} (hS : 1 ≤ S) (hN : N ≤ S)
    (hn : n ≤ S) (c : Crossing ι) (s : ι → ℕ) (hl : s c.left ≤ S) (hr : s c.right ≤ S) :
    IsMonomialSum (32 * S ^ 2) (2 ^ (3 * S)) (c.weight (Q ^ N) Q s n) := by
  obtain ⟨ht, ht'⟩ := val_pow_Q Q hQ hQ' N
  rw [Crossing.weight_eq]
  split_ifs
  · simp only [wpos, ht, hQ', hQ, T_pow, ← T_add]
    rw [T_add]
    refine isMonomialSum_weight_aux _ _ _ hS hN hn hl hr ?_ ?_ fun i => ?_
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      norm_num
      ring
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      norm_num
      exact le_of_eq (by ring)
    · omega
  · simp only [wneg, ht', hQ, T_pow, ← T_add]
    rw [T_add]
    refine isMonomialSum_weight_aux _ _ _ hS hN hn hr hl ?_ ?_ fun i => ?_
    · simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      norm_num
      ring
    · simp only [Int.natAbs_mul, Int.natAbs_natCast]
      norm_num
      have h : s c.left * (s c.right - n + 1) ≤ s c.left * (s c.right + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    · omega

variable [DecidableEq ι] [Fintype ι]

/-- The amplitude at `Q = T ^ 4`, `t = Q ^ N` of a word of `c` crossings from a labelling with
sum at most `S` is a sum of at most `2 ^ (4 * S * c)` monomials of exponents at most
`32 * S ^ 2 * c`. -/
theorem isMonomialSum_amp (Q : (ℤ[T;T⁻¹])ˣ) (hQ : (Q : ℤ[T;T⁻¹]) = T 4)
    (hQ' : ((Q⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-4)) {S N : ℕ} (hS : 1 ≤ S) (hN : N ≤ S)
    (w : List (Crossing ι)) (s s' : ι → ℕ) (hs : ∑ x, s x ≤ S) :
    IsMonomialSum (32 * S ^ 2 * w.length) (2 ^ (4 * S * w.length)) (amp (Q ^ N) Q w s s') := by
  induction w generalizing s with
  | nil =>
    rw [amp_nil]
    split_ifs
    · exact IsMonomialSum.one Nat.one_le_two_pow
    · exact IsMonomialSum.zero _ _
  | cons c w ih =>
    rw [amp_cons]
    have hx : ∀ x, s x ≤ S := fun x =>
      (Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ x)).trans hs
    have hb : c.bound s ≤ S := by
      unfold Crossing.bound
      split_ifs
      exacts [hx _, hx _]
    have h : ∀ n ∈ Finset.range (c.bound s + 1),
        IsMonomialSum (32 * S ^ 2 + 32 * S ^ 2 * w.length) (2 ^ (3 * S) * 2 ^ (4 * S * w.length))
          (c.weight (Q ^ N) Q s n * amp (Q ^ N) Q w (c.move s n) s') := by
      intro n hn
      have hn' : n ≤ c.bound s := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      exact (c.isMonomialSum_weight Q hQ hQ' hS hN (hn'.trans hb) s (hx _) (hx _)).mul
        (ih (c.move s n) (c.sum_move s hn' ▸ hs))
    refine (IsMonomialSum.sum _ _ h).mono (le_of_eq (by simp only [List.length_cons]; ring)) ?_
    rw [Finset.card_range, List.length_cons, mul_add, mul_one, pow_add,
      mul_comm (2 ^ (4 * S * w.length)), ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc (c.bound s + 1) * 2 ^ (3 * S) ≤ 2 ^ S * 2 ^ (3 * S) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le
            (Nat.pow_le_pow_right two_pos hb))
      _ = 2 ^ (4 * S) := by rw [← pow_add]; congr 1; ring

/-- The state sum at `Q = T ^ 4`, `t = Q ^ N` over the labels below `N`, for `1 ≤ N`, with
`S = m * N` for `m` positions and `c` crossings: at most `2 ^ (S * (4 * c + 1))` monomials of
exponents at most `32 * S ^ 2 * c + 4 * S`. -/
theorem isMonomialSum_stateSum (Q : (ℤ[T;T⁻¹])ˣ) (hQ : (Q : ℤ[T;T⁻¹]) = T 4)
    (hQ' : ((Q⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-4)) {N : ℕ} (hN : 1 ≤ N)
    (w : List (Crossing ι)) (o : ι) :
    IsMonomialSum (4 * (Fintype.card ι * N) + 32 * (Fintype.card ι * N) ^ 2 * w.length)
      (2 ^ (Fintype.card ι * N * (4 * w.length + 1))) (stateSum (Q ^ N) Q w o (N - 1)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = Fintype.card ι * N := ⟨_, rfl⟩
  rw [← hS]
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨o⟩
  have hNS : N ≤ S := hS ▸ Nat.le_mul_of_pos_left N hcard
  have hterm : ∀ s ∈ box o (N - 1), IsMonomialSum (4 * S + 32 * S ^ 2 * w.length)
      (2 ^ (4 * S * w.length)) ((Q : ℤ[T;T⁻¹]) ^ (∑ i, s i) * amp (Q ^ N) Q w s s) := by
    intro s hs
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
    have hsum : ∑ x, s x ≤ S := by
      refine (Finset.sum_le_card_nsmul _ _ N fun x _ => ?_).trans_eq ?_
      · have := hs.1 x
        omega
      · rw [hS, Finset.card_univ, smul_eq_mul]
    rw [hQ, T_pow]
    refine ((IsMonomialSum.monomial (D := 4 * S) ?_ le_rfl).mul
      (isMonomialSum_amp Q hQ hQ' (hN.trans hNS) hNS w s s hsum)).mono le_rfl (one_mul _).le
    omega
  refine (IsMonomialSum.sum _ _ hterm).mono le_rfl ?_
  have hbox : (box o (N - 1)).card ≤ 2 ^ S := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Nat.sub_add_cancel hN, hS, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc (box o (N - 1)).card * 2 ^ (4 * S * w.length) ≤ 2 ^ S * 2 ^ (4 * S * w.length) :=
        Nat.mul_le_mul_right _ hbox
    _ = 2 ^ (S * (4 * w.length + 1)) := by rw [← pow_add]; congr 1; ring

end MelvinMorton

namespace ColoredJones

open LaurentPolynomial MelvinMorton

/-- The powers of `Q * (Q ^ N)⁻¹` are monomials with exponent at most `8 * N` times the
exponent. -/
theorem isMonomialSum_normFactor (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    IsMonomialSum (8 * N * k.natAbs) 1
      (((v ^ 2 * ((v ^ 2) ^ N)⁻¹) ^ k : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
  obtain ⟨ht, ht'⟩ := val_pow_Q (v ^ 2) val_Q val_Q_inv N
  have h1 : IsMonomialSum (8 * N) 1 ((v ^ 2 * ((v ^ 2) ^ N)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
    rw [Units.val_mul, val_Q, ht', ← T_add]
    exact IsMonomialSum.monomial (by omega) le_rfl
  have h2 : IsMonomialSum (8 * N) 1
      (((v ^ 2 * ((v ^ 2) ^ N)⁻¹)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) := by
    rw [mul_inv_rev, inv_inv, Units.val_mul, val_Q_inv, ht, ← T_add]
    exact IsMonomialSum.monomial (by omega) le_rfl
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · rw [zpow_natCast, Int.natAbs_natCast, Units.val_pow_eq_pow_val]
    simpa [mul_comm j] using IsMonomialSum.prod (Finset.range j) _ fun _ _ => h1
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast,
      Units.val_pow_eq_pow_val]
    simpa [mul_comm j] using IsMonomialSum.prod (Finset.range j) _ fun _ _ => h2

/-- For a braid word whose closure is a knot the coloured Jones polynomial of colour `n` is a sum
of at most `b ^ n` monomials of exponents at most `a * n ^ 2`, for numbers `a`, `b` that do not
depend on `n`. -/
theorem exists_isMonomialSum_normalized {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ a b : ℕ, 1 ≤ b ∧ ∀ n, 1 ≤ n → IsMonomialSum (a * n ^ 2) (b ^ n) (normalized n m w) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ((Fintype.card (Fin m) : ℤ) - 1 -
      exponentSum (w.reverse.map toCrossing)) / 2 := ⟨_, rfl⟩
  refine ⟨8 * k.natAbs + 4 * m + 32 * m ^ 2 * w.length, 2 ^ (m * (4 * w.length + 1)),
    Nat.one_le_two_pow, fun n hn => ?_⟩
  obtain ⟨hm, -, he⟩ := normalized_eq_of_isClosure n hn w K h
  rw [he, normalisedStateSum, ← hk]
  have hs := isMonomialSum_stateSum (v ^ 2) val_Q val_Q_inv hn (w.reverse.map toCrossing)
    (⟨0, hm⟩ : Fin m)
  rw [Fintype.card_fin, List.length_map, List.length_reverse] at hs
  refine ((isMonomialSum_normFactor n hn k).mul hs).mono ?_ ?_
  · have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have h1 : 8 * n * k.natAbs ≤ 8 * k.natAbs * n ^ 2 := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_left _ hn2
    have h2 : 4 * (m * n) ≤ 4 * m * n ^ 2 := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ hn2
    nlinarith
  · rw [one_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (le_of_eq (by ring))

/-- For a braid word whose closure is a knot there is `C > 1` such that in the coloured Jones
polynomial of colour `n` every exponent with a non-zero coefficient, and every coefficient, is at
most `C ^ n` in absolute value. -/
theorem exists_bound_normalized {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      |((normalized n m w).coeff j : ℝ)| ≤ C ^ n ∧
      ((normalized n m w).coeff j ≠ 0 → |(j : ℝ)| ≤ C ^ n) := by
  obtain ⟨a, b, hb, hab⟩ := exists_isMonomialSum_normalized w K h
  refine ⟨((4 * (a + b) : ℕ) : ℝ), Nat.one_lt_cast.mpr (by omega), fun n hn j => ?_⟩
  obtain ⟨h1, h2⟩ := (hab n hn).natAbs_coeff_le j
  have cast : ∀ (x : ℤ) (y : ℕ), x.natAbs ≤ y → |(x : ℝ)| ≤ (y : ℝ) := by
    intro x y hxy
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr hxy
  rw [← Nat.cast_pow]
  refine ⟨cast _ _ (h1.trans (Nat.pow_le_pow_left (by omega) n)),
    fun hj => cast _ _ ((h2 hj).trans ?_)⟩
  calc a * n ^ 2 ≤ (a + b) ^ n * (2 ^ n) ^ 2 :=
        Nat.mul_le_mul ((Nat.le_add_right a b).trans (Nat.le_self_pow (by omega) _))
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
    _ = (4 * (a + b)) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow]
        ring

end ColoredJones
