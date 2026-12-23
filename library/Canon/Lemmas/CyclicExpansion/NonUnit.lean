import Canon.Lemmas.CyclicExpansion.Evaluation
import Canon.Lemmas.CyclicExpansion.Ramanujan

/-!
# Cyclic expansions whose polynomial is neither zero nor a unit

Let `y p ∈ ℝ[A]/(φ_{2p}(A))` be a sequence with

`y p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

in the least `ℓ¹`-norm of a representation `∑_{n ≤ p} c_n A ^ n`, where `P` is a Laurent
polynomial with integer coefficients.  If `P` is neither zero nor a unit, then for every large
even `p` some evaluation of `y p` at a primitive `2p`-th root of unity has modulus greater than
one.  This is the analytic half of Theorem 1.6 of Marché and Santharoubane; the mean square of
`P` over the unit circle, used in their Lemma 1.7, is taken here over the primitive `2p`-th roots
of unity.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- A Laurent polynomial with integer coefficients which is neither zero nor a unit has sum of
squares of coefficients at least `2` (Lemma 1.7 of Marché and Santharoubane, in the form used
here). -/
theorem two_le_sum_sq_coeff {P : LaurentPolynomial ℤ} (hP0 : P ≠ 0) (hPu : ¬ IsUnit P) :
    2 ≤ ∑ e ∈ P.coeff.support, P.coeff e ^ 2 := by
  have hone : ∀ e ∈ P.coeff.support, 1 ≤ P.coeff e ^ 2 := by
    intro e he
    have h0 : P.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
    have h1 : 1 ≤ |P.coeff e| := Int.one_le_abs h0
    nlinarith [sq_abs (P.coeff e)]
  rcases Nat.lt_or_ge P.coeff.support.card 2 with hcard | hcard
  · have hne : P.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => hP0 (AddMonoidAlgebra.coeff_eq_zero.mp h)
    have h1 : P.coeff.support.card = 1 := by
      have := hne.card_pos
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    rw [he₀, Finset.sum_singleton]
    have hmem : e₀ ∈ P.coeff.support := by rw [he₀]; exact mem_singleton_self _
    have h0 : P.coeff e₀ ≠ 0 := Finsupp.mem_support_iff.mp hmem
    have hP : P = LaurentPolynomial.C (P.coeff e₀) * LaurentPolynomial.T e₀ := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, ← AddMonoidAlgebra.coeff_inj,
        AddMonoidAlgebra.coeff_single]
      exact Finsupp.eq_single_iff.mpr ⟨he₀.le, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have habs : |P.coeff e₀| = 1 := by
      have h2 : 1 ≤ |P.coeff e₀| := Int.one_le_abs h0
      nlinarith [sq_abs (P.coeff e₀), abs_nonneg (P.coeff e₀)]
    apply hPu
    rw [hP]
    exact ((Int.isUnit_iff_abs_eq.mpr habs).map LaurentPolynomial.C).mul
      (LaurentPolynomial.isUnit_T e₀)
  · calc (2 : ℤ) ≤ P.coeff.support.card := by exact_mod_cast hcard
      _ = ∑ e ∈ P.coeff.support, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hone

/-- The analytic half of Theorem 1.6 of Marché and Santharoubane: let `y p ∈ ℝ[A]/(φ_{2p}(A))` be
a sequence such that `y p - P(A) - (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` has a
representation `∑_{n ≤ p} c_n A ^ n` with `∑ |c_n|` arbitrarily close to at most `C / p`, for all
even `p ≥ p₀`, where the `f_α` are continuous, compactly supported and piecewise polynomial.  If
the Laurent polynomial `P` is neither zero nor a unit, then for every large even `p` there is an
`ℝ`-algebra map `φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, an evaluation at a primitive `2p`-th root of unity,
with `‖φ (y p)‖ > 1`. -/
theorem exists_one_lt_norm_algHom
    (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    {P : LaurentPolynomial ℤ} (hP0 : P ≠ 0) (hPu : ¬ IsUnit P) (β : ℕ)
    (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f α t = q.eval t) (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p) :
    ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
      ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ, 1 < ‖φ (y p)‖ := by
  classical
  set s : Finset ℤ := P.coeff.support with hs
  have hsne : s.Nonempty := by
    rw [hs, Finsupp.support_nonempty_iff]
    exact fun h => hP0 (AddMonoidAlgebra.coeff_eq_zero.mp h)
  set D : ℕ := (s.max' hsne - s.min' hsne).natAbs with hD
  have hDle : ∀ e ∈ s, ∀ e' ∈ s, (e - e').natAbs ≤ D := by
    intro e he e' he'
    have h1 := s.le_max' e he
    have h2 := s.min'_le e he
    have h3 := s.le_max' e' he'
    have h4 := s.min'_le e' he'
    omega
  set M : ℕ := max (2 * β) 1 * (D + 1) with hM
  have hMD : D < M := by
    have h1 : 1 ≤ max (2 * β) 1 := le_max_right _ _
    calc D < D + 1 := Nat.lt_succ_self D
      _ = 1 * (D + 1) := (one_mul _).symm
      _ ≤ M := Nat.mul_le_mul_right _ h1
  obtain ⟨C', hC', hC'b⟩ :=
    exists_norm_one_sub_pow_mul_algHom_le y u hu P β f hf C p₀ h (D + 1)
  set W : ℝ := ∑ e ∈ s, |(P.coeff e : ℝ)| with hW
  set E : ℝ := (2 * W) ^ 2 * ((D + M : ℕ) : ℝ) ^ 2 + 4 * (M : ℝ) ^ 2 + 8 * C' + 2 * C' ^ 2
    with hE
  obtain ⟨n₀, hn₀⟩ := exists_forall_lt_totient ⌈E⌉₊
  refine ⟨max (max p₀ 1) n₀, fun p hp hev => ?_⟩
  by_contra hcon
  push Not at hcon
  have hp1 : max p₀ 1 ≤ p := le_of_max_le_left hp
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp1
    omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
  have h2p : 0 < 2 * p := by omega
  -- the polynomial `(1 - T ^ M) P` as a trigonometric polynomial with distinct exponents
  set I : Finset (ℤ × Bool) := s ×ˢ (univ : Finset Bool) with hI
  set κ : ℤ × Bool → ℝ := fun i => if i.2 then -(P.coeff i.1 : ℝ) else (P.coeff i.1 : ℝ) with hκ
  set ε : ℤ × Bool → ℤ := fun i => if i.2 then i.1 + (M : ℤ) else i.1 with hε
  have hεinj : Set.InjOn ε I := by
    rintro ⟨e, b⟩ hi ⟨e', b'⟩ hj heq
    have h1 := hDle e (mem_product.mp (mem_coe.mp hi)).1 e' (mem_product.mp (mem_coe.mp hj)).1
    have h2 : e = e' ∧ b = b' := by
      cases b <;> cases b' <;>
        simp only [hε, if_true, if_false, Bool.false_eq_true] at heq <;>
        refine ⟨?_, ?_⟩ <;> first | rfl | omega
    rw [h2.1, h2.2]
  have hεK : ∀ i ∈ I, ∀ j ∈ I, (ε i - ε j).natAbs ≤ D + M := by
    rintro ⟨e, b⟩ hi ⟨e', b'⟩ hj
    have h1 := hDle e (mem_product.mp hi).1 e' (mem_product.mp hj).1
    cases b <;> cases b' <;> simp only [hε, if_true, if_false, Bool.false_eq_true] <;> omega
  have hQ : ∀ ζ : ℂ, ζ ≠ 0 → ∑ i ∈ I, κ i • ζ ^ ε i =
      (1 - ζ ^ M) * ∑ e ∈ s, (P.coeff e : ℂ) * ζ ^ e := by
    intro ζ hζ0
    rw [hI, sum_product, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [hκ, hε, if_true, Bool.false_eq_true, if_false, Complex.real_smul]
    rw [zpow_add₀ hζ0, zpow_natCast]
    push_cast
    ring
  have hκ2 : ∑ i ∈ I, κ i ^ 2 = 2 * ∑ e ∈ s, (P.coeff e : ℝ) ^ 2 := by
    rw [hI, sum_product, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [hκ, if_true, Bool.false_eq_true, if_false]
    ring
  have hκ1 : ∑ i ∈ I, |κ i| = 2 * W := by
    rw [hI, sum_product, hW, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [hκ, if_true, Bool.false_eq_true, if_false, abs_neg]
    ring
  have hS : (2 : ℝ) ≤ ∑ e ∈ s, (P.coeff e : ℝ) ^ 2 := by
    exact_mod_cast two_le_sum_sq_coeff hP0 hPu
  have hpars := abs_sum_primitiveRoots_norm_sq_sub_le I κ ε hεinj (D + M) hεK (2 * p) h2p
  rw [hκ2, hκ1] at hpars
  -- the polynomial `1 - T ^ M`
  set κ₀ : Bool → ℝ := fun b => if b then -1 else 1 with hκ₀
  set ε₀ : Bool → ℤ := fun b => if b then (M : ℤ) else 0 with hε₀
  have hε₀inj : Set.InjOn ε₀ (univ : Finset Bool) := by
    intro b _ b' _ heq
    cases b <;> cases b' <;> simp only [hε₀, if_true, if_false, Bool.false_eq_true] at heq <;>
      first | rfl | omega
  have hε₀K : ∀ i ∈ (univ : Finset Bool), ∀ j ∈ (univ : Finset Bool),
      (ε₀ i - ε₀ j).natAbs ≤ M := by
    intro b _ b' _
    cases b <;> cases b' <;> simp only [hε₀, if_true, if_false, Bool.false_eq_true] <;> omega
  have hpars₀ := abs_sum_primitiveRoots_norm_sq_sub_le (univ : Finset Bool) κ₀ ε₀ hε₀inj M hε₀K
    (2 * p) h2p
  have hκ₀2 : ∑ b, κ₀ b ^ 2 = 2 := by
    rw [Fintype.sum_bool]
    simp only [hκ₀, if_true, Bool.false_eq_true, if_false]
    norm_num
  have hκ₀1 : ∑ b, |κ₀ b| = 2 := by
    rw [Fintype.sum_bool]
    simp only [hκ₀, if_true, Bool.false_eq_true, if_false, abs_neg, abs_one]
    norm_num
  rw [hκ₀2, hκ₀1] at hpars₀
  have hQ₀ : ∀ ζ : ℂ, ∑ b, κ₀ b • ζ ^ ε₀ b = 1 - ζ ^ M := by
    intro ζ
    rw [Fintype.sum_bool]
    simp only [hκ₀, hε₀, if_true, Bool.false_eq_true, if_false, Complex.real_smul, zpow_natCast,
      zpow_zero]
    push_cast
    ring
  -- the bound at each primitive root
  have hpt : ∀ ζ ∈ primitiveRoots (2 * p) ℂ, ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 ≤
      ‖∑ b, κ₀ b • ζ ^ ε₀ b‖ ^ 2 + (4 * C' + C' ^ 2) / p := by
    intro ζ hζ
    have hζp : IsPrimitiveRoot ζ (2 * p) := (mem_primitiveRoots h2p).mp hζ
    have hζ0 : ζ ≠ 0 := hζp.ne_zero h2p.ne'
    have hζ1 : ‖ζ‖ = 1 := hζp.norm'_eq_one h2p.ne'
    obtain ⟨φ, hφ⟩ := exists_algHom_root_eq p hp0 hζp
    have hb := hC'b p hp1 hev φ
    rw [hφ, ← hM] at hb
    have hPφ : φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P) =
        ∑ e ∈ s, (P.coeff e : ℂ) * ζ ^ e := by
      rw [algHom_laurent_eval₂, hu, hφ]
    have heq : ∑ i ∈ I, κ i • ζ ^ ε i = (1 - ζ ^ M) * φ (y p) -
        (1 - ζ ^ M) * φ (y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P) := by
      rw [hQ ζ hζ0, ← hPφ, map_sub]
      ring
    have ht2 : ‖1 - ζ ^ M‖ ≤ 2 := by
      calc ‖1 - ζ ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ M‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hζ1, one_pow]; norm_num
    have hc0 : 0 ≤ C' / p := div_nonneg hC' (by linarith)
    have hle : ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ≤ ‖1 - ζ ^ M‖ + C' / p := by
      rw [heq]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hb)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hcon φ)
    have hcsq : (C' / p) ^ 2 ≤ C' ^ 2 / p := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
      have : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    rw [hQ₀]
    calc ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 ≤ (‖1 - ζ ^ M‖ + C' / p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖1 - ζ ^ M‖ ^ 2 + 2 * ‖1 - ζ ^ M‖ * (C' / p) + (C' / p) ^ 2 := by ring
      _ ≤ ‖1 - ζ ^ M‖ ^ 2 + 2 * 2 * (C' / p) + C' ^ 2 / p := by
          have := mul_le_mul_of_nonneg_right ht2 hc0
          linarith
      _ = ‖1 - ζ ^ M‖ ^ 2 + (4 * C' + C' ^ 2) / p := by ring
  -- summation over the primitive roots
  have hφle : (Nat.totient (2 * p) : ℝ) ≤ 2 * p := by
    exact_mod_cast Nat.totient_le (2 * p)
  have hφ0 : (0 : ℝ) ≤ Nat.totient (2 * p) := Nat.cast_nonneg _
  have hsum : ∑ ζ ∈ primitiveRoots (2 * p) ℂ, ‖∑ i ∈ I, κ i • ζ ^ ε i‖ ^ 2 ≤
      ∑ ζ ∈ primitiveRoots (2 * p) ℂ, ‖∑ b, κ₀ b • ζ ^ ε₀ b‖ ^ 2 + 2 * (4 * C' + C' ^ 2) := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_const, Complex.card_primitiveRoots, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    have hX : (0 : ℝ) ≤ 4 * C' + C' ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h1 := (abs_le.mp hpars).1
  have h2 := (abs_le.mp hpars₀).2
  have h3 : (2 : ℝ) * Nat.totient (2 * p) ≤ E := by
    have h4 := mul_nonneg hφ0 (by linarith : (0 : ℝ) ≤ 2 * ∑ e ∈ s, (P.coeff e : ℝ) ^ 2 - 4)
    rw [hE]
    push_cast at h1 h2 ⊢
    nlinarith
  have h5 := hn₀ (2 * p) (by have := le_of_max_le_right hp; omega)
  have h6 : (⌈E⌉₊ : ℝ) < Nat.totient (2 * p) := by exact_mod_cast h5
  have h7 := Nat.le_ceil E
  linarith

end CyclicExpansion
