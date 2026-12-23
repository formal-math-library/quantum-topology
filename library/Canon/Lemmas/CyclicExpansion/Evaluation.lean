import Canon.Lemmas.CyclicExpansion.SumInf
import Canon.Lemmas.CyclicExpansion.Functional
import Canon.Lemmas.CyclicExpansion.Telescope

/-!
# Evaluations of a cyclic expansion at roots of unity

The `ℝ`-algebra maps `φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, `p ≠ 0`, are the evaluations `A ↦ ζ` at the
complex primitive `2p`-th roots of unity.  Each of them is bounded by the least `ℓ¹`-norm of a
representation `y = ∑_{n ≤ p} c_n A ^ n`.  So, if a sequence `y p` satisfies

`y p = P(A) + (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α) + O(1/p)`

in that norm, then its evaluations satisfy
`(1 - ζ ^ m) (φ (y p) - P(ζ)) = O(1/p)` uniformly in `ζ = φ(A)`, for every multiple `m` of `2β`:
this is the computation behind Theorem 1.1 of Marché and Santharoubane.
-/

namespace CyclicExpansion

open Polynomial Finset

/-- An `ℝ`-algebra map `ℝ[A]/(φ_{2p}(A)) → ℂ`, `p ≠ 0`, sends `A` to a primitive `2p`-th root of
unity. -/
theorem isPrimitiveRoot_algHom_root (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) :
    IsPrimitiveRoot (φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ))) (2 * p) := by
  have h2p : 2 * p ≠ 0 := by omega
  have : NeZero ((2 * p : ℕ) : ℂ) := ⟨by exact_mod_cast h2p⟩
  rw [← isRoot_cyclotomic_iff, IsRoot, ← map_cyclotomic (2 * p) (algebraMap ℝ ℂ), eval_map,
    ← aeval_def, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- Every complex primitive `2p`-th root of unity, `p ≠ 0`, is the image of `A` under an
`ℝ`-algebra map `ℝ[A]/(φ_{2p}(A)) → ℂ`. -/
theorem exists_algHom_root_eq (p : ℕ) (hp : p ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * p)) :
    ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) = ζ := by
  have h2p : 2 * p ≠ 0 := by omega
  have hroot : (cyclotomic (2 * p) ℝ).eval₂ (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) ζ = 0 := by
    have h := hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero h2p)
    rw [← map_cyclotomic (2 * p) (algebraMap ℝ ℂ), IsRoot, eval_map] at h
    exact h
  exact ⟨AdjoinRoot.liftAlgHom (cyclotomic (2 * p) ℝ) (Algebra.ofId ℝ ℂ) _ hroot,
    AdjoinRoot.liftAlgHom_root ..⟩

/-- An `ℝ`-algebra map `ℝ[A]/(φ_{2p}(A)) → ℂ`, `p ≠ 0`, sends `A` to a number of modulus one. -/
theorem norm_algHom_root (p : ℕ) (hp : p ≠ 0) (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) :
    ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ))‖ = 1 :=
  (isPrimitiveRoot_algHom_root p hp φ).norm'_eq_one (by omega)

/-- An `ℝ`-algebra map `φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, `p ≠ 0`, is bounded on `y` by the least
`ℓ¹`-norm of a representation `y = ∑_{n ≤ p} c_n A ^ n`. -/
theorem norm_algHom_le_sInf_sum_abs (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    ‖φ y‖ ≤ sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
      {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y}) := by
  have h := norm_map_le_mul_sInf_sum_abs
    (fun n : Fin (p + 1) => AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ)) φ.toLinearMap
    (B := 1) (fun n => by simp [norm_algHom_root p hp φ]) (exists_repr p hp y)
  rwa [one_mul] at h

/-- An algebra map to `ℂ` sends the integer power `u ^ e` of a unit to the power `φ(u) ^ e`. -/
theorem algHom_coe_zpow {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] ℂ) (u : Rˣ) (e : ℤ) :
    φ ((u ^ e : Rˣ) : R) = φ (u : R) ^ e := by
  have h : φ ((u ^ e : Rˣ) : R) = ((Units.map (φ : R →* ℂ) u ^ e : ℂˣ) : ℂ) := by
    rw [← map_zpow]; rfl
  rw [h, Units.val_zpow_eq_zpow_val]
  rfl

/-- An algebra map `φ` to `ℂ` sends the value at a unit `u` of a Laurent polynomial `P` with
integer coefficients to the value `∑_e a_e φ(u) ^ e` of `P` at `φ(u)`. -/
theorem algHom_laurent_eval₂ {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] ℂ) (u : Rˣ)
    (P : LaurentPolynomial ℤ) :
    φ (LaurentPolynomial.eval₂ (Int.castRingHom R) u P) =
      ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * φ (u : R) ^ e := by
  rw [laurent_eval₂_eq_sum, Finsupp.sum, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [map_mul, map_intCast, algHom_coe_zpow]

/-- For a continuous map `f` with compact support and `p ≠ 0`, only finitely many of the terms
`f(n/p) • g n`, `n ∈ ℤ`, are non-zero. -/
theorem finite_support_smul_of_hasCompactSupport {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) (p : ℕ) (hp : p ≠ 0)
    (g : ℤ → M) : (Function.support fun n : ℤ => f (n / p) • g n).Finite := by
  obtain ⟨B, R, -, -, hfR⟩ := exists_bound_of_hasCompactSupport hc hs
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  refine (Finset.Icc (-((R : ℤ) * p)) ((R : ℤ) * p)).finite_toSet.subset fun n hn => ?_
  rw [Function.mem_support] at hn
  rw [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnI
  apply hn
  have hbig : (R : ℝ) < |(n : ℝ) / p| := by
    rw [abs_div, abs_of_pos hpR, lt_div_iff₀ hpR]
    have : (R : ℤ) * p < |n| := by
      rw [not_and_or] at hnI
      rcases hnI with h | h
      · have := neg_le_abs n
        omega
      · have := le_abs_self n
        omega
    exact_mod_cast this
  rw [hfR _ hbig, zero_smul]

/-- An `ℝ`-algebra map `φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, `p ≠ 0`, with `ζ = φ(A)`, sends the sum
`(1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) A ^ (m n + a_j)`, for continuous maps `f_j` with compact support,
to `(1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) ζ ^ (m n + a_j)`. -/
theorem algHom_smul_sum_finsum_zpow (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ)
    (u : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : (u : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _) {J : Type*} [Fintype J]
    (m : ℤ) (a : J → ℤ) (f : J → ℝ → ℝ)
    (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j)) :
    φ ((1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ, f j (n / p) •
      ((u ^ (m * n + a j) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))) =
      (1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ,
        f j (n / p) • φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) ^ (m * n + a j) := by
  rw [map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hfin := finite_support_smul_of_hasCompactSupport (hf j).1 (hf j).2 p hp
    (fun n : ℤ => ((u ^ (m * n + a j) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)))
  rw [← AlgHom.coe_toAddMonoidHom, AddMonoidHom.map_finsum _ hfin]
  refine finsum_congr fun n => ?_
  rw [AlgHom.coe_toAddMonoidHom, map_smul, algHom_coe_zpow, hu]

/-- The sums over `ℤ` of a cyclic expansion are bounded at the complex numbers of modulus one:
for continuous maps `f_j` with compact support and integers `m`, `a_j` there is a constant `K`
with `‖(1/p) ∑_j ∑_{n ∈ ℤ} f_j(n/p) ζ ^ (m n + a_j)‖ ≤ K` for every `p ≠ 0` and every `ζ` of
modulus one. -/
theorem exists_norm_smul_sum_finsum_zpow_le {J : Type*} [Fintype J] (m : ℤ) (a : J → ℤ)
    (f : J → ℝ → ℝ) (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℕ, p ≠ 0 → ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖(1 / (p : ℝ)) • ∑ j, ∑ᶠ n : ℤ, f j (n / p) • ζ ^ (m * n + a j)‖ ≤ K := by
  choose B R hB hfB hfR using fun j => exists_bound_of_hasCompactSupport (hf j).1 (hf j).2
  refine ⟨∑ j, (2 * R j + 1 : ℕ) * B j,
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hB j), fun p hp ζ hζ => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  have hz : ‖ζ ^ m‖ = 1 := by rw [norm_zpow, hζ, one_zpow]
  have hterm : ∀ j, ‖∑ᶠ n : ℤ, f j (n / p) • ζ ^ (m * n + a j)‖ ≤
      (2 * R j * p + 1 : ℕ) * B j := by
    intro j
    have hinner : ∑ᶠ n : ℤ, f j (n / p) • ζ ^ (m * n + a j) =
        ζ ^ a j * ∑ᶠ n : ℤ, f j (n / p) • (ζ ^ m) ^ n := by
      rw [mul_finsum]
      refine finsum_congr fun n => ?_
      rw [zpow_add₀ hζ0, zpow_mul, mul_smul_comm, mul_comm]
    set I : Finset ℤ := Finset.Icc (-((R j : ℤ) * p)) ((R j : ℤ) * p) with hI
    have hzero : ∀ n : ℤ, n ∉ I → f j (n / p) = 0 := by
      intro n hn
      refine hfR j _ ?_
      rw [abs_div, abs_of_pos hpR, lt_div_iff₀ hpR]
      have : (R j : ℤ) * p < |n| := by
        rw [hI, Finset.mem_Icc, not_and_or] at hn
        rcases hn with h | h
        · have := neg_le_abs n
          omega
        · have := le_abs_self n
          omega
      exact_mod_cast this
    rw [hinner, norm_mul, norm_zpow, hζ, one_zpow, one_mul]
    refine (norm_finsum_smul_zpow_le (fun n : ℤ => f j (n / p)) I hzero hz).trans ?_
    have hcard : I.card = 2 * R j * p + 1 := by
      rw [hI, Int.card_Icc]
      have : (R j : ℤ) * p + 1 - -((R j : ℤ) * p) = ((2 * R j * p + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [this, Int.toNat_natCast]
    calc ∑ n ∈ I, |f j (n / p)| ≤ ∑ _n ∈ I, B j := sum_le_sum fun n _ => hfB j _
      _ = (2 * R j * p + 1 : ℕ) * B j := by rw [sum_const, nsmul_eq_mul, hcard]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hpR,
    mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => (hterm j).trans ?_)
  have h1 : ((2 * R j * p + 1 : ℕ) : ℝ) ≤ p * (2 * R j + 1 : ℕ) := by
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have : 2 * R j * p + 1 ≤ p * (2 * R j + 1) := by nlinarith
    exact_mod_cast this
  calc ((2 * R j * p + 1 : ℕ) : ℝ) * B j ≤ (p * (2 * R j + 1 : ℕ)) * B j :=
        mul_le_mul_of_nonneg_right h1 (hB j)
    _ = p * ((2 * R j + 1 : ℕ) * B j) := by ring

/-- The evaluations of a cyclic expansion: let `y p ∈ ℝ[A]/(φ_{2p}(A))` be a sequence such that
`y p - P(A) - (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` has a representation
`∑_{n ≤ p} c_n A ^ n` with `∑ |c_n|` arbitrarily close to at most `C / p`, for all even
`p ≥ p₀`, where the `f_α` are continuous, compactly supported and piecewise polynomial.  Then for
every `N` there is a constant `C'` such that, for every even `p ≥ max p₀ 1` and every `ℝ`-algebra
map `φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, with `ζ = φ(A)` and `m = max (2β) 1`,

`‖(1 - ζ ^ (m N)) φ(y p - P(A))‖ ≤ C' / p`. -/
theorem exists_norm_one_sub_pow_mul_algHom_le
    (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f α t = q.eval t) (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p) (N : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p : ℕ, max p₀ 1 ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
        ‖(1 - φ (AdjoinRoot.root _) ^ (max (2 * β) 1 * N)) *
          φ (y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P)‖ ≤ C' / p := by
  have htwo : ∀ (ζ : ℂ) (k : ℕ), ‖ζ‖ = 1 → ‖1 - ζ ^ k‖ ≤ 2 := by
    intro ζ k hζ
    calc ‖1 - ζ ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ k‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_pow, hζ, one_pow]; norm_num
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · refine ⟨2 * max C 0, by positivity, fun p hp hev φ => ?_⟩
    have hp0 : p ≠ 0 := by have := le_of_max_le_right hp; omega
    have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have hζ := norm_algHom_root p hp0 φ
    have h1 := h p (le_of_max_le_left hp) hev
    have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
    rw [Finset.sum_of_isEmpty, smul_zero, sub_zero] at h1
    have h2 := (norm_algHom_le_sInf_sum_abs p hp0 φ _).trans h1
    rw [norm_mul, mul_div_assoc]
    refine mul_le_mul (htwo _ _ hζ) (h2.trans ?_) (norm_nonneg _) (by norm_num)
    exact div_le_div_of_nonneg_right (le_max_left _ _) hpR.le
  · have hmax : max (2 * β) 1 = 2 * β := max_eq_left (by omega)
    obtain ⟨C₁, hC₁, hC₁b⟩ := exists_norm_one_sub_zpow_mul_sum_finsum_le (2 * (β : ℤ))
      (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f hf N
    refine ⟨2 * max C 0 + C₁, by positivity, fun p hp hev φ => ?_⟩
    have hp0 : p ≠ 0 := by have := le_of_max_le_right hp; omega
    have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have hζ := norm_algHom_root p hp0 φ
    set ζ : ℂ := φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) with hζdef
    have h1 := (norm_algHom_le_sInf_sum_abs p hp0 φ _).trans (h p (le_of_max_le_left hp) hev)
    have h2 := hC₁b p hp0 ζ hζ
    have hS : φ ((1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
        f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)) =
        (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
          f α (n / p) • ζ ^ (2 * (β : ℤ) * n + ((α : ℕ) : ℤ)) :=
      algHom_smul_sum_finsum_zpow p hp0 φ (u p) (hu p) (2 * (β : ℤ))
        (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩
    have hsplit : (1 - ζ ^ (max (2 * β) 1 * N)) *
        φ (y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P) =
        (1 - ζ ^ (2 * β * N)) * φ (y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
          - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
              f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)) +
        (1 - ζ ^ (2 * (β : ℤ) * (N : ℤ))) * ((1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
          f α (n / p) • ζ ^ (2 * (β : ℤ) * n + ((α : ℕ) : ℤ))) := by
      have hz : ζ ^ (2 * (β : ℤ) * (N : ℤ)) = ζ ^ (2 * β * N) := by norm_cast
      rw [← hS, hmax, hz, ← mul_add, ← map_add, sub_add_cancel]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ h2
    rw [norm_mul, mul_div_assoc]
    refine mul_le_mul (htwo _ _ hζ) (h1.trans ?_) (norm_nonneg _) (by norm_num)
    exact div_le_div_of_nonneg_right (le_max_left _ _) hpR.le

/-- The limits of the evaluations of a cyclic expansion (Theorem 1.1 of Marché and
Santharoubane): let `y p ∈ ℝ[A]/(φ_{2p}(A))` be a sequence such that
`y p - P(A) - (1/p) ∑_{α < 2β} ∑_{n ∈ ℤ} f_α(n/p) A ^ (2βn + α)` has a representation
`∑_{n ≤ p} c_n A ^ n` with `∑ |c_n|` arbitrarily close to at most `C / p`, for all even
`p ≥ p₀`, where the `f_α` are continuous, compactly supported and piecewise polynomial.  Let `w`
be a complex number of modulus one with `w ^ m ≠ 1`, `m = max (2β) 1`.  Then the evaluations
`φ (y p)` at the `ℝ`-algebra maps `φ : ℝ[A]/(φ_{2p}(A)) → ℂ` tend to `P(w) = ∑_e a_e w ^ e` as
`p` tends to infinity along the even integers and `φ(A)` tends to `w`. -/
theorem exists_forall_norm_algHom_sub_lt
    (y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℝ))
    (u : (p : ℕ) → (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ)
    (hu : ∀ p, (u p : AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _)
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, Continuous (f α) ∧ HasCompactSupport (f α) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f α t = q.eval t) (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      sInf ((fun c : Fin (p + 1) → ℝ => ∑ n, |c n|) ''
        {c | ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) =
          y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P
            - (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
                f α (n / p) • ((u p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)})
        ≤ C / p) {w : ℂ} (hw : ‖w‖ = 1) (hwm : w ^ max (2 * β) 1 ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
        ‖φ (AdjoinRoot.root _) - w‖ < δ →
          ‖φ (y p) - ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * w ^ e‖ < ε := by
  obtain ⟨C', hC', hb⟩ := exists_norm_one_sub_pow_mul_algHom_le y u hu P β f hf C p₀ h 1
  set m : ℕ := max (2 * β) 1 with hm
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; exact zero_ne_one hw
  have hd : 0 < ‖1 - w ^ m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwm))
  set d : ℝ := ‖1 - w ^ m‖ with hddef
  have hg₁ : ContinuousAt (fun ζ : ℂ => 1 - ζ ^ m) w :=
    (continuous_const.sub (continuous_pow m)).continuousAt
  have hg₂ : ContinuousAt (fun ζ : ℂ => ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * ζ ^ e) w :=
    tendsto_finsetSum _ fun e _ =>
      (continuousAt_const.mul (continuousAt_zpow₀ w e (Or.inl hw0)))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hg₁ (d / 2) (half_pos hd)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hg₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (max p₀ 1) (⌈4 * C' / (d * ε)⌉₊ + 1),
    fun p hp hev φ hφ => ?_⟩
  have hp1 : max p₀ 1 ≤ p := le_of_max_le_left hp
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp1
    omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  set ζ : ℂ := φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) with hζ
  have hlarge : 4 * C' / (d * ε) < p := by
    have h1 : ⌈4 * C' / (d * ε)⌉₊ + 1 ≤ p := le_of_max_le_right hp
    have h2 : ((⌈4 * C' / (d * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast h1
    have h3 := Nat.le_ceil (4 * C' / (d * ε))
    push_cast at h2
    linarith
  have hsmall : C' / p < d * ε / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hlarge
    rw [div_lt_iff₀ hpR]
    linarith
  have hd2 : d / 2 < ‖1 - ζ ^ m‖ := by
    have h3 := h₁ (lt_of_lt_of_le (by rw [dist_eq_norm]; exact hφ) (min_le_left _ _))
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (1 - w ^ m) (1 - ζ ^ m)
    rw [norm_sub_rev] at h3
    linarith
  have hmul := hb p hp1 hev φ
  rw [mul_one, norm_mul] at hmul
  have hrem : ‖φ (y p - LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P)‖ < ε / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h5 : d / 2 * (ε / 2) ≤ ‖1 - ζ ^ m‖ * ‖φ (y p -
        LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P)‖ :=
      mul_le_mul hd2.le hcon (by positivity) (norm_nonneg _)
    linarith
  have hPζ : φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (u p) P) =
      ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * ζ ^ e := by
    rw [algHom_laurent_eval₂, hu]
  have hcont := h₂ (lt_of_lt_of_le (by rw [dist_eq_norm]; exact hφ) (min_le_right _ _))
  rw [dist_eq_norm] at hcont
  rw [map_sub, hPζ] at hrem
  calc ‖φ (y p) - ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * w ^ e‖
      ≤ ‖φ (y p) - ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * ζ ^ e‖ +
        ‖∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * ζ ^ e -
          ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * w ^ e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hrem hcont
    _ = ε := add_halves ε

end CyclicExpansion
