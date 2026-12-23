/-
The global dimension of the modular category of `SU(N)` at level `k`.
-/
import Canon.Export.Invariant.SumSuQuantumDimensionSq.Statements
import Canon.Lemmas.Export.Invariant.TypeALevelDimension
import Canon.Lemmas.LinkPoly.ColoredJones

/-!
# Proof of the global dimension of `SU(N)` at level `k`

The sum of the squared products of sines over the weights of a level is the unitarity of the first
row of the `S`-matrix of Kac and Peterson; the value of the quantum dimension at
`exp (π i / (k + N))` is the quotient of these products.
-/

noncomputable section

open Finset QuantumGroup QuantumGroup.CartanDatum

namespace Export

/-- A difference of opposite powers of a point of the unit circle is a sine. -/
theorem exp_pow_sub_inv (ℓ m : ℕ) :
    Complex.exp (Real.pi * Complex.I / ℓ) ^ m - (Complex.exp (Real.pi * Complex.I / ℓ) ^ m)⁻¹ =
      2 * Complex.I * (Real.sin (Real.pi * m / ℓ) : ℂ) := by
  have h := zpow_sub_zpow_neg_eq_sin (ℓ := ℓ)
    (ζ := Units.mk0 _ (Complex.exp_ne_zero (Real.pi * Complex.I / ℓ))) rfl (m : ℤ)
  simpa using h

/-- The value at `exp (π i / ℓ)` of a product of quotients `(X ^ m - X ^ (-m)) / (X ^ r - X ^ (-r))`
is the product of the quotients of sines, when no divisor vanishes. -/
theorem ratFunc_eval_prod_qInt {κ : Type*} (s : Finset κ) (ℓ : ℕ) (m r : κ → ℕ)
    (hr : ∀ p ∈ s, Real.sin (Real.pi * r p / ℓ) ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) (Complex.exp (Real.pi * Complex.I / ℓ))
        (∏ p ∈ s, ((RatFunc.X : RatFunc ℚ) ^ (m p : ℤ) - RatFunc.X ^ (-(m p : ℤ))) /
          (RatFunc.X ^ (r p : ℤ) - RatFunc.X ^ (-(r p : ℤ)))) =
      ((∏ p ∈ s, Real.sin (Real.pi * m p / ℓ) / Real.sin (Real.pi * r p / ℓ) : ℝ) : ℂ) := by
  set a := Complex.exp (Real.pi * Complex.I / ℓ)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  set P : Polynomial ℚ := ∏ p ∈ s, Polynomial.X ^ r p * (Polynomial.X ^ (2 * m p) - 1)
  set Q : Polynomial ℚ := ∏ p ∈ s, Polynomial.X ^ m p * (Polynomial.X ^ (2 * r p) - 1)
  have hform : (∏ p ∈ s, ((RatFunc.X : RatFunc ℚ) ^ (m p : ℤ) - RatFunc.X ^ (-(m p : ℤ))) /
      (RatFunc.X ^ (r p : ℤ) - RatFunc.X ^ (-(r p : ℤ)))) =
      algebraMap _ (RatFunc ℚ) P / algebraMap _ (RatFunc ℚ) Q := by
    rw [map_prod, map_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp only [map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_X, zpow_natCast, zpow_neg,
      two_mul, pow_add]
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    field_simp
  have hsin : ∀ n : ℕ, a ^ (2 * n) - 1 =
      a ^ n * (2 * Complex.I * (Real.sin (Real.pi * n / ℓ) : ℂ)) := fun n => by
    rw [← exp_pow_sub_inv ℓ n, mul_sub, mul_inv_cancel₀ (pow_ne_zero n ha), two_mul, pow_add]
  have hne : ∀ p ∈ s, a ^ (2 * r p) - 1 ≠ 0 := fun p hp => by
    rw [hsin]
    exact mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 (hr p hp)))
  have hQ : Q.eval₂ (algebraMap ℚ ℂ) a = ∏ p ∈ s, a ^ m p * (a ^ (2 * r p) - 1) := by
    simp [Q, Polynomial.eval₂_finsetProd]
  have hP : P.eval₂ (algebraMap ℚ ℂ) a = ∏ p ∈ s, a ^ r p * (a ^ (2 * m p) - 1) := by
    simp [P, Polynomial.eval₂_finsetProd]
  rw [hform, LinkPoly.ratFunc_eval_div (algebraMap ℚ ℂ) a P Q (by
    rw [hQ]; exact prod_ne_zero_iff.2 fun p hp => mul_ne_zero (pow_ne_zero _ ha) (hne p hp)),
    hP, hQ, ← prod_div_distrib, Complex.ofReal_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [hsin, hsin, Complex.ofReal_div]
  have hs : (Real.sin (Real.pi * r p / ℓ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr p hp)
  have hp1 := pow_ne_zero (r p) ha
  have hp2 := pow_ne_zero (m p) ha
  field_simp

/-- The trace of the vacuum projector of `sl_(n+1)` is the inverse of the sum of the squares. -/
theorem inv_projectorTrace_typeA_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Verlinde.projectorTrace (typeA n) k 0)⁻¹ =
      (Real.sqrt (n + 1 : ℕ) * Real.sqrt (k + (n + 1) : ℕ) ^ n /
        ∏ p ∈ orderedPairs n, 2 * Real.sin (Real.pi *
          pairForm (fun _ : Fin n => (1 : ℤ)) p / (k + (n + 1) : ℕ))) ^ 2 := by
  rw [div_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have hC := isSimple_typeA hn
  have hcard : hC.1.finite_positiveRoots.toFinset.card = (orderedPairs n).card := by
    rw [show hC.1.finite_positiveRoots.toFinset =
      (orderedPairs n).image fun p => typeAPair n (p.1 : ℕ) (p.2 : ℕ) from
        Finset.coe_injective ((Set.Finite.coe_toFinset _).trans (positiveRoots_typeA n)),
      card_image_of_injOn (typeAPair_injOn n)]
  rw [Verlinde.projectorTrace_eq_sinWeylProduct hC, typeA_lacingNumber hn, one_mul,
    typeA_dualCoxeterNumber, TypeAVector.det_cartan_typeA, hcard, sinWeylProduct_typeA,
    inv_div, prod_mul_distrib, prod_const]
  simp only [zero_add, show ∀ i, (typeA n).d i = 1 from fun _ => rfl, Nat.div_one,
    prod_const, card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- The squares of the quantum dimensions of the level `k` weights of `sl_N` sum to `S₀₀⁻²`.

Route: the cited identity `∑ d_λ² = S₀₀⁻²` is the unitarity of the first row of the `S`-matrix
of Kac and Peterson, `Verlinde.sum_projectorTrace`, read on the pairs `i < j` by
`Export.sum_levelWeights_sinProduct_sq`; `N = 1` is the empty product, and the vacuum trace is
`Export.inv_projectorTrace_typeA_zero`. The quantum dimension at
the root of unity is `Export.ratFunc_eval_prod_qInt`. -/
theorem sum_suQuantumDimension_sq_proved (N k : ℕ) (hN : 1 ≤ N) :
    (∀ C : QuantumGroup.CartanDatum (Fin (N - 1)), 2 ≤ N → C.cartan = CartanMatrix.A (N - 1) →
        (∀ i, C.d i = 1) →
          ∑ x ∈ Verlinde.levelWeights C k, RatFunc.eval (algebraMap ℚ ℂ)
              (Complex.exp (Real.pi * Complex.I / ((k : ℂ) + N))) (C.quantumDimension x) ^ 2 =
            ((Verlinde.projectorTrace C k 0 : ℝ) : ℂ)⁻¹) ∧
      (N = 1 → (1 : ℝ) = ((Real.sqrt N)⁻¹)⁻¹ ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨fun C h2 hA hd => ?_, fun h => by simp [h]⟩
  · have hn : 1 ≤ n := by omega
    have hC : C = typeA n := eq_typeA_of_cartan_eq C hA hd
    subst hC
    have hS := isSimple_typeA hn
    rw [show Complex.exp (Real.pi * Complex.I / ((k : ℂ) + ((n + 1 : ℕ) : ℂ))) =
      Complex.exp (Real.pi * Complex.I / ((k + (n + 1) : ℕ) : ℂ)) by rw [Nat.cast_add k]]
    show ∑ x ∈ Verlinde.levelWeights (typeA n) k, _ = _
    rw [levelWeights_typeA hn,
      sum_image (fun a _ b _ h => funext fun i => by exact_mod_cast congrFun h i)]
    rw [← Complex.ofReal_inv]
    refine Eq.trans ?_ (congrArg (fun x : ℝ => (x : ℂ)) ((sum_levelWeights_sinQuotient_sq n k).trans
      (inv_projectorTrace_typeA_zero hn k).symm))
    · rw [Complex.ofReal_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow]
      refine congrArg (· ^ 2) ?_
      have hdom : (typeA n).IsDominant fun i => (a i : ℤ) := fun i => Int.natCast_nonneg _
      let m : Fin (n + 1) × Fin (n + 1) → ℕ := fun p => (pairForm (fun l => (a l : ℤ) + 1) p).toNat
      let r : Fin (n + 1) × Fin (n + 1) → ℕ :=
        fun p => (pairForm (fun _ : Fin n => (1 : ℤ)) p).toNat
      have hm : ∀ p, ((m p : ℕ) : ℤ) = pairForm (fun l => (a l : ℤ) + 1) p := fun p =>
        Int.toNat_of_nonneg (sum_nonneg fun l _ => by positivity)
      have hr : ∀ p, ((r p : ℕ) : ℤ) = pairForm (fun _ : Fin n => (1 : ℤ)) p := fun p =>
        Int.toNat_of_nonneg (sum_nonneg fun l _ => zero_le_one)
      have hmR : ∀ p, ((m p : ℕ) : ℝ) = (pairForm (fun l => (a l : ℤ) + 1) p : ℝ) := fun p => by
        rw [← hm]; rfl
      have hrR : ∀ p, ((r p : ℕ) : ℝ) = (pairForm (fun _ : Fin n => (1 : ℤ)) p : ℝ) := fun p => by
        rw [← hr]; rfl
      have hne : ∀ p ∈ orderedPairs n,
          Real.sin (Real.pi * (r p : ℝ) / (k + (n + 1) : ℕ)) ≠ 0 := fun p hp => by
        have := prod_ne_zero_iff.1 (sinProduct_rho_pos n k).ne' p hp
        rw [hrR]
        exact right_ne_zero_of_mul this
      have hev := ratFunc_eval_prod_qInt (orderedPairs n) (k + (n + 1)) m r hne
      rw [quantumDimension, if_pos ⟨hS, hdom⟩, positiveRoots_typeA, finprod_mem_coe_finset]
      refine Eq.trans (congrArg _ ((prod_image fun x hx y hy h => typeAPair_injOn n hx hy h).trans
        (prod_congr rfl fun p hp => ?_))) (hev.trans ?_)
      · rw [form_typeAPair _ hp, form_typeAPair _ hp, hm, hr]
        rfl
      · simp only [hmR, hrR]
        refine congrArg _ ?_
        rw [← prod_div_distrib]
        exact prod_congr rfl fun p _ => (mul_div_mul_left _ _ two_ne_zero).symm

end Export
