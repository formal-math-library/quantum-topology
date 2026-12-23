import Canon.Lemmas.EllipticHall.HilbertInvariant.Invariant
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointBasis
import Canon.Lemmas.FurtherTheory.EllipticHall.LatticeBasis
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The Hilbert-scheme invariant of the unknot

The invariant of Gorsky, Oblomkov, Rasmussen and Shende of the unknots `(1, m)` is
`(1 - a) / (1 - t⁻¹)`.  So it is not normalised at the unknot, and no unit `± q^α t^β a^γ` makes it
a superpolynomial.

## Main results

* `EllipticHall.HallAlgebra.isHilbertSchemeInvariant_unknot_iff`: the value.
* `EllipticHall.HallAlgebra.hilbertSchemeInvariant_unknot_ne`: it is no Laurent polynomial in `q`,
  `t` and `a` with integer coefficients.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open FurtherTheory FixedPoint MvPolynomial SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}
  {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

omit [CharZero K] in
/-- The Macdonald function of the empty diagram is `1`. -/
theorem isMacdonaldFunction_bot_eq {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t ⊥ P) :
    P = 1 := by
  obtain ⟨_, -, c, ⟨hc1, hle, -⟩, rfl, -⟩ := hP
  have hsub : c.support ⊆ {⊥} := fun ν hν => Finset.mem_singleton.2 <| by
    ext b
    simp [Finset.card_eq_zero.1 ((hle ν hν).1.trans Finset.card_empty)]
  rw [Finsupp.sum_of_support_subset c hsub _ fun i _ => zero_smul K (schur K i),
    Finset.sum_singleton, hc1, one_smul, SmallDiagrams.schur_bot]

/-- The vertical generators `u_(0,1)` and `u_(0,-1)` on `1` and `p₁`. -/
theorem apply_vertical_one_and_powerSum (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) {e : ℤ} (he : e = 1 ∨ e = -1) {y : Index}
    (hy : 0 ≤ (y : ℤ × ℤ).1) (hye : (y : ℤ × ℤ) = (0, e)) :
    ρ (nonnegativeU q⁻¹ t y hy) 1 = 0 ∧
      ρ (nonnegativeU q⁻¹ t y hy) (powerSum K 1) = (e : K) • powerSum K 1 := by
  have hqt' := algebraicIndependent_inv_left hqt
  have hs : (Int.sign e : K) = e := by obtain rfl | rfl := he <;> simp
  constructor
  · obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction hqt' ⊥
    rw [← isMacdonaldFunction_bot_eq hP, h.vertical e y hy hye ⊥ P hP]
    simp [verticalEigenvalue]
  · have hb : (YoungDiagram.ofRowLens [1]
        (List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _))).cells = {(0, 0)} := by decide
    obtain ⟨P, hP, -⟩ := existsUnique_isMacdonaldFunction hqt' (YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _)))
    rw [← isMacdonaldFunction_box_eq hb hP, h.vertical e y hy hye _ P hP]
    simp [verticalEigenvalue, hb, hs]

/-- The generator of the unknot `(1, m)` takes `1` to `p₁`. -/
theorem apply_unknot_one (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (m : ℤ) : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      (x : ℤ × ℤ) = (1, m) → (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = powerSum K 1 := by
  have step : ∀ (e m : ℤ), e = 1 ∨ e = -1 → (∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      (x : ℤ × ℤ) = (1, m) → (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = powerSum K 1) →
      ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, m + e) →
        (q - 1) • ρ (nonnegativeU q⁻¹ t x hx) 1 = powerSum K 1 := fun e m he ih z hz hze => by
    have hx0 : ((1, m) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have hy0 : ((0, e) : ℤ × ℤ) ≠ 0 := fun h => by
      have : e = 0 := congrArg Prod.snd h
      omega
    have h1 := ih ⟨(1, m), hx0⟩ zero_le_one rfl
    obtain ⟨v1, vp⟩ := apply_vertical_one_and_powerSum hqt h he (y := ⟨(0, e), hy0⟩) le_rfl rfl
    obtain rfl | rfl := he
    · rw [apply_add hqt h (x := ⟨(1, m), hx0⟩) (y := ⟨(0, 1), hy0⟩) zero_le_one le_rfl hz
        (by simp [det]) (by rw [hze]; rfl) 1, v1, map_zero, sub_zero, ← map_smul, h1, vp,
        Int.cast_one, one_smul]
    · rw [apply_add hqt h (x := ⟨(0, -1), hy0⟩) (y := ⟨(1, m), hx0⟩) le_rfl zero_le_one hz
        (by simp [det]) (by rw [hze, add_comm]; rfl) 1, v1, map_zero, zero_sub, smul_neg,
        ← map_smul, h1, vp, Int.cast_neg, Int.cast_one, neg_one_smul, neg_neg]
  induction m using Int.induction_on with
  | zero => exact fun x hx hxe => by simpa using h.horizontal x hx hxe 1
  | succ k ih => exact step 1 k (.inl rfl) ih
  | pred k ih => exact step (-1) (-k) (.inr rfl) ih

/-- The invariant of the unknots `(1, m)` is `(1 - a) / (1 - t⁻¹)`. -/
theorem isHilbertSchemeInvariant_unknot_iff (hqt : AlgebraicIndependent ℚ ![q, t])
    (h : IsMacdonaldRepresentation q⁻¹ t ρ) (m : ℤ) (HS : Polynomial K) :
    IsHilbertSchemeInvariant q t ρ 1 m one_pos HS ↔
      HS = (1 - Polynomial.X) * Polynomial.C (1 - t⁻¹)⁻¹ := by
  rw [isHilbertSchemeInvariant_iff hqt h one_pos isCoprime_one_left
    (x := ⟨(1, m), fun h => one_ne_zero (congrArg Prod.fst h)⟩) zero_le_one rfl,
    apply_unknot_one hqt h m _ zero_le_one rfl, show powerSum K 1 = X 0 by
      rw [powerSum]; simp [complete]]
  simp [principalSpecialization]

omit [CharZero K] in
/-- The value at `a = -1` of a polynomial that is a polynomial in `-a⁻¹` up to a unit. -/
theorem eval_neg_one_of_eq_eval₂ {HS P : Polynomial K} {u : K} {γ : ℤ}
    (h : algebraMap (Polynomial K) (RatFunc K) HS =
      RatFunc.C u * RatFunc.X ^ γ * P.eval₂ RatFunc.C (-RatFunc.X⁻¹)) :
    ∃ s : ℤˣ, HS.eval (-1) = (s : ℤ) * u * P.eval 1 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, γ = a - b := ⟨γ.toNat, (-γ).toNat, by omega⟩
  let _ : Invertible (-RatFunc.X⁻¹ : RatFunc K) := ⟨-RatFunc.X, by field_simp, by field_simp⟩
  have h1 : HS * Polynomial.X ^ (b + P.natDegree) =
      Polynomial.C (u * (-1) ^ P.natDegree) * Polynomial.X ^ a *
        P.reverse.comp (-Polynomial.X) := by
    refine IsFractionRing.injective (Polynomial K) (RatFunc K) ?_
    have h3 : algebraMap (Polynomial K) (RatFunc K) (P.reverse.comp (-Polynomial.X)) =
        P.reverse.eval₂ RatFunc.C (⅟(-RatFunc.X⁻¹)) := by
      rw [Polynomial.comp, Polynomial.hom_eval₂, map_neg, RatFunc.algebraMap_X]
      rfl
    rw [map_mul, h, ← Polynomial.eval₂_reverse_mul_pow, map_mul, map_mul, h3, zpow_sub₀ hX]
    simp only [map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul, map_neg, map_one,
      zpow_natCast, pow_add]
    generalize P.reverse.eval₂ RatFunc.C (⅟(-RatFunc.X⁻¹)) = y
    rw [neg_pow (RatFunc.X⁻¹ : RatFunc K), inv_pow]
    field_simp
  have h2 := congrArg (Polynomial.eval (-1)) h1
  have h4 : P.reverse.eval 1 = P.eval 1 := by
    let _ : Invertible (1 : K) := invertibleOne
    simpa [Polynomial.eval₂_id] using Polynomial.eval₂_reverse_mul_pow (RingHom.id K) 1 P
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_neg, neg_neg, h4, pow_add] at h2
  refine ⟨(-1) ^ (a + b), ?_⟩
  have h5 : ((-1 : K) ^ P.natDegree) * (-1) ^ P.natDegree = 1 := by
    rw [← mul_pow]; simp
  have h6 : ((-1 : K) ^ b) * (-1) ^ b = 1 := by
    rw [← mul_pow]; simp
  push_cast
  rw [pow_add]
  linear_combination (-1) ^ b * (-1) ^ P.natDegree * h2 +
    (u * (-1) ^ a * (-1) ^ b * P.eval 1 - HS.eval (-1) * ((-1) ^ b * (-1) ^ b)) * h5 -
    HS.eval (-1) * h6

/-- **The Hilbert-scheme invariant of the unknot is no superpolynomial**: it is not a unit
`± q^α t^β a^γ` times a polynomial with integer coefficients. -/
theorem hilbertSchemeInvariant_unknot_ne {m : ℤ} {HS : Polynomial K}
    (h : IsHilbertSchemeInvariant q t ρ 1 m one_pos HS) (D : MvPolynomial (Fin 3) ℤ) (s : ℤˣ)
    (α β γ : ℤ) :
    algebraMap (Polynomial K) (RatFunc K) HS ≠
      RatFunc.C ((s : ℤ) * q ^ α * t ^ β) * RatFunc.X ^ γ *
        eval₂ (Int.castRingHom (RatFunc K)) ![RatFunc.C q⁻¹, RatFunc.C t, -RatFunc.X⁻¹] D := by
  intro e
  obtain ⟨_, hpt⟩ := h.2.1.independent
  have hqt : AlgebraicIndependent ℚ ![q, t] := by
    simpa using algebraicIndependent_inv_left hpt
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 (by simpa using (h.2.1.generic.2.2 1 one_pos).2)
  rw [isHilbertSchemeInvariant_unknot_iff hqt h.2.1] at h
  have hD : eval₂ (Int.castRingHom (RatFunc K)) ![RatFunc.C q⁻¹, RatFunc.C t, -RatFunc.X⁻¹] D =
      (eval₂ (Int.castRingHom (Polynomial K)) ![Polynomial.C q⁻¹, Polynomial.C t, Polynomial.X]
        D).eval₂ RatFunc.C (-RatFunc.X⁻¹) := by
    rw [← Polynomial.coe_eval₂RingHom, ← coe_eval₂Hom, ← coe_eval₂Hom, ← RingHom.comp_apply]
    congr 1
    refine ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    fin_cases i <;> simp
  rw [hD] at e
  obtain ⟨s', e'⟩ := eval_neg_one_of_eq_eval₂ e
  have hval : (eval₂ (Int.castRingHom (Polynomial K))
      ![Polynomial.C q⁻¹, Polynomial.C t, Polynomial.X] D).eval 1 =
      aeval ![q⁻¹, t] (aeval ![X 0, X 1, 1] D : MvPolynomial (Fin 2) ℤ) := by
    rw [← Polynomial.coe_evalRingHom, ← coe_eval₂Hom, ← RingHom.comp_apply]
    refine DFunLike.congr_fun (f := RingHom.comp _ _) (g := ((aeval ![q⁻¹, t] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K).comp (aeval ![X 0, X 1, 1])).toRingHom) ?_ D
    refine ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    fin_cases i <;> simp
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, α = a - b := ⟨α.toNat, (-α).toNat, by omega⟩
  obtain ⟨c, d, rfl⟩ : ∃ a b : ℕ, β = a - b := ⟨β.toNat, (-β).toNat, by omega⟩
  rw [hval, h] at e'
  have key : (2 * X 0 ^ a * X 1 ^ (d + 1) : MvPolynomial (Fin 2) ℤ) =
      C ((s' * s : ℤˣ) : ℤ) * (X 1 - 1) * X 0 ^ b * X 1 ^ c * aeval ![X 0, X 1, 1] D := by
    refine (hpt.restrictScalars (R := ℤ) Int.cast_injective) ?_
    simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, aeval_X, eq_intCast, map_intCast]
    generalize aeval ![q⁻¹, t] (aeval ![X 0, X 1, 1] D : MvPolynomial (Fin 2) ℤ) = y at e' ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C, zpow_sub₀ hq, zpow_sub₀ ht, zpow_natCast] at e'
    have h2 : 2 = (s' : ℤ) * ((s : ℤ) * (q ^ a / q ^ b) * (t ^ c / t ^ d)) * y * (1 - t⁻¹) := by
      rw [← e', mul_assoc, inv_mul_cancel₀ (by field_simp; exact div_ne_zero ht1 ht)]
      norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, inv_pow, Units.val_mul]
    push_cast
    field_simp
    ring
  simpa using congrArg (aeval (1 : Fin 2 → ℤ)) key

end EllipticHall.HallAlgebra
