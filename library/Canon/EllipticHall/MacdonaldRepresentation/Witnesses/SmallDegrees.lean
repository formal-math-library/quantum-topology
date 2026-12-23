/-
Actions of the elliptic Hall algebra on the symmetric functions of degree at most two.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.FurtherTheory.EllipticHall.Generators
import Canon.SymmetricFunction.Macdonald.Sanity

/-!
# Small degrees

If `v_(1,0)` multiplies by `p₁` and `v_(0,1)` is diagonal on the Macdonald functions, then the
relations of the algebra give the values of the steeper generators on `1` and on `p₁`.

## Main results

* `EllipticHall.MacdonaldRepresentationTests.commutator_apply`: the operators of a lattice basis and
  of its sum.
* `EllipticHall.MacdonaldRepresentationTests.smallDegree_values`: the values of `v_(1,1)`,
  `v_(2,1)`, `v_(2,2)` and `v_(2,3)`.
-/

noncomputable section

namespace EllipticHall.MacdonaldRepresentationTests

open FurtherTheory HallAlgebra MvPolynomial SymmetricFunction SymmetricFunction.MacdonaldSanity

variable {K : Type*} [Field K] {q t : K}

/-- The vector `(a, b)`, when it is not the origin. -/
abbrev point (a b : ℤ) (h : (a, b) ≠ (0 : ℤ × ℤ) := by decide) : Index := ⟨(a, b), h⟩

/-- The Macdonald function of a row of two boxes is `h₂ + c (h₁² - h₂)` with
`c (1 - q t) = q - t`. -/
theorem exists_row_eq {P : MvPolynomial ℕ K} (hq : q ≠ 1) (hP : IsMacdonaldFunction q t row P) :
    ∃ c : K, c * (1 - q * t) = q - t ∧ P = X 1 + c • (X 0 * X 0 - X 1) := by
  obtain ⟨_, ht, c, hc, rfl, -⟩ := hP
  have ht1 : (1 : K) - t ≠ 0 := sub_ne_zero.2 fun e => ht 0 (by rw [← e, one_pow])
  have ht2 : (1 : K) - t ^ 2 ≠ 0 := sub_ne_zero.2 fun e => ht 1 e.symm
  refine ⟨c column, ?_, ?_⟩
  · have h := hc.2.2 column column_le_row row_ne_column.symm
    rw [sum_row_column hc (fun A a => a * schurPairing q t A column) (by simp), hc.1,
      schurPairing_column _ _ _ (Or.inl rfl), schurPairing_column _ _ _ (Or.inr rfl)] at h
    simp only [coeff_values] at h
    push_cast at h
    have ha : (1 - q) / (1 - t) * (1 - t) = 1 - q := div_mul_cancel₀ _ ht1
    have hb : (1 - q ^ 2) / (1 - t ^ 2) * (1 - t ^ 2) = 1 - q ^ 2 := div_mul_cancel₀ _ ht2
    generalize (1 - q) / (1 - t) = a at h ha
    generalize (1 - q ^ 2) / (1 - t ^ 2) = b at h hb
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.2 hq.symm)) ?_
    linear_combination (2 * (1 - t) * (1 - t ^ 2)) * h -
      (1 + t) * (1 + c column) * (a * (1 - t) + (1 - q)) * ha + (1 - t) * (1 - c column) * hb
  · rw [sum_row_column hc _ (by simp), hc.1, one_smul,
      SmallDiagrams.schur_row_eq_X K row_lens.2.2.1 row_lens.2.2.2.1, TwoBoxes.schur_column K]

variable [CharZero K]

/-- The commutator of an empty triangle with a primitive sum. -/
theorem hall_commutator (q t : K) (hα : alpha q t 1 ≠ 0) (x y z : Index)
    (hx : deg (x : ℤ × ℤ) = 1) (h : IsEmptyTriangle x y) (hz : (z : ℤ × ℤ) = x + y)
    (hd : deg (z : ℤ × ℤ) = 1) :
    u q t y * u q t x - u q t x * u q t y = (Int.sign (det (x : ℤ × ℤ) y) : K) • u q t z := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_exponentialSeries q t z hd
  have e := h1 0
  have e' := h2 x y 1 hx h (by rw [← hz, Nat.cast_one, one_smul])
  have ha : alpha q t 1 = (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) := by simp [alpha]
  simp only [Nat.cast_zero, zero_add, one_smul, Finset.sum_range_one, pow_one, h0, mul_one, ← ha]
    at e e'
  rw [e, smul_comm] at e'
  exact (smul_right_injective _ hα e').trans (congrArg (fun w => _ • u q t w)
    (Subtype.ext (one_smul ℤ (z : ℤ × ℤ))))

/-- The commutator of the triangle `0, (2,1), (2,2)`, which has no point inside. -/
theorem hall_commutator_square (q t : K) (hα : alpha q t 1 ≠ 0) :
    u q t (point 0 1) * u q t (point 2 1) - u q t (point 2 1) * u q t (point 0 1) =
      (alpha q t 2 / alpha q t 1) • u q t (point 2 2) +
        (2⁻¹ * alpha q t 1) • (u q t (point 1 1) * u q t (point 1 1)) := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_exponentialSeries q t (point 1 1) (by decide)
  have e := h1 0
  have e2 := h1 1
  have e' := h2 (point 2 1) (point 0 1) 2 (by decide)
    (isEmptyTriangle_multiple (x := (2, 1)) (p := (1, 1)) (by decide) two_pos) (by decide)
  have ha : alpha q t 1 = (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) := by simp [alpha]
  have hb : (1 - q ^ 2) * (1 - t⁻¹ ^ 2) * (1 - (q⁻¹ * t) ^ 2) = 2 * alpha q t 2 := by
    rw [alpha, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hs : scale (point 1 1) 1 one_pos = point 1 1 := rfl
  have hs' : scale (point 1 1) 2 two_pos = point 2 2 := rfl
  rw [Finset.sum_range_succ] at e2
  simp only [Finset.sum_range_one, zero_add, Nat.reduceAdd, Nat.reduceSub, hb, pow_one, hs, hs', h0,
    mul_one, Nat.cast_zero, Nat.cast_one, one_smul, ← ha, Int.cast_one,
    show Int.sign (det (2, 1) (0, 1)) = 1 by decide] at e e2 e'
  rw [e, mul_smul_comm, one_add_one_eq_two] at e2
  refine smul_right_injective _ (mul_ne_zero two_ne_zero hα) ?_
  show (_ * _) • _ = (_ * _) • _
  rw [mul_smul, e', e2, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc, mul_div_cancel₀ _ hα]
  module

/-- For independent parameters no `α_i` vanishes at the inverse parameters. -/
theorem alpha_inv_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) (i : ℕ) (hi : 0 < i) :
    alpha q⁻¹ t⁻¹ i ≠ 0 := by
  have h : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → 1 - q ^ a * t ^ b ≠ 0 := fun a b hab e => by
    have := eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 e).symm
    omega
  have h1 := h (-i) 0 (by omega)
  have h2 := h 0 i (by omega)
  have h3 := h i (-i) (by omega)
  simp only [zpow_neg, zpow_natCast, zpow_zero, mul_one, one_mul] at h1 h2 h3
  rw [alpha, inv_inv, inv_inv, inv_pow, mul_pow, inv_pow]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (by exact_mod_cast hi.ne')

/-- An independent parameter is not `1`. -/
theorem sub_one_ne_zero (hqt : AlgebraicIndependent ℚ ![q, t]) : q - 1 ≠ 0 := fun e => by
  have := eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := 0) (by simp [sub_eq_zero.1 e])
  omega

/-- An independent parameter is no root of unity. -/
theorem pow_succ_ne_one (hqt : AlgebraicIndependent ℚ ![q, t]) (k : ℕ) : t ^ (k + 1) ≠ 1 :=
  fun e => by
    have := eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 0) (b := (k + 1 : ℕ)) (by
      rwa [zpow_zero, one_mul, zpow_natCast])
    omega

variable {S : Subalgebra K (HallAlgebra q⁻¹ t⁻¹)} {ρ : S →ₐ[K] Module.End K (MvPolynomial ℕ K)}
  {v : ∀ x : Index, 0 ≤ (x : ℤ × ℤ).1 → S}

/-- **The operators of a lattice basis**: the commutator of those of `v_x` and `v_y` is a multiple
of that of `v_(x+y)`. -/
theorem commutator_apply (hqt : AlgebraicIndependent ℚ ![q, t])
    (hv : ∀ x hx, (v x hx : HallAlgebra q⁻¹ t⁻¹) = (q ^ deg (x : ℤ × ℤ) - 1) • u q⁻¹ t⁻¹ x)
    {x y z : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1) (hz : 0 ≤ (z : ℤ × ℤ).1)
    (h : (det (x : ℤ × ℤ) y).natAbs = 1) (hs : (z : ℤ × ℤ) = x + y) (f : MvPolynomial ℕ K) :
    ρ (v y hy) (ρ (v x hx) f) - ρ (v x hx) (ρ (v y hy) f) =
      ((Int.sign (det (x : ℤ × ℤ) y) : K) * (q - 1)) • ρ (v z hz) f := by
  have h1 : (det (y : ℤ × ℤ) x).natAbs = 1 := by
    rw [← h, ← Int.natAbs_neg]
    congr 1
    simp only [det]
    ring
  have h2 : (det (z : ℤ × ℤ) y).natAbs = 1 := by
    rw [← h, hs]
    congr 1
    simp only [det, Prod.fst_add, Prod.snd_add]
    ring
  have e : v y hy * v x hx - v x hx * v y hy =
      ((Int.sign (det (x : ℤ × ℤ) y) : K) * (q - 1)) • v z hz := by
    refine Subtype.ext ?_
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul, hv,
      deg_eq_one_of_natAbs_det h, deg_eq_one_of_natAbs_det h1, deg_eq_one_of_natAbs_det h2,
      smul_mul_smul_comm, ← smul_sub, smul_smul,
      hall_commutator _ _ (alpha_inv_ne_zero hqt 1 one_pos) x y z (deg_eq_one_of_natAbs_det h)
        (isEmptyTriangle_of_natAbs_det h) hs (deg_eq_one_of_natAbs_det h2)]
    ring_nf
  simpa using LinearMap.congr_fun (congrArg ρ e) f

/-- **The values in small degrees** of an action in which `v_(1,0)` multiplies by `p₁` and `v_(0,1)`
has the eigenvalues `∑ (q^(μ_i) - 1) t^(-(i-1))` on the Macdonald functions: on `1` and `p₁` for
`v_(1,1)`, on `h₂` and `e₂` for `v_(0,1)` and on `1` for `v_(2,1)`, `v_(2,2)` and `v_(2,3)`. -/
theorem smallDegree_values (hqt : AlgebraicIndependent ℚ ![q, t])
    (hv : ∀ x hx, (v x hx : HallAlgebra q⁻¹ t⁻¹) = (q ^ deg (x : ℤ × ℤ) - 1) • u q⁻¹ t⁻¹ x)
    (hh : ∀ f, ρ (v (point 1 0) zero_le_one) f = X 0 * f)
    (hd : ∀ μ P, IsMacdonaldFunction q t μ P → ρ (v (point 0 1) le_rfl) P =
      (∑ i ∈ Finset.range (μ.colLen 0), (q ^ μ.rowLen i - 1) * t⁻¹ ^ i) • P) :
    (ρ (v (point 1 1) zero_le_one) 1 = X 0 ∧ ρ (v (point 1 1) zero_le_one) (X 0) =
        q • X 1 + (1 + t⁻¹ - q * t⁻¹) • (X 0 * X 0 - X 1)) ∧
      (ρ (v (point 0 1) le_rfl) (X 1) =
          (q - 1) • ((q + 1) • X 1 + (1 - q * t⁻¹) • (X 0 * X 0 - X 1)) ∧
        ρ (v (point 0 1) le_rfl) (X 0 * X 0 - X 1) =
          ((q - 1) * (1 + t⁻¹)) • (X 0 * X 0 - X 1)) ∧
      ρ (v (point 2 1) zero_le_two) 1 = X 1 - t⁻¹ • (X 0 * X 0 - X 1) ∧
      ρ (v (point 2 2) zero_le_two) 1 =
        q • X 1 + (1 - t⁻¹ - q * t⁻¹) • (X 0 * X 0 - X 1) ∧
      ρ (v (point 2 3) zero_le_two) 1 =
        q • X 1 + (1 - q * t⁻¹ - t⁻¹ ^ 2) • (X 0 * X 0 - X 1) := by
  have hq := sub_one_ne_zero hqt
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  -- the vertical generator
  obtain ⟨P, hP, -⟩ := existsUnique_of_generic hqt row
  obtain ⟨c, hc, rfl⟩ := exists_row_eq (sub_ne_zero.1 hq) hP
  set E : MvPolynomial ℕ K := X 0 * X 0 - X 1
  have hcol := isMacdonaldFunction_column q t (pow_succ_ne_one hqt)
  rw [TwoBoxes.schur_column K] at hcol
  have hD0 := hd _ _ (MacdonaldSanity.bot q t (pow_succ_ne_one hqt))
  have hDX := hd _ _ (isMacdonaldFunction_box q t (pow_succ_ne_one hqt))
  have hDP := hd _ _ hP
  have hDE := hd _ _ hcol
  rw [SmallDiagrams.colLen_eq (μ := ⊥) (k := 0) fun i => by simp] at hD0
  simp only [row_lens, Finset.sum_range_succ, Finset.sum_range_zero] at hD0 hDX hDP hDE
  rw [zero_smul] at hD0
  replace hDX : ρ (v (point 0 1) le_rfl) (X 0) = (q - 1) • X 0 :=
    hDX.trans (congrArg (· • X 0) (by ring))
  replace hDE : ρ (v (point 0 1) le_rfl) E = ((q - 1) * (1 + t⁻¹)) • E :=
    hDE.trans (congrArg (· • E) (by ring))
  have hD : ρ (v (point 0 1) le_rfl) (X 1) =
      (q - 1) • ((q + 1) • X 1 + (1 - q * t⁻¹) • E) := by
    rw [map_add, map_smul, hDE] at hDP
    rw [eq_sub_of_add_eq hDP]
    have hc' : c * (q - t⁻¹) = 1 - q * t⁻¹ := by
      linear_combination (-t⁻¹) * hc + (-(c * q) + 1) * ht'
    rw [← hc']
    module
  have hsq : (X 0 * X 0 : MvPolynomial ℕ K) = X 1 + E := (add_sub_cancel _ _).symm
  -- the generators `v_(1,1)` and `v_(2,1)`
  have k1 : ∀ f, _ = ((1 : ℤ) * (q - 1) : K) • _ := fun f => commutator_apply hqt hv (ρ := ρ)
    (x := point 1 0) (y := point 0 1) (z := point 1 1) zero_le_one le_rfl zero_le_one rfl rfl f
  have k2 : _ = ((1 : ℤ) * (q - 1) : K) • _ := commutator_apply hqt hv (ρ := ρ)
    (x := point 1 0) (y := point 1 1) (z := point 2 1) zero_le_one zero_le_one zero_le_two rfl rfl 1
  rw [Int.cast_one, one_mul] at k2
  simp only [Int.cast_one, one_mul] at k1
  have hB0 : ρ (v (point 1 1) zero_le_one) 1 = X 0 := smul_right_injective _ hq <| by
    show (q - 1) • _ = (q - 1) • _
    rw [← k1, hh, mul_one, hDX, hD0, map_zero, sub_zero]
  have hB : ρ (v (point 1 1) zero_le_one) (X 0) = q • X 1 + (1 + t⁻¹ - q * t⁻¹) • E :=
    smul_right_injective _ hq <| by
      show (q - 1) • _ = (q - 1) • _
      rw [← k1, hh, hh, hDX, mul_smul_comm, hsq, map_add, hD, hDE]
      module
  have hW : ρ (v (point 2 1) zero_le_two) 1 = X 1 - t⁻¹ • E := smul_right_injective _ hq <| by
    show (q - 1) • _ = (q - 1) • _
    rw [← k2, hh, hh, mul_one, hB0, hB, hsq]
    module
  -- the generator `v_(2,2)`
  have hα := alpha_inv_ne_zero hqt 1 one_pos
  have hr : (q - 1) * (alpha q⁻¹ t⁻¹ 2 / alpha q⁻¹ t⁻¹ 1) ≠ 0 :=
    mul_ne_zero hq (div_ne_zero (alpha_inv_ne_zero hqt 2 two_pos) hα)
  have hr' : alpha q⁻¹ t⁻¹ 2 / alpha q⁻¹ t⁻¹ 1 = (1 + q⁻¹) * (1 + t) * (1 + q * t⁻¹) / 2 := by
    rw [div_eq_iff hα]
    simp only [alpha, inv_inv]
    push_cast
    ring
  have e : (q + 1) • (v (point 0 1) le_rfl * v (point 2 1) zero_le_two -
      v (point 2 1) zero_le_two * v (point 0 1) le_rfl) =
        ((q - 1) * (alpha q⁻¹ t⁻¹ 2 / alpha q⁻¹ t⁻¹ 1)) • v (point 2 2) zero_le_two +
          ((q + 1) * (2⁻¹ * alpha q⁻¹ t⁻¹ 1)) • (v (point 1 1) zero_le_one *
            v (point 1 1) zero_le_one) := by
    refine Subtype.ext ?_
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_add, hv,
      show deg ((point 2 1 : Index) : ℤ × ℤ) = 1 by decide,
      show deg ((point 0 1 : Index) : ℤ × ℤ) = 1 by decide,
      show deg ((point 2 2 : Index) : ℤ × ℤ) = 2 by decide,
      show deg ((point 1 1 : Index) : ℤ × ℤ) = 1 by decide, smul_mul_smul_comm, ← smul_sub,
      hall_commutator_square _ _ hα]
    module
  have e1 := LinearMap.congr_fun (congrArg ρ e) 1
  simp only [map_smul, map_sub, map_add, map_mul, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, Module.End.mul_apply, hD0, map_zero, hW, hB0, hB, hD, hDE] at e1
  have i1 : (q + 1) * (q - 1) * (q + 1) - (q + 1) * (2⁻¹ * alpha q⁻¹ t⁻¹ 1) * q =
      (q - 1) * (alpha q⁻¹ t⁻¹ 2 / alpha q⁻¹ t⁻¹ 1) * q := by
    rw [hr', alpha]
    field_simp
    ring
  have i2 : (q + 1) * (q - 1) * (1 - q * t⁻¹ - t⁻¹ * (1 + t⁻¹)) -
      (q + 1) * (2⁻¹ * alpha q⁻¹ t⁻¹ 1) * (1 + t⁻¹ - q * t⁻¹) =
      (q - 1) * (alpha q⁻¹ t⁻¹ 2 / alpha q⁻¹ t⁻¹ 1) * (1 - t⁻¹ - q * t⁻¹) := by
    rw [hr', alpha]
    field_simp
    ring
  have hZ : ρ (v (point 2 2) zero_le_two) 1 = q • X 1 + (1 - t⁻¹ - q * t⁻¹) • E := by
    refine smul_right_injective _ hr ?_
    show _ • _ = _ • _
    rw [smul_add, smul_smul, smul_smul, ← i1, ← i2]
    linear_combination (norm := module) -e1
  -- the generator `v_(2,3)`
  have k3 : ∀ f, _ = ((-1 : ℤ) * (q - 1) : K) • _ := fun f => commutator_apply hqt hv (ρ := ρ)
    (x := point 0 1) (y := point 1 1) (z := point 1 2) le_rfl zero_le_one zero_le_one rfl rfl f
  have k4 : _ = ((1 : ℤ) * (q - 1) : K) • _ := commutator_apply hqt hv (ρ := ρ)
    (x := point 1 1) (y := point 1 2) (z := point 2 3) zero_le_one zero_le_one zero_le_two rfl rfl 1
  rw [Int.cast_one, one_mul] at k4
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at k3
  have k5 := k3 1
  have k6 := k3 (X 0)
  rw [hB0, hD0, hDX, map_zero, zero_sub, ← neg_smul] at k5
  have hC : ρ (v (point 1 2) zero_le_one) 1 = X 0 :=
    smul_right_injective _ (neg_ne_zero.2 hq) k5.symm
  simp only [hC, hB0, hDX, hB, map_smul, map_add, hD, hDE] at k4 k6
  refine ⟨⟨hB0, hB⟩, ⟨hD, hDE⟩, hW, hZ, smul_right_injective _ (mul_ne_zero hq hq) ?_⟩
  show (_ * _) • _ = (_ * _) • _
  linear_combination (norm := module) (-(q - 1)) • k4 + k6

end EllipticHall.MacdonaldRepresentationTests

end
