import Canon.AlgebraicTopology.KTheory.Connective.ChernCharacter

universe v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

/-- `ν(4) = 2`, `ν(3) = 0` and `ν(1/8) = -3`, as the source states.
Catalogue: ht-not-p-adic-valuation. -/
theorem padicValRat_two_test :
    padicValRat 2 4 = 2 ∧ padicValRat 2 3 = 0 ∧ padicValRat 2 (1 / 8) = -3 := by
  have h4 : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = ((2 ^ 2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.prime_pow]
    rfl
  have h8 : padicValRat 2 8 = 3 := by
    rw [show (8 : ℚ) = ((2 ^ 3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.prime_pow]
    rfl
  refine ⟨h4, ?_, ?_⟩
  · rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rfl
  · rw [one_div, padicValRat.inv, h8]

namespace PowerSeries

/-- The coefficient of `zⁿ` in `ln(1+z)/z` is `(-1)ⁿ/(n+1)`: `1 - z/2 + z²/3 - z³/4 + ⋯`.
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem coeff_logDivXPowOrder (n : ℕ) : coeff n logDivXPowOrder = (-1) ^ n / (n + 1) := by
  rw [logDivXPowOrder, coeff_divXPowOrder, order_log]
  simp only [ENat.toNat_one, coeff_log, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Algebra.algebraMap_self, pow_succ, mul_neg, mul_one, neg_neg, Nat.cast_add, Nat.cast_one,
    map_div₀, eq_ratCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]

/-- The constant term of `ln(1+z)/z` is `1`. -/
theorem constantCoeff_logDivXPowOrder : constantCoeff logDivXPowOrder = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logDivXPowOrder]
  norm_num

/-- The coefficient of `z²` in `φᴺ` for `φ` with constant term `1`. -/
theorem coeff_two_pow (φ : ℚ⟦X⟧) (h0 : constantCoeff φ = 1) (N : ℕ) :
    coeff 2 (φ ^ N) = N * coeff 2 φ + (N * (N - 1) / 2 : ℚ) * coeff 1 φ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by exact rfl
    rw [pow_succ, coeff_mul, h]
    simp only [Finset.mem_insert, Prod.mk.injEq, zero_ne_one, OfNat.ofNat_ne_one, and_self,
      Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, or_self, not_false_eq_true,
      Finset.sum_insert, coeff_zero_eq_constantCoeff_apply, map_pow, h0, one_pow, one_mul,
      OfNat.one_ne_ofNat, one_ne_zero, coeff_one_pow, mul_one, Finset.sum_singleton, ih,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

/-- Degenerate case `m = 0`: `b_0 = 1` for every `k` (the constant term of `f`).
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowCoeff_zero (k : ℕ) : logDivXPowCoeff k 0 = 1 := by
  rw [logDivXPowCoeff, coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_logDivXPowOrder,
    one_pow]

/-- `b_1 = -(4k+1)/2` for every `k`.
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowCoeff_one (k : ℕ) : logDivXPowCoeff k 1 = -(4 * k + 1) / 2 := by
  rw [logDivXPowCoeff, coeff_one_pow, constantCoeff_logDivXPowOrder, coeff_logDivXPowOrder]
  push_cast
  ring

/-- For `k = 1`, `b_2 = 25/6` (the coefficient of `z²` in `(ln(1+z)/z)⁵`).
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowCoeff_one_two : logDivXPowCoeff 1 2 = 25 / 6 := by
  rw [logDivXPowCoeff, coeff_two_pow _ constantCoeff_logDivXPowOrder, coeff_logDivXPowOrder,
    coeff_logDivXPowOrder]
  norm_num

/-- Degenerate tuple: `b_{(4k+1, 0, 0, …)} = 1 = b_0`, the only tuple with `m = 0`.
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowTupleCoeff_single_zero (k : ℕ) :
    logDivXPowTupleCoeff k (Finsupp.single 0 (4 * k + 1)) = logDivXPowCoeff k 0 := by
  rw [logDivXPowCoeff_zero, logDivXPowTupleCoeff, Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  simp only [ne_eq, Nat.cast_eq_zero, Nat.factorial_ne_zero, not_false_eq_true, div_self, pow_zero,
    CharP.cast_eq_zero, zero_add, one_ne_zero, one_pow, mul_one]

/-- Decomposition at `k = 1`, `m = 1`: the only tuple `(4, 1)` gives `b_{(4,1)} = -5/2 = b_1`.
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowTupleCoeff_eq_one_one :
    logDivXPowTupleCoeff 1 (Finsupp.single 0 4 + Finsupp.single 1 1) = logDivXPowCoeff 1 1 := by
  have hd : Disjoint (Finsupp.single 0 4).support (Finsupp.single 1 1).support :=
    (Finsupp.support_single_disjoint (by norm_num) (by norm_num)).2 (by norm_num)
  rw [logDivXPowCoeff_one, logDivXPowTupleCoeff, Finsupp.prod_add_index_of_disjoint hd,
    Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  norm_num [Nat.factorial]

/-- Decomposition at `k = 1`, `m = 2`: the tuples `(3, 2)` and `(4, 0, 1)` sum to `b_2 = 25/6`.
Catalogue: ht-con-coefficients-b-m-of-ln-1-z-z-4k-1-and-their-multinomial-tupl. -/
theorem logDivXPowTupleCoeff_sum_one_two :
    logDivXPowTupleCoeff 1 (Finsupp.single 0 3 + Finsupp.single 1 2) +
      logDivXPowTupleCoeff 1 (Finsupp.single 0 4 + Finsupp.single 2 1) = logDivXPowCoeff 1 2 := by
  have hd₁ : Disjoint (Finsupp.single 0 3).support (Finsupp.single 1 2).support :=
    (Finsupp.support_single_disjoint (by norm_num) (by norm_num)).2 (by norm_num)
  have hd₂ : Disjoint (Finsupp.single 0 4).support (Finsupp.single 2 1).support :=
    (Finsupp.support_single_disjoint (by norm_num) (by norm_num)).2 (by norm_num)
  rw [logDivXPowCoeff_one_two, logDivXPowTupleCoeff, logDivXPowTupleCoeff,
    Finsupp.prod_add_index_of_disjoint hd₁, Finsupp.prod_add_index_of_disjoint hd₁,
    Finsupp.prod_add_index_of_disjoint hd₂, Finsupp.prod_add_index_of_disjoint hd₂]
  simp only [Finsupp.prod_single_index, Nat.factorial_zero, Nat.cast_one, pow_zero]
  norm_num [Nat.factorial]

end PowerSeries

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {M : SubringMooreSpectrum C ⊤} {X : C}

/-- The rationalization followed by `q : X_ℚ → X_{Q/Z}` is zero.
Catalogue: ht-con-the-spectrum-ko-q-z. -/
theorem RationalizationCofiber.hurewicz_comp_quot (K : RationalizationCofiber M X) :
    M.hurewicz X ≫ K.quot = 0 :=
  comp_distTriang_mor_zero₁₂ _ K.distinguished

/-- `X_{Q/Z} = 0` exactly when `X` is rational, i.e. when `X → X_ℚ` is an isomorphism.
Catalogue: ht-con-the-spectrum-ko-q-z. -/
theorem RationalizationCofiber.isZero_iff_isIso (K : RationalizationCofiber M X) :
    IsZero K.obj ↔ IsIso (M.hurewicz X) :=
  Triangle.isZero₃_iff_isIso₁ _ K.distinguished

end CategoryTheory.Pretriangulated

namespace SSet.SymmetricSpectrum

section RatModInt

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {L : SSet.SymmetricSpectrum.{0} ⥤ C} [L.IsLocalization stableEquivalences]
  {sphereIso : L.obj sphereSpectrum ≅ 𝟙_ C}
  {suspIso : ∀ X, L.obj (suspension X) ≅ (L.obj X)⟦(1 : ℤ)⟧}

/-- A map `Y → ko_ℚ` killed in `ko_{Q/Z}` lifts along the rationalization `ko → ko_ℚ`.
Catalogue: ht-con-the-spectrum-ko-q-z. -/
theorem KoRatModInt.exists_lift {M : SubringMooreSpectrum C ⊤}
    (K : KoRatModInt L sphereIso suspIso M) {Y : C}
    (f : Y ⟶ M.localization (L.obj connectiveRealKTheory)) (hf : f ≫ K.quot = 0) :
    ∃ g : Y ⟶ L.obj connectiveRealKTheory, f = g ≫ M.hurewicz (L.obj connectiveRealKTheory) :=
  Triangle.coyoneda_exact₂ _ K.distinguished f hf

end RatModInt

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [MonoidalCategory C]
  {L : SSet.SymmetricSpectrum.{0} ⥤ C} [L.IsLocalization stableEquivalences]
  {sphereIso : L.obj sphereSpectrum ≅ 𝟙_ C}
  {suspIso : ∀ X, L.obj (suspension X) ≅ (L.obj X)⟦(1 : ℤ)⟧} {H : EilenbergMacLaneObject C ℚ}

/-- `ℚ ⊗ π_k(ch ∘ c)` is injective for every `k`: the laws on `c` and `ch` compose.
Catalogue: ht-def-ko-injective-spectrum. -/
theorem KoChernCharacter.rationallyInjective_comp (χ : KoChernCharacter L sphereIso suspIso H)
    (k : ℤ) :
    Function.Injective (LinearMap.lTensor (⊤ : Subring ℚ)
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (χ.complexification ≫ χ.chern)).toIntLinearMap) := by
  have h : (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (χ.complexification ≫ χ.chern)).toIntLinearMap =
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) χ.chern).toIntLinearMap ∘ₗ
        (Preadditive.rightComp ((𝟙_ C)⟦k⟧) χ.complexification).toIntLinearMap :=
    LinearMap.ext fun a => (Category.assoc a _ _).symm
  rw [h, LinearMap.lTensor_comp, LinearMap.coe_comp]
  exact (χ.isREquivalence k).1.comp (χ.rationallyInjective k)

/-- Degenerate case: a zero spectrum is ko-injective.
Catalogue: ht-def-ko-injective-spectrum. -/
theorem KoChernCharacter.isKoInjective_of_isZero (χ : KoChernCharacter L sphereIso suspIso H)
    {W : C} (hW : IsZero W) : χ.IsKoInjective W :=
  fun a b _ => hW.eq_of_src a b

/-- `W` is ko-injective iff no nonzero `α ∈ ko⁰(W)` has `ch(c(α)) = 0`.
Catalogue: ht-def-ko-injective-spectrum. -/
theorem KoChernCharacter.isKoInjective_iff (χ : KoChernCharacter L sphereIso suspIso H) (W : C) :
    χ.IsKoInjective W ↔ ∀ α : W ⟶ L.obj connectiveRealKTheory,
      α ≫ χ.complexification ≫ χ.chern = 0 → α = 0 := by
  constructor
  · intro h α hα
    apply h
    show α ≫ _ = 0 ≫ _
    rw [zero_comp]
    exact hα
  · intro h a b hab
    have : (a - b) ≫ χ.complexification ≫ χ.chern = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact hab
    exact sub_eq_zero.1 (h _ this)

/-- Non-instance: a nonzero `α ∈ ko⁰(W)` with `c(α) = 0` (as `η ∈ ko⁰(S¹)`) makes `W` not
ko-injective.
Catalogue: ht-def-ko-injective-spectrum. -/
theorem KoChernCharacter.not_isKoInjective_of_complexification
    (χ : KoChernCharacter L sphereIso suspIso H) {W : C}
    (α : W ⟶ L.obj connectiveRealKTheory) (hα : α ≠ 0) (hc : α ≫ χ.complexification = 0) :
    ¬ χ.IsKoInjective W := fun h =>
  hα ((χ.isKoInjective_iff W).1 h α (by rw [← Category.assoc, hc, zero_comp]))

/-- `W` is ko-injective iff `α ∈ ko⁰(W)` is determined by its Chern components
`ch_n(c(α)) ∈ H^{2n}(W; ℚ)`, `n ≥ 0` (tested through the projections of the product).
Catalogue: ht-def-ko-injective-spectrum. -/
theorem KoChernCharacter.isKoInjective_iff_components (χ : KoChernCharacter L sphereIso suspIso H)
    (W : C) :
    χ.IsKoInjective W ↔ ∀ α β : W ⟶ L.obj connectiveRealKTheory,
      (∀ n : ℕ, α ≫ χ.complexification ≫ χ.chern ≫ χ.proj n =
        β ≫ χ.complexification ≫ χ.chern ≫ χ.proj n) → α = β := by
  constructor
  · intro h α β hαβ
    apply h
    refine Fan.IsLimit.hom_ext χ.isLimit _ _ fun n => ?_
    change _ ≫ χ.proj n = _ ≫ χ.proj n
    simpa only [Category.assoc] using hαβ n
  · intro h α β hαβ
    exact h α β fun n => by
      simpa only [Category.assoc] using congrArg (· ≫ χ.proj n) hαβ

end SSet.SymmetricSpectrum

