/-
The affine Kac–Moody algebra of the multiplicative group.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The Heisenberg algebra of Laurent series

The affine Kac–Moody algebra of the commutative Lie algebra `k` with the form `x y` is the central
extension `k((t)) ⊕ k` with bracket `[(f, a), (h, b)] = (0, Res h df)`.

## Main definitions

All names are in `ComplementaryLemmas.HeisenbergPair`.

* `Heisenberg`: the Lie algebra.
* `coords`: its elements as pairs of a Laurent series and a number.
* `one`: the central element `(0, 1)`.
* `polarCoeff`: the coefficients of the negative powers of `t` in a Laurent series.

## Main results

* `coords_lie`: the bracket.
* `residuePairing_eq`: the residue `Res h df` in terms of the coefficients.
-/

noncomputable section

open LieAlgebra LieModule.Cohomology LaurentSeries PowerSeries

namespace ComplementaryLemmas.HeisenbergPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Form

variable (k : Type*) [Field k]

/-- The product is an invariant form on the commutative Lie algebra `k`. -/
theorem lieInvariant_mul : LinearMap.BilinForm.lieInvariant k (LinearMap.mul k k) := fun x y z ↦ by
  simp [Ring.lie_def, mul_comm]

/-- The product is a symmetric form. -/
theorem isSymm_mul : LinearMap.BilinForm.IsSymm (LinearMap.mul k k) :=
  ⟨fun x y ↦ mul_comm x y⟩

end Form

variable (k : Type*) [Field k] [CharZero k]

/-- The Heisenberg algebra `k((t)) ⊕ k`: the affine Kac–Moody algebra of the commutative Lie algebra
`k` with the form `x y`. -/
abbrev Heisenberg : Type _ :=
  ofTwoCocycle (kacMoodyCocycle k k (LinearMap.mul k k) (lieInvariant_mul k) (isSymm_mul k))

/-- An element of the Heisenberg algebra as a pair of a Laurent series and a number. -/
def coords : Heisenberg k ≃ₗ[k] LaurentSeries k × k :=
  { (ofProd _).symm with
    map_add' := of_symm_add _
    map_smul' := of_symm_smul _ } ≪≫ₗ
  (TensorProduct.rid k (LaurentSeries k)).prodCongr (TrivialLieModule.equiv k _ k)

variable {k}

omit [CharZero k] in
/-- The loops in a commutative Lie algebra commute. -/
theorem loop_lie_eq_zero (u v : formalLoopAlgebra k k) : ⁅u, v⁆ = 0 := by
  have h : (LieAlgebra.ad k (formalLoopAlgebra k k)).toLinearMap = 0 :=
    TensorProduct.ext' fun f x ↦ TensorProduct.ext' fun h y ↦ by
      change (f * h) ⊗ₜ[k] ⁅x, y⁆ = 0
      rw [Ring.lie_def, mul_comm x, sub_self, TensorProduct.tmul_zero]
  exact LinearMap.congr_fun₂ h u v

/-- The bracket of the Heisenberg algebra. -/
theorem coords_lie (x y : Heisenberg k) :
    coords k ⁅x, y⁆ = (0, residuePairing k (coords k x).1 (coords k y).1) := by
  have h : (residuePairing k).tmul (LinearMap.mul k k) = (residuePairing k).compl₁₂
      (TensorProduct.rid k _).toLinearMap (TensorProduct.rid k _).toLinearMap :=
    TensorProduct.ext' fun f x ↦ TensorProduct.ext' fun h y ↦ by
      simp [mul_assoc, mul_left_comm y]
  rw [bracket_ofTwoCocycle, loop_lie_eq_zero, trivial_lie_zero, trivial_lie_zero, add_zero,
    sub_zero]
  exact Prod.ext (map_zero (TensorProduct.rid k (LaurentSeries k))) (LinearMap.congr_fun₂ h _ _)

variable (k) in
/-- The central element `(0, 1)` of the Heisenberg algebra. -/
def one : center k (Heisenberg k) :=
  ⟨(coords k).symm (0, 1), (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun x ↦
    (coords k).injective <| by
      rw [coords_lie, LinearEquiv.apply_symm_apply, map_zero, map_zero]
      rfl⟩

section Polar

variable {k : Type*} [Field k]

/-- Two linear maps of Laurent series are equal if they agree on power series and on the negative
powers of `t`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] {F G : LaurentSeries k →ₗ[k] M}
    (h₁ : ∀ n : ℕ, F (HahnSeries.single (-n - 1 : ℤ) 1) = G (HahnSeries.single (-n - 1 : ℤ) 1))
    (h₂ : ∀ p : k⟦X⟧, F (HahnSeries.ofPowerSeries ℤ k p) = G (HahnSeries.ofPowerSeries ℤ k p)) :
    F = G := by
  have key (m : ℕ) (p : k⟦X⟧) :
      F (HahnSeries.single (-m : ℤ) 1 * HahnSeries.ofPowerSeries ℤ k p) =
        G (HahnSeries.single (-m : ℤ) 1 * HahnSeries.ofPowerSeries ℤ k p) := by
    induction m generalizing p with
    | zero =>
      have h : (HahnSeries.single (-(0 : ℕ) : ℤ) 1 : LaurentSeries k) = 1 := by simp
      rw [h, one_mul, h₂]
    | succ m ih =>
      have h : (HahnSeries.single (-(m + 1 : ℕ) : ℤ) 1 : LaurentSeries k) *
          HahnSeries.ofPowerSeries ℤ k p = HahnSeries.single (-m : ℤ) 1 *
            HahnSeries.ofPowerSeries ℤ k (.mk fun n ↦ coeff (n + 1) p) +
          constantCoeff p • HahnSeries.single (-m - 1 : ℤ) 1 := by
        conv_lhs => rw [eq_X_mul_shift_add_const p]
        rw [map_add, map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, mul_add,
          ← mul_assoc, HahnSeries.single_mul_single, mul_comm _ (HahnSeries.C _),
          HahnSeries.C_mul_eq_smul]
        simp [sub_eq_add_neg, add_comm]
      rw [h, map_add, map_add, map_smul, map_smul, ih, h₁]
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨m, hm | hm⟩ := f.order.eq_nat_or_neg
  · rw [← X_order_mul_powerSeriesPart hm.symm, h₂]
  · rw [← single_order_mul_powerSeriesPart f, hm, key]

variable (k) in
/-- The coefficients of the negative powers of `t` in a Laurent series: the value at `n` is the
coefficient of `t ^ (-n - 1)`. -/
def polarCoeff : LaurentSeries k →ₗ[k] ℕ →₀ k where
  toFun f := .ofSupportFinite (fun n ↦ f.coeff (-n - 1)) <|
    (Set.finite_lt_nat f.order.natAbs).subset fun n hn ↦ by
      have := HahnSeries.order_le_of_coeff_ne_zero hn
      change n < f.order.natAbs
      omega
  map_add' f h := by ext n; rfl
  map_smul' c f := by ext n; rfl

/-- The values of `polarCoeff`. -/
theorem polarCoeff_apply (f : LaurentSeries k) (n : ℕ) : polarCoeff k f n = f.coeff (-n - 1) :=
  rfl

/-- The coefficients of a negative power of `t`. -/
theorem polarCoeff_single (n : ℕ) :
    polarCoeff k (HahnSeries.single (-n - 1 : ℤ) 1) = .single n 1 := by
  ext m
  rw [polarCoeff_apply]
  obtain rfl | h := eq_or_ne m n
  · rw [HahnSeries.coeff_single_same, Finsupp.single_eq_same]
  · rw [HahnSeries.coeff_single_of_ne (by omega), Finsupp.single_eq_of_ne h]

/-- A power series has no negative powers of `t`. -/
theorem polarCoeff_ofPowerSeries (p : k⟦X⟧) :
    polarCoeff k (HahnSeries.ofPowerSeries ℤ k p) = 0 := by
  ext m
  rw [polarCoeff_apply, coeff_coe, if_pos (by omega), Finsupp.zero_apply]

variable (k) in
/-- The coefficients of the derivative `df / dt` of a Laurent series at the powers `t ^ n` with
`n ≥ 0`. -/
def derivCoeff : LaurentSeries k →ₗ[k] ℕ → k where
  toFun f n := (n + 1) * f.coeff (n + 1)
  map_add' f h := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp [mul_left_comm]

/-- The values of `derivCoeff`. -/
theorem derivCoeff_apply (f : LaurentSeries k) (n : ℕ) :
    derivCoeff k f n = (n + 1) * f.coeff (n + 1) :=
  rfl

/-- The derivative of a negative power of `t` has no terms `t ^ n` with `n ≥ 0`. -/
theorem derivCoeff_single (n : ℕ) : derivCoeff k (HahnSeries.single (-n - 1 : ℤ) 1) = 0 := by
  ext m
  rw [derivCoeff_apply, HahnSeries.coeff_single_of_ne (by omega), mul_zero, Pi.zero_apply]

/-- The derivative of a power series. -/
theorem derivCoeff_ofPowerSeries (p : k⟦X⟧) (n : ℕ) :
    derivCoeff k (HahnSeries.ofPowerSeries ℤ k p) n = coeff n (PowerSeries.derivative k p) := by
  rw [derivCoeff_apply, PowerSeries.coeff_derivative, mul_comm]
  exact congrArg (· * _) (coeff_coe_powerSeries p (n + 1))

/-- The residue of the product of a Laurent series and a power series. -/
theorem coeff_mul_ofPowerSeries (f : LaurentSeries k) (p : k⟦X⟧) :
    (f * HahnSeries.ofPowerSeries ℤ k p).coeff (-1) =
      Finsupp.linearCombination k (fun n ↦ coeff n p) (polarCoeff k f) := by
  have h : HahnSeries.coeff.linearMap (-1) ∘ₗ
      LinearMap.mulRight k (HahnSeries.ofPowerSeries ℤ k p) =
        Finsupp.linearCombination k (fun n ↦ coeff n p) ∘ₗ polarCoeff k := by
    refine linearMap_ext (fun n ↦ ?_) fun q ↦ ?_
    · change (HahnSeries.single (-n - 1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ k p).coeff (-1) = _
      rw [HahnSeries.coeff_single_mul, LinearMap.comp_apply, polarCoeff_single,
        Finsupp.linearCombination_single, one_mul, one_smul, coeff_coe, if_neg (by omega)]
      congr 2
      omega
    · change (HahnSeries.ofPowerSeries ℤ k q * HahnSeries.ofPowerSeries ℤ k p).coeff (-1) = _
      rw [← map_mul, coeff_coe, if_pos (by omega), LinearMap.comp_apply, polarCoeff_ofPowerSeries,
        map_zero]
  exact LinearMap.congr_fun h f

/-- The residue `Res h df` for a negative power `h` of `t`. -/
theorem residuePairing_single (f : LaurentSeries k) (n : ℕ) :
    residuePairing k f (HahnSeries.single (-n - 1 : ℤ) 1) = derivCoeff k f n := by
  have h₀ : (0 - (-n - 1) : ℤ) = n + 1 := by omega
  change (eulerDerivation k f * HahnSeries.single (-n - 1 : ℤ) 1).coeff 0 = _
  rw [HahnSeries.coeff_mul_single, h₀, mul_one, derivCoeff_apply]
  change ((n + 1 : ℤ) : k) * f.coeff (n + 1) = _
  push_cast
  rfl

/-- The residue `Res h df` for a negative power `f` of `t` and a power series `h`. -/
theorem residuePairing_single_left (n : ℕ) (p : k⟦X⟧) :
    residuePairing k (HahnSeries.single (-n - 1 : ℤ) 1) (HahnSeries.ofPowerSeries ℤ k p) =
      -derivCoeff k (HahnSeries.ofPowerSeries ℤ k p) n := by
  have h : eulerDerivation k (HahnSeries.single (-n - 1 : ℤ) 1) =
      HahnSeries.single (-n - 1 : ℤ) (-n - 1 : k) := by
    ext m
    change (m : k) * (HahnSeries.single (-n - 1 : ℤ) (1 : k)).coeff m = _
    obtain rfl | hm := eq_or_ne m (-n - 1)
    · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
      push_cast
      ring
    · rw [HahnSeries.coeff_single_of_ne hm, HahnSeries.coeff_single_of_ne hm, mul_zero]
  have h₀ : (0 - (-n - 1) : ℤ) = n + 1 := by omega
  change (eulerDerivation k (HahnSeries.single (-n - 1 : ℤ) 1) *
    HahnSeries.ofPowerSeries ℤ k p).coeff 0 = _
  rw [h, HahnSeries.coeff_single_mul, h₀, derivCoeff_apply]
  ring

/-- The residue `Res h df` of power series is zero. -/
theorem residuePairing_ofPowerSeries (p q : k⟦X⟧) :
    residuePairing k (HahnSeries.ofPowerSeries ℤ k p) (HahnSeries.ofPowerSeries ℤ k q) = 0 := by
  have h : eulerDerivation k (HahnSeries.ofPowerSeries ℤ k p) =
      HahnSeries.ofPowerSeries ℤ k (.mk fun n ↦ n * coeff n p) := by
    ext m
    change (m : k) * (HahnSeries.ofPowerSeries ℤ k p).coeff m = _
    rw [coeff_coe, coeff_coe]
    split_ifs with hm
    · rw [mul_zero]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hm)
      simp
  change (eulerDerivation k (HahnSeries.ofPowerSeries ℤ k p) *
    HahnSeries.ofPowerSeries ℤ k q).coeff 0 = _
  rw [h, ← map_mul, coeff_coe, if_neg (lt_irrefl _), Int.natAbs_zero,
    coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- The residue `Res h df` in terms of the coefficients. -/
theorem residuePairing_eq (f h : LaurentSeries k) : residuePairing k f h =
    Finsupp.linearCombination k (derivCoeff k f) (polarCoeff k h) -
      Finsupp.linearCombination k (derivCoeff k h) (polarCoeff k f) := by
  let B : LaurentSeries k →ₗ[k] LaurentSeries k →ₗ[k] k :=
    (Finsupp.bilinearCombination k k).compl₁₂ (derivCoeff k) (polarCoeff k)
  have hB (f h) : (B - B.flip) f h = Finsupp.linearCombination k (derivCoeff k f) (polarCoeff k h) -
      Finsupp.linearCombination k (derivCoeff k h) (polarCoeff k f) := rfl
  have key : residuePairing k = B - B.flip := by
    refine LinearMap.ext fun f ↦ linearMap_ext (fun n ↦ ?_) fun p ↦ ?_
    · rw [hB, residuePairing_single, polarCoeff_single, derivCoeff_single]
      simp [Finsupp.linearCombination_apply]
    · refine LinearMap.congr_fun
        (f := LinearMap.flip (residuePairing k) (HahnSeries.ofPowerSeries ℤ k p))
        (g := (B - B.flip).flip (HahnSeries.ofPowerSeries ℤ k p))
        (linearMap_ext (fun n ↦ ?_) fun q ↦ ?_) f
      · rw [LinearMap.flip_apply, LinearMap.flip_apply, hB, residuePairing_single_left,
          polarCoeff_ofPowerSeries, polarCoeff_single]
        simp
      · rw [LinearMap.flip_apply, LinearMap.flip_apply, hB, residuePairing_ofPowerSeries,
          polarCoeff_ofPowerSeries, polarCoeff_ofPowerSeries, map_zero, map_zero, sub_zero]
  rw [key, hB]

end Polar

end ComplementaryLemmas.HeisenbergPair
