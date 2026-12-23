/-
Orders of the values of curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# Orders of the values of curves

## Main definitions

* `SkeinCount.integralRing`: the coefficients without negative powers of `z`.

## Main result

* `BareCurves.ChainSystem.value_mem_orderSubgroup`: the value of a curve has at least the order of
  `z ^ (-χ)`, where `χ` is its Euler characteristic.
-/

open AlgebraicTopology Manifold Set SkeinCount Topology
open Homfly (ClosedLink)
open scoped ContDiff LaurentSeries

noncomputable section

namespace SkeinCount

/-- The coefficients without negative powers of `z`. -/
def integralRing : Subring Scalars where
  carrier := {r | ∀ n < 0, r.coeff n = 0}
  mul_mem' h h' := coeff_mul_eq_zero (M := 0) (N := 0) h h'
  one_mem' n hn := by rw [HahnSeries.coeff_one, if_neg hn.ne]
  add_mem' h h' n hn := by rw [HahnSeries.coeff_add, h n hn, h' n hn, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  neg_mem' h n hn := by rw [HahnSeries.coeff_neg, h n hn, neg_zero]

theorem zpow_mem_integralRing {a : Scalarsˣ} (ha : (a : Scalars) ∈ integralRing)
    (ha' : ((a⁻¹ : Scalarsˣ) : Scalars) ∈ integralRing) (k : ℤ) :
    ((a ^ k : Scalarsˣ) : Scalars) ∈ integralRing := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem ha n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem ha' n

/-- The powers of `z`. -/
theorem coe_zpow_eq_single {z : Scalarsˣ} (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) (k : ℤ) :
    ((z ^ k : Scalarsˣ) : Scalars) = HahnSeries.single k 1 := by
  rw [rootVar_sub_inv] at hz
  have h (n : ℕ) : ((z ^ n : Scalarsˣ) : Scalars) = HahnSeries.single (n : ℤ) 1 := by
    rw [Units.val_pow_eq_pow_val, hz, HahnSeries.single_pow, one_pow, nsmul_one]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, Units.inv_eq_of_mul_eq_one_right]
    rw [h, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    rfl

end SkeinCount

namespace BareCurves

/-- Curves with a small Euler characteristic have values of a high order in `z`. -/
theorem ChainSystem.value_mem_orderSubgroup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {F F' : Set ℂ}
    {ι : Type} [Fintype ι] {part : EuclideanSpace ℝ (Fin 3) → ι} {J : ℝ → EndoField E X}
    {i : thickening F → X} (C : ChainSystem part J i) {a : ι → Scalarsˣ} {z : Scalarsˣ}
    {b : BareMap (∅ : Set X) → Scalars} {Φ : ClosedLink F → CountSkein F'}
    (hz : (z : Scalars) = ↑rootVar - ↑rootVar⁻¹) (ha : ∀ k, ∀ n < 0, (a k : Scalars).coeff n = 0 ∧
      (((a k)⁻¹ : Scalarsˣ) : Scalars).coeff n = 0) (hb : ∀ v, ∀ n < 0, (b v).coeff n = 0)
    (hΦ : ∀ D, Φ D ∈ orderSubgroup F' 0) (t : ℝ) (u : BareMap (range i)) :
    C.value a z b Φ (t, u) ∈ orderSubgroup F' (-eulerCharacteristic u.carrier) := by
  have h1 (m : ι → ℤ) : ((∏ k, a k ^ m k : Scalarsˣ) : Scalars) ∈ integralRing := by
    rw [Units.coe_prod]
    exact prod_mem fun k _ => zpow_mem_integralRing (fun n hn => (ha k n hn).1)
      (fun n hn => (ha k n hn).2) _
  rw [ChainSystem.value]
  split_ifs with h
  swap
  · exact zero_mem _
  rw [ChainSystem.valueAt, Units.smul_def]
  have h2 : ∏ᶠ K : ConnectedComponents u.carrier,
      C.factor a b (t, h.choose) u (Quotient.out K) ∈ integralRing := by
    refine finprod_induction (· ∈ integralRing) (one_mem _) (fun _ _ => mul_mem) fun K => ?_
    rw [ChainSystem.factor]
    split_ifs with hp
    · exact one_mem _
    · exact mul_mem (intCast_mem _ _) (sub_mem (h1 _) (hb _))
  have h3 : C.boundaryClass Φ (t, h.choose) u ∈ orderSubgroup F' 0 := by
    rw [ChainSystem.boundaryClass]
    split_ifs with hD
    · exact hΦ _
    · exact zero_mem _
  have h4 : ∀ n < -eulerCharacteristic u.carrier,
      ((z ^ (-eulerCharacteristic u.carrier) : Scalarsˣ) : Scalars).coeff n = 0 := fun n hn => by
    rw [coe_zpow_eq_single hz, HahnSeries.coeff_single_of_ne hn.ne]
  have h5 := smul_mem_orderSubgroup (M := 0) h2 (smul_mem_orderSubgroup
    (coeff_mul_eq_zero (N := 0) h4 (h1 fun k => C.hits k (t, h.choose) u (openPart u.carrier))) h3)
  rw [zero_add, add_zero, add_zero, ← Units.val_mul] at h5
  exact h5

end BareCurves
