import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Canon.Lemmas.StandardForms.CentralCharge.Formula

/-!
# Central charges of degree prime to the order of the twists

For a modular category over `ℂ` whose T-matrix has order `N`, its Frobenius–Schur exponent, the
Gauss sum `τ_n` is not zero for any `n` prime to `N`, and the central charge `ξ_n` is then a root of
unity.
-/

universe v u

namespace Checks.HigherCentralCharge

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- For every degree prime to the order of the T-matrix the Gauss sum of a modular category is not
zero and its central charge is a root of unity. -/
theorem isOfFinOrder_higherCentralCharge [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {n : ℤ}
    (hn : IsCoprime n (orderOf (twistMatrix ℂ θ) : ℤ)) :
    higherGaussSum ℂ θ n ≠ 0 ∧ IsOfFinOrder (higherCentralCharge θ n) := by
  let _ : IsFusion ℂ C := h.1.1
  have hN : orderOf (twistMatrix ℂ θ) ≠ 0 :=
    (h.isOfFinOrder_diagonal_twistScalar ℂ).orderOf_pos.ne'
  obtain ⟨a, b, hab⟩ := hn
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
    (Int.emod_nonneg a (Int.natCast_ne_zero.2 hN))
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (m : ℤ) * n = 1 + q * orderOf (twistMatrix ℂ θ) :=
    ⟨-b - n * (a / orderOf (twistMatrix ℂ θ)), by
      linear_combination hab - n * hm + n * Int.emod_add_mul_ediv a (orderOf (twistMatrix ℂ θ))⟩
  have hmN : m.Coprime (orderOf (twistMatrix ℂ θ)) :=
    Nat.isCoprime_iff_coprime.1 ⟨n, -q, by linear_combination hq⟩
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow hN hmN
  have hθ (i : SimpleClass C) : σ (twistScalar ℂ θ i.out ^ n) = twistScalar ℂ θ i.out := by
    have h1 := twistScalar_pow_orderOf_diagonal ℂ θ i
    have h0 : twistScalar ℂ θ i.out ≠ 0 := fun h0 => by simp [h0, hN] at h1
    rw [map_zpow₀, hσ _ h1, ← zpow_natCast, ← zpow_mul, hq, zpow_add₀ h0, zpow_one, mul_comm q,
      zpow_mul, zpow_natCast, h1, one_zpow, mul_one]
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq
    (gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ)) three_pos
  have hγ' : IsOfFinOrder γ := by
    refine IsOfFinOrder.of_pow (n := 3) ?_ (by norm_num)
    rw [hγ]
    exact h.isOfFinOrder_gaussSum_div_norm
  obtain ⟨c, -, -, hne, -, hξ, -, hfin⟩ := h.exists_galois_centralCharge σ hθ hγ
  have hsum := StandardForms.CentralCharge.higherGaussSum_eq_sum h.1 n
  refine ⟨hsum ▸ hne, ?_⟩
  obtain ⟨r, hr, hγr⟩ := isOfFinOrder_iff_pow_eq_one.1 hγ'
  have hσr : σ (σ γ) ^ r = 1 := by rw [← map_pow, ← map_pow, hγr, map_one, map_one]
  rw [higherCentralCharge, hsum, hξ]
  refine (Commute.all _ _).isOfFinOrder_mul hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, ?_⟩)
  rw [div_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm n, zpow_mul,
    zpow_mul, zpow_natCast, zpow_natCast, hγr, hσr, one_zpow, div_one]

end Checks.HigherCentralCharge
