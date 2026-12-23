import Canon.GroupTheory.Coxeter.SmallGroups
import Mathlib.GroupTheory.IndexNormal

open DihedralGroup SemidirectProduct

/-- Test for `D₁₆ = DihedralGroup 8` (Mathlib): `x = r 1` has order 8, `y = sr 0` has order 2,
`y x y⁻¹ = x⁻¹`, `|D₁₆| = 16`, and `⟨x⟩` is a normal subgroup of index 2. -/
theorem DihedralGroup.eight_rotation_normal_index_two :
    orderOf (r 1 : DihedralGroup 8) = 8 ∧ orderOf (sr 0 : DihedralGroup 8) = 2 ∧
      sr 0 * r 1 * (sr 0)⁻¹ = (r 1 : DihedralGroup 8)⁻¹ ∧ Nat.card (DihedralGroup 8) = 16 ∧
      (Subgroup.zpowers (r 1 : DihedralGroup 8)).index = 2 ∧
      (Subgroup.zpowers (r 1 : DihedralGroup 8)).Normal := by
  have hidx : (Subgroup.zpowers (r 1 : DihedralGroup 8)).index = 2 := by
    have h := (Subgroup.zpowers (r 1 : DihedralGroup 8)).index_mul_card
    rw [Nat.card_zpowers, orderOf_r_one, DihedralGroup.nat_card] at h
    omega
  refine ⟨orderOf_r_one, orderOf_sr 0, ?_, by rw [DihedralGroup.nat_card], hidx,
    Subgroup.normal_of_index_eq_two hidx⟩
  simp [sr_mul_r, sr_mul_sr, inv_sr, inv_r]

namespace SemidihedralGroup16

/-- Test for `SD₁₆`: `x` has order 8, `y` has order 2, conjugation by `y` acts on `⟨x⟩` by
`x ↦ x³`, and `|SD₁₆| = 16`. -/
theorem orderOf_x_orderOf_y_conj_card :
    orderOf x = 8 ∧ orderOf y = 2 ∧ y * x * y⁻¹ = x ^ 3 ∧ Nat.card SemidihedralGroup16 = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [x, orderOf_injective inl inl_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [y, orderOf_injective inr inr_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [x, y, show (inr (Multiplicative.ofAdd (1 : ZMod 2)) : SemidihedralGroup16)⁻¹ =
      inr (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ from (map_inv _ _).symm, ← inl_aut, ← map_pow]
    exact congrArg inl (by decide)
  · rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

/-- `xy` has order 4 in `SD₁₆`. In `D₁₆` every element outside `⟨x⟩` is an involution, and in
the modular group `⟨x, y | x⁸ = y² = 1, y x y⁻¹ = x⁵⟩` the element `xy` has order 8. -/
theorem orderOf_x_mul_y : orderOf (x * y) = 4 := by
  obtain ⟨hx, hy, hc, -⟩ := orderOf_x_orderOf_y_conj_card
  have hy2 : y⁻¹ = y :=
    inv_eq_of_mul_eq_one_right (by rw [← sq]; simpa [hy] using pow_orderOf_eq_one y)
  have h2 : (x * y) ^ 2 = x ^ 4 := by
    rw [sq, show x * y * (x * y) = x * (y * x * y⁻¹) by rw [hy2]; simp only [mul_assoc], hc,
      ← pow_succ']
  have hx4 : x ^ 4 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this
    omega
  have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x * y) (by rw [pow_one, h2]; exact hx4)
    (by rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, h2, ← pow_mul]
        simpa [hx] using pow_orderOf_eq_one x)
  simpa using this

end SemidihedralGroup16

namespace FrobeniusGroup21

/-- Test for `C₇ ⋊ C₃`: `x` has order 7, `y` has order 3, conjugation by `y` acts on `⟨x⟩` by
`x ↦ x²`, and `|C₇ ⋊ C₃| = 21`. -/
theorem orderOf_x_orderOf_y_conj_card :
    orderOf x = 7 ∧ orderOf y = 3 ∧ y * x * y⁻¹ = x ^ 2 ∧ Nat.card FrobeniusGroup21 = 21 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [x, orderOf_injective inl inl_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [y, orderOf_injective inr inr_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [x, y, show (inr (Multiplicative.ofAdd (1 : ZMod 3)) : FrobeniusGroup21)⁻¹ =
      inr (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ from (map_inv _ _).symm, ← inl_aut, ← map_pow]
    exact congrArg inl (by decide)
  · rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

/-- `C₇ ⋊ C₃` is nonabelian: the generators `x` and `y` do not commute (the product is a genuine,
not a direct, product). -/
theorem not_commute_x_y : ¬Commute x y := fun h => by
  obtain ⟨hx, -, hc, -⟩ := orderOf_x_orderOf_y_conj_card
  rw [← h.eq, mul_inv_cancel_right] at hc
  have h1 : x = 1 := by simpa [pow_two] using congrArg (· * x⁻¹) hc.symm
  rw [h1, orderOf_one] at hx
  omega

end FrobeniusGroup21

namespace CoxeterMatrix

/-- The universal Coxeter matrix of rank 2 is the Coxeter matrix of the infinite dihedral
group `U₂`. -/
theorem universal_fin_two_eq_infiniteDihedral : universal (Fin 2) = infiniteDihedral :=
  CoxeterMatrix.ext rfl

end CoxeterMatrix

namespace UniversalCoxeterGroup

/-- In the universal Coxeter group `U₃`, the product `s₀ s₁` of two distinct simple reflections
has infinite order (no braid relation): it maps to the rotation `r 1` of the infinite dihedral
group `DihedralGroup 0`. -/
theorem orderOf_simple_mul_simple_eq_zero :
    orderOf ((CoxeterMatrix.universal (Fin 3)).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.universal (Fin 3)).toCoxeterSystem.simple 1) = 0 := by
  set cs := (CoxeterMatrix.universal (Fin 3)).toCoxeterSystem
  let f : Fin 3 → DihedralGroup 0 := fun i => sr ((i : ℕ) : ZMod 0)
  have hf : (CoxeterMatrix.universal (Fin 3)).IsLiftable f := by
    intro i j
    show (f i * f j) ^ (if i = j then 1 else 0) = 1
    split_ifs with h
    · rw [h, pow_one, sr_mul_self]
    · rw [pow_zero]
  have hmap : cs.lift ⟨f, hf⟩ (cs.simple 0 * cs.simple 1) = r 1 := by
    rw [map_mul, cs.lift_apply_simple hf, cs.lift_apply_simple hf]
    simp [f, sr_mul_sr]
  have := orderOf_map_dvd (cs.lift ⟨f, hf⟩) (cs.simple 0 * cs.simple 1)
  rw [hmap, orderOf_r_one] at this
  exact zero_dvd_iff.mp this

end UniversalCoxeterGroup

namespace CoxeterSystem

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- The first alternating words: `s(0) = e`, `s(1) = s`, `s(2) = sr`, `s(3) = srs`, `r(1) = r`,
`r(2) = rs`, with `s = cs.simple 0` and `r = cs.simple 1`. -/
theorem alternatingS_alternatingR_small :
    cs.alternatingS 0 = 1 ∧ cs.alternatingS 1 = cs.simple 0 ∧
      cs.alternatingS 2 = cs.simple 0 * cs.simple 1 ∧
      cs.alternatingS 3 = cs.simple 0 * cs.simple 1 * cs.simple 0 ∧
      cs.alternatingR 1 = cs.simple 1 ∧ cs.alternatingR 2 = cs.simple 1 * cs.simple 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show cs.wordProd [] = 1
    simp
  · show cs.wordProd [0] = cs.simple 0
    simp
  · show cs.wordProd [0, 1] = cs.simple 0 * cs.simple 1
    simp [wordProd]
  · show cs.wordProd [0, 1, 0] = cs.simple 0 * cs.simple 1 * cs.simple 0
    simp [wordProd, mul_assoc]
  · show cs.wordProd [1] = cs.simple 1
    simp
  · show cs.wordProd [1, 0] = cs.simple 1 * cs.simple 0
    simp [wordProd]

/-- The braid relation in `I₂(n)` in Libedinsky's notation: `s(n) = r(n)`. -/
theorem alternatingS_eq_alternatingR_dihedral (n : ℕ) (hn : 2 ≤ n) :
    (CoxeterMatrix.dihedral n hn).toCoxeterSystem.alternatingS n =
      (CoxeterMatrix.dihedral n hn).toCoxeterSystem.alternatingR n := by
  have h := (CoxeterMatrix.dihedral n hn).toCoxeterSystem.wordProd_braidWord_eq 1 0
  have h10 : (CoxeterMatrix.dihedral n hn) 1 0 = n := rfl
  have h01 : (CoxeterMatrix.dihedral n hn) 0 1 = n := rfl
  simp only [CoxeterSystem.braidWord, h10, h01] at h
  rw [alternatingS, alternatingR, wordProd_reverse, wordProd_reverse, h]

end CoxeterSystem
