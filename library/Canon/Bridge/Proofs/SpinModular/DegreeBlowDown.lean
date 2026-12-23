import Canon.Bridge.Proofs.SpinModular.Grading
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum

/-!
# The blow-down identity of a degree

In a graded modular category whose braiding classes have degree zero and twist `χ c`, a kinked
circle coloured by the Kirby colour of one degree `g` around a simple colour of degree `h` is
zero unless `g` solves the linking equation of the pair, and is then what the whole Kirby
colour gives.

## Main results

* `Canon.SpinModular.sum_degree_eq_card_inv_mul_sum`
* `Canon.SpinModular.add_self_eq_zero_of_twistScalar`
* `Canon.SpinModular.sum_degree_twist_qdim_mul_sMatrix`
* `Canon.SpinModular.sum_degree_inv_twist_qdim_mul_sMatrix`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Canon.SpinModular

open GrothendieckRing

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  {G : Type*} [AddCommGroup G] [Finite G] {deg : SimpleClass C → G}

open scoped Classical in
omit [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory ℂ C] in
/-- A sum over one degree as the average of the sums weighted by the characters. -/
theorem sum_degree_eq_card_inv_mul_sum [Fintype (AddChar G ℂ)]
    (g : G) (f : SimpleClass C → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s => deg s = g), f s =
      (Nat.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, (χ g)⁻¹ * ∑ s, χ (deg s) * f s := by
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ χ : AddChar G ℂ, (Nat.card G : ℂ)⁻¹ * ((χ g)⁻¹ * (χ (deg s) * f s)) =
      (Nat.card G : ℂ)⁻¹ * f s * ((χ g)⁻¹ * χ (deg s)) := fun χ => by ring
  simp only [h1, ← Finset.mul_sum, sum_char_inv_mul_char]
  split_ifs
  · field_simp [Nat.card_pos.ne']
  · simp

variable (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg) (J : AddChar G ℂ → SimpleClass C)
  (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (c : G) (hd : ∀ χ, deg (J χ) = 0)
  (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c)

include hS h hJ hd hθ

/-- The element giving the twists of the braiding classes has order at most two. -/
theorem add_self_eq_zero_of_twistScalar : c + c = 0 := by
  refine AddChar.forall_apply_eq_zero.1 fun χ => ?_
  have h1 := (hJ χ).twistScalar_mul hS h (hJ χ⁻¹) (hJ (χ * χ⁻¹))
  rw [hd, AddChar.map_zero_eq_one, mul_one, hθ, hθ, hθ] at h1
  have h2 := hθ χ⁻¹
  rw [((hJ χ).qdim_mul_eq_one_aux hS (hJ χ⁻¹) (mul_inv_cancel χ)).1, twistScalar_dualClass,
    hθ] at h2
  rw [mul_inv_cancel, AddChar.one_apply, ← h2, ← AddChar.map_add_eq_mul] at h1
  exact h1.symm

open scoped Classical in
/-- **Blowing down a positive circle of one degree.** -/
theorem sum_degree_twist_qdim_mul_sMatrix (g : G) (Y : SimpleClass C) :
    ∑ s ∈ Finset.univ.filter (fun s => deg s = g),
        twistScalar ℂ s.rep * qdim ℂ s.rep * sMatrix ℂ C s Y =
      if g + deg Y = c then (twistScalar ℂ Y.rep)⁻¹ * qdim ℂ Y.rep * gaussSum ℂ C else 0 := by
  cases nonempty_fintype (AddChar G ℂ)
  have key : ∀ χ : AddChar G ℂ,
      ∑ s, χ (deg s) * (twistScalar ℂ s.rep * qdim ℂ s.rep * sMatrix ℂ C s Y) =
        χ (-(c + deg Y)) * ((twistScalar ℂ Y.rep)⁻¹ * qdim ℂ Y.rep * gaussSum ℂ C) := by
    intro χ
    have hi := (hJ χ).isInvertibleObject hS h
    have hsum : ∑ t, twistScalar ℂ t.rep * qdim ℂ t.rep * sMatrix ℂ C t Y =
        (twistScalar ℂ Y.rep)⁻¹ * qdim ℂ Y.rep * gaussSum ℂ C := by
      rw [← sum_twist_qdim_mul_hopfLinkScalar]
      exact Finset.sum_congr (by ext; simp) fun X _ => rfl
    rw [← hsum]
    conv_rhs => rw [← (Equiv.ofBijective _ (bijective_shiftClass hi)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hY : sMatrix ℂ C (shiftClass hi s) Y =
        qdim ℂ (J χ).rep * χ (deg Y) * sMatrix ℂ C s Y := by
      have h1 := sMatrix_mul_eq_sum (k := ℂ) Y (J χ) s
      simp only [multiplicity_invertible_tensor hi, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      rw [sMatrix_comm Y (J χ), sMatrix_comm Y s, hJ χ Y] at h1
      refine mul_left_cancel₀ (qdim_simple_ne_zero (k := ℂ) Y.rep) ?_
      rw [sMatrix_comm _ Y, ← h1]
      ring
    simp only [Equiv.ofBijective_apply]
    rw [(hJ χ).twistScalar_shiftClass hi, qdim_shiftClass, hY, hθ, AddChar.map_neg_eq_inv,
      AddChar.map_add_eq_mul]
    have h2 : (χ c * χ (deg Y))⁻¹ * (χ c * χ (deg Y)) = 1 := by
      rw [← AddChar.map_add_eq_mul]
      exact inv_mul_cancel₀ (IsUnit.map χ.toMonoidHom (Group.isUnit _)).ne_zero
    linear_combination -(twistScalar ℂ s.rep * qdim ℂ s.rep * sMatrix ℂ C s Y *
      χ (deg s) * qdim ℂ (J χ).rep ^ 2) * h2 -
      (twistScalar ℂ s.rep * qdim ℂ s.rep * sMatrix ℂ C s Y * χ (deg s)) * (hJ χ).qdim_sq hS h
  rw [sum_degree_eq_card_inv_mul_sum g]
  simp only [key, fun χ : AddChar G ℂ => (mul_assoc (χ g)⁻¹ (χ (-(c + deg Y)))
    ((twistScalar ℂ Y.rep)⁻¹ * qdim ℂ Y.rep * gaussSum ℂ C)).symm, ← Finset.sum_mul,
    sum_char_inv_mul_char]
  have hc := add_self_eq_zero_of_twistScalar hS h J hJ c hd hθ
  have hiff : (-(c + deg Y) = g) ↔ g + deg Y = c := by
    rw [neg_add, neg_eq_of_add_eq_zero_right hc]
    constructor
    · rintro rfl
      abel
    · rintro rfl
      abel
  by_cases hg : g + deg Y = c
  · rw [if_pos (hiff.2 hg), if_pos hg]
    field_simp [Nat.card_pos.ne']
  · rw [if_neg (mt hiff.1 hg), if_neg hg]
    simp

open scoped Classical in
/-- **Blowing down a negative circle of one degree.** -/
theorem sum_degree_inv_twist_qdim_mul_sMatrix (g : G)
    (Y : SimpleClass C) :
    ∑ s ∈ Finset.univ.filter (fun s => deg s = g),
        (twistScalar ℂ s.rep)⁻¹ * qdim ℂ s.rep * sMatrix ℂ C s Y =
      if deg Y + c = g then twistScalar ℂ Y.rep * qdim ℂ Y.rep * gaussSumInv ℂ C else 0 := by
  cases nonempty_fintype (AddChar G ℂ)
  have key : ∀ χ : AddChar G ℂ,
      ∑ s, χ (deg s) * ((twistScalar ℂ s.rep)⁻¹ * qdim ℂ s.rep * sMatrix ℂ C s Y) =
        χ (deg Y + c) * (twistScalar ℂ Y.rep * qdim ℂ Y.rep * gaussSumInv ℂ C) := by
    intro χ
    have hi := (hJ χ⁻¹).isInvertibleObject hS h
    have hsum : ∑ t, (twistScalar ℂ t.rep)⁻¹ * qdim ℂ t.rep * sMatrix ℂ C t Y =
        twistScalar ℂ Y.rep * qdim ℂ Y.rep * gaussSumInv ℂ C := by
      rw [mul_comm _ (gaussSumInv ℂ C), ← sum_sMatrix_mul_inv_twist_qdim hS Y]
      exact Finset.sum_congr (by ext; simp) fun X _ => by rw [sMatrix_comm X Y]; ring
    rw [← hsum]
    conv_rhs => rw [← (Equiv.ofBijective _ (bijective_shiftClass hi)).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hY : sMatrix ℂ C (shiftClass hi s) Y =
        qdim ℂ (J χ⁻¹).rep * (χ (deg Y))⁻¹ * sMatrix ℂ C s Y := by
      have h1 := sMatrix_mul_eq_sum (k := ℂ) Y (J χ⁻¹) s
      simp only [multiplicity_invertible_tensor hi, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      rw [sMatrix_comm Y (J χ⁻¹), sMatrix_comm Y s, hJ χ⁻¹ Y, AddChar.inv_apply'] at h1
      refine mul_left_cancel₀ (qdim_simple_ne_zero (k := ℂ) Y.rep) ?_
      rw [sMatrix_comm _ Y, ← h1]
      ring
    simp only [Equiv.ofBijective_apply]
    rw [(hJ χ⁻¹).twistScalar_shiftClass hi, qdim_shiftClass, hY, hθ, AddChar.inv_apply',
      AddChar.inv_apply', AddChar.map_add_eq_mul]
    have h2 : ∀ a : G, χ a ≠ 0 := fun a => (IsUnit.map χ.toMonoidHom (Group.isUnit _)).ne_zero
    have := h2 c
    have := h2 (deg Y)
    have := h2 (deg s)
    have h3 : χ c * χ c = 1 := by
      rw [← AddChar.map_add_eq_mul, add_self_eq_zero_of_twistScalar hS h J hJ c hd hθ,
        AddChar.map_zero_eq_one]
    field_simp
    linear_combination -((twistScalar ℂ s.rep)⁻¹ * qdim ℂ s.rep * sMatrix ℂ C s Y *
      qdim ℂ (J χ⁻¹).rep ^ 2) * h3 -
      ((twistScalar ℂ s.rep)⁻¹ * qdim ℂ s.rep * sMatrix ℂ C s Y) * (hJ χ⁻¹).qdim_sq hS h
  rw [sum_degree_eq_card_inv_mul_sum g]
  simp only [key, fun χ : AddChar G ℂ => (mul_assoc (χ g)⁻¹ (χ (deg Y + c))
    (twistScalar ℂ Y.rep * qdim ℂ Y.rep * gaussSumInv ℂ C)).symm, ← Finset.sum_mul,
    sum_char_inv_mul_char]
  by_cases hg : deg Y + c = g
  · rw [if_pos hg, if_pos hg]
    field_simp [Nat.card_pos.ne']
  · rw [if_neg hg, if_neg hg]
    simp

end Canon.SpinModular
