import Canon.NumberTheory.DirichletCharacter.Conductor
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The primitive Dirichlet character modulo four

The character `χ₄` of Mathlib takes values in `ℤ`. Here are its order, its conductor and its Gauss
sum over the complex numbers.
-/

open Complex DirichletCharacter

namespace ComplementaryLemmas

/-- `χ₄` with complex values. -/
noncomputable def chiModFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chiModFour_apply (a : ZMod 4) : chiModFour a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

lemma chiModFour_two : chiModFour 2 = 0 := by
  rw [chiModFour_apply, show ZMod.χ₄ 2 = 0 by decide, Int.cast_zero]

lemma chiModFour_three : chiModFour 3 = -1 := by
  rw [chiModFour_apply, show ZMod.χ₄ 3 = -1 by decide, Int.cast_neg, Int.cast_one]

lemma chiModFour_inv : chiModFour⁻¹ = chiModFour :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv

lemma chiModFour_ne_one : chiModFour ≠ 1 := by
  intro h
  have h3 := chiModFour_three
  rw [h, MulChar.one_apply (show IsUnit (3 : ZMod 4) from ⟨⟨3, 3, by decide, by decide⟩, rfl⟩)]
    at h3
  norm_num at h3

lemma orderOf_chiModFour : orderOf chiModFour = 2 :=
  orderOf_eq_prime (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one chiModFour_ne_one

lemma conductor_chiModFour : chiModFour.conductor = 4 := by
  have h1 : chiModFour.conductor ≠ 1 := fun h =>
    chiModFour_ne_one (eq_one_iff_conductor_eq_one.mpr h)
  have h2 : ¬ chiModFour.conductor ∣ 2 := by
    intro hc
    have hf : chiModFour.FactorsThrough 2 :=
      (mem_conductorSet_iff_conductor_dvd chiModFour (by norm_num : 2 ∣ 4)).mpr hc
    have hk := (factorsThrough_iff_ker_unitsMap (χ := chiModFour) (by norm_num : 2 ∣ 4)).mp hf
      (MonoidHom.mem_ker.mpr (show ZMod.unitsMap (by norm_num : 2 ∣ 4)
        (⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) = 1 by decide))
    rw [MonoidHom.mem_ker] at hk
    have h3 : chiModFour ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) = 1 := by
      rw [← MulChar.coe_toUnitHom, hk, Units.val_one]
    rw [show (((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4)) = 3 from rfl,
      chiModFour_three] at h3
    norm_num at h3
  have hmem : chiModFour.conductor ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨conductor_dvd_level _, by norm_num⟩
  rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact (h1 h).elim
  · exact (h2 (by rw [h])).elim
  · exact h

lemma stdGaussSum_chiModFour : chiModFour.stdGaussSum = 2 * I := by
  have h1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
    have := ZMod.stdAddChar_coe (N := 4) 1
    simp only [Int.cast_one] at this
    rw [this]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
    rw [show (3 : ZMod 4) = 1 + 1 + 1 by decide, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, h1, ← I_pow_three]
    ring
  rw [stdGaussSum, gaussSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, h3]
  simp only [chiModFour_apply]
  rw [show ZMod.χ₄ (0 : ZMod 4) = 0 by decide, show ZMod.χ₄ (1 : ZMod 4) = 1 by decide,
    show ZMod.χ₄ (2 : ZMod 4) = 0 by decide, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
  push_cast
  ring

end ComplementaryLemmas
