import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Characters of abelian groups with values in the nonzero complex numbers

The group `ℂˣ` contains the circle group, which contains a copy of `ℚ/ℤ`, an injective cogenerator
of abelian groups. Hence the homomorphisms `A → ℂˣ` separate the elements of an abelian group `A`
from the unit.

## Main results

* `CommGroup.exists_character_apply_ne_one`: for `a ≠ 1` in an abelian group `A` there is a
  homomorphism `χ : A → ℂˣ` with `χ a ≠ 1`.
* `CommGroup.exists_character_ne_one`: a nontrivial abelian group has a nontrivial character.
-/

namespace CommGroup

open Real in
/-- The homomorphism `ℚ → S¹`, `q ↦ exp (2 π i q)`, written additively. -/
noncomputable def ratToCircle : ℚ →+ Additive Circle where
  toFun q := Additive.ofMul (Circle.exp (2 * π * (q : ℝ)))
  map_zero' := by simp
  map_add' x y := by
    rw [← ofMul_mul, ← Circle.exp_add]
    push_cast
    ring_nf

/-- The kernel of `q ↦ exp (2 π i q)` on the rational numbers is the group of integers. -/
theorem ratToCircle_eq_zero_iff (q : ℚ) : ratToCircle q = 0 ↔ ∃ n : ℤ, q = n := by
  change Additive.ofMul (Circle.exp (2 * Real.pi * (q : ℝ))) = 0 ↔ _
  rw [ofMul_eq_zero, Circle.exp_eq_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h2 : (q : ℝ) = n := by
      have h3 : (2 * Real.pi) * (q : ℝ) = (2 * Real.pi) * n := by rw [hn]; ring
      exact mul_left_cancel₀ hpi h3
    exact_mod_cast h2
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The characters with values in `ℂˣ` separate the elements of an abelian group from the unit:
for `a ≠ 1` there is a homomorphism `χ : A → ℂˣ` with `χ a ≠ 1`. -/
theorem exists_character_apply_ne_one {A : Type*} [CommGroup A] {a : A} (ha : a ≠ 1) :
    ∃ χ : A →* ℂˣ, χ a ≠ 1 := by
  have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ ratToCircle.ker := by
    rintro x ⟨n, rfl⟩
    exact (ratToCircle_eq_zero_iff _).2 ⟨n, by simp⟩
  let j : AddCircle (1 : ℚ) →+ Additive Circle := QuotientAddGroup.lift _ ratToCircle hker
  have hj : ∀ x : AddCircle (1 : ℚ), j x = 0 → x = 0 := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      obtain ⟨n, rfl⟩ := (ratToCircle_eq_zero_iff q).1 hx
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp⟩
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (A := Additive A) (a := Additive.ofMul a) (fun h => ha (by simpa using h))
  refine ⟨Circle.toUnits.comp (MonoidHom.toAdditive.symm (j.comp c)), fun h => hc (hj _ ?_)⟩
  have h1 : MonoidHom.toAdditive.symm (j.comp c) a = 1 := by
    have h2 : ((Circle.toUnits (MonoidHom.toAdditive.symm (j.comp c) a) : ℂˣ) : ℂ) = 1 := by
      rw [← MonoidHom.comp_apply, h]
      rfl
    exact Circle.ext h2
  exact h1

/-- A nontrivial abelian group has a nontrivial homomorphism to `ℂˣ`. -/
theorem exists_character_ne_one (A : Type*) [CommGroup A] [Nontrivial A] :
    ∃ χ : A →* ℂˣ, χ ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨χ, hχ⟩ := exists_character_apply_ne_one ha
  exact ⟨χ, fun h => hχ (by rw [h]; rfl)⟩

end CommGroup
