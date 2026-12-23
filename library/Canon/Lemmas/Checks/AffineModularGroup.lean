import Canon.Lemmas.Checks.AffineSl2.ModularRelation

/-!
# The modular group acts on the characters of affine `sl₂`

Kirillov and Ostrik normalise the twists of a modular category by a number `ζ` so that the
matrices `s` and `t` satisfy the relations `(s t)³ = s²` and `s⁴ = 1` of the modular group. For
affine `sl₂` the relations fix the number `ζ` up to a cube root of unity.
-/

namespace Checks.AffineModularGroup

open _root_.AffineSl2 Checks.AffineSl2

/-- **The matrices of affine `sl₂` satisfy the relations of the modular group.** -/
theorem modular_relations (k : ℕ) :
    (sMatrix k * tMatrix k) ^ 3 = sMatrix k ^ 2 ∧ sMatrix k ^ 4 = 1 :=
  ⟨sMatrix_mul_tMatrix_pow_three k, by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sMatrix_pow_two, one_pow]⟩

/-- **The constant in `T`** is determined by the relations up to a cube root of unity: a multiple of
`T` satisfies them only if the cube of the factor is `1`. -/
theorem smul_tMatrix_iff (k : ℕ) (z : ℂ) :
    (sMatrix k * (z • tMatrix k)) ^ 3 = sMatrix k ^ 2 ↔ z ^ 3 = 1 := by
  rw [mul_smul_comm, smul_pow, (modular_relations k).1, sMatrix_pow_two]
  constructor
  · intro h
    simpa using congrFun (congrFun h 0) 0
  · intro h
    rw [h, one_smul]

end Checks.AffineModularGroup
