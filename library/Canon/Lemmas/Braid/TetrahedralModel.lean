import Canon.Lemmas.Braid.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

/-!
# Two homomorphisms from small braid groups to the symmetric group on four points

The permutation of a braid and its exponent sum do not separate the conjugate of `σ 0` by `σ 1`
from the conjugate of `σ 1` by `σ 0`, which is its mirror image. The two three-cycles
`(1 2 3)` and `(0 1 3)` of the symmetric group on four points satisfy the braid relation, so
they define a homomorphism `Braid.BraidGroup.threeToPerm` from the braid group on three strands;
sending the third generator to the first three-cycle again gives a homomorphism
`Braid.BraidGroup.fourToPerm` from the braid group on four strands. These finite models are
fine enough to show, by evaluation, that

* the conjugates `σ 1 * σ 0 * (σ 1)⁻¹` and `σ 0 * σ 1 * (σ 0)⁻¹` on three strands are
  distinct;
* the square of `σ 1` does not commute with `σ 0` on three strands;
* the conjugates `σ 1 * σ 0 * (σ 1)⁻¹` and `σ 2 * σ 1 * (σ 2)⁻¹` on four strands do not
  commute.
-/

namespace Braid

namespace BraidGroup

/-- The three-cycles `(1 2 3)` and `(0 1 3)` of the symmetric group on four points, as the
images of the two generators of the braid group on three strands. -/
def threeCycles : Fin (3 - 1) → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3]

/-- The homomorphism from the braid group on three strands to the symmetric group on four
points that sends `σ 0` to the three-cycle `(1 2 3)` and `σ 1` to the three-cycle `(0 1 3)`. -/
def threeToPerm : BraidGroup 3 →* Equiv.Perm (Fin 4) :=
  lift threeCycles (by decide) (by decide)

/-- The value of `threeToPerm` on a generator. -/
@[simp]
theorem threeToPerm_σ (i : Fin (3 - 1)) : threeToPerm (σ i) = threeCycles i :=
  lift_σ _ _ _ i

/-- The images of the three generators of the braid group on four strands: the three-cycles
`(1 2 3)`, `(0 1 3)` and `(1 2 3)` again. -/
def fourCycles : Fin (4 - 1) → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.swap 1 2 * Equiv.swap 2 3]

/-- The homomorphism from the braid group on four strands to the symmetric group on four points
that sends `σ 0` and `σ 2` to the three-cycle `(1 2 3)` and `σ 1` to the three-cycle
`(0 1 3)`. -/
def fourToPerm : BraidGroup 4 →* Equiv.Perm (Fin 4) :=
  lift fourCycles (by decide) (by decide)

/-- The value of `fourToPerm` on a generator. -/
@[simp]
theorem fourToPerm_σ (i : Fin (4 - 1)) : fourToPerm (σ i) = fourCycles i :=
  lift_σ _ _ _ i

/-- On three strands the conjugate of `σ 0` by `σ 1` differs from the conjugate of `σ 1` by
`σ 0`. -/
theorem σ_one_conj_ne_σ_zero_conj :
    (σ 1 * σ 0 * (σ 1)⁻¹ : BraidGroup 3) ≠ σ 0 * σ 1 * (σ 0)⁻¹ := by
  intro h
  have h1 := congrArg threeToPerm h
  simp only [map_mul, map_inv, threeToPerm_σ] at h1
  revert h1
  decide

/-- On three strands the square of `σ 1` does not commute with `σ 0`. -/
theorem σ_one_sq_mul_σ_zero_ne : (σ 1 ^ 2 * σ 0 : BraidGroup 3) ≠ σ 0 * σ 1 ^ 2 := by
  intro h
  have h1 := congrArg threeToPerm h
  simp only [map_mul, map_pow, threeToPerm_σ] at h1
  revert h1
  decide

/-- On four strands the conjugate of `σ 0` by `σ 1` and the conjugate of `σ 1` by `σ 2` do not
commute. -/
theorem σ_one_conj_mul_σ_two_conj_ne :
    (σ 1 * σ 0 * (σ 1)⁻¹ * (σ 2 * σ 1 * (σ 2)⁻¹) : BraidGroup 4) ≠
      σ 2 * σ 1 * (σ 2)⁻¹ * (σ 1 * σ 0 * (σ 1)⁻¹) := by
  intro h
  have h1 := congrArg fourToPerm h
  simp only [map_mul, map_inv, fourToPerm_σ] at h1
  revert h1
  decide

end BraidGroup

end Braid
