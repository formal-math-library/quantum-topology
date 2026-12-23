import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Field.Rat

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.CocharacterWidening

/-- The identity cocharacter `t ↦ t` of `𝔾_m` over the ring `ℤ`, an element of `X_*(𝔾_m)`.
See more: getz-hahn, Definition 2.27.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
def idCocharacterInt : Cocharacter (multiplicativeGroup.{0} ℤ) :=
  𝟙 _

/-- At the `ℤ`-algebra `ℤ`, the identity cocharacter sends the unit `-1` to `-1`.
See more: getz-hahn, Definition 2.27.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem idCocharacterInt_app_neg_one :
    (idCocharacterInt.app (CommAlgCat.of ℤ ℤ)).hom (-1 : ℤˣ) = (-1 : ℤˣ) :=
  rfl

/-- The identity cocharacter over `ℤ` is not trivial: its value at `-1 ∈ ℤˣ` is not `1`.
See more: getz-hahn, Definition 2.27.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem idCocharacterInt_ne_one :
    (idCocharacterInt.app (CommAlgCat.of ℤ ℤ)).hom (-1 : ℤˣ) ≠ (1 : ℤˣ) := by
  rw [idCocharacterInt_app_neg_one]
  intro h
  have h' : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h
  norm_num at h'

/-- The assumption that is dropped fails at this instance: the base ring `ℤ` is not a field.
See more: getz-hahn, §2.5, prose.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

/-- An instance inside the source's case: over the field `ℚ` there is a cocharacter of `𝔾_m` (the
proof gives the identity), and
`ℚ` is a field.
See more: getz-hahn, Definition 2.27.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem exists_cocharacter_rat :
    IsField ℚ ∧ Nonempty (Cocharacter (multiplicativeGroup.{0} ℚ)) :=
  ⟨Field.toIsField ℚ, ⟨𝟙 _⟩⟩

end AlgebraicGeometry.AffineGroupScheme.CocharacterWidening
