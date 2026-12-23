import Canon.CategoryTheory.Monoidal.Center.Unitary

namespace SqrtDoubleWithoutDuals

open CategoryTheory MonoidalCategory

/-- The object `Bool` of the centre `Z₁(Type)`, with the half-braiding `Bool × U ≅ U × Bool`
given by the symmetry of the cartesian monoidal category of types.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
abbrev boolZ : Center Type := (Center.ofBraided Type).obj Bool

/-- Negation on `Bool`, as an endomorphism of `boolZ` in the centre.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
def notZ : boolZ ⟶ boolZ := (Center.ofBraided Type).map (TypeCat.ofHom not)

/-- The pair `(Bool, not)`: an object of `Z₁(Type)` with an endomorphism in `Z₁(Type)`.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
def boolNot : Endofunctor.Algebra (𝟭 (Center Type)) where
  a := boolZ
  str := notZ

/-- The declaration holds at this instance: `θ² = ν_X` for `θ = not` and `ν` the identity, so
`(Bool, not)` satisfies the square-root condition over `Type`.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
theorem sqrtProperty_boolNot : Center.sqrtProperty (Iso.refl (𝟭 (Center Type))) boolNot := by
  apply Center.ext
  ext b
  cases b <;> rfl

/-- The object of the square-root double `SqrtDouble ν`, `ν` the identity, over `Type`.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
def boolNotObj : Center.SqrtDouble (Iso.refl (𝟭 (Center Type))) :=
  ⟨boolNot, sqrtProperty_boolNot⟩

/-- The witness is not the trivial one: `θ = not` is not the identity of `Bool`.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
theorem boolNot_str_ne_id : boolNot.str ≠ 𝟙 boolZ := fun h => by
  have h' := congrArg (fun g : boolZ ⟶ boolZ => g.f true) h
  change (false : Bool) = true at h'
  exact Bool.false_ne_true h'

/-- The assumption of the source fails at this instance: no type `Y` is paired exactly with
`Bool` in the cartesian monoidal category of types (the zigzag would make every element of `Bool`
equal to one fixed element), so `Bool` has no left dual.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
theorem isEmpty_exactPairing_bool (Y : Type) : IsEmpty (ExactPairing Y Bool) := by
  refine ⟨fun P => ?_⟩
  have h := P.coevaluation_evaluation'
  have h1 := congrArg (fun g : Bool ⊗ 𝟙_ Type ⟶ 𝟙_ Type ⊗ Bool =>
    (g ((true, PUnit.unit) : Bool ⊗ 𝟙_ Type)).2) h
  have h2 := congrArg (fun g : Bool ⊗ 𝟙_ Type ⟶ 𝟙_ Type ⊗ Bool =>
    (g ((false, PUnit.unit) : Bool ⊗ 𝟙_ Type)).2) h
  simp at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- Hence the cartesian monoidal category of types is not left rigid.
See more: none printed.
Catalogue: qt-def-kassel-turaev-quantum-double-of-a-tensor-category. -/
theorem isEmpty_leftRigidCategory : IsEmpty (LeftRigidCategory Type) :=
  ⟨fun R => (isEmpty_exactPairing_bool (R.leftDual Bool).leftDual).false
    (R.leftDual Bool).exact⟩

end SqrtDoubleWithoutDuals
