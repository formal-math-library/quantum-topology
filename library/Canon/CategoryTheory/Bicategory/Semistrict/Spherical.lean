import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal

/-!
# The 2-spherical traces of a pivotal 2-category and spherical 2-categories

A 2-endomorphism of a 1-morphism of a pivotal 2-category has a back and a front 2-spherical
trace, which are 2-endomorphisms of the identity 1-morphism of the unit object.  The pivotal
2-category is spherical when the two traces agree on the 2-endomorphisms of identity
1-morphisms.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.backTrace`,
  `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.frontTrace`: the back and the front
  2-spherical trace.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.IsSpherical`: spherical 2-categories.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The fold `e_{A#}` of the dual object, as a 1-morphism from `A# ⊠ A` to `I` along
`A## = A`. -/
def evDual (A : B) : M.tensorObj (V.dualObj A) A ⟶ M.tensorUnit :=
  eqToHom (congrArg (M.tensorObj (V.dualObj A)) (V.dualObj_dualObj A).symm) ≫
    V.ev (V.dualObj A)

/-- The *back 2-spherical trace* `Tr_B(α)` of a 2-endomorphism `α` of a 1-morphism `f : A ⟶ X`
of a pivotal 2-category: the right planar trace of the 2-endomorphism `e_X ∘ (α ⊠ X#)` of the
1-morphism `e_X ∘ (f ⊠ X#)` from `A ⊠ X#` to the unit object `I`.  It is a 2-endomorphism of
the identity 1-morphism of `I`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.54
Convention: defined by the right planar trace, as in the source; that it is also the left planar trace of `(α ⊠ A#) ∘ i_{A#}` is a property of pivotal 2-categories (Proposition 2.2.9 of the source), not a part of this definition. -/
def backTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) : 𝟙 M.tensorUnit ⟶ 𝟙 M.tensorUnit :=
  P.rightTrace ((M.tensorRight (V.dualObj X)).map α ▷ V.ev X)

/-- The *front 2-spherical trace* `Tr_F(α)` of a 2-endomorphism `α` of a 1-morphism
`f : A ⟶ X` of a pivotal 2-category: the right planar trace of the 2-endomorphism
`e_{X#} ∘ (X# ⊠ α)` of the 1-morphism `e_{X#} ∘ (X# ⊠ f)` from `X# ⊠ A` to the unit object
`I`, where `e_{X#}` is the fold of the dual object `X#`, from `X# ⊠ X` to `I`.  It is a
2-endomorphism of the identity 1-morphism of `I`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.55
Convention: defined by the right planar trace, as in the source; that it is also the left planar trace of `(A# ⊠ α) ∘ i_A` is a property of pivotal 2-categories, not a part of this definition. -/
def frontTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) : 𝟙 M.tensorUnit ⟶ 𝟙 M.tensorUnit :=
  P.rightTrace ((M.tensorLeft (V.dualObj X)).map α ▷ V.evDual X)

/-- A pivotal 2-category is *spherical* when for every object `A` and every 2-endomorphism `α`
of the identity 1-morphism of `A` the front 2-spherical trace of `α` is equal to its back
2-spherical trace.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.55
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7 -/
def IsSpherical : Prop :=
  ∀ (A : B) (α : 𝟙 A ⟶ 𝟙 A), V.frontTrace α = V.backTrace α

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
