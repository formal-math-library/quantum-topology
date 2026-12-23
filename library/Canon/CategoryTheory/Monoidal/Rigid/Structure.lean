import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Rigid structures on monoidal categories, after Baez and Dolan

A rigid structure on a monoidal category chooses for every object `x` a dual `x*`, a unit
`1 ⟶ x ⊗ x*` and a counit `x* ⊗ x ⟶ 1` subject to the two triangle identities. Baez and Dolan ask
for one more thing when the category is symmetric: `x** = x`, and the morphism `x ⟶ x**` built
from the symmetry, the unit of `x*` and the counit of `x` is the identity.

## Main definitions

* `CategoryTheory.MonoidalCategory.RigidStructure C σ`: the rigid structures on the monoidal
  category `C`, where `σ` is `none` when `C` is read as a bare monoidal category and `some s`
  when it is read as a symmetric monoidal category with symmetry `s`.

Without a symmetry this is the data of Mathlib's `RightRigidCategory`: an `ExactPairing x (x*)`
for every object `x`.
-/

universe v u

namespace CategoryTheory

namespace MonoidalCategory

/-- A **rigid structure** on a monoidal category `C` that may carry a symmetry: `σ = none` for
`C` as a bare monoidal category, and `σ = some s` for `C` as a symmetric monoidal category with
symmetry `s`.

Every object `x` comes with an object `dual x`, a morphism `unit x : 𝟙_ C ⟶ x ⊗ dual x` and a
morphism `counit x : dual x ⊗ x ⟶ 𝟙_ C`, such that

* `x ⟶ 𝟙_ C ⊗ x ⟶ (x ⊗ dual x) ⊗ x ⟶ x ⊗ (dual x ⊗ x) ⟶ x ⊗ 𝟙_ C ⟶ x` is the identity, and
* `dual x ⟶ dual x ⊗ 𝟙_ C ⟶ dual x ⊗ (x ⊗ dual x) ⟶ (dual x ⊗ x) ⊗ dual x ⟶ 𝟙_ C ⊗ dual x ⟶ dual x`
  is the identity,

where the arrows are unitors, associators, and the unit and counit of `x` tensored with
identities. When `σ = some s`, moreover `dual (dual x) = x` as objects, and the composite
`x ⟶ x ⊗ 𝟙_ C ⟶ x ⊗ (dual x ⊗ dual (dual x)) ⟶ (x ⊗ dual x) ⊗ dual (dual x) ⟶
(dual x ⊗ x) ⊗ dual (dual x) ⟶ 𝟙_ C ⊗ dual (dual x) ⟶ dual (dual x)`, built from the unit of
`dual x`, the symmetry `s` at `x` and `dual x`, and the counit of `x`, is the identity of `x`
carried along that equality of objects.

Convention: the counit goes from `dual x ⊗ x`, as the triangle identities need; so `dual x` is a
right dual of `x` in Mathlib's sense. The last two conditions are empty when `σ = none`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.4
See more: baez-dolan-higher-dimensional-algebra-tqft p.5 -/
structure RigidStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (σ : Option (SymmetricCategory C)) where
  /-- The dual `x*` of an object `x`. -/
  dual (x : C) : C
  /-- The unit `i_x : 1 ⟶ x ⊗ x*`. -/
  unit (x : C) : 𝟙_ C ⟶ x ⊗ dual x
  /-- The counit `e_x : x* ⊗ x ⟶ 1`. -/
  counit (x : C) : dual x ⊗ x ⟶ 𝟙_ C
  /-- The first triangle identity: the zigzag on `x` is the identity. -/
  triangle_left (x : C) :
    (λ_ x).inv ≫ unit x ▷ x ≫ (α_ x (dual x) x).hom ≫ x ◁ counit x ≫ (ρ_ x).hom = 𝟙 x
  /-- The second triangle identity: the zigzag on `x*` is the identity. -/
  triangle_right (x : C) :
    (ρ_ (dual x)).inv ≫ dual x ◁ unit x ≫ (α_ (dual x) x (dual x)).inv ≫
      counit x ▷ dual x ≫ (λ_ (dual x)).hom = 𝟙 (dual x)
  /-- In the symmetric case the double dual of `x` is `x` itself. -/
  dual_dual (s : SymmetricCategory C) (hs : σ = some s) (x : C) : dual (dual x) = x
  /-- In the symmetric case the morphism `x ⟶ x**` induced by the symmetry is the identity. -/
  toDualDual_eq (s : SymmetricCategory C) (hs : σ = some s) (x : C) :
    (ρ_ x).inv ≫ x ◁ unit (dual x) ≫ (α_ x (dual x) (dual (dual x))).inv ≫
      (s.braiding x (dual x)).hom ▷ dual (dual x) ≫ counit x ▷ dual (dual x) ≫
        (λ_ (dual (dual x))).hom = eqToHom (dual_dual s hs x).symm

end MonoidalCategory

end CategoryTheory
