import Canon.CategoryTheory.Monoidal.UnitConstraint
import Canon.CategoryTheory.Monoidal.UnitObject.Sanity
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the unit constraints of a monoidal category

* The components are Mathlib's unitors.
* The two equations that define the unit constraints from the unit object `(1, ι)` hold, with
  `ι` the unit constraint at `1`, and each of them has only one solution; both are also stated
  for the unit object `UnitObject.ofMonoidal C` of the tensor product bifunctor.
* For any unit object of a bifunctor with an associativity constraint, each of the two equations
  has exactly one solution.
* The components at `1` agree with each other; the triangle identity; the values on types.
-/

namespace CategoryTheory.MonoidalCategory.UnitConstraintSanity

open scoped CategoryTheory.Prod

universe v u

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The components of the left unit constraint are the left unitors. -/
theorem leftUnitConstraint_hom_app (X : C) : (leftUnitConstraint C).hom.app X = (λ_ X).hom :=
  rfl

/-- The components of the right unit constraint are the right unitors. -/
theorem rightUnitConstraint_hom_app (X : C) : (rightUnitConstraint C).hom.app X = (ρ_ X).hom :=
  rfl

/-- The equation that defines `l_X`: `id_1 ⊗ l_X = (ι ⊗ id_X) ∘ a⁻¹_{1,1,X}`, where `ι` is the
unit constraint at `1`. -/
theorem whiskerLeft_leftUnitConstraint (X : C) :
    𝟙_ C ◁ (leftUnitConstraint C).hom.app X =
      (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (leftUnitConstraint C).hom.app (𝟙_ C) ▷ X := by
  rw [leftUnitConstraint_hom_app, leftUnitConstraint_hom_app]
  monoidal

/-- The equation that defines `r_X`: `r_X ⊗ id_1 = (id_X ⊗ ι) ∘ a_{X,1,1}`, where `ι` is the
unit constraint at `1`. -/
theorem rightUnitConstraint_whiskerRight (X : C) :
    (rightUnitConstraint C).hom.app X ▷ 𝟙_ C =
      (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (leftUnitConstraint C).hom.app (𝟙_ C) := by
  rw [rightUnitConstraint_hom_app, leftUnitConstraint_hom_app]
  monoidal

/-- The equation for `l_X` has no other solution: tensoring with `1` on the left is faithful. -/
theorem eq_leftUnitConstraint_of_whiskerLeft {X : C} (f : 𝟙_ C ⊗ X ⟶ X)
    (h : 𝟙_ C ◁ f = (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (leftUnitConstraint C).hom.app (𝟙_ C) ▷ X) :
    f = (leftUnitConstraint C).hom.app X := by
  have h' : 𝟙_ C ◁ f = 𝟙_ C ◁ (leftUnitConstraint C).hom.app X :=
    h.trans (whiskerLeft_leftUnitConstraint C X).symm
  rw [← cancel_epi (λ_ (𝟙_ C ⊗ X)).hom, ← leftUnitor_naturality, h', leftUnitor_naturality]
  rfl

/-- The equation for `r_X` has no other solution: tensoring with `1` on the right is faithful. -/
theorem eq_rightUnitConstraint_of_whiskerRight {X : C} (f : X ⊗ 𝟙_ C ⟶ X)
    (h : f ▷ 𝟙_ C = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (leftUnitConstraint C).hom.app (𝟙_ C)) :
    f = (rightUnitConstraint C).hom.app X := by
  have h' : f ▷ 𝟙_ C = (rightUnitConstraint C).hom.app X ▷ 𝟙_ C :=
    h.trans (rightUnitConstraint_whiskerRight C X).symm
  rw [← cancel_epi (ρ_ (X ⊗ 𝟙_ C)).hom, ← rightUnitor_naturality, h', rightUnitor_naturality]
  rfl

/-- The two unit constraints have the same component at `1`. -/
theorem leftUnitConstraint_unit_eq_rightUnitConstraint_unit :
    (leftUnitConstraint C).hom.app (𝟙_ C) = (rightUnitConstraint C).hom.app (𝟙_ C) :=
  unitors_equal

/-- The triangle identity: `(id_X ⊗ l_Y) ∘ a_{X,1,Y} = r_X ⊗ id_Y`. -/
theorem associator_whiskerLeft_leftUnitConstraint (X Y : C) :
    (α_ X (𝟙_ C) Y).hom ≫ X ◁ (leftUnitConstraint C).hom.app Y =
      (rightUnitConstraint C).hom.app X ▷ Y :=
  triangle X Y

/-- The equation for `l_X` in terms of the unit object `(1, ι)` of the tensor product bifunctor
and of the associativity constraint as a natural isomorphism on triples. -/
theorem tensor_map_leftUnitConstraint (X : C) :
    (tensor C).map (𝟙 (UnitObject.ofMonoidal C).obj ×ₘ (leftUnitConstraint C).hom.app X) =
      (UnitObject.assocIso C).inv.app (((UnitObject.ofMonoidal C).obj,
          (UnitObject.ofMonoidal C).obj), X) ≫
        (tensor C).map ((UnitObject.ofMonoidal C).ι.hom ×ₘ 𝟙 X) := by
  change 𝟙 (𝟙_ C) ⊗ₘ (λ_ X).hom = (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 X)
  rw [id_tensorHom, tensorHom_id]
  exact whiskerLeft_leftUnitConstraint C X

/-- The equation for `r_X` in terms of the unit object `(1, ι)` of the tensor product bifunctor
and of the associativity constraint as a natural isomorphism on triples. -/
theorem tensor_map_rightUnitConstraint (X : C) :
    (tensor C).map ((rightUnitConstraint C).hom.app X ×ₘ 𝟙 (UnitObject.ofMonoidal C).obj) =
      (UnitObject.assocIso C).hom.app ((X, (UnitObject.ofMonoidal C).obj),
          (UnitObject.ofMonoidal C).obj) ≫
        (tensor C).map (𝟙 X ×ₘ (UnitObject.ofMonoidal C).ι.hom) := by
  change (ρ_ X).hom ⊗ₘ 𝟙 (𝟙_ C) = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 X ⊗ₘ (λ_ (𝟙_ C)).hom)
  rw [id_tensorHom, tensorHom_id]
  exact rightUnitConstraint_whiskerRight C X

end Monoidal

section UnitObject

variable {C : Type u} [Category.{v} C] {tensor : C × C ⥤ C}
  {a : tensor.prod (𝟭 C) ⋙ tensor ≅ prod.associator C C C ⋙ (𝟭 C).prod tensor ⋙ tensor}

/-- For every unit object `(1, ι)` of a bifunctor with an associativity constraint, the equation
`id_1 ⊗ l = (ι ⊗ id_X) ∘ a⁻¹_{1,1,X}` has exactly one solution `l : 1 ⊗ X ⟶ X`. -/
theorem existsUnique_left (U : UnitObject tensor a) (X : C) :
    ∃! l : tensor.obj (U.obj, X) ⟶ X,
      tensor.map (𝟙 U.obj ×ₘ l) =
        a.inv.app ((U.obj, U.obj), X) ≫ tensor.map (U.ι.hom ×ₘ 𝟙 X) := by
  have := U.isEquivalence_tensorLeft
  refine ⟨(Prod.sectR U.obj C ⋙ tensor).preimage
    (a.inv.app ((U.obj, U.obj), X) ≫ tensor.map (U.ι.hom ×ₘ 𝟙 X)),
    (Prod.sectR U.obj C ⋙ tensor).map_preimage _, fun l hl => ?_⟩
  exact (Prod.sectR U.obj C ⋙ tensor).map_injective
    (hl.trans ((Prod.sectR U.obj C ⋙ tensor).map_preimage _).symm)

/-- For every unit object `(1, ι)` of a bifunctor with an associativity constraint, the equation
`r ⊗ id_1 = (id_X ⊗ ι) ∘ a_{X,1,1}` has exactly one solution `r : X ⊗ 1 ⟶ X`. -/
theorem existsUnique_right (U : UnitObject tensor a) (X : C) :
    ∃! r : tensor.obj (X, U.obj) ⟶ X,
      tensor.map (r ×ₘ 𝟙 U.obj) =
        a.hom.app ((X, U.obj), U.obj) ≫ tensor.map (𝟙 X ×ₘ U.ι.hom) := by
  have := U.isEquivalence_tensorRight
  refine ⟨(Prod.sectL C U.obj ⋙ tensor).preimage
    (a.hom.app ((X, U.obj), U.obj) ≫ tensor.map (𝟙 X ×ₘ U.ι.hom)),
    (Prod.sectL C U.obj ⋙ tensor).map_preimage _, fun r hr => ?_⟩
  exact (Prod.sectL C U.obj ⋙ tensor).map_injective
    (hr.trans ((Prod.sectL C U.obj ⋙ tensor).map_preimage _).symm)

end UnitObject

section Types

/-- Value: on types with the product, `l_X` forgets the point of the one-point type. -/
theorem leftUnitConstraint_types_apply (X : Type u) (x : X) :
    (leftUnitConstraint (Type u)).hom.app X (PUnit.unit, x) = x :=
  rfl

/-- Value: on types with the product, `r_X` forgets the point of the one-point type. -/
theorem rightUnitConstraint_types_apply (X : Type u) (x : X) :
    (rightUnitConstraint (Type u)).hom.app X (x, PUnit.unit) = x :=
  rfl

/-- The two unit constraints are different data: on `Bool`, `l` reads the second entry of a pair
and `r` the first. -/
theorem leftUnitConstraint_types_bool :
    (leftUnitConstraint Type).hom.app Bool (PUnit.unit, true) = true ∧
      (rightUnitConstraint Type).hom.app Bool (false, PUnit.unit) = false :=
  ⟨rfl, rfl⟩

end Types

end CategoryTheory.MonoidalCategory.UnitConstraintSanity
