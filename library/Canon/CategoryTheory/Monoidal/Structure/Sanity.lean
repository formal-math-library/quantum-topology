import Canon.CategoryTheory.Monoidal.Structure
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Int.Units

/-!
# Tests for `CategoryTheory.MonoidalStructure`
-/

namespace CategoryTheory.MonoidalStructure

open CategoryTheory MonoidalCategory

universe v u v₁ u₁

variable {C : Type u} [Category.{v} C]

/-- The Mathlib monoidal category given by a monoidal structure: `X ⊗ Y` is the value of the
tensor bifunctor at `(X, Y)`, and the constraints are the components of the natural
isomorphisms. -/
abbrev toMonoidalCategory (M : MonoidalStructure C) : MonoidalCategory C :=
  letI : MonoidalCategoryStruct C :=
    { tensorObj := fun X Y => M.tensor.obj (X, Y)
      whiskerLeft := fun X _ _ f => M.tensor.map (Prod.mkHom (𝟙 X) f)
      whiskerRight := fun f Y => M.tensor.map (Prod.mkHom f (𝟙 Y))
      tensorHom := fun f g => M.tensor.map (Prod.mkHom f g)
      tensorUnit := M.unit
      associator := fun X Y Z => M.associator.app (X, Y, Z)
      leftUnitor := fun X => M.leftUnitor.app X
      rightUnitor := fun X => M.rightUnitor.app X }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => M.tensor.map_id (X₁, X₂))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      (M.tensor.map_comp (Prod.mkHom f₁ f₂) (Prod.mkHom g₁ g₂)).symm)
    (associator_naturality := fun f₁ f₂ f₃ =>
      M.associator.hom.naturality (Prod.mkHom f₁ (Prod.mkHom f₂ f₃)))
    (leftUnitor_naturality := fun f => M.leftUnitor.hom.naturality f)
    (rightUnitor_naturality := fun f => M.rightUnitor.hom.naturality f)
    (pentagon := fun W X Y Z => (M.pentagon W X Y Z).symm)
    (triangle := fun X Y => M.triangle X Y)

/-- The monoidal structure given by a Mathlib monoidal category. -/
def ofMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MonoidalStructure C where
  tensor := MonoidalCategory.tensor C
  associator := NatIso.ofComponents (fun X => α_ X.1 X.2.1 X.2.2)
    (fun f => associator_naturality f.1 f.2.1 f.2.2)
  unit := 𝟙_ C
  leftUnitor := NatIso.ofComponents (fun X => λ_ X) (fun {X Y} f => by
    show (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f
    rw [id_tensorHom]
    exact leftUnitor_naturality f)
  rightUnitor := NatIso.ofComponents (fun X => ρ_ X) (fun {X Y} f => by
    show (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f
    rw [tensorHom_id]
    exact rightUnitor_naturality f)
  pentagon W X Y Z := by
    show (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom =
      ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom)
    rw [tensorHom_id, id_tensorHom]
    exact (MonoidalCategory.pentagon W X Y Z).symm
  triangle X Y := by
    show (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y)
    rw [tensorHom_id, id_tensorHom]
    exact MonoidalCategory.triangle X Y

/-- Going from a monoidal structure to Mathlib's class and back returns the structure. -/
theorem ofMonoidalCategory_toMonoidalCategory (M : MonoidalStructure C) :
    @ofMonoidalCategory C _ M.toMonoidalCategory = M :=
  rfl

/-- The unit constraints agree on the unit object. -/
theorem leftUnitor_unit_eq_rightUnitor_unit (M : MonoidalStructure C) :
    M.leftUnitor.hom.app M.unit = M.rightUnitor.hom.app M.unit := by
  let _ := M.toMonoidalCategory
  exact (unitors_equal : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom)

/-- The endomorphisms of the unit object commute with each other. -/
theorem end_unit_comm (M : MonoidalStructure C) (f g : M.unit ⟶ M.unit) : f ≫ g = g ≫ f := by
  let _ := M.toMonoidalCategory
  have hlr : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := unitors_equal
  have e1 : (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f := leftUnitor_naturality f
  have e2 : (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ g := by
    rw [hlr]
    exact rightUnitor_naturality g
  have e3 : (𝟙_ C ◁ f) ≫ (g ▷ 𝟙_ C) = (g ▷ 𝟙_ C) ≫ (𝟙_ C ◁ f) := whisker_exchange g f
  have key : (λ_ (𝟙_ C)).hom ≫ f ≫ g = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
    calc (λ_ (𝟙_ C)).hom ≫ f ≫ g = ((𝟙_ C ◁ f) ≫ (g ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
          rw [← Category.assoc, ← e1, Category.assoc, ← e2, Category.assoc]
      _ = ((g ▷ 𝟙_ C) ≫ (𝟙_ C ◁ f)) ≫ (λ_ (𝟙_ C)).hom := by rw [e3]
      _ = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
          rw [Category.assoc, e1, ← Category.assoc, e2, Category.assoc]
  exact (cancel_epi (λ_ (𝟙_ C)).hom).mp key

/-- The cartesian monoidal structure on the category of types. -/
def types : MonoidalStructure (Type u) :=
  ofMonoidalCategory (Type u)

/-- In the monoidal structure on types the tensor product is the cartesian product, the unit
is the one-point type, and the constraints are the evident bijections. -/
theorem types_values (X Y Z : Type u) (x : X) (y : Y) (z : Z) (p : PUnit) :
    types.tensor.obj (X, Y) = (X × Y) ∧ types.unit = PUnit.{u + 1} ∧
      types.associator.hom.app (X, Y, Z) ((x, y), z) = (x, (y, z)) ∧
      types.leftUnitor.hom.app X (p, x) = x ∧ types.rightUnitor.hom.app X (x, p) = x :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- On morphisms of types the tensor bifunctor is the product of functions. -/
theorem types_tensor_map {X X' Y Y' : Type u} (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    types.tensor.map (Prod.mkHom f g) (x, y) = (f x, g y) :=
  rfl

/-- The multiplication of a commutative group `A`, as a bifunctor on its one-object category:
the tensor product of two morphisms is their product in `A`. -/
def mulFunctor (A : Type u) [CommGroup A] : SingleObj A × SingleObj A ⥤ SingleObj A where
  obj _ := SingleObj.star A
  map f := (f.1 * f.2 : A)
  map_id _ := mul_one (1 : A)
  map_comp f g := mul_mul_mul_comm (g.1 : A) f.1 g.2 f.2

/-- Two functors into the one-object category of a commutative group `A` that agree on
morphisms are isomorphic by the natural isomorphism with all components equal to `a : A`. -/
def constIso {D : Type u₁} [Category.{v₁} D] {A : Type u} [CommGroup A] (F G : D ⥤ SingleObj A)
    (h : ∀ {X Y : D} (f : X ⟶ Y), (F.map f : A) = G.map f) (a : A) : F ≅ G where
  hom :=
    { app := fun _ => a
      naturality := fun _ _ f => by
        show a * (F.map f : A) = (G.map f : A) * a
        rw [h f, mul_comm] }
  inv :=
    { app := fun _ => (a⁻¹ : A)
      naturality := fun _ _ f => by
        show a⁻¹ * (G.map f : A) = (F.map f : A) * a⁻¹
        rw [h f, mul_comm] }
  hom_inv_id := by
    ext
    exact inv_mul_cancel a
  inv_hom_id := by
    ext
    exact mul_inv_cancel a

/-- The one-object category of a commutative group `A` is monoidal: the tensor product of
morphisms is their product in `A`, the associativity constraint is the identity, and both unit
constraints are one and the same element `l : A`. -/
def singleObj (A : Type u) [CommGroup A] (l : A) : MonoidalStructure (SingleObj A) where
  tensor := mulFunctor A
  associator := constIso
    ((prod.associativity _ _ _).inverse ⋙ (mulFunctor A).prod (𝟭 _) ⋙ mulFunctor A)
    ((𝟭 _).prod (mulFunctor A) ⋙ mulFunctor A) (fun f => mul_assoc (f.1 : A) f.2.1 f.2.2) 1
  unit := SingleObj.star A
  leftUnitor := constIso (Prod.sectR (SingleObj.star A) _ ⋙ mulFunctor A) (𝟭 _)
    (fun f => one_mul (f : A)) l
  rightUnitor := constIso (Prod.sectL _ (SingleObj.star A) ⋙ mulFunctor A) (𝟭 _)
    (fun f => mul_one (f : A)) l
  pentagon _ _ _ _ := by
    show (1 * 1 : A) = ((1 * 1) * 1) * (1 * 1)
    simp only [mul_one]
  triangle _ _ := by
    show (1 * l : A) * 1 = l * 1
    simp only [mul_one, one_mul]

/-- A morphism of the one-object category of `A`, read as an element of `A`. -/
def elt {A : Type u} [Monoid A] {X Y : SingleObj A} (f : X ⟶ Y) : A := f

/-- On the one-object category of the group `{1, -1}` of units of the integers, every monoidal
structure has trivial associativity constraint. -/
theorem associator_singleObj_units_int (M : MonoidalStructure (SingleObj ℤˣ))
    (X Y Z : SingleObj ℤˣ) : elt (M.associator.hom.app (X, Y, Z)) = 1 := by
  have hr : ∀ f : ℤˣ, elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ)
      (X₂ := SingleObj.star ℤˣ) (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ)
      f (1 : ℤˣ))) = f := fun f => by
    have h : elt (M.rightUnitor.hom.app (SingleObj.star ℤˣ)) *
        elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ) (X₂ := SingleObj.star ℤˣ)
          (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ) f (1 : ℤˣ))) =
          f * elt (M.rightUnitor.hom.app (SingleObj.star ℤˣ)) :=
      M.rightUnitor.hom.naturality (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) f
    rw [mul_comm] at h
    exact mul_right_cancel h
  have hl : ∀ f : ℤˣ, elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ)
      (X₂ := SingleObj.star ℤˣ) (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ)
      (1 : ℤˣ) f)) = f := fun f => by
    have h : elt (M.leftUnitor.hom.app (SingleObj.star ℤˣ)) *
        elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ) (X₂ := SingleObj.star ℤˣ)
          (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ) (1 : ℤˣ) f)) =
          f * elt (M.leftUnitor.hom.app (SingleObj.star ℤˣ)) :=
      M.leftUnitor.hom.naturality (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) f
    rw [mul_comm] at h
    exact mul_right_cancel h
  set a : ℤˣ := elt (M.associator.hom.app (X, Y, Z)) with ha
  have hp : a * a = (elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ)
      (X₂ := SingleObj.star ℤˣ) (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ) (1 : ℤˣ) a))
        * a) * elt (M.tensor.map (Prod.mkHom (X₁ := SingleObj.star ℤˣ) (X₂ := SingleObj.star ℤˣ)
          (Y₁ := SingleObj.star ℤˣ) (Y₂ := SingleObj.star ℤˣ) a (1 : ℤˣ))) :=
    M.pentagon (SingleObj.star ℤˣ) (SingleObj.star ℤˣ) (SingleObj.star ℤˣ) (SingleObj.star ℤˣ)
  rw [hl, hr] at hp
  have h3 : a * a * 1 = a * a * a := by rw [mul_one]; exact hp
  exact (mul_left_cancel h3).symm

/-- On the same one-object category, the two unit constraints of every monoidal structure are
equal. -/
theorem unitors_singleObj_units_int (M : MonoidalStructure (SingleObj ℤˣ))
    (X : SingleObj ℤˣ) : elt (M.leftUnitor.hom.app X) = elt (M.rightUnitor.hom.app X) :=
  congrArg elt (leftUnitor_unit_eq_rightUnitor_unit M)

/-- A one-object category with non-commuting endomorphisms carries no monoidal structure. -/
theorem isEmpty_singleObj_perm : IsEmpty (MonoidalStructure (SingleObj (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun M => ?_⟩
  have h := end_unit_comm M (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h' : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := h
  exact absurd h' (by decide)

/-- The empty category carries no monoidal structure: there is no unit object. -/
theorem isEmpty_discrete_pempty : IsEmpty (MonoidalStructure (Discrete PEmpty.{1})) :=
  ⟨fun M => M.unit.as.elim⟩

end CategoryTheory.MonoidalStructure
