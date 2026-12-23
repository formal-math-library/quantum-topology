import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Braided 2-groups and their quadratic maps

A braided 2-group is a braided monoidal category all of whose objects and morphisms are invertible.
It has two abelian groups, the group `π₂` of isomorphism classes of objects and the group `π₃` of
automorphisms of the unit, and a quadratic map `q : π₂ → π₃`, found by Joyal and Street: `q` sends
the class of an object `X` to the braiding of `X` with itself.  Whitehead's functor `Γ` turns the
quadratic maps on an abelian group `A` into the homomorphisms on `Γ(A)`.

## Main definitions

* `WhiteheadGamma`: the group `Γ(A)` of an abelian group `A`.
* `CategoryTheory.IsBraidedTwoGroup`: braided 2-groups.
* `CategoryTheory.joyalStreetQuadratic`: the automorphism of the unit that belongs to an object.
* `CategoryTheory.IsBraidedTwoGroup.quadraticMap`: the quadratic map of a braided 2-group.

## See more

* A. Joyal, R. Street, *Braided tensor categories*, Section 3
* C. Schommer-Pries, *Dualizability in low-dimensional higher category theory*, Sections 17 and 18
-/

universe v u u'

open CategoryTheory MonoidalCategory

/-- The relations between the generators `γ(a)` of Whitehead's group `Γ(A)`: the map `γ` is even,
and its values satisfy the identity in three variables that holds for squares. -/
def WhiteheadGamma.relations (A : Type u) [AddCommGroup A] : AddSubgroup (FreeAbelianGroup A) :=
  AddSubgroup.closure
    ({x | ∃ a : A, x = .of a - .of (-a)} ∪
      {x | ∃ a b c : A, x = .of a + .of b + .of c + .of (a + b + c) -
        (.of (a + b) + .of (b + c) + .of (c + a))})

/-- Whitehead's group `Γ(A)` of an abelian group `A`, given by generators and relations. -/
abbrev WhiteheadGamma (A : Type u) [AddCommGroup A] : Type u :=
  FreeAbelianGroup A ⧸ WhiteheadGamma.relations A

namespace WhiteheadGamma

variable {A : Type u} [AddCommGroup A] {B : Type u'} [AddCommGroup B]

/-- The generator `γ(a)` of `Γ(A)`. -/
def gamma (a : A) : WhiteheadGamma A :=
  QuotientAddGroup.mk' (relations A) (FreeAbelianGroup.of a)

/-- The homomorphism `Γ(A) → Γ(B)` that a homomorphism `f : A → B` induces: it sends `γ(a)` to
`γ(f(a))`. -/
def map (f : A →+ B) : WhiteheadGamma A →+ WhiteheadGamma B :=
  QuotientAddGroup.map (relations A) (relations B) (FreeAbelianGroup.map f) <| by
    rw [relations, AddSubgroup.closure_le]
    rintro x (⟨a, rfl⟩ | ⟨a, b, c, rfl⟩) <;> simp only [SetLike.mem_coe, AddSubgroup.mem_comap]
    · exact AddSubgroup.subset_closure
        (Or.inl ⟨f a, by simp only [map_sub, map_neg, FreeAbelianGroup.map_of_apply]⟩)
    · exact AddSubgroup.subset_closure
        (Or.inr ⟨f a, f b, f c, by
          simp only [map_sub, map_add, FreeAbelianGroup.map_of_apply]⟩)

/-- Whitehead's functor `Γ` from abelian groups to abelian groups. -/
def functor : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (WhiteheadGamma A)
  map f := AddCommGrpCat.ofHom (map f.hom)
  map_id _ := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <|
    FreeAbelianGroup.lift_ext _ _ fun _ => rfl
  map_comp _ _ := AddCommGrpCat.hom_ext <| QuotientAddGroup.addMonoidHom_ext _ <|
    FreeAbelianGroup.lift_ext _ _ fun _ => rfl

end WhiteheadGamma

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided 2-group: a braided monoidal category in which every morphism is an isomorphism and
every object has an inverse for the tensor product. -/
class IsBraidedTwoGroup (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    Prop extends IsGroupoid C where
  /-- Every object has an inverse for the tensor product. -/
  exists_tensor_inverse (X : C) :
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

variable {C}

/-- The endomorphism `q(X)` of the unit that belongs to an object `X` with dual `Y`: create `X ⊗ Y`,
exchange the two factors, and cancel `Y ⊗ X`.

If `X` is invertible, `q(X)` is the braiding `X ⊗ X ⟶ X ⊗ X` of `X` with itself, read as an
automorphism of the unit, as Joyal and Street define it.  This decides which of the two braidings
exchanges the factors: it is the inverse of the braiding `Y ⊗ X ⟶ X ⊗ Y`.  The braiding
`X ⊗ Y ⟶ Y ⊗ X`, which one may also read into the formula in Schommer-Pries's notes, would give the
inverse of `q(X)`.  Those notes treat invertible objects only; here `X` need not be invertible. -/
def joyalStreetQuadratic (X Y : C) [ExactPairing X Y] : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ (β_ Y X).inv ≫ ε_ X Y

namespace IsBraidedTwoGroup

variable (C)

/-- The group `π₂` of a braided 2-group: the isomorphism classes of its objects. -/
def Pi2 : Type u := Skeleton C

noncomputable instance [IsBraidedTwoGroup C] : CommGroup (Pi2 C) :=
  letI : CommMonoid (Pi2 C) := inferInstanceAs (CommMonoid (Skeleton C))
  commGroupOfIsUnit fun x => by
    obtain ⟨Y, ⟨e⟩, -⟩ := exists_tensor_inverse (Quotient.out x : C)
    refine isUnit_iff_exists_inv.2 ⟨toSkeleton Y, ?_⟩
    rw [← Quotient.out_eq x]
    exact (Skeleton.toSkeleton_tensorObj _ Y).symm.trans (Quotient.sound ⟨e⟩)

/-- The group `π₃` of a braided 2-group: the automorphisms of its unit. -/
def Pi3 : Type v := Aut (𝟙_ C)

instance : CommGroup (Pi3 C) :=
  { (inferInstance : Group (Aut (𝟙_ C))) with
    mul_comm := fun f g => Iso.ext <| by
      change g.hom ≫ f.hom = f.hom ≫ g.hom
      calc g.hom ≫ f.hom = (ρ_ _).inv ≫ (𝟙_ C ◁ g.hom ≫ f.hom ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
            simp only [id_whiskerLeft, unitors_equal, unitors_inv_equal, whiskerRight_id,
              Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (ρ_ _).inv ≫ (f.hom ▷ 𝟙_ C ≫ 𝟙_ C ◁ g.hom) ≫ (ρ_ _).hom := by
            rw [whisker_exchange]
        _ = f.hom ≫ g.hom := by
            simp only [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal,
              Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] }

variable {C} in
/-- An object `Y` that is inverse to `X` is also dual to `X`: the given isomorphism `X ⊗ Y ≅ 𝟙` is
the inverse of the coevaluation, and the isomorphism `Y ⊗ X ≅ 𝟙` is changed to fit it. -/
@[instance_reducible]
def exactPairingOfInverse {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (f : Y ⊗ X ≅ 𝟙_ C) : ExactPairing X Y :=
  let a : Bicategory.Equivalence (MonoidalSingleObj.star C) (MonoidalSingleObj.star C) :=
    .mkOfAdjointifyCounit (f := X) (g := Y) e.symm f
  { coevaluation' := e.inv
    evaluation' := a.counit.hom
    coevaluation_evaluation' := by
      convert! a.right_triangle_hom
      simp [bicategoricalComp]
      rfl
    evaluation_coevaluation' := by
      convert! a.left_triangle_hom
      simp [bicategoricalComp]
      rfl }

/-- In a braided 2-group every object has a dual, namely its inverse. -/
@[instance_reducible]
noncomputable def rightRigidCategory [IsBraidedTwoGroup C] : RightRigidCategory C where
  rightDual X :=
    { rightDual := (exists_tensor_inverse X).choose
      exact := exactPairingOfInverse (exists_tensor_inverse X).choose_spec.1.some
        (exists_tensor_inverse X).choose_spec.2.some }

/-- The quadratic map `q : π₂ → π₃` of a braided 2-group, found by Joyal and Street: the class of an
object `X` goes to the braiding of `X` with itself, read as an automorphism of the unit.  It is
computed from a representative `X` of the class and a dual of `X`; neither choice matters. -/
noncomputable def quadraticMap [IsBraidedTwoGroup C] : Pi2 C → Pi3 C :=
  fun x =>
    let _ := rightRigidCategory C
    let X : C := (fromSkeleton C).obj x
    asIso (joyalStreetQuadratic X (Xᘁ : C))

end IsBraidedTwoGroup

end CategoryTheory
