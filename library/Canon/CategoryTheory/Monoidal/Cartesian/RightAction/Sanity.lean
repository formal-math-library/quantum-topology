import Canon.CategoryTheory.Monoidal.Cartesian.RightAction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for right actions of group objects

* Every object carries the trivial action, a group object acts on itself by multiplication on the
  right, and the trivial group object acts only through the right unitor.
* On `T`-valued points a right action is an action of the opposite of the group of `T`-valued
  points of the group object.
* In Mathlib's terms a right action of `G` on `X` is a module structure on `X` over the monoid
  object `mop G` of the monoidal opposite, which acts by tensoring on the right.
* In the category of types a right action of a group on a set is an action of the opposite group.
  Multiplication on the left is a right action only of a commutative group, and a constant map
  is not an action of the trivial group.
* Over a base scheme `S` the action morphism is a morphism of schemes `X ×_S Λ ⟶ X` over `S`;
  examples are the trivial action of a group scheme on an `S`-scheme, the action of a group scheme
  on itself by multiplication on the right, and the multiplicative group acting on itself.
-/

namespace CategoryTheory.GrpObj.RightAction

universe v u

open MonoidalCategory CartesianMonoidalCategory CategoryTheory.MonObj

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Every object carries the trivial action of a group object: `x · g = x`. -/
def trivial (G : C) [GrpObj G] (X : C) : RightAction G X where
  act := fst X G
  assoc := by simp
  unit := by simp

/-- A group object acts on itself by multiplication on the right. -/
def regular (G : C) [GrpObj G] : RightAction G G where
  act := μ[G]
  assoc := by simp
  unit := by simp

variable {G : C} [GrpObj G] {X : C}

/-- A right action is determined by its action morphism. -/
theorem eq_of_act_eq {a b : RightAction G X} (h : a.act = b.act) : a = b := by
  cases a
  cases b
  congr

/-- On points: acting by `g` and then by `h` is acting by `g * h`. -/
theorem lift_lift_act (a : RightAction G X) {T : C} (x : T ⟶ X) (g h : T ⟶ G) :
    lift (lift x g ≫ a.act) h ≫ a.act = lift x (g * h) ≫ a.act := by
  simpa [Hom.mul_def, ← lift_whiskerRight_assoc] using congr(lift (lift x g) h ≫ $(a.assoc))

/-- On points: the unit acts as the identity. -/
theorem lift_one_act (a : RightAction G X) {T : C} (x : T ⟶ X) : lift x 1 ≫ a.act = x := by
  have h : lift x (1 : T ⟶ G) = x ≫ (ρ_ X).inv ≫ X ◁ η[G] := by
    ext <;> simp [Hom.one_def]
  rw [h, Category.assoc, Category.assoc, a.unit, Category.comp_id]

/-- On points: acting by `g` and then by its inverse moves nothing. -/
theorem lift_lift_inv_act (a : RightAction G X) {T : C} (x : T ⟶ X) (g : T ⟶ G) :
    lift (lift x g ≫ a.act) g⁻¹ ≫ a.act = x := by
  rw [lift_lift_act, mul_inv_cancel, lift_one_act]

/-- For every object `T`, a right action of `G` on `X` makes the opposite of the group of
`T`-valued points of `G` act on the `T`-valued points of `X`, by `x · g = a ∘ (x, g)`. -/
@[instance_reducible]
def pointsMulAction (a : RightAction G X) (T : C) : MulAction (T ⟶ G)ᵐᵒᵖ (T ⟶ X) where
  smul g x := lift x g.unop ≫ a.act
  one_smul x := a.lift_one_act x
  mul_smul g h x := (a.lift_lift_act x h.unop g.unop).symm

/-- The action on points is natural in the object of parameters. -/
theorem comp_lift_act (a : RightAction G X) {T T' : C} (f : T' ⟶ T) (x : T ⟶ X) (g : T ⟶ G) :
    f ≫ lift x g ≫ a.act = lift (f ≫ x) (f ≫ g) ≫ a.act := by
  rw [comp_lift_assoc]

/-- The points of the trivial action are not moved. -/
theorem lift_trivial_act {T : C} (x : T ⟶ X) (g : T ⟶ G) : lift x g ≫ (trivial G X).act = x := by
  simp [trivial]

/-- On points, the action of a group object on itself is the multiplication of points. -/
theorem lift_regular_act {T : C} (x g : T ⟶ G) : lift x g ≫ (regular G).act = x * g :=
  (Hom.mul_def x g).symm

/-- The trivial group object acts on an object only through the right unitor. -/
theorem act_eq_rightUnitor_hom (a : RightAction (𝟙_ C) X) : a.act = (ρ_ X).hom := by
  have h := a.unit
  rw [show η[𝟙_ C] = 𝟙 (𝟙_ C) from rfl, whiskerLeft_id, Category.id_comp] at h
  rw [← cancel_epi (ρ_ X).inv, h, Iso.inv_hom_id]

end General

section Mathlib

open MonoidalOpposite MonoidalLeftAction MonoidalRightAction

attribute [local instance] monoidalOppositeLeftAction

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G : C} [GrpObj G] {X : C}

/-- A right action of `G` on `X` is a module structure on `X` over the monoid object `mop G` of
the monoidal opposite of `C`, which acts on `C` by tensoring on the right. -/
@[reducible]
def toModObj (a : RightAction G X) : ModObj (mop G) X where
  smul := a.act
  one_smul := by
    change X ◁ η[G] ≫ a.act = (ρ_ X).hom
    rw [← cancel_epi (ρ_ X).inv, a.unit, Iso.inv_hom_id]
  mul_smul := by
    change X ◁ μ[G] ≫ a.act = (α_ X G G).inv ≫ a.act ▷ G ≫ a.act
    rw [a.assoc, Iso.inv_hom_id_assoc]

/-- A module structure on `X` over `mop G`, for the action of the monoidal opposite by tensoring
on the right, is a right action of `G` on `X`. -/
def ofModObj (m : ModObj (mop G) X) : RightAction G X where
  act := m.smul
  assoc := by
    have h : X ◁ μ[G] ≫ m.smul = (α_ X G G).inv ≫ m.smul ▷ G ≫ m.smul := m.mul_smul
    rw [h, Iso.hom_inv_id_assoc]
  unit := by
    have h : X ◁ η[G] ≫ m.smul = (ρ_ X).hom := m.one_smul
    rw [h, Iso.inv_hom_id]

/-- Right actions of `G` on `X` are the module structures of Mathlib on `X` over `mop G`. -/
def equivModObj : RightAction G X ≃ ModObj (mop G) X where
  toFun := toModObj
  invFun := ofModObj
  left_inv _ := rfl
  right_inv _ := rfl

end Mathlib

section Types

open ConcreteCategory

variable {G X : Type u} [GrpObj G]

/-- In the category of types: `(x · g) · h = x · (g * h)`. -/
theorem act_act (a : RightAction G X) (x : X) (g h : G) :
    a.act (a.act (x, g), h) = a.act (x, g * h) :=
  congr_hom (CC := fun X ↦ X) a.assoc ((x, g), h)

/-- In the category of types: `x · 1 = x`. -/
theorem act_one (a : RightAction G X) (x : X) : a.act (x, 1) = x :=
  congr_hom (CC := fun X ↦ X) a.unit x

/-- A right action of a group on a set, as an action of the opposite group. -/
@[instance_reducible]
def toMulAction (a : RightAction G X) : MulAction Gᵐᵒᵖ X where
  smul g x := a.act (x, g.unop)
  one_smul x := a.act_one x
  mul_smul g h x := (a.act_act x h.unop g.unop).symm

/-- An action of the opposite group on a set, as a right action. -/
def ofMulAction (m : MulAction Gᵐᵒᵖ X) : RightAction G X where
  act := ↾fun p => MulOpposite.op p.2 • p.1
  assoc := by
    ext ⟨⟨x, g⟩, h⟩
    exact (mul_smul (MulOpposite.op h) (MulOpposite.op g) x).symm
  unit := by
    ext x
    exact one_smul Gᵐᵒᵖ x

/-- In the category of types, right actions of a group `G` on a set `X` are the actions of the
opposite group on `X`. -/
def equivMulAction : RightAction G X ≃ MulAction Gᵐᵒᵖ X where
  toFun := toMulAction
  invFun := ofMulAction
  left_inv _ := rfl
  right_inv _ := rfl

/-- A group acts on itself by multiplication on the right. -/
theorem regular_act_apply (x g : G) : (regular G).act (x, g) = x * g :=
  rfl

/-- The trivial action on a set moves no point. -/
theorem trivial_act_apply (x : X) (g : G) : (trivial G X).act (x, g) = x :=
  rfl

end Types

section Examples

open ConcreteCategory

/-- The symmetric group on three letters, as a group object of the category of types. -/
noncomputable abbrev symmetricGroupThree : Grp Type :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The symmetric group on three letters acts on itself by multiplication on the right. -/
theorem regular_symmetricGroupThree_act_apply (x g : Equiv.Perm (Fin 3)) :
    (regular symmetricGroupThree.X).act (x, g) = x * g :=
  rfl

/-- If multiplication on the left, `(x, g) ↦ g * x`, is a right action of a group on itself, then
the group is commutative. -/
theorem mul_comm_of_act_eq_mul_left (G : Type) [GrpObj G] (a : RightAction G G)
    (h : ∀ x g : G, a.act (x, g) = g * x) (g k : G) : g * k = k * g := by
  simpa [h] using (act_act a 1 g k).symm

/-- Multiplication on the left, `(x, g) ↦ g * x`, is not a right action of the symmetric group on
three letters on itself. -/
theorem not_exists_act_eq_mul_left_symmetricGroupThree :
    ¬ ∃ a : RightAction symmetricGroupThree.X symmetricGroupThree.X,
      ∀ x g : Equiv.Perm (Fin 3), a.act (x, g) = g * x := by
  rintro ⟨a, h⟩
  have key : (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 0 2 * Equiv.swap 0 1 :=
    mul_comm_of_act_eq_mul_left symmetricGroupThree.X a h _ _
  exact absurd key (by decide)

/-- The trivial group acts on the two-element set only through the right unitor: a constant map is
not an action. -/
theorem act_eq_rightUnitor_hom_bool (a : RightAction (𝟙_ Type) Bool) : a.act = (ρ_ Bool).hom :=
  a.act_eq_rightUnitor_hom

end Examples

section Schemes

open AlgebraicGeometry Limits LaurentPolynomial

variable {S : Scheme.{u}}

/-- Over a base scheme `S`, the source of the action morphism is the fibre product `X ×_S Λ`. -/
theorem tensorObj_left_eq_pullback (X Λ : Over S) : (X ⊗ Λ).left = pullback X.hom Λ.hom :=
  rfl

variable {Λ X : Over S} [GrpObj Λ]

/-- Over a base scheme `S`, the action morphism is a morphism of schemes `X ×_S Λ ⟶ X` over `S`. -/
theorem act_left_comp_hom (a : RightAction Λ X) :
    a.act.left ≫ X.hom = pullback.fst X.hom Λ.hom ≫ X.hom :=
  Over.w a.act

/-- Over a base scheme `S`, with unit section `e : S ⟶ Λ`: the action morphism composed with
`(id, e ∘ p) : X ⟶ X ×_S Λ`, for `p` the structure morphism of `X`, is the identity of `X`. -/
theorem lift_id_one_act_left (a : RightAction Λ X) :
    pullback.lift (𝟙 X.left) (X.hom ≫ η[Λ].left) (by simp) ≫ a.act.left = 𝟙 X.left :=
  congr($(a.lift_one_act (𝟙 X)).left)

variable (Λ X)

/-- The trivial action of a group scheme `Λ` over `S` on an `S`-scheme `X` is the first projection
`X ×_S Λ ⟶ X`. -/
theorem trivial_act_left : (trivial Λ X).act.left = pullback.fst X.hom Λ.hom :=
  rfl

/-- A group scheme over `S` acts on itself from the right by its multiplication. -/
theorem regular_act_left : (regular Λ).act.left = μ[Λ].left :=
  rfl

/-- The multiplicative group over the integers, `Spec ℤ[T;T⁻¹]` over `Spec ℤ`, acts on itself by
multiplication on the right. -/
noncomputable def multiplicativeGroupRegular :
    RightAction ((Spec (.of ℤ[T;T⁻¹])).asOver (Spec (.of ℤ)))
      ((Spec (.of ℤ[T;T⁻¹])).asOver (Spec (.of ℤ))) :=
  regular _

/-- The action morphism of the multiplicative group on itself is induced by the comultiplication
`T ↦ T ⊗ T` of the ring of Laurent polynomials. -/
theorem multiplicativeGroupRegular_act_left :
    multiplicativeGroupRegular.act.left =
      (pullbackSpecIso ℤ ℤ[T;T⁻¹] ℤ[T;T⁻¹]).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℤ ℤ[T;T⁻¹]).toRingHom) :=
  rfl

end Schemes

end CategoryTheory.GrpObj.RightAction
