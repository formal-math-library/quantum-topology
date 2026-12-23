/-
Lifts of a homomorphism into a categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh

/-!
# Lifts of a homomorphism into a categorical group

A group `G` is the monoidal category `Discrete G` with identities as its only morphisms.  A lift
of a homomorphism `c : G →* Skeleton C` is a monoidal functor `Discrete G ⥤ C` that induces `c` on
isomorphism classes of objects.

* `CategoryTheory.IsCategoricalGroup.Lift c`: the lifts of `c`.
* `CategoryTheory.IsCategoricalGroup.LiftClass c`: lifts up to isomorphism of monoidal functors.
* `CategoryTheory.IsCategoricalGroup.Lift.IsTwist x F F'`: `F'` is the lift `F` with its
  tensorators multiplied by a representative of the class `x : H²(G, Aut (𝟙_ C))`.
-/

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory groupCohomology

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
variable {G : Type u} [Group G]

attribute [local instance] commGroupAutUnit groupSkeleton

/-- A **lift** of a homomorphism `c` from a group to the group of isomorphism classes of a
categorical group: a monoidal functor from the group, as a category with only identities, whose
value at `g` lies in the class `c g`.

See more: gjs-cyclic-extensions-fusion p.5 -/
def Lift (c : G →* Skeleton C) : Type u :=
  { F : MonoidalFunctor (Discrete G) C // ∀ g : G, toSkeleton (F.obj ⟨g⟩) = c g }

/-- Two lifts are equivalent when they are isomorphic as monoidal functors. -/
def Lift.setoid (c : G →* Skeleton C) : Setoid (Lift c) where
  r F F' := Nonempty (F.1 ≅ F'.1)
  iseqv := ⟨fun F => ⟨Iso.refl F.1⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

/-- The set of lifts of a homomorphism up to isomorphism of monoidal functors.

See more: gjs-cyclic-extensions-fusion p.5 -/
def LiftClass (c : G →* Skeleton C) : Type u :=
  _root_.Quotient (Lift.setoid c)

/-- The class of a lift up to isomorphism of monoidal functors.

See more: gjs-cyclic-extensions-fusion p.5 -/
def LiftClass.mk {c : G →* Skeleton C} (F : Lift c) : LiftClass c :=
  _root_.Quotient.mk (Lift.setoid c) F

theorem LiftClass.mk_eq_mk_iff {c : G →* Skeleton C} {F F' : Lift c} :
    LiftClass.mk F = LiftClass.mk F' ↔ Nonempty (F.1 ≅ F'.1) :=
  _root_.Quotient.eq (r := Lift.setoid c)

/-- **The twist of a lift by a class of degree two.**  The lift `F'` is the twist of `F` by
`x : H²(G, Aut (𝟙_ C))` when, after identifying their objects by some isomorphisms
`e g : F g ≅ F' g`, the tensorator of `F'` at `(g, h)` is that of `F` followed by the action on
`F (g * h)` of `β (g, h)`, for some cocycle `β` in the class `x`.

Convention: the group acts on `Aut (𝟙_ C)` through `c`; the unit constraint of a monoidal functor out of a group is determined by its tensorators and is not compared.

See more: gjs-cyclic-extensions-fusion p.5 -/
def Lift.IsTwist {c : G →* Skeleton C}
    (x : groupCohomology (Rep.res c (unitAutModule C)) 2) (F F' : Lift c) : Prop :=
  ∃ β : cocycles (Rep.res c (unitAutModule C)) 2,
    groupCohomology.π (Rep.res c (unitAutModule C)) 2 β = x ∧
      ∃ e : ∀ g : G, F.1.obj ⟨g⟩ ≅ F'.1.obj ⟨g⟩, ∀ g h : G,
        (functorFamily F.1 g h).hom ≫
            (unitAct (Additive.toMul (iCocycles (Rep.res c (unitAutModule C)) 2 β ![g, h]))
              (F.1.obj ⟨g * h⟩)).hom ≫ (e (g * h)).hom =
          ((e g).hom ⊗ₘ (e h).hom) ≫ (functorFamily F'.1 g h).hom

end CategoryTheory.IsCategoricalGroup
