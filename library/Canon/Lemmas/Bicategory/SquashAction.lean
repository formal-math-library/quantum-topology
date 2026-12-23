import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.Lemmas.Bicategory.Examples
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.CategoryTheory.Slice

/-!
# An action of the arrow bicategory by a functor that is not additive

Let `k = ZMod 2` and let `S` be the ring `k × k`. The map `(x, y) ↦ (x, x * y)` of `S` is
multiplicative and fixes the scalars, but it is not additive, and no addition on the set `S`
makes it additive. So the functor that it defines on the one-object category of `S` commutes
with the scalars and is additive for no preadditive structure on that category.
`ArrowBicat.squashAction` is the strict 2-functor from the arrow bicategory of `k` to categories
that sends both objects to this category, the arrow to this functor and a scalar to the
multiplication by it; on 2-morphisms it is linear.
-/

open CategoryTheory

namespace CategoryTheory.Bicategory.ArrowBicat

universe u

section Linear

variable (R : Type u) [CommRing R]

/-- The categories of 1-morphisms of the arrow bicategory of `R` are `R`-linear: a scalar
multiplies a 2-morphism as in `R`. -/
@[instance_reducible]
def scalarLinear (a b : ArrowBicat R) : Linear R (a ⟶ b) where
  homModule _ _ := (inferInstance : Module R R)
  smul_comp _ _ _ r x y := smul_mul_assoc r (x : R) y
  comp_smul _ _ _ x r y := mul_smul_comm r (x : R) y

attribute [local instance] scalarLinear

/-- Whiskering in the arrow bicategory of `R` does nothing, so it is `R`-linear. -/
theorem bicategoryLinear_scalarLinear : BicategoryLinear R (ArrowBicat R) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Linear

/-- The ring `ZMod 2 × ZMod 2`. -/
abbrev Pair : Type :=
  ZMod 2 × ZMod 2

/-- The multiplicative map `(x, y) ↦ (x, x * y)` of `ZMod 2 × ZMod 2` for two different values of
the two indices, and the identity for equal ones. -/
def squash (s t : Bool) : Pair →* Pair where
  toFun x := if s = t then x else (x.1, x.1 * x.2)
  map_one' := by revert s t; decide
  map_mul' := by revert s t; decide

/-- The map of an index to itself is the identity. -/
theorem squash_self (s : Bool) (x : Pair) : squash s s x = x :=
  if_pos rfl

/-- The maps compose along indices that can only go from `false` to `true`. -/
theorem squash_squash : ∀ {s t v : Bool}, (s = true → t = true) → (t = true → v = true) →
    ∀ x : Pair, squash t v (squash s t x) = squash s v x := by
  decide

/-- The maps fix the scalar multiples of `1`. -/
theorem squash_scalar : ∀ (s t : Bool) (r : ZMod 2), squash s t (r, r) = (r, r) := by
  decide

/-- The maps commute with scalars. -/
theorem squash_smul : ∀ (s t : Bool) (r : ZMod 2) (x : Pair),
    squash s t (r • x) = r • squash s t x := by
  decide

/-- The category with one object and the elements of `ZMod 2 × ZMod 2` as morphisms. -/
abbrev Squared : Type :=
  SingleObj Pair

/-- The one-object category of `ZMod 2 × ZMod 2` is linear over `ZMod 2`. -/
@[instance_reducible]
def squaredLinear : Linear (ZMod 2) Squared where
  homModule _ _ := (inferInstance : Module (ZMod 2) Pair)
  smul_comp _ _ _ r x y := @mul_smul_comm (ZMod 2) Pair _ _ _ r y x
  comp_smul _ _ _ x r y := @smul_mul_assoc (ZMod 2) Pair _ _ _ r y x

/-- The functor of the one-object category given by `ArrowBicat.squash`. -/
def squashFunctor (s t : Bool) : Squared ⥤ Squared where
  obj X := X
  map x := (squash s t (x : Pair) : Pair)
  map_id _ := (squash s t).map_one
  map_comp x y := (squash s t).map_mul (y : Pair) x

/-- The functor of an index to itself is the identity. -/
theorem squashFunctor_self (s : Bool) : squashFunctor s s = 𝟭 Squared :=
  Functor.ext (fun _ => rfl) fun _ _ x => by
    show squash s s (x : Pair) = 1 * (x : Pair) * 1
    rw [one_mul, mul_one, squash_self]

/-- The functors compose along indices that can only go from `false` to `true`. -/
theorem squashFunctor_comp {s t v : Bool} (h : s = true → t = true) (h' : t = true → v = true) :
    squashFunctor s t ⋙ squashFunctor t v = squashFunctor s v :=
  Functor.ext (fun _ => rfl) fun _ _ x => by
    show squash t v (squash s t (x : Pair)) = 1 * squash s v (x : Pair) * 1
    rw [one_mul, mul_one, squash_squash h h']

/-- The functors compose in the 2-category of categories. -/
theorem toCatHom_squashFunctor_comp {s t v : Bool} (h : s = true → t = true)
    (h' : t = true → v = true) :
    (squashFunctor s v).toCatHom = (squashFunctor s t).toCatHom ≫ (squashFunctor t v).toCatHom :=
  (congrArg Functor.toCatHom (squashFunctor_comp h h')).symm

/-- The functor of an index to itself is the identity in the 2-category of categories. -/
theorem toCatHom_squashFunctor_self (s : Bool) :
    (squashFunctor s s).toCatHom = 𝟙 (Cat.of Squared) :=
  congrArg Functor.toCatHom (squashFunctor_self s)

/-- A scalar as a transformation of the functor given by `ArrowBicat.squash` to itself. -/
def squashScalar (s t : Bool) (r : ZMod 2) : squashFunctor s t ⟶ squashFunctor s t where
  app _ := ((r, r) : Pair)
  naturality _ _ x := mul_comm ((r, r) : Pair) (squash s t (x : Pair))

/-- The values of a transformation of functors of the one-object category do not change on
conjugating it by equalities of functors. -/
theorem app_conj_eqToHom {F F' G G' : Cat.of Squared ⟶ Cat.of Squared} (h : F = F')
    (β : F' ⟶ G')
    (h' : G' = G) (X : Cat.of Squared) : (eqToHom h ≫ β ≫ eqToHom h').toNatTrans.app X =
      (eqToHom congr(($h).toFunctor.obj X) ≫ β.toNatTrans.app X) ≫
        eqToHom congr(($h').toFunctor.obj X) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((Category.comp_id (𝟙 _ ≫ β.toNatTrans.app X)).trans
    (Category.id_comp (β.toNatTrans.app X))).symm

attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso
  Strict.associator_eqToIso in
/-- The strict 2-functor from the arrow bicategory of `ZMod 2` to categories that sends both
objects to the one-object category of `ZMod 2 × ZMod 2`, the arrow to the functor
`(x, y) ↦ (x, x * y)` and a 2-morphism to the multiplication by it. -/
def squashAction : StrictPseudofunctor (ArrowBicat (ZMod 2)) Cat.{0, 0} :=
  StrictPseudofunctor.mk'
    { obj := fun _ => Cat.of Squared
      map := fun {a b} _ => (squashFunctor a.isSecond b.isSecond).toCatHom
      map₂ := fun {a b _ _} x =>
        NatTrans.toCatHom₂ (squashScalar a.isSecond b.isSecond (x : ZMod 2))
      map₂_id := fun _ => congrArg NatTrans.toCatHom₂ (NatTrans.ext (funext fun _ => rfl))
      map₂_comp := fun x y => congrArg NatTrans.toCatHom₂ (NatTrans.ext (funext fun _ =>
        Prod.ext (@mul_comm (ZMod 2) _ x y) (@mul_comm (ZMod 2) _ x y)))
      map_id := fun a => toCatHom_squashFunctor_self a.isSecond
      map_comp := fun f g => toCatHom_squashFunctor_comp f.imp g.imp
      map₂_whisker_left := fun {a b c} f {g h} η => by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun X => ?_))
        refine Eq.trans ?_ (app_conj_eqToHom _ _ _ X).symm
        show (@Prod.mk (ZMod 2) (ZMod 2) η η) =
          (1 : Pair) * (@Prod.mk (ZMod 2) (ZMod 2) η η * (1 : Pair))
        rw [one_mul, mul_one]
      map₂_whisker_right := fun {a b c f g} η h => by
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun X => ?_))
        refine Eq.trans ?_ (app_conj_eqToHom _ _ _ X).symm
        show (@Prod.mk (ZMod 2) (ZMod 2) η η) = (1 : Pair) *
          (squash b.isSecond c.isSecond (@Prod.mk (ZMod 2) (ZMod 2) η η) * (1 : Pair))
        rw [one_mul, mul_one, squash_scalar]
      map₂_left_unitor := fun f =>
        (congrArg NatTrans.toCatHom₂ (NatTrans.ext (funext fun _ => rfl) :
          squashScalar _ _ 1 = 𝟙 _)).trans (by simp)
      map₂_right_unitor := fun f =>
        (congrArg NatTrans.toCatHom₂ (NatTrans.ext (funext fun _ => rfl) :
          squashScalar _ _ 1 = 𝟙 _)).trans (by simp)
      map₂_associator := fun f g h =>
        (congrArg NatTrans.toCatHom₂ (NatTrans.ext (funext fun _ => rfl) :
          squashScalar _ _ 1 = 𝟙 _)).trans (by simp) }

/-- No additions on the source and the target make the map `(x, y) ↦ (x, x * y)` additive: it
sends `(0, 1)` and `(0, 0)` to the same element, and only `(1, 0)` to `(1, 0)`. -/
theorem squash_not_additive (P P' : AddCommGroup Pair) :
    ¬ ∀ x y : Pair, squash false true (P.add x y) =
      P'.add (squash false true x) (squash false true y) := fun h => by
  let d : Pair := P.add (0, 1) (P.neg (0, 0))
  have e0 : P.add (P.neg (0, 0)) (0, 0) = P.zero := P.neg_add_cancel _
  have e1 : squash false true d = squash false true P.zero := by
    rw [← e0, h, h, show squash false true ((0, 1) : Pair) = squash false true (0, 0) by decide]
    exact P'.add_comm _ _
  have e2 : squash false true (P.add (1, 0) d) = squash false true (1, 0) := by
    rw [h, e1, ← h]
    exact congrArg (squash false true) (P.add_zero _)
  have e3 : P.add ((1, 0) : Pair) d = (1, 0) := by
    generalize P.add ((1, 0) : Pair) d = w at e2 ⊢
    revert w
    decide
  have e4 : d = P.zero := by
    calc d = P.add (P.add (P.neg (1, 0)) (1, 0)) d :=
          ((congrArg (fun t => P.add t d) (P.neg_add_cancel _)).trans (P.zero_add d)).symm
      _ = P.add (P.neg (1, 0)) (1, 0) := (P.add_assoc _ _ _).trans (congrArg (P.add _) e3)
      _ = P.zero := P.neg_add_cancel _
  exact absurd (@add_neg_eq_zero Pair P.toAddGroup (0, 1) (0, 0) |>.1 e4) (by decide)

end CategoryTheory.Bicategory.ArrowBicat
