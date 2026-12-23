import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Multiplicative families of objects

A family of objects of a monoidal category indexed by an additive monoid, with multiplication
isomorphisms that are associative and unital, is the same as a monoidal functor out of the
discrete monoidal category of the monoid. Working with families keeps the coherence conditions
free of the functorial bookkeeping.

* `CategoryTheory.MulFamily`: such a family.
* `CategoryTheory.MulFamily.functor`: its monoidal functor, braided when the family is
  commutative.
* `CategoryTheory.MulFamily.Equiv`: isomorphisms of families.
* `CategoryTheory.MulFamily.ofFunctor`: the family of a monoidal functor.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Objects indexed by an additive monoid with coherent multiplication isomorphisms. -/
structure MulFamily (A : Type w) [AddMonoid A] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] where
  /-- The object at an index. -/
  obj : A → C
  /-- The object at zero is the unit. -/
  unitIso : 𝟙_ C ≅ obj 0
  /-- The tensor product of two members is the member at the sum. -/
  mulIso : ∀ a b, obj a ⊗ obj b ≅ obj (a + b)
  assoc : ∀ a b c, (mulIso a b).hom ▷ obj c ≫ (mulIso (a + b) c).hom ≫
    eqToHom (congrArg obj (add_assoc a b c)) =
      (α_ _ _ _).hom ≫ obj a ◁ (mulIso b c).hom ≫ (mulIso a (b + c)).hom
  left_unit : ∀ a, (λ_ (obj a)).hom = unitIso.hom ▷ obj a ≫ (mulIso 0 a).hom ≫
    eqToHom (congrArg obj (zero_add a))
  right_unit : ∀ a, (ρ_ (obj a)).hom = obj a ◁ unitIso.hom ≫ (mulIso a 0).hom ≫
    eqToHom (congrArg obj (add_zero a))

namespace MulFamily

variable {A : Type w} [AddMonoid A] (F G H : MulFamily A C)

/-- Multiplication commutes with a change of the first index along an equality. -/
@[reassoc]
theorem eqToHom_whiskerRight_mulIso {a a' : A} (h : a = a') (b : A) :
    eqToHom (congrArg F.obj h) ▷ F.obj b ≫ (F.mulIso a' b).hom =
      (F.mulIso a b).hom ≫ eqToHom (congrArg (fun x => F.obj (x + b)) h) := by
  subst h; simp

/-- Multiplication commutes with a change of the second index along an equality. -/
@[reassoc]
theorem whiskerLeft_eqToHom_mulIso (a : A) {b b' : A} (h : b = b') :
    F.obj a ◁ eqToHom (congrArg F.obj h) ≫ (F.mulIso a b').hom =
      (F.mulIso a b).hom ≫ eqToHom (congrArg (fun x => F.obj (a + x)) h) := by
  subst h; simp

/-- An isomorphism of families, compatible with units and multiplication. -/
@[ext]
protected structure Equiv where
  /-- The isomorphism at an index. -/
  app : ∀ a, F.obj a ≅ G.obj a
  unit : F.unitIso.hom ≫ (app 0).hom = G.unitIso.hom
  mul : ∀ a b, (F.mulIso a b).hom ≫ (app (a + b)).hom =
    ((app a).hom ⊗ₘ (app b).hom) ≫ (G.mulIso a b).hom

/-- The functor of a family on the discrete category. -/
def functor : Discrete (Multiplicative A) ⥤ C :=
  Discrete.functor fun a => F.obj a.toAdd

/-- The monoidal structure of the functor of a family. -/
instance functorMonoidal : F.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := F.unitIso
      μIso := fun X Y => F.mulIso X.as.toAdd Y.as.toAdd
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain ⟨x⟩ := X
        obtain ⟨y⟩ := Y
        obtain rfl : x = y := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain ⟨x⟩ := X
        obtain ⟨y⟩ := Y
        obtain rfl : x = y := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp
      associativity := fun X Y Z => by
        refine Eq.trans ?_ (F.assoc X.as.toAdd Y.as.toAdd Z.as.toAdd)
        congr 2
      left_unitality := fun X => by
        refine (F.left_unit X.as.toAdd).trans ?_
        congr 2
      right_unitality := fun X => by
        refine (F.right_unit X.as.toAdd).trans ?_
        congr 2 }

end MulFamily

namespace MulFamily

variable {A : Type w} [AddCommMonoid A] [BraidedCategory C]

/-- A family is commutative when multiplication is compatible with the braiding. -/
def IsComm (F : MulFamily A C) : Prop :=
  ∀ a b, (β_ (F.obj a) (F.obj b)).hom ≫ (F.mulIso b a).hom ≫
    eqToHom (congrArg F.obj (add_comm b a)) = (F.mulIso a b).hom

/-- The functor of a commutative family is braided. -/
@[instance_reducible]
def IsComm.braided {F : MulFamily A C} (hF : F.IsComm) : F.functor.Braided where
  toMonoidal := F.functorMonoidal
  braided X Y := by
    rw [show F.functor.map (β_ X Y).hom =
      eqToHom (congrArg F.obj (add_comm X.as.toAdd Y.as.toAdd)) from
      eqToHom_map F.functor (Discrete.ext (mul_comm X.as Y.as))]
    have h := hF X.as.toAdd Y.as.toAdd
    change (F.mulIso X.as.toAdd Y.as.toAdd).hom ≫ _ =
      (β_ (F.obj X.as.toAdd) (F.obj Y.as.toAdd)).hom ≫ (F.mulIso Y.as.toAdd X.as.toAdd).hom
    rw [← h]
    simp

end MulFamily

section OfFunctor

open Functor.LaxMonoidal

variable {A : Type w} [AddMonoid A] (Φ : Discrete (Multiplicative A) ⥤ C) [Φ.Monoidal]

/-- The family of a monoidal functor out of a discrete category. -/
def MulFamily.ofFunctor : MulFamily A C where
  obj a := Φ.obj ⟨Multiplicative.ofAdd a⟩
  unitIso := Functor.Monoidal.εIso Φ
  mulIso a b := Functor.Monoidal.μIso Φ ⟨Multiplicative.ofAdd a⟩ ⟨Multiplicative.ofAdd b⟩
  assoc a b c := by
    refine Eq.trans ?_
      (Functor.LaxMonoidal.associativity (F := Φ) ⟨Multiplicative.ofAdd a⟩
        ⟨Multiplicative.ofAdd b⟩ ⟨Multiplicative.ofAdd c⟩)
    congr 2
    exact (eqToHom_map Φ (Discrete.ext (mul_assoc (Multiplicative.ofAdd a)
      (Multiplicative.ofAdd b) (Multiplicative.ofAdd c)))).symm
  left_unit a := by
    refine (Functor.LaxMonoidal.left_unitality Φ ⟨Multiplicative.ofAdd a⟩).trans ?_
    congr 2
    exact eqToHom_map Φ (Discrete.ext (one_mul (Multiplicative.ofAdd a)))
  right_unit a := by
    refine (Functor.LaxMonoidal.right_unitality Φ ⟨Multiplicative.ofAdd a⟩).trans ?_
    congr 2
    exact eqToHom_map Φ (Discrete.ext (mul_one (Multiplicative.ofAdd a)))

/-- The family of a braided functor is commutative. -/
theorem MulFamily.isComm_ofFunctor {A : Type w} [AddCommMonoid A] [BraidedCategory C]
    (Φ : Discrete (Multiplicative A) ⥤ C) [Φ.Braided] : (MulFamily.ofFunctor Φ).IsComm := by
  intro a b
  let X : Discrete (Multiplicative A) := ⟨Multiplicative.ofAdd a⟩
  let Y : Discrete (Multiplicative A) := ⟨Multiplicative.ofAdd b⟩
  have h := Functor.LaxBraided.braided (F := Φ) X Y
  rw [show Φ.map (β_ X Y).hom = eqToHom (congrArg Φ.obj (Discrete.ext (mul_comm X.as Y.as))) from
    eqToHom_map Φ (Discrete.ext (mul_comm X.as Y.as))] at h
  change (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X ≫
    eqToHom (congrArg Φ.obj (Discrete.ext (mul_comm Y.as X.as))) = μ Φ X Y
  rw [← reassoc_of% h]
  simp

end OfFunctor

end CategoryTheory
