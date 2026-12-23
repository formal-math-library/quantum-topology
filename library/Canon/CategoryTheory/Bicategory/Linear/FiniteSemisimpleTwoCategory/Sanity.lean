import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.DualNumbers
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.FiniteSemisimple
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.MarkedModels
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.TwoComponents
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Decomposition
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd

/-!
# Tests for finite semisimple 2-categories and splittings of separable monads

In a locally discrete bicategory the only monad on an object is its identity, which splits. In the
one-object bicategory of the ordered monoid `(Bool, ∨)`, with `false ≤ true`, the idempotent `true`
is a separable monad that does not split: a splitting would factor `true` as `l ∨ r` with
`r ∨ l = false`. Over the monoid of monotone self-maps of a chain of two elements every monad
splits, but not every one through a counit with a section. The zero 2-category is finite semisimple;
the discrete bicategory on two objects is not, having an empty category of 1-morphisms. The finite
semisimple categories over an algebraically closed field, with linear functors, form a finite
semisimple 2-category with one simple object up to equivalence, the category of finite-dimensional
vector spaces. Graded by a set of two elements they have exactly two, and in characteristic zero the
finite semisimple module categories of a multifusion category are an example too. Its variants with
marked classes of objects fail to be finite semisimple for want of adjoints, of direct sums, of
finiteness and of splittings, and the one with dual number coefficients for natural transformations
because its categories of functors are not semisimple. In a finite semisimple 2-category the
1-endomorphisms of an object form a multifusion category, with finitely many simple ones, and over
an algebraically closed field every object is a direct sum of simple objects.
-/

namespace CategoryTheory.Bicategory.FiniteSemisimpleTwoCategorySanity

open Limits

universe w v u

section LocallyDiscrete

variable (C : Type u) [Category.{v} C]

/-- A monad in a locally discrete bicategory is an identity, so it splits. -/
theorem separableMonadsSplit_locallyDiscrete : SeparableMonadsSplit (LocallyDiscrete C) := by
  intro a p _ _
  have h : 𝟙 a = p := LocallyDiscrete.eq_of_hom (MonObj.one (X := p))
  refine ⟨a, 𝟙 a, 𝟙 a, ⟨Adjunction.id a, (λ_ _) ≪≫ eqToIso h,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩
  exact IsSplitEpi.mk' ⟨(λ_ (𝟙 a)).inv, Subsingleton.elim _ _⟩

end LocallyDiscrete

section Bool

/-- The monoidal category of the ordered monoid `(Bool, ∨)`. -/
@[reducible]
def boolMonoidal : MonoidalCategory Bool :=
  letI : MonoidalCategoryStruct Bool :=
    { tensorObj := fun a b => a || b
      whiskerLeft := fun a {b b'} f => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a b b'; decide)
      whiskerRight := fun {a a'} f b => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a a' b; decide)
      tensorUnit := false
      associator := fun a b c => eqToIso (Bool.or_assoc a b c)
      leftUnitor := fun a => eqToIso (Bool.false_or a)
      rightUnitor := fun a => eqToIso (Bool.or_false a) }
  MonoidalCategory.ofTensorHom

attribute [local instance] boolMonoidal

/-- The monad `true` of the delooping of `(Bool, ∨)`. -/
@[reducible]
def trueMonad : MonObj (C := EndMonoidal (MonoidalSingleObj.star Bool)) true where
  one := (homOfLE (by decide) : (false : Bool) ⟶ true)
  mul := (homOfLE (by decide) : ((true || true : Bool)) ⟶ true)
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

attribute [local instance] trueMonad

/-- A separable monad that does not split. -/
theorem not_separableMonadsSplit_bool : ¬ SeparableMonadsSplit (MonoidalSingleObj Bool) := by
  intro h
  obtain ⟨b, l, r, S, hS⟩ := h (MonoidalSingleObj.star Bool)
    (true : Bool) ⟨(homOfLE (by decide) : (true : Bool) ⟶ (true || true : Bool)),
      Subsingleton.elim (α := (true || true : Bool) ⟶ (true || true : Bool)) _ _,
      Subsingleton.elim (α := (true || true : Bool) ⟶ (true || true : Bool)) _ _,
      Subsingleton.elim (α := (true : Bool) ⟶ (true : Bool)) _ _⟩
  have h₁ : true ≤ (@id Bool l || @id Bool r) := leOfHom (S.ψ.inv : (true : Bool) ⟶ (@id Bool l || @id Bool r))
  have h₂ : (@id Bool r || @id Bool l) ≤ false := leOfHom (S.adj.counit : (@id Bool r || @id Bool l) ⟶ (false : Bool))
  revert h₁ h₂
  cases (@id Bool l) <;> cases (@id Bool r) <;> decide

end Bool

section Chain

/-- The product of monotone self-maps of the chain with two elements, numbered `0`, `1`, `2` for
the lower constant, the identity and the upper constant. -/
def chainMul (a b : Fin 3) : Fin 3 := if b = 1 then a else b

/-- The ordered monoid of monotone self-maps of the chain with two elements, as a monoidal
category. -/
@[reducible]
def chainMonoidal : MonoidalCategory (Fin 3) :=
  letI : MonoidalCategoryStruct (Fin 3) :=
    { tensorObj := chainMul
      whiskerLeft := fun a {b b'} f => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a b b'; decide)
      whiskerRight := fun {a a'} f b => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a a' b; decide)
      tensorUnit := 1
      associator := fun a b c => eqToIso (by revert a b c; decide)
      leftUnitor := fun a => eqToIso (by revert a; decide)
      rightUnitor := fun a => eqToIso (by revert a; decide) }
  MonoidalCategory.ofTensorHom

attribute [local instance] chainMonoidal

/-- The closure to the upper end, as a monad. -/
@[reducible]
def upperMonad : MonObj (C := EndMonoidal (MonoidalSingleObj.star (Fin 3))) (2 : Fin 3) where
  one := (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)
  mul := (homOfLE (by decide) : (chainMul 2 2) ⟶ (2 : Fin 3))
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

attribute [local instance] upperMonad

/-- Every monad of this bicategory splits through the constant maps, but the upper closure has no
splitting whose counit has a section. -/
theorem not_separableMonadsSplit_chain : ¬ SeparableMonadsSplit (MonoidalSingleObj (Fin 3)) := by
  intro h
  obtain ⟨b, l, r, S, ⟨⟨s⟩⟩⟩ := h (MonoidalSingleObj.star (Fin 3))
    (2 : Fin 3) ⟨(homOfLE (by decide) : (2 : Fin 3) ⟶ chainMul 2 2),
      Subsingleton.elim (α := chainMul 2 2 ⟶ chainMul 2 2) _ _,
      Subsingleton.elim (α := chainMul 2 2 ⟶ chainMul 2 2) _ _,
      Subsingleton.elim (α := (2 : Fin 3) ⟶ (2 : Fin 3)) _ _⟩
  have h₁ : 2 ≤ chainMul (@id (Fin 3) l) (@id (Fin 3) r) :=
    leOfHom (S.ψ.inv : (2 : Fin 3) ⟶ chainMul (@id (Fin 3) l) (@id (Fin 3) r))
  have h₂ : chainMul (@id (Fin 3) r) (@id (Fin 3) l) ≤ 1 :=
    leOfHom (S.adj.counit : chainMul (@id (Fin 3) r) (@id (Fin 3) l) ⟶ (1 : Fin 3))
  have h₃ : 1 ≤ chainMul (@id (Fin 3) r) (@id (Fin 3) l) :=
    leOfHom (s.section_ : (1 : Fin 3) ⟶ chainMul (@id (Fin 3) r) (@id (Fin 3) l))
  revert h₁ h₂ h₃
  generalize (@id (Fin 3) l) = x
  generalize (@id (Fin 3) r) = y
  revert x y
  decide

end Chain

section Sets

/-- The function underlying a 2-morphism of the one-object bicategory of sets. -/
def setFn {X Y : Type} (f : X ⟶ Y) : X → Y := (ConcreteCategory.hom f : TypeCat.Fun X Y)

/-- The separable monads of the one-object bicategory of sets, under the product, are the monoids
with one element, so they split. -/
theorem separableMonadsSplit_sets : SeparableMonadsSplit (MonoidalSingleObj Type) := by
  rintro a p hM ⟨c, h₁, h₂, h₃⟩
  let P : Type := p
  let m : P × P → P := setFn (X := P × P) (Y := P) (monadMul p)
  let e : P := setFn (X := PUnit) (Y := P) (monadUnit p) PUnit.unit
  let d : P → P × P := setFn (X := P) (Y := P × P) c
  have hone : ∀ x, m (e, x) = x := fun x =>
    congrArg (fun f : PUnit × P ⟶ P => setFn f (PUnit.unit, x)) (MonObj.one_mul p)
  have hmul : ∀ x, m (x, e) = x := fun x =>
    congrArg (fun f : P × PUnit ⟶ P => setFn f (x, PUnit.unit)) (MonObj.mul_one p)
  have hl : ∀ x y, d (m (x, y)) = (m (x, (d y).1), (d y).2) := fun x y =>
    congrArg (fun f : P × P ⟶ P × P => setFn f (x, y)) h₁
  have hr : ∀ x y, d (m (x, y)) = ((d x).1, m ((d x).2, y)) := fun x y =>
    congrArg (fun f : P × P ⟶ P × P => setFn f (x, y)) h₂
  have hc : ∀ x, m (d x) = x := fun x => congrArg (fun f : P ⟶ P => setFn f x) h₃
  have hassoc : ∀ x y z, m (m (x, y), z) = m (x, m (y, z)) := fun x y z =>
    congrArg (fun f : (P × P) × P ⟶ P => setFn f ((x, y), z)) (MonObj.mul_assoc p)
  have hpoint : ∀ x, x = e := fun x => by
    have h := (hl x e).symm.trans ((congrArg d ((hmul x).trans (hone x).symm)).trans (hr e x))
    have hab : m ((d e).1, (d e).2) = e := hc e
    calc x = m (x, m ((d e).1, (d e).2)) := by rw [hab, hmul]
      _ = m (m (x, (d e).1), (d e).2) := (hassoc _ _ _).symm
      _ = e := by rw [show m (x, (d e).1) = (d e).1 from (Prod.ext_iff.1 h).1, hab]
  have hS : ∀ x y : P, x = y := fun x y => (hpoint x).trans (hpoint y).symm
  let ψ : (PUnit × PUnit : Type) ≅ P :=
    { hom := TypeCat.ofHom fun _ => e
      inv := TypeCat.ofHom fun _ => (PUnit.unit, PUnit.unit)
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => rfl
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun x => hS _ x }
  exact ⟨a, 𝟙 a, 𝟙 a, ⟨Adjunction.id a, ψ,
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => hS _ _,
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => hS _ _⟩,
    IsSplitEpi.mk' ⟨(λ_ (𝟙 a)).inv, (λ_ (𝟙 a)).inv_hom_id⟩⟩

end Sets

section Separability

variable {B : Type u} [Bicategory.{w, v} B]

/-- Transport of a separating section along an isomorphism that respects the multiplications. -/
theorem isSeparableMonad_of_iso {a : B} {p q : a ⟶ a} [MonObj p] (ψ : q ≅ p)
    (μ : q ≫ q ⟶ q) (c : q ⟶ q ≫ q) (hμ : μ ≫ ψ.hom = ψ.hom ▷ q ≫ p ◁ ψ.hom ≫ monadMul p)
    (hl : μ ≫ c = q ◁ c ≫ (α_ q q q).inv ≫ μ ▷ q)
    (hr : μ ≫ c = c ▷ q ≫ (α_ q q q).hom ≫ q ◁ μ) (hc : c ≫ μ = 𝟙 q) :
    IsSeparableMonad p := by
  have hm : monadMul p = p ◁ ψ.inv ≫ ψ.inv ▷ q ≫ μ ≫ ψ.hom := by
    rw [hμ]
    simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  refine ⟨ψ.inv ≫ c ≫ ψ.hom ▷ q ≫ p ◁ ψ.hom, ?_, ?_, ?_⟩
  · change monadMul p ≫ _ = _ ◁ _ ≫ _ ≫ monadMul p ▷ p
    simp only [hm, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hl, comp_whiskerRight,
      whiskerLeft_comp, whisker_assoc]
    simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [whisker_exchange (θ := ψ.hom) (η := ψ.inv)]
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight (ψ.inv ▷ q ≫ μ) ψ.hom,
      associator_inv_naturality_right_assoc, whisker_exchange, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc, associator_inv_naturality_left_assoc]
    rw [comp_whiskerRight, Category.assoc]
  · change monadMul p ≫ _ = _ ▷ _ ≫ _ ≫ _ ◁ monadMul p
    simp only [hm, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr, comp_whiskerRight,
      whiskerLeft_comp, whisker_assoc]
    simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [← whisker_exchange_assoc ψ.hom ψ.inv]
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp, associator_naturality_left_assoc]
    simp only [← whiskerLeft_comp]
    rw [← whisker_exchange ψ.hom (q ◁ ψ.inv ≫ μ ≫ ψ.hom)]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange ψ.hom ψ.hom, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc]
  · change _ ≫ monadMul p = _
    simp only [Category.assoc, ← hμ, reassoc_of% hc, Iso.inv_hom_id]

/-- A separably split monad is separable. -/
theorem isSeparableMonad_of_monadSplitting {a b : B} {p : a ⟶ a} [MonObj p] {l : a ⟶ b}
    {r : b ⟶ a} (S : MonadSplitting p l r) (h : IsSplitEpi S.adj.counit) :
    IsSeparableMonad p := by
  obtain ⟨⟨⟨s, hs⟩⟩⟩ := h
  refine isSeparableMonad_of_iso S.ψ
    ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom)
    (l ◁ (λ_ r).inv ≫ l ◁ (s ▷ r) ≫ l ◁ (α_ r l r).hom ≫ (α_ l r (l ≫ r)).inv) ?_ ?_ ?_ ?_
  · simpa using S.mul_ψ
  · calc _ = 𝟙 _ ⊗≫ l ◁ (S.adj.counit ≫ s) ▷ r ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ l ◁ ((r ≫ l) ◁ s ≫ S.adj.counit ▷ (r ≫ l)) ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by bicategory
  · calc _ = 𝟙 _ ⊗≫ l ◁ (S.adj.counit ≫ s) ▷ r ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ l ◁ (s ▷ (r ≫ l) ≫ (r ≫ l) ◁ S.adj.counit) ▷ r ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by bicategory
  · calc _ = 𝟙 _ ⊗≫ l ◁ (s ≫ S.adj.counit) ▷ r ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hs]; bicategory

/-- Where separable monads split, the separable monads are exactly those that split through an
adjunction whose counit has a section. -/
theorem isSeparableMonad_iff_exists_monadSplitting (h : SeparableMonadsSplit B) {a : B}
    (p : a ⟶ a) [MonObj p] :
    IsSeparableMonad p ↔
      ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit :=
  ⟨h a p, fun ⟨_, _, _, S, hS⟩ => isSeparableMonad_of_monadSplitting S hS⟩

/-- Separable linear monads on finite semisimple categories split. -/
theorem separableMonadsSplit_finSemisimpleLinCat (k : Type v) [Field k] [IsAlgClosed k] :
    SeparableMonadsSplit (FinSemisimpleLinCat.{v, v, v + 1} k) :=
  haveI := FinSemisimpleLinCat.locallyLinear.{v, v, v + 1} k
  (FinSemisimpleLinCat.isFiniteSemisimpleTwoCategory.{v, v + 1} k).separableMonadsSplit

end Separability

section Zero

open CategoryTheory.LocallyDiscrete

attribute [local instance] unique2Hom preadditiveHomPUnit linearHomPUnit

/-- The zero 2-category is finite semisimple over any field. -/
theorem isFiniteSemisimpleTwoCategory_punit (k : Type w) [Field k] :
    haveI := locallyLinear_punit k
    IsFiniteSemisimpleTwoCategory (LocallyDiscrete (Discrete PUnit.{1})) k := by
  haveI := locallyLinear_punit k
  have hom : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), Nonempty (a ⟶ b) := fun a b =>
    ⟨⟨eqToHom (Subsingleton.elim _ _)⟩⟩
  have zero : ∀ (a b : LocallyDiscrete (Discrete PUnit.{1})) (f : a ⟶ b), IsZero f :=
    fun _ _ f => isZero_hom f
  have ss : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), IsSemisimpleCategory (a ⟶ b) :=
    fun a b => isSemisimpleCategory_hom a b (hom a b)
  refine ⟨fun a b => ⟨ss a b, fun X Y => inferInstance, ∅, fun T hT =>
    absurd (zero a b T) (Simple.not_isZero T)⟩, fun f => exists_adjunction_punit f, ?_,
    separableMonadsSplit_locallyDiscrete _, ?_⟩
  · refine
      { toIsLocallyAdditive :=
          { homBiproducts := fun a b => (ss a b).toHasFiniteBiproducts
            whiskerLeft_add := by intros; exact Subsingleton.elim _ _
            add_whiskerRight := by intros; exact Subsingleton.elim _ _ }
        exists_isZero := ⟨⟨⟨PUnit.unit⟩⟩, zero _ _ _⟩
        nonempty_binaryDirectSum := fun X₁ X₂ => ?_ }
    refine ⟨{
      pt := X₁
      ι₁ := 𝟙 _
      ι₂ := (hom _ _).some
      π₁ := 𝟙 _
      π₂ := (hom _ _).some
      ιπ₁ := (zero _ _ _).iso (zero _ _ _)
      ιπ₂ := (zero _ _ _).iso (zero _ _ _)
      isZero_ι₁_π₂ := zero _ _ _
      isZero_ι₂_π₁ := zero _ _ _
      bicone := ⟨𝟙 _, default, default, default, default, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      isBilimit := isBinaryBilimitOfTotal _ (Subsingleton.elim _ _)
      biconeIso := (zero _ _ _).iso (zero _ _ _) }⟩
  · haveI : IsEmpty {X : LocallyDiscrete (Discrete PUnit.{1}) // Simple (𝟙 X)} :=
      ⟨fun X => haveI := X.2; (Simple.not_isZero (𝟙 X.1)) (zero _ _ _)⟩
    exact Finite.of_surjective _ Quot.mk_surjective

attribute [local instance] preadditiveHomBool linearHomBool

/-- The discrete bicategory on two objects is not finite semisimple. -/
theorem not_isFiniteSemisimpleTwoCategory_bool (k : Type w) [Field k] :
    haveI := locallyLinear_bool k
    ¬ IsFiniteSemisimpleTwoCategory (LocallyDiscrete (Discrete Bool)) k := by
  haveI := locallyLinear_bool k
  intro h
  haveI := (h.isFiniteSemisimple ⟨⟨false⟩⟩ ⟨⟨true⟩⟩).1.toHasFiniteBiproducts
  obtain ⟨Z, -⟩ := (inferInstance : Limits.HasZeroObject
    ((⟨⟨false⟩⟩ : LocallyDiscrete (Discrete Bool)) ⟶ ⟨⟨true⟩⟩)).zero
  exact isEmpty_hom_bool.false Z

end Zero

section FiniteSemisimpleCategories

open FinSemisimpleLinCat

variable (k : Type v) [Field k] [IsAlgClosed k]

/-- The 2-category of finite semisimple categories is finite semisimple. -/
theorem isFiniteSemisimpleTwoCategory_finSemisimpleLinCat :
    haveI := FinSemisimpleLinCat.locallyLinear.{v, v, v + 1} k
    IsFiniteSemisimpleTwoCategory (FinSemisimpleLinCat.{v, v, v + 1} k) k :=
  FinSemisimpleLinCat.isFiniteSemisimpleTwoCategory.{v, v + 1} k

/-- It is not zero: the vector spaces are a simple object. -/
theorem exists_simple_id_finSemisimpleLinCat :
    ∃ X : FinSemisimpleLinCat.{v, v, v + 1} k, Simple (𝟙 X) ∧ ¬ IsZero (𝟙 X) :=
  ⟨fgModuleCatObject k, simple_id_fgModuleCat k,
    haveI := simple_id_fgModuleCat k
    Simple.not_isZero _⟩

/-- It has exactly one class of simple objects. -/
theorem natCard_equivalenceClasses_finSemisimpleLinCat :
    Nat.card (Quot fun X Y : {X : FinSemisimpleLinCat.{v, v, v + 1} k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨Quot.mk _ ⟨fgModuleCatObject k, simple_id_fgModuleCat k⟩, fun a => ?_⟩
  induction a using Quot.ind with
  | mk X =>
    have := X.2
    have := simple_id_fgModuleCat k
    exact Quot.sound nonempty_equivalence_of_simple_id

end FiniteSemisimpleCategories

section Marked

open FinSemisimpleLinCat FinSemisimpleLinCat.Marked

/-- Finite semisimple categories with one marked class, and the functors preserving it, are not a
finite semisimple 2-category: some of these functors have no adjoint. -/
theorem not_isFiniteSemisimpleTwoCategory_withClass (k : Type) [Field k] [IsAlgClosed k] :
    ¬ IsFiniteSemisimpleTwoCategory (WithClass k) k := fun h =>
  let ⟨_, _, f, hf⟩ := exists_not_hasAdjoints_withClass k
  hf (h.hasAdjoints f)

/-- Finite semisimple categories concentrated in one of two degrees are not a finite semisimple
2-category: the vector spaces in the two degrees have no direct sum, although both are simple,
every 1-morphism has adjoints and separable monads split. -/
theorem not_isFiniteSemisimpleTwoCategory_concentrated (k : Type) [Field k] [IsAlgClosed k] :
    ¬ IsFiniteSemisimpleTwoCategory (Concentrated k) k := fun h =>
  not_hasFiniteDirectSums_concentrated k h.hasFiniteDirectSums

/-- Finite semisimple categories graded by `ℕ` are not a finite semisimple 2-category: the vector
spaces in different degrees are inequivalent simple objects. -/
theorem not_isFiniteSemisimpleTwoCategory_natGraded (k : Type) [Field k] [IsAlgClosed k] :
    ¬ IsFiniteSemisimpleTwoCategory (NatGraded k) k := fun h =>
  not_finite_equivalenceClasses_natGraded k h.finite_equivalenceClasses

/-- Finite semisimple categories graded by `Bool` with both parts zero or neither are not a finite
semisimple 2-category: the projection to one part is a separable monad that does not split. -/
theorem not_isFiniteSemisimpleTwoCategory_balancedGraded (k : Type) [Field k] [IsAlgClosed k] :
    ¬ IsFiniteSemisimpleTwoCategory (BalancedGraded k) k := fun h => by
  obtain ⟨a, p, _, hp, hns⟩ := exists_not_monadSplitting_balancedGraded k
  exact hns (h.separableMonadsSplit a p hp)

end Marked

section DualNumbers

attribute [local instance] FinSemisimpleLinCat.isLocallyAdditive FinSemisimpleLinCat.locallyLinear

/-- Finite semisimple categories with dual number coefficients for the natural transformations are
not a finite semisimple 2-category, although 1-morphisms have adjoints, direct sums exist, separable
monads split and the vector spaces are the only simple object: the categories of functors are not
semisimple. -/
theorem not_isFiniteSemisimpleTwoCategory_dualNumbers (k : Type) [Field k] [IsAlgClosed k] :
    ¬ IsFiniteSemisimpleTwoCategory (DualNumberBicat (FinSemisimpleLinCat.{0, 0, 1} k)) k :=
  fun h => let ⟨a, ha⟩ := DualNumberBicat.not_isPresemisimple_hom k
  ha (h.isFiniteSemisimple a a).1.toIsPresemisimple

end DualNumbers

section Consequences

variable {B : Type u} [Bicategory.{w, v} B] {k : Type*} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- Idempotent 2-morphisms of a finite semisimple 2-category split. -/
theorem isIdempotentComplete_hom (h : IsFiniteSemisimpleTwoCategory B k) (a b : B) :
    _root_.CategoryTheory.IsIdempotentComplete (a ⟶ b) :=
  (h.isFiniteSemisimple a b).1.toIsIdempotentComplete

/-- There is an object with zero identity 1-morphism. -/
theorem exists_isZero_id (h : IsFiniteSemisimpleTwoCategory B k) : ∃ Z : B, IsZero (𝟙 Z) :=
  h.hasFiniteDirectSums.exists_isZero

/-- The 1-endomorphisms of an object of a finite semisimple 2-category form a multifusion category
under composition: there are finitely many simple ones. -/
theorem isMultifusion_end (h : IsFiniteSemisimpleTwoCategory B k) (X : B) :
    TensorCat.IsMultifusion k (EndMonoidal X) :=
  HigherFusion.isMultifusion_end (h.isFiniteSemisimple X X) fun f => h.hasAdjoints f

/-- Corollary 1.4.6, existence: over an algebraically closed field every object of a finite
semisimple 2-category is a direct sum of finitely many simple objects. -/
theorem exists_isDirectSum_simple [IsAlgClosed k] (h : IsFiniteSemisimpleTwoCategory B k) (X : B) :
    ∃ (n : ℕ) (Y : Fin n → B), (∀ i, Simple (𝟙 (Y i))) ∧ IsDirectSum Y X :=
  h.exists_isDirectSum_simple X

end Consequences

section Examples

open FinSemisimpleLinCat FinSemisimpleLinCat.Marked

/-- The categories graded by `Bool`, two copies of the 2-category of finite semisimple categories,
are finite semisimple. -/
theorem isFiniteSemisimpleTwoCategory_boolGraded (k : Type) [Field k] [IsAlgClosed k] :
    IsFiniteSemisimpleTwoCategory (BoolGraded k) k where
  isFiniteSemisimple := linearIsFiniteSemisimple_hom
  hasAdjoints f := hasAdjoints (fun a => a.prop) f
  hasFiniteDirectSums := hasFiniteDirectSums_boolGraded k
  separableMonadsSplit a p _ hp := exists_monadSplitting_boolGraded k a p hp
  finite_equivalenceClasses := finite_equivalenceClasses_of_finite k Bool _

/-- They have two inequivalent simple objects. -/
theorem exists_two_simples_boolGraded (k : Type) [Field k] [IsAlgClosed k] :
    ¬ Subsingleton (Quot fun X Y : {X : BoolGraded k // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  not_subsingleton_equivalenceClasses_boolGraded k

/-- Theorem 1.4.8: in characteristic zero the module categories over a multifusion
category which are finite semisimple form a finite semisimple 2-category. -/
theorem isFiniteSemisimpleTwoCategory_semisimpleModuleCat {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsMultifusion k A] :
    haveI := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := A)
    IsFiniteSemisimpleTwoCategory (SemisimpleModuleCat.{v, max u v} k A) k :=
  SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} k A

end Examples

end CategoryTheory.Bicategory.FiniteSemisimpleTwoCategorySanity
