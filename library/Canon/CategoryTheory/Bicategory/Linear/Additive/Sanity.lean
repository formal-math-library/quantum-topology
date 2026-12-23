import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Linear.LocallyAdditive.Sanity
import Canon.CategoryTheory.Bicategory.Linear.LocallySemisimple
import Canon.CategoryTheory.Linear.Semisimple.Sanity
import Canon.Lemmas.Bicategory.DirectSum.AdditiveCategories
import Canon.Lemmas.Bicategory.DirectSum.TwoVectorSpace
import Canon.Lemmas.Bicategory.DirectSum.Whiskering
import Canon.Lemmas.Bicategory.DirectSum.ZeroAndVect
import Canon.Lemmas.Bicategory.Presemisimple.AbProductSimple
import Canon.Lemmas.Bicategory.Presemisimple.LocallyDiscreteZero
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineHom
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineModel
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.CategoryTheory.Bicategory.AbProductDeloop
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteAdditive
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopiesAdditive
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for fully faithful 1-morphisms, simple objects, direct sums and local semisimplicity

`CategoryTheory.Bicategory.IsFullyFaithful f` says that whiskering with `f` on the right is a
bijection on 2-morphisms between any two 1-morphisms into the source of `f`. Identities and
equivalences are fully faithful, fully faithful 1-morphisms compose, and the property passes to
isomorphic 1-morphisms. In the bicategory of small categories the fully faithful 1-morphisms
are the full and faithful functors: the inclusion of the ordered set `{0, 1}` in `ℕ` is one, the
functor from `ℕ` to a point is not. In the locally discrete bicategory of a category the fully
faithful 1-morphisms are the monomorphisms: for sets, the inclusion of a point in a two-point
set is fully faithful and the map of a two-point set to a point is not.

`CategoryTheory.Bicategory.IsSimple X` says that the object `X` is not a zero object, that is,
its category of 1-endomorphisms is not trivial, and that every fully faithful 1-morphism into
`X` is an equivalence or has a zero object as its source. A zero object is not simple, and
simplicity is invariant under equivalence of objects. In an additive 2-category the zero objects
are the objects whose identity 1-morphism is zero, which gives the simple objects a second
description. The object of the 2-category of finite-dimensional vector spaces composed by the
tensor product is simple, like every object of a 2-category of copies of it; in the pointed line
model on a preordered set the simple objects are the minimal elements, and on the two-element
chain the upper object is a nonzero object that is not simple. Among sets, with equalities of
maps as 2-morphisms, the simple objects are computed through monomorphisms: the two-point set
is simple, the one-point set and the three-point set are not. The object of the bicategory of
abelian groups composed by the direct product is simple although its identity 1-morphism is
zero.

`CategoryTheory.Bicategory.BinaryDirectSum A₁ A₂` is a direct sum of two objects of a 2-category
with additive categories of 1-morphisms: an object with inclusions `ιᵢ` and projections `ρᵢ` such
that `ρᵢ ∘ ιᵢ` is isomorphic to the identity of `Aᵢ`, the composites `ρ₂ ∘ ι₁` and `ρ₁ ∘ ι₂` are
zero 1-morphisms, and the identity 1-morphism of the object is a direct sum of `ι₁ ∘ ρ₁` and
`ι₂ ∘ ρ₂`. In a locally additive 2-category any two direct sums of the same pair are equivalent,
a direct sum is zero exactly when both summands are, and a linear 2-functor carries a direct sum
to a direct sum. In the 2-category of additive categories the product of two categories is their
direct sum, which reads the source's example `(∗) ⊞ (∗) = (∗, ∗)` for the category of
finite-dimensional rational vector spaces; in the one-object 2-category of these vector spaces
the object has no direct sum with itself.  In the 2-category of 2-vector spaces over `ℚ`, whose
objects are the natural numbers, the lists `(∗, …, ∗)`, the object `2 = (∗, ∗)` is a direct sum
of two copies of the object `1 = (∗)`, by inclusions with the matrices `(1 0)` and `(0 1)`.

`CategoryTheory.Bicategory.HasFiniteDirectSums B` asks for the empty and the binary direct sums:
the additive categories have them; a bicategory without objects lacks the empty one, and the
2-category on the two categories `0` and `Vect_ℚ` lacks a binary one.

`CategoryTheory.Bicategory.IsLocallyAdditive B` says that `B` is an additive 2-category: the
categories of 1-morphisms have finite direct sums and composition with a 1-morphism on either
side is additive on 2-morphisms. The abelian groups composed by the tensor product, the
finite-dimensional vector spaces composed by the tensor product, and the copies of the
2-category of vector spaces are additive 2-categories, like the 2-category of additive
categories above. The abelian groups composed by the direct product are not one, although
their category of 1-morphisms is additive: `𝟙 × (η + θ)` is not `𝟙 × η + 𝟙 × θ`.

`CategoryTheory.Bicategory.IsLocallySemisimple B` says that `B` is an additive 2-category all
of whose categories of 1-morphisms are semisimple; in a linear 2-category the additivity is
automatic. Then every 1-morphism is a finite direct sum of simple 1-morphisms, composites of
nonzero 2-morphisms between simple 1-morphisms are nonzero, and idempotent 2-morphisms split.
The 2-category of finite-dimensional vector spaces composed by the tensor product, the copies
of it, and the 2-category with one object, one 1-morphism and one 2-morphism are locally
semisimple. The abelian groups composed by the tensor product form an additive 2-category that
is not locally semisimple, and the pointed line model is not locally semisimple either.
-/

namespace CategoryTheory.Bicategory

universe w v u w' v' u' w₀

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-! ### The form of the definition -/

/-- A 1-morphism `f` is fully faithful exactly when, for all 1-morphisms `g` and `h` from any
object into the source of `f`, whiskering with `f` on the right is a bijection from the
2-morphisms `g ⟶ h` to the 2-morphisms `g ≫ f ⟶ h ≫ f`. -/
theorem isFullyFaithful_iff_bijective {A X : B} (f : A ⟶ X) :
    IsFullyFaithful f ↔ ∀ (a : B) (g h : a ⟶ A),
      Function.Bijective fun η : g ⟶ h => η ▷ f := by
  constructor
  · intro hf a g h
    obtain ⟨hfull, hfaith⟩ := hf a
    exact ⟨fun η θ e => (postcomp a f).map_injective e, fun θ => (postcomp a f).map_surjective θ⟩
  · intro hf a
    exact ⟨⟨fun {g h} θ => (hf a g h).2 θ⟩, ⟨fun {g h} η θ e => (hf a g h).1 e⟩⟩

/-! ### Properties -/

/-- The property passes along an isomorphism of 1-morphisms. -/
theorem isFullyFaithful_of_iso {A X : B} {f g : A ⟶ X} (e : f ≅ g) (hf : IsFullyFaithful f) :
    IsFullyFaithful g := fun a =>
  have e' : postcomp a f ≅ postcomp a g := (postcomposing a A X).mapIso e
  have := (hf a).1
  have := (hf a).2
  ⟨Functor.Full.of_iso e', Functor.Faithful.of_iso e'⟩

/-- The identity 1-morphism of an object is fully faithful. -/
theorem isFullyFaithful_id (A : B) : IsFullyFaithful (𝟙 A) := fun a =>
  have e : 𝟭 (a ⟶ A) ≅ postcomp a (𝟙 A) := (rightUnitorNatIso a A).symm
  ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

/-- The composite of two fully faithful 1-morphisms is fully faithful. -/
theorem isFullyFaithful_comp {A X Y : B} {f : A ⟶ X} {g : X ⟶ Y} (hf : IsFullyFaithful f)
    (hg : IsFullyFaithful g) : IsFullyFaithful (f ≫ g) := fun a =>
  have e : postcomp a f ⋙ postcomp a g ≅ postcomp a (f ≫ g) := associatorNatIsoLeft a f g
  have := (hf a).1
  have := (hf a).2
  have := (hg a).1
  have := (hg a).2
  ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

/-- The 1-morphism of an equivalence is fully faithful. -/
theorem isFullyFaithful_equivalence {A X : B} (e : Bicategory.Equivalence A X) :
    IsFullyFaithful e.hom := fun a => by
  let E : (a ⟶ A) ≌ (a ⟶ X) := CategoryTheory.Equivalence.mk (postcomp a e.hom)
    (postcomp a e.inv)
    ((rightUnitorNatIso a A).symm ≪≫ (postcomposing a A A).mapIso e.unit ≪≫
      (associatorNatIsoLeft a e.hom e.inv).symm)
    (associatorNatIsoLeft a e.inv e.hom ≪≫ (postcomposing a X X).mapIso e.counit ≪≫
      rightUnitorNatIso a X)
  exact ⟨E.full_functor, E.faithful_functor⟩

end General

section LocallyDiscrete

variable {C : Type u} [Category.{v} C]

/-! ### The locally discrete bicategory of a category -/

/-- In the locally discrete bicategory of a category, whose 2-morphisms are the equalities of
morphisms, a 1-morphism is fully faithful exactly when it is a monomorphism. -/
theorem isFullyFaithful_locallyDiscrete_iff {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    IsFullyFaithful f ↔ Mono f.as := by
  rw [isFullyFaithful_iff_bijective]
  constructor
  · intro h
    refine ⟨fun {Z} g₁ g₂ e => ?_⟩
    have e' : (Quiver.Hom.toLoc g₁ : LocallyDiscrete.mk Z ⟶ X) ≫ f = Quiver.Hom.toLoc g₂ ≫ f :=
      Discrete.ext e
    obtain ⟨η, -⟩ := (h (LocallyDiscrete.mk Z) (Quiver.Hom.toLoc g₁) (Quiver.Hom.toLoc g₂)).2
      (eqToHom e')
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom η)
  · intro hmono a g h
    refine ⟨fun η θ _ => Subsingleton.elim _ _, fun θ => ?_⟩
    have e : g.as ≫ f.as = h.as ≫ f.as := congrArg Discrete.as (LocallyDiscrete.eq_of_hom θ)
    have e' : g = h := Discrete.ext ((cancel_mono f.as).mp e)
    exact ⟨eqToHom e', Subsingleton.elim _ _⟩

end LocallyDiscrete

section Cat

/-! ### The bicategory of categories -/

/-- In the bicategory of small categories, a functor is a fully faithful 1-morphism exactly when
it is a full and faithful functor. -/
theorem isFullyFaithful_cat_iff {C D : Cat.{u, u}} (F : C ⟶ D) :
    IsFullyFaithful F ↔ F.toFunctor.Full ∧ F.toFunctor.Faithful := by
  rw [isFullyFaithful_iff_bijective]
  constructor
  · intro h
    let pt : C → (Cat.of (Discrete PUnit.{u + 1}) ⟶ C) := fun x =>
      Cat.Hom.ofFunctor (Functor.fromPUnit x)
    let nt : ∀ {x y : C}, (x ⟶ y) → (pt x ⟶ pt y) := fun f =>
      Cat.Hom₂.ofNatTrans (Discrete.natTrans fun _ => f)
    constructor
    · refine ⟨fun {x y} φ => ?_⟩
      obtain ⟨η, hη⟩ := (h _ (pt x) (pt y)).2 (Cat.Hom₂.ofNatTrans (Discrete.natTrans fun _ => φ))
      exact ⟨η.toNatTrans.app ⟨⟨⟩⟩, congrArg (fun θ => θ.toNatTrans.app ⟨⟨⟩⟩) hη⟩
    · refine ⟨fun {x y} f g e => ?_⟩
      have h1 : nt f = nt g := by
        apply (h _ (pt x) (pt y)).1
        apply Cat.Hom₂.ext
        ext ⟨⟨⟩⟩
        exact e
      exact congrArg (fun θ => θ.toNatTrans.app ⟨⟨⟩⟩) h1
  · rintro ⟨hfull, hfaith⟩ a G H
    constructor
    · intro η θ e
      apply Cat.Hom₂.ext
      ext x
      have := congrArg (fun θ => θ.toNatTrans.app x) e
      simp only [Cat.whiskerRight_app] at this
      exact F.toFunctor.map_injective this
    · intro θ
      refine ⟨Cat.Hom₂.ofNatTrans
        (((Functor.FullyFaithful.ofFullyFaithful F.toFunctor).whiskeringRight a).preimage
          θ.toNatTrans), ?_⟩
      apply Cat.Hom₂.ext
      ext x
      simp [Functor.FullyFaithful.whiskeringRight]

/-- The inclusion of the ordered set `{0, 1}` in the ordered set of natural numbers, a functor
between categories, is a fully faithful 1-morphism of the bicategory of categories. -/
theorem isFullyFaithful_cat_fin_nat :
    IsFullyFaithful
      (Monotone.functor (f := fun i : Fin 2 => (i : ℕ)) fun _ _ h => h).toCatHom := by
  rw [isFullyFaithful_cat_iff]
  have hfull : (Monotone.functor (f := fun i : Fin 2 => (i : ℕ)) fun _ _ h => h).Full :=
    ⟨fun {i j} f => ⟨homOfLE (Fin.le_def.mpr (leOfHom f)), Subsingleton.elim _ _⟩⟩
  have hfaith : (Monotone.functor (f := fun i : Fin 2 => (i : ℕ)) fun _ _ h => h).Faithful :=
    ⟨fun {i j} f g _ => Subsingleton.elim _ _⟩
  exact ⟨hfull, hfaith⟩

/-- The functor from the ordered set of natural numbers to the one-point ordered set is not a
fully faithful 1-morphism: it is faithful, but not full, as `1 ≤ 0` fails in `ℕ`. -/
theorem not_isFullyFaithful_cat_nat_punit :
    ¬ IsFullyFaithful
      (Monotone.functor (f := fun _ : ℕ => PUnit.unit) fun _ _ _ => le_rfl).toCatHom := by
  rw [isFullyFaithful_cat_iff]
  rintro ⟨⟨hfull⟩, -⟩
  obtain ⟨f, -⟩ := hfull (X := (1 : ℕ)) (Y := (0 : ℕ)) (𝟙 _)
  have f' : (1 : ℕ) ⟶ (0 : ℕ) := f
  exact Nat.not_succ_le_zero 0 (leOfHom f')

end Cat

section Examples

/-! ### Examples and non-examples -/

/-- Among sets, with equalities of maps as 2-morphisms, the inclusion of a point in the
two-point set is a fully faithful 1-morphism. -/
theorem isFullyFaithful_point_bool :
    IsFullyFaithful (Quiver.Hom.toLoc (↾fun _ : Unit => true) :
      LocallyDiscrete.mk Unit ⟶ LocallyDiscrete.mk Bool) := by
  rw [isFullyFaithful_locallyDiscrete_iff, Quiver.Hom.toLoc_as, mono_iff_injective]
  intro x y _
  rfl

/-- Among sets, the map of the two-point set to a point is not a fully faithful 1-morphism:
whiskering with it identifies the two maps of a point to the two-point set. -/
theorem not_isFullyFaithful_bool_point :
    ¬ IsFullyFaithful (Quiver.Hom.toLoc (↾fun _ : Bool => ()) :
      LocallyDiscrete.mk Bool ⟶ LocallyDiscrete.mk Unit) := by
  rw [isFullyFaithful_locallyDiscrete_iff, Quiver.Hom.toLoc_as, mono_iff_injective]
  intro h
  exact Bool.noConfusion (h (a₁ := true) (a₂ := false) rfl)

end Examples

section Simple

open Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-! ### Simple objects: the form of the definition and first properties -/

/-- An object is simple exactly when it is not a zero object and every fully faithful
1-morphism into it has a zero object as its source or is an equivalence, in the sense that it
has an inverse up to isomorphism. -/
theorem isSimple_iff_forall_isEquivalence (X : B) :
    IsSimple X ↔ ¬IsZeroObject X ∧
      ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f → IsZeroObject A ∨ IsEquivalence f :=
  isSimple_iff_isEquivalence X

/-- A zero object is not simple. -/
theorem not_isSimple_of_isZeroObject {X : B} (h : IsZeroObject X) : ¬IsSimple X :=
  h.not_isSimple

/-- A simple object has a 1-endomorphism that is not a zero object of its category of
1-endomorphisms. -/
theorem exists_not_isZero_of_isSimple {X : B} (h : IsSimple X) : ∃ f : X ⟶ X, ¬IsZero f :=
  exists_not_isZero_of_not_isZeroObject h.1

/-- A subobject of a simple object is zero or everything: the source of a fully faithful
1-morphism into a simple object is a zero object or is equivalent to the simple object. -/
theorem isZeroObject_or_equivalent_of_isSimple {X A : B} (hX : IsSimple X) (f : A ⟶ X)
    (hf : IsFullyFaithful f) : IsZeroObject A ∨ Equivalent B A X :=
  (((isSimple_iff_isEquivalence X).1 hX).2 A f hf).imp_right fun h => ⟨f, h⟩

/-- An object equivalent to a simple object is simple. -/
theorem isSimple_of_equivalent {X Y : B} (hX : IsSimple X) (h : Equivalent B X Y) :
    IsSimple Y :=
  hX.of_equivalent h

/-- In an additive 2-category the zero objects are the objects whose identity 1-morphism is a
zero 1-morphism.  So an object of an additive 2-category is simple exactly when its identity
1-morphism is not zero and every fully faithful 1-morphism into it is an equivalence or has a
source whose identity 1-morphism is zero. -/
theorem isSimple_iff_not_isZero_id [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]
    (X : B) :
    IsSimple X ↔ ¬IsZero (𝟙 X) ∧
      ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f → IsZero (𝟙 A) ∨ IsEquivalence f := by
  simp only [isSimple_iff_isEquivalence, IsLocallyAdditive.isZeroObject_iff_isZero_id]

end Simple

section SimpleExamples

open Limits

/-! ### Simple objects: examples in linear 2-categories -/

/-- The one object of the 2-category of finite-dimensional vector spaces over a field, whose
1-morphisms are the vector spaces composed by the tensor product, is simple: a fully faithful
1-morphism into it is a line, which is an equivalence. -/
theorem isSimple_deloopVect (K : Type u) [Field K] :
    IsSimple (MonoidalSingleObj.star (FGModuleCat.{u} K)) :=
  MonoidalSingleObj.isSimple_fgModuleCat K _

/-- The one object of the 2-category of finite-dimensional rational vector spaces is simple. -/
theorem isSimple_deloopVect_rat : IsSimple (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  isSimple_deloopVect ℚ

/-- Every object of a 2-category of copies of the 2-category of finite-dimensional vector
spaces, glued along an equivalence relation, is simple. -/
theorem isSimple_vecCopies (k : Type) [Field k] {I : Type} (r : Setoid I) (i : VecCopies k r) :
    IsSimple i :=
  VecCopies.isSimple i

open Canon.PointedLineModel in
/-- In the pointed line model on a preordered set, where there is a line from `a` to `b` when
`a ≤ b`, an object is simple exactly when it is minimal: everything below it is also above
it. -/
theorem isSimple_pointedLineModel_iff {K : Type u} [Field K] {P : Type v} [Preorder P]
    (a : Pt K P) : IsSimple a ↔ ∀ b : P, b ≤ a.pt → a.pt ≤ b := by
  rw [isSimple_iff_isEquivalence]
  constructor
  · intro h b hb
    rcases h.2 ⟨b⟩ (line hb) ((isFullyFaithful_iff _).2 rfl) with h0 | he
    · exact absurd h0 (not_isZeroObject _)
    · exact ((isEquivalence_iff _).1 he).2
  · intro h
    refine ⟨not_isZeroObject a, fun A f hf => Or.inr ?_⟩
    have hl := (isFullyFaithful_iff f).1 hf
    exact (isEquivalence_iff f).2 ⟨hl, h A.pt (Arr.le f hl)⟩

open Canon.PointedLineModel in
/-- On the two-element chain, the lower object of the pointed line model is simple. -/
theorem isSimple_pointedLineModel_false : IsSimple (⟨false⟩ : Pt ℚ Bool) :=
  (isSimple_pointedLineModel_iff _).2 fun b _ => Bool.false_le b

open Canon.PointedLineModel in
/-- On the two-element chain, the upper object of the pointed line model is not a zero object
and is not simple: the line from the lower object is fully faithful, its source is not a zero
object and it is not an equivalence. -/
theorem not_isSimple_pointedLineModel_true :
    ¬IsZeroObject (⟨true⟩ : Pt ℚ Bool) ∧ ¬IsSimple (⟨true⟩ : Pt ℚ Bool) :=
  ⟨not_isZeroObject _, fun h =>
    absurd ((isSimple_pointedLineModel_iff _).1 h false (Bool.false_le true)) (by decide)⟩

/-- The object of the 2-category with one object, one 1-morphism and one 2-morphism is a zero
object, and so it is not simple. -/
theorem not_isSimple_terminal (a : LocallyDiscrete (Discrete PUnit.{1})) :
    IsZeroObject a ∧ ¬IsSimple a :=
  ⟨LocallyDiscrete.isZeroObject a, (LocallyDiscrete.isZeroObject a).not_isSimple⟩

/-! ### Simple objects: sets and maps -/

/-- In the locally discrete bicategory of a category, whose 2-morphisms are the equalities of
morphisms, an object is simple exactly when it has an endomorphism other than the identity and
every monomorphism into it is an isomorphism or has a source whose only endomorphism is the
identity. -/
theorem isSimple_locallyDiscrete_iff {C : Type u} [Category.{v} C] (X : LocallyDiscrete C) :
    IsSimple X ↔ (∃ g : X.as ⟶ X.as, g ≠ 𝟙 X.as) ∧
      ∀ (A : C) (f : A ⟶ X.as), Mono f → (∀ g : A ⟶ A, g = 𝟙 A) ∨ IsIso f := by
  unfold IsSimple
  rw [LocallyDiscrete.isZeroObject_iff, not_forall]
  refine and_congr Iff.rfl ⟨fun h A f hf => ?_, fun h A f hf => ?_⟩
  · have := h (LocallyDiscrete.mk A) (Quiver.Hom.toLoc f)
      ((isFullyFaithful_locallyDiscrete_iff _).2 hf)
    rwa [LocallyDiscrete.isZeroObject_iff, LocallyDiscrete.exists_equivalence_iff_isIso] at this
  · have := h A.as f.as ((isFullyFaithful_locallyDiscrete_iff f).1 hf)
    rwa [LocallyDiscrete.isZeroObject_iff, LocallyDiscrete.exists_equivalence_iff_isIso]

/-- Among sets, with equalities of maps as 2-morphisms, the two-point set is simple: it has a
map to itself other than the identity, and a set that injects into it has at most one point,
hence only one map to itself, or has two points, and then the injection is a bijection. -/
theorem isSimple_locallyDiscrete_bool : IsSimple (LocallyDiscrete.mk Bool) := by
  rw [isSimple_locallyDiscrete_iff]
  refine ⟨⟨↾not, fun h => Bool.noConfusion (congrArg (fun f : Bool ⟶ Bool => f true) h)⟩,
    fun A f hf => ?_⟩
  have hinj : Function.Injective f := (mono_iff_injective f).1 hf
  by_cases hA : Subsingleton A
  · exact Or.inl fun g => by
      ext x
      exact Subsingleton.elim _ _
  · refine Or.inr ((isIso_iff_bijective f).2 ⟨hinj, fun b => ?_⟩)
    rw [not_subsingleton_iff_nontrivial] at hA
    obtain ⟨x, y, hxy⟩ := hA
    have hf := hinj.ne hxy
    by_cases hx : f x = b
    · exact ⟨x, hx⟩
    · refine ⟨y, ?_⟩
      revert hf hx
      cases f x <;> cases f y <;> cases b <;> simp

/-- Among sets, the one-point set is a zero object, and so it is not simple: its only map to
itself is the identity. -/
theorem not_isSimple_locallyDiscrete_unit : ¬IsSimple (LocallyDiscrete.mk Unit) := by
  rw [isSimple_locallyDiscrete_iff]
  rintro ⟨⟨g, hg⟩, -⟩
  exact hg (by ext)

/-- Among sets, the three-point set is not simple: the two-point set injects into it, has a
map to itself other than the identity, and the injection is not a bijection. -/
theorem not_isSimple_locallyDiscrete_fin_three : ¬IsSimple (LocallyDiscrete.mk (Fin 3)) := by
  rw [isSimple_locallyDiscrete_iff]
  rintro ⟨-, h⟩
  have hmono : Mono (↾fun b : Bool => (if b then 1 else 0 : Fin 3)) := by
    rw [mono_iff_injective]
    intro x y
    cases x <;> cases y <;> simp
  rcases h Bool (↾fun b : Bool => (if b then 1 else 0 : Fin 3)) hmono with h1 | h2
  · exact Bool.noConfusion (congrArg (fun f : Bool ⟶ Bool => f true) (h1 (↾not)))
  · obtain ⟨b, hb⟩ := ((isIso_iff_bijective _).1 h2).2 (2 : Fin 3)
    revert hb
    cases b <;> decide

/-! ### Simple objects: the identity 1-morphism outside additive 2-categories -/

/-- The object of the bicategory of abelian groups composed by the direct product is simple,
although its identity 1-morphism, the zero group, is a zero object of the category of abelian
groups: a zero object of a bicategory is an object whose category of 1-endomorphisms is trivial,
and outside additive 2-categories this asks more than a zero identity 1-morphism. -/
theorem isSimple_abProductDeloop : IsSimple AbProductDeloop.star :=
  AbProductDeloop.isSimple_star

/-- The identity 1-morphism of the simple object of the bicategory of abelian groups composed
by the direct product is a zero object of its category of 1-endomorphisms. -/
theorem isSimple_and_isZero_id_abProductDeloop :
    IsSimple AbProductDeloop.star ∧
      @IsZero _ _ (𝟙 AbProductDeloop.star) :=
  ⟨AbProductDeloop.isSimple_star, AbProductDeloop.isZero_id_star⟩

end SimpleExamples

section DirectSum

open Limits ZeroObject

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {X₁ X₂ : B}

/-! ### Direct sums: the three requirements -/

/-- The composite `ρ₂ ∘ ι₁` of a direct sum is a zero object in the sense of the source: its
only endomorphism is zero. -/
theorem BinaryDirectSum.subsingleton_end_ι₁_π₂ (S : BinaryDirectSum X₁ X₂) :
    Subsingleton (S.ι₁ ≫ S.π₂ ⟶ S.ι₁ ≫ S.π₂) :=
  ⟨fun _ _ => S.isZero_ι₁_π₂.eq_of_src _ _⟩

/-- The composite `ρ₁ ∘ ι₂` of a direct sum is a zero object in the sense of the source: its
only endomorphism is zero. -/
theorem BinaryDirectSum.subsingleton_end_ι₂_π₁ (S : BinaryDirectSum X₁ X₂) :
    Subsingleton (S.ι₂ ≫ S.π₁ ⟶ S.ι₂ ≫ S.π₁) :=
  ⟨fun _ _ => S.isZero_ι₂_π₁.eq_of_src _ _⟩

/-- Every 2-morphism out of the composite `ρ₂ ∘ ι₁` of a direct sum is the unique 2-morphism
out of a zero object. -/
theorem BinaryDirectSum.eq_to_of_ι₁_π₂ (S : BinaryDirectSum X₁ X₂) {g : X₁ ⟶ X₂}
    (η : S.ι₁ ≫ S.π₂ ⟶ g) : η = S.isZero_ι₁_π₂.to_ g :=
  S.isZero_ι₁_π₂.eq_of_src _ _

/-- Every 2-morphism into the composite `ρ₁ ∘ ι₂` of a direct sum is the unique 2-morphism
into a zero object. -/
theorem BinaryDirectSum.eq_from_of_ι₂_π₁ (S : BinaryDirectSum X₁ X₂) {g : X₂ ⟶ X₁}
    (η : g ⟶ S.ι₂ ≫ S.π₁) : η = S.isZero_ι₂_π₁.from_ g :=
  S.isZero_ι₂_π₁.eq_of_tgt _ _

/-- The third requirement in the form recalled by the source for a linear category: there are
projections `p₁`, `p₂` from the identity 1-morphism of `A₁ ⊞ A₂` to `ι₁ ∘ ρ₁` and `ι₂ ∘ ρ₂` and
inclusions `i₁`, `i₂` back, with `pⱼ ∘ iⱼ = 1`, `p₂ ∘ i₁ = 0`, `p₁ ∘ i₂ = 0` and
`i₁ ∘ p₁ + i₂ ∘ p₂ = 1`. -/
theorem BinaryDirectSum.exists_projections_inclusions (S : BinaryDirectSum X₁ X₂) :
    ∃ (p₁ : 𝟙 S.pt ⟶ S.π₁ ≫ S.ι₁) (p₂ : 𝟙 S.pt ⟶ S.π₂ ≫ S.ι₂)
      (i₁ : S.π₁ ≫ S.ι₁ ⟶ 𝟙 S.pt) (i₂ : S.π₂ ≫ S.ι₂ ⟶ 𝟙 S.pt),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧
        p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  refine ⟨S.biconeIso.inv ≫ S.bicone.fst, S.biconeIso.inv ≫ S.bicone.snd,
    S.bicone.inl ≫ S.biconeIso.hom, S.bicone.inr ≫ S.biconeIso.hom, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · have h := IsBilimit.binary_total S.isBilimit
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, h,
      Category.id_comp, Iso.inv_hom_id]

/-- The identity 1-morphism of a direct sum is isomorphic to the chosen direct sum of the
1-morphisms `ι₁ ∘ ρ₁` and `ι₂ ∘ ρ₂`, when the latter exists. -/
theorem BinaryDirectSum.nonempty_id_iso_biprod (S : BinaryDirectSum X₁ X₂)
    [HasBinaryBiproduct (S.π₁ ≫ S.ι₁) (S.π₂ ≫ S.ι₂)] :
    Nonempty (𝟙 S.pt ≅ (S.π₁ ≫ S.ι₁) ⊞ (S.π₂ ≫ S.ι₂)) :=
  ⟨S.biconeIso.symm ≪≫ biprod.uniqueUpToIso _ _ S.isBilimit⟩

/-- A direct sum of `A₁` and `A₂` exists exactly when some object carries inclusions and
projections that satisfy the three requirements of the source: the isomorphisms and the direct
sum of 1-morphisms kept in the structure are witnesses of these requirements. -/
theorem nonempty_binaryDirectSum_iff :
    Nonempty (BinaryDirectSum X₁ X₂) ↔
      ∃ (P : B) (ι₁ : X₁ ⟶ P) (ι₂ : X₂ ⟶ P) (ρ₁ : P ⟶ X₁) (ρ₂ : P ⟶ X₂),
        Nonempty (ι₁ ≫ ρ₁ ≅ 𝟙 X₁) ∧ Nonempty (ι₂ ≫ ρ₂ ≅ 𝟙 X₂) ∧
        IsZero (ι₁ ≫ ρ₂) ∧ IsZero (ι₂ ≫ ρ₁) ∧
        ∃ c : BinaryBicone (ρ₁ ≫ ι₁) (ρ₂ ≫ ι₂), Nonempty c.IsBilimit ∧ Nonempty (c.pt ≅ 𝟙 P) := by
  constructor
  · rintro ⟨S⟩
    exact ⟨S.pt, S.ι₁, S.ι₂, S.π₁, S.π₂, ⟨S.ιπ₁⟩, ⟨S.ιπ₂⟩, S.isZero_ι₁_π₂, S.isZero_ι₂_π₁,
      S.bicone, ⟨S.isBilimit⟩, ⟨S.biconeIso⟩⟩
  · rintro ⟨P, ι₁, ι₂, ρ₁, ρ₂, ⟨e₁⟩, ⟨e₂⟩, z₁, z₂, c, ⟨hc⟩, ⟨e⟩⟩
    exact ⟨⟨P, ι₁, ι₂, ρ₁, ρ₂, e₁, e₂, z₁, z₂, c, hc, e⟩⟩

/-- A direct sum of `A₁` and `A₂` is a direct sum of `A₂` and `A₁`, with the inclusions and
the projections exchanged. -/
def BinaryDirectSum.swap (S : BinaryDirectSum X₁ X₂) : BinaryDirectSum X₂ X₁ where
  pt := S.pt
  ι₁ := S.ι₂
  ι₂ := S.ι₁
  π₁ := S.π₂
  π₂ := S.π₁
  ιπ₁ := S.ιπ₂
  ιπ₂ := S.ιπ₁
  isZero_ι₁_π₂ := S.isZero_ι₂_π₁
  isZero_ι₂_π₁ := S.isZero_ι₁_π₂
  bicone :=
    { pt := S.bicone.pt
      fst := S.bicone.snd
      snd := S.bicone.fst
      inl := S.bicone.inr
      inr := S.bicone.inl
      inl_fst := S.bicone.inr_snd
      inl_snd := S.bicone.inr_fst
      inr_fst := S.bicone.inl_snd
      inr_snd := S.bicone.inl_fst }
  isBilimit := isBinaryBilimitOfTotal _ ((add_comm _ _).trans (IsBilimit.binary_total S.isBilimit))
  biconeIso := S.biconeIso

/-! ### Properties in a locally additive 2-category -/

/-- In a locally additive 2-category, a direct sum is a zero object, in the sense that its
identity 1-morphism is zero, exactly when both summands are. -/
theorem BinaryDirectSum.isZero_id_pt_iff [IsLocallyAdditive B] (S : BinaryDirectSum X₁ X₂) :
    IsZero (𝟙 S.pt) ↔ IsZero (𝟙 X₁) ∧ IsZero (𝟙 X₂) := by
  have hl := @IsLocallyAdditive.whiskerLeft_add B _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  constructor
  · intro h
    have key : ∀ {X : B} (ι : X ⟶ S.pt) (π : S.pt ⟶ X), IsZero (ι ≫ π) := fun ι π =>
      (isZero_comp_right_of_add hl ι (isZero_comp_left_of_add hr h π)).of_iso
        (whiskerLeftIso ι (λ_ π).symm)
    exact ⟨(key S.ι₁ S.π₁).of_iso S.ιπ₁.symm, (key S.ι₂ S.π₂).of_iso S.ιπ₂.symm⟩
  · rintro ⟨h₁, h₂⟩
    have key : ∀ {X : B} (π : S.pt ⟶ X) (ι : X ⟶ S.pt), IsZero (𝟙 X) → IsZero (π ≫ ι) :=
      fun π ι h => (isZero_comp_right_of_add hl π (isZero_comp_left_of_add hr h ι)).of_iso
        (whiskerLeftIso π (λ_ ι).symm)
    refine IsZero.of_iso ?_ S.biconeIso.symm
    rw [IsZero.iff_id_eq_zero, ← IsBilimit.binary_total S.isBilimit,
      (key S.π₁ S.ι₁ h₁).eq_of_tgt S.bicone.fst 0, (key S.π₂ S.ι₂ h₂).eq_of_tgt S.bicone.snd 0,
      zero_comp, zero_comp, add_zero]

/-- In a locally additive 2-category, any two direct sums of the same pair of objects are
equivalent: the 1-morphism `ι₁' ∘ ρ₁ ⊕ ι₂' ∘ ρ₂` from one to the other is an equivalence. -/
theorem BinaryDirectSum.equivalent_pt [IsLocallyAdditive B] (S T : BinaryDirectSum X₁ X₂) :
    Equivalent B S.pt T.pt := by
  have hl := @IsLocallyAdditive.whiskerLeft_add B _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  have hB : ∀ a b : B, HasBinaryBiproducts (a ⟶ b) := fun a b =>
    hasBinaryBiproducts_of_finite_biproducts (a ⟶ b)
  -- the comparison 1-morphism from one direct sum to another, followed by the one back
  have key : ∀ S T : BinaryDirectSum X₁ X₂,
      Nonempty (((S.π₁ ≫ T.ι₁) ⊞ (S.π₂ ≫ T.ι₂)) ≫ ((T.π₁ ≫ S.ι₁) ⊞ (T.π₂ ≫ S.ι₂)) ≅
        𝟙 S.pt) := fun S T => by
    have e₁₁ : (S.π₁ ≫ T.ι₁) ≫ (T.π₁ ≫ S.ι₁) ≅ S.π₁ ≫ S.ι₁ :=
      α_ _ _ _ ≪≫ whiskerLeftIso S.π₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso T.ιπ₁ S.ι₁ ≪≫ λ_ _)
    have e₂₂ : (S.π₂ ≫ T.ι₂) ≫ (T.π₂ ≫ S.ι₂) ≅ S.π₂ ≫ S.ι₂ :=
      α_ _ _ _ ≪≫ whiskerLeftIso S.π₂ ((α_ _ _ _).symm ≪≫ whiskerRightIso T.ιπ₂ S.ι₂ ≪≫ λ_ _)
    have z₁₂ : IsZero ((S.π₁ ≫ T.ι₁) ≫ (T.π₂ ≫ S.ι₂)) :=
      (isZero_comp_right_of_add hl S.π₁ (isZero_comp_left_of_add hr T.isZero_ι₁_π₂ S.ι₂)).of_iso
        (α_ _ _ _ ≪≫ whiskerLeftIso S.π₁ (α_ _ _ _).symm)
    have z₂₁ : IsZero ((S.π₂ ≫ T.ι₂) ≫ (T.π₁ ≫ S.ι₁)) :=
      (isZero_comp_right_of_add hl S.π₂ (isZero_comp_left_of_add hr T.isZero_ι₂_π₁ S.ι₁)).of_iso
        (α_ _ _ _ ≪≫ whiskerLeftIso S.π₂ (α_ _ _ _).symm)
    exact ⟨biprodWhiskerRightIso hr _ _ _ ≪≫
      biprod.mapIso
        (whiskerLeftBiprodIso hl _ _ _ ≪≫ (isoBiprodZero z₁₂).symm ≪≫ e₁₁)
        (whiskerLeftBiprodIso hl _ _ _ ≪≫ (isoZeroBiprod z₂₁).symm ≪≫ e₂₂) ≪≫
      (biprod.uniqueUpToIso _ _ S.isBilimit).symm ≪≫ S.biconeIso⟩
  obtain ⟨e⟩ := key S T
  obtain ⟨e'⟩ := key T S
  exact ⟨(S.π₁ ≫ T.ι₁) ⊞ (S.π₂ ≫ T.ι₂), (T.π₁ ≫ S.ι₁) ⊞ (T.π₂ ≫ S.ι₂), ⟨e.symm⟩, ⟨e'⟩⟩

/-- In a locally additive 2-category, an object `A` is a direct sum of itself and any zero
object, with the identity as first inclusion and first projection. -/
theorem exists_binaryDirectSum_of_isZero [IsLocallyAdditive B] (A : B) {Z : B}
    (hZ : IsZero (𝟙 Z)) : ∃ S : BinaryDirectSum A Z, S.pt = A := by
  have hl := @IsLocallyAdditive.whiskerLeft_add B _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  have h₁ : Limits.HasZeroObject (Z ⟶ A) := hasZeroObject_of_hasFiniteBiproducts _
  have h₂ : Limits.HasZeroObject (A ⟶ Z) := hasZeroObject_of_hasFiniteBiproducts _
  have zl : ∀ {Y : B} (f : Z ⟶ Y), IsZero f := fun f =>
    (isZero_comp_left_of_add hr hZ f).of_iso (λ_ f).symm
  have zr : ∀ {Y : B} (f : Y ⟶ Z), IsZero f := fun f =>
    (isZero_comp_right_of_add hl f hZ).of_iso (ρ_ f).symm
  let ι₂ : Z ⟶ A := 0
  let π₂ : A ⟶ Z := 0
  have hz : IsZero (π₂ ≫ ι₂) := isZero_comp_left_of_add hr (zr π₂) ι₂
  let c : BinaryBicone (𝟙 A ≫ 𝟙 A) (π₂ ≫ ι₂) :=
    { pt := 𝟙 A ≫ 𝟙 A
      fst := 𝟙 _
      snd := 0
      inl := 𝟙 _
      inr := 0
      inl_fst := Category.id_comp _
      inl_snd := comp_zero
      inr_fst := zero_comp
      inr_snd := hz.eq_of_src _ _ }
  exact ⟨
    { pt := A
      ι₁ := 𝟙 A
      ι₂ := ι₂
      π₁ := 𝟙 A
      π₂ := π₂
      ιπ₁ := λ_ _
      ιπ₂ := (zl _).iso (zl _)
      isZero_ι₁_π₂ := zr _
      isZero_ι₂_π₁ := zl _
      bicone := c
      isBilimit := isBinaryBilimitOfTotal c (by simp [c])
      biconeIso := λ_ _ }, rfl⟩

/-- In a locally additive 2-category, a direct sum of an object `A` and a zero object is
equivalent to `A`. -/
theorem BinaryDirectSum.equivalent_pt_of_isZero [IsLocallyAdditive B] {A Z : B}
    (S : BinaryDirectSum A Z) (hZ : IsZero (𝟙 Z)) : Equivalent B S.pt A := by
  obtain ⟨T, hT⟩ := exists_binaryDirectSum_of_isZero A hZ
  have h := S.equivalent_pt T
  rwa [hT] at h

/-! ### Linear 2-functors -/

/-- A linear 2-functor carries a direct sum of `A₁` and `A₂` to a direct sum of their images:
the images of the inclusions and of the projections satisfy the three requirements. -/
noncomputable def BinaryDirectSum.map (k : Type w₀) [Field k] {C : Type u'}
    [Bicategory.{w', v'} C] [∀ a b : B, Linear k (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] (F : Pseudofunctor B C) [F.LocallyLinear k]
    (S : BinaryDirectSum X₁ X₂) : BinaryDirectSum (F.obj X₁) (F.obj X₂) :=
  haveI _add : ∀ a b : B, (F.mapFunctor a b).Additive := fun _ _ =>
    ⟨fun {_ _} {η θ} => Pseudofunctor.LocallyLinear.map₂_add k η θ⟩
  { pt := F.obj S.pt
    ι₁ := F.map S.ι₁
    ι₂ := F.map S.ι₂
    π₁ := F.map S.π₁
    π₂ := F.map S.π₂
    ιπ₁ := (F.mapComp S.ι₁ S.π₁).symm ≪≫ (F.mapFunctor _ _).mapIso S.ιπ₁ ≪≫ F.mapId X₁
    ιπ₂ := (F.mapComp S.ι₂ S.π₂).symm ≪≫ (F.mapFunctor _ _).mapIso S.ιπ₂ ≪≫ F.mapId X₂
    isZero_ι₁_π₂ := ((F.mapFunctor _ _).map_isZero S.isZero_ι₁_π₂).of_iso
      (F.mapComp S.ι₁ S.π₂).symm
    isZero_ι₂_π₁ := ((F.mapFunctor _ _).map_isZero S.isZero_ι₂_π₁).of_iso
      (F.mapComp S.ι₂ S.π₁).symm
    bicone := binaryBiconeOfIso ((F.mapFunctor _ _).mapBinaryBicone S.bicone)
      (F.mapComp S.π₁ S.ι₁) (F.mapComp S.π₂ S.ι₂)
    isBilimit := binaryBiconeOfIsoIsBilimit
      (mapBinaryBiconeIsBilimit (F.mapFunctor _ _) S.isBilimit) _ _
    biconeIso := (F.mapFunctor _ _).mapIso S.biconeIso ≪≫ F.mapId S.pt }

/-- The object, the inclusions and the projections of the image of a direct sum under a linear
2-functor are the images of those of the direct sum. -/
theorem BinaryDirectSum.map_pt_ι_π (k : Type w₀) [Field k] {C : Type u'}
    [Bicategory.{w', v'} C] [∀ a b : B, Linear k (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] (F : Pseudofunctor B C) [F.LocallyLinear k]
    (S : BinaryDirectSum X₁ X₂) :
    (S.map k F).pt = F.obj S.pt ∧ (S.map k F).ι₁ = F.map S.ι₁ ∧ (S.map k F).ι₂ = F.map S.ι₂ ∧
      (S.map k F).π₁ = F.map S.π₁ ∧ (S.map k F).π₂ = F.map S.π₂ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DirectSum

section AdditiveCategories

open Canon.AdditiveCategoryModel

/-! ### Direct sums of additive categories -/

/-- The 2-category of additive categories, additive functors and natural transformations is
locally additive. -/
theorem isLocallyAdditive_addCat : IsLocallyAdditive AddCat :=
  { homBiproducts := AddCat.hasFiniteBiproducts_hom
    whiskerLeft_add := AddCat.whiskerLeft_add
    add_whiskerRight := AddCat.add_whiskerRight }

/-- The product `C × D` of two additive categories is a direct sum of `C` and `D` in the
2-category of additive categories: the inclusions are `X ↦ (X, 0)` and `Y ↦ (0, Y)`, the
projections are the two projections, and the identity functor of `C × D` is the direct sum of
the functors `(X, Y) ↦ (X, 0)` and `(X, Y) ↦ (0, Y)`. -/
noncomputable def prodBinaryDirectSum (C D : AddCat) : BinaryDirectSum C D where
  pt := AddCat.prod C D
  ι₁ := AddCat.inl C D
  ι₂ := AddCat.inr C D
  π₁ := AddCat.fst C D
  π₂ := AddCat.snd C D
  ιπ₁ := AddCat.inlFstIso C D
  ιπ₂ := AddCat.inrSndIso C D
  isZero_ι₁_π₂ := AddCat.isZero_inl_snd C D
  isZero_ι₂_π₁ := AddCat.isZero_inr_fst C D
  bicone := AddCat.idBicone C D
  isBilimit := AddCat.idBiconeIsBilimit C D
  biconeIso := Iso.refl _

/-- The source's example `(∗) ⊞ (∗) = (∗, ∗)`, read in additive categories: the category of
pairs of finite-dimensional rational vector spaces is a direct sum of two copies of the category
of finite-dimensional rational vector spaces. -/
theorem exists_binaryDirectSum_vect_vect :
    ∃ S : BinaryDirectSum AddCat.vect AddCat.vect, S.pt = AddCat.prod AddCat.vect AddCat.vect :=
  ⟨prodBinaryDirectSum AddCat.vect AddCat.vect, rfl⟩

/-- Every direct sum of two additive categories `C` and `D` is equivalent to their product. -/
theorem equivalent_pt_prod {C D : AddCat} (S : BinaryDirectSum C D) :
    Equivalent AddCat S.pt (AddCat.prod C D) :=
  haveI := isLocallyAdditive_addCat
  S.equivalent_pt (prodBinaryDirectSum C D)

/-- A direct sum of two additive categories is a zero object, in the sense that its identity
functor is a zero 1-morphism, exactly when both categories are. -/
theorem isZero_id_pt_iff_addCat {C D : AddCat} (S : BinaryDirectSum C D) :
    Limits.IsZero (𝟙 S.pt) ↔ Limits.IsZero (𝟙 C) ∧ Limits.IsZero (𝟙 D) :=
  haveI := isLocallyAdditive_addCat
  S.isZero_id_pt_iff

/-- The category of finite-dimensional rational vector spaces is not a direct sum of two copies
of the additive category all of whose objects are zero. -/
theorem not_exists_binaryDirectSum_trivial_pt_vect :
    ¬∃ S : BinaryDirectSum AddCat.trivial AddCat.trivial, S.pt = AddCat.vect := by
  rintro ⟨S, h⟩
  have h0 : Limits.IsZero (𝟙 S.pt) :=
    (isZero_id_pt_iff_addCat S).2 ⟨AddCat.isZero_of_trivial_left _, AddCat.isZero_of_trivial_left _⟩
  rw [h] at h0
  exact AddCat.not_isZero_id_vect h0

/-- The additive category all of whose objects are zero is not a direct sum of itself and the
category of finite-dimensional rational vector spaces. -/
theorem not_exists_binaryDirectSum_trivial_vect_pt_trivial :
    ¬∃ S : BinaryDirectSum AddCat.trivial AddCat.vect, S.pt = AddCat.trivial := by
  rintro ⟨S, h⟩
  have h0 : Limits.IsZero (𝟙 S.pt) := by
    rw [h]
    exact AddCat.isZero_of_trivial_left _
  exact AddCat.not_isZero_id_vect ((isZero_id_pt_iff_addCat S).1 h0).2

/-! ### Finite direct sums -/

/-- The additive categories have finite direct sums: the category all of whose objects are zero
has a zero identity functor, and any two additive categories have their product. -/
theorem hasFiniteDirectSums_addCat : HasFiniteDirectSums AddCat :=
  { toIsLocallyAdditive := isLocallyAdditive_addCat
    exists_isZero := ⟨AddCat.trivial, AddCat.isZero_of_trivial_left _⟩
    nonempty_binaryDirectSum := fun C D => ⟨prodBinaryDirectSum C D⟩ }

/-- The full sub-2-category on the zero category and the category of finite-dimensional rational
vector spaces is additive and has a zero object, and does not have finite direct sums: the
vector spaces have no direct sum with themselves in it. -/
theorem not_hasFiniteDirectSums_zeroAndVect : ¬ HasFiniteDirectSums ZeroAndVect := fun h => by
  obtain ⟨S⟩ := h.nonempty_binaryDirectSum ZeroAndVect.vectObject ZeroAndVect.vectObject
  exact ZeroAndVect.false_of_vect_directSum S.ι₁ S.ι₂ S.π₁ S.π₂ S.ιπ₁ S.ιπ₂ S.bicone S.biconeIso

/-- A bicategory without objects does not have finite direct sums: it has no empty direct
sum. -/
theorem not_hasFiniteDirectSums_of_isEmpty :
    ∀ (B : Type) [Bicategory.{0, 0} B] [IsEmpty B] [∀ a b : B, Preadditive (a ⟶ b)],
      ¬ HasFiniteDirectSums B := fun _ _ _ _ h =>
  isEmptyElim h.exists_isZero.choose

/-- A bicategory with finite direct sums has a zero object in the sense that its category of
1-endomorphisms is trivial. -/
theorem exists_isZeroObject_of_hasFiniteDirectSums (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [HasFiniteDirectSums B] : ∃ Z : B, IsZeroObject Z :=
  (HasFiniteDirectSums.exists_isZero (B := B)).imp fun Z hZ =>
    (IsLocallyAdditive.isZeroObject_iff_isZero_id Z).2 hZ

end AdditiveCategories

section DeloopVect

open Limits MonoidalCategory

attribute [local instance] MonoidalSingleObj.preadditiveHom

/-! ### The one-object 2-category of vector spaces has no direct sums -/

/-- In the one-object 2-category `B(Vec_ℚ)` of finite-dimensional rational vector spaces, the
object has no direct sum with itself: inclusions and projections with `ρᵢ ∘ ιᵢ` isomorphic to
the identity are lines, and then `ρ₂ ∘ ι₁` is a line and not zero.  This is why the source
passes to the additive completion. -/
theorem isEmpty_binaryDirectSum_deloopVect (X Y : MonoidalSingleObj (FGModuleCat.{0} ℚ)) :
    IsEmpty (BinaryDirectSum X Y) := by
  refine ⟨fun S => ?_⟩
  have hiso : ∀ {V W : FGModuleCat.{0} ℚ}, (V ≅ W) → Module.finrank ℚ V = Module.finrank ℚ W :=
    fun e => ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mapIso e).toLinearEquiv.finrank_eq
  have hmul : ∀ V W : FGModuleCat.{0} ℚ, Module.finrank ℚ (V ⊗ W : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ V * Module.finrank ℚ W := fun _ _ => Module.finrank_tensorProduct
  have hone : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := Module.finrank_self ℚ
  have hz : ∀ V : FGModuleCat.{0} ℚ, IsZero V → Module.finrank ℚ V = 0 := fun V hV => by
    have : Subsingleton V := ModuleCat.subsingleton_of_isZero
      ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero hV)
    exact Module.finrank_zero_of_subsingleton
  let a₁ : FGModuleCat.{0} ℚ := S.ι₁
  let b₁ : FGModuleCat.{0} ℚ := S.π₁
  let a₂ : FGModuleCat.{0} ℚ := S.ι₂
  let b₂ : FGModuleCat.{0} ℚ := S.π₂
  have h₁ : Module.finrank ℚ a₁ * Module.finrank ℚ b₁ = 1 := by
    rw [← hmul, ← hone]
    exact hiso S.ιπ₁
  have h₂ : Module.finrank ℚ a₂ * Module.finrank ℚ b₂ = 1 := by
    rw [← hmul, ← hone]
    exact hiso S.ιπ₂
  have h₁₂ : Module.finrank ℚ a₁ * Module.finrank ℚ b₂ = 0 := by
    rw [← hmul]
    exact hz _ S.isZero_ι₁_π₂
  rcases mul_eq_zero.mp h₁₂ with h | h
  · rw [h, zero_mul] at h₁
    exact zero_ne_one h₁
  · rw [h, mul_zero] at h₂
    exact zero_ne_one h₂

end DeloopVect

section TwoVectorSpaces

/-! ### The direct sum `(∗) ⊞ (∗) = (∗, ∗)` of 2-vector spaces -/

/-- The source's example `(∗) ⊞ (∗) = (∗, ∗)` in the completion of `B(Vec_ℚ)` under direct sums,
whose objects are the lists `(∗, …, ∗)` and whose 1-morphisms are the matrices of vector spaces.
It is taken here in the 2-category of 2-vector spaces of Kapranov and Voevodsky over `ℚ`, in
which the list of length `n` is the natural number `n` and a 1-morphism from `m` to `n` is a
linear functor from the modules over `ℚᵐ` to the modules over `ℚⁿ`, with its `m × n` matrix of
vector spaces.  The object `2 = (∗, ∗)` is a direct sum of two copies of the object `1 = (∗)`:
every coordinate of `2` has dimension `1` in the matrix of exactly one of the two inclusions, so
that these matrices are the rows `(1 0)` and `(0 1)`, and the matrices of the two projections
are their transposes. -/
theorem exists_binaryDirectSum_one_one_twoVect :
    ∃ S : BinaryDirectSum (⟨1⟩ : KV2Vect ℚ) ⟨1⟩, S.pt = ⟨2⟩ ∧
      (∀ j : Fin S.pt.rank,
        Module.finrank ℚ (KV2Vect.Hom.matrix S.ι₁ (0 : Fin 1) j) +
          Module.finrank ℚ (KV2Vect.Hom.matrix S.ι₂ (0 : Fin 1) j) = 1) ∧
      ∀ j : Fin S.pt.rank,
        Module.finrank ℚ (KV2Vect.Hom.matrix S.π₁ j (0 : Fin 1)) =
            Module.finrank ℚ (KV2Vect.Hom.matrix S.ι₁ (0 : Fin 1) j) ∧
          Module.finrank ℚ (KV2Vect.Hom.matrix S.π₂ j (0 : Fin 1)) =
            Module.finrank ℚ (KV2Vect.Hom.matrix S.ι₂ (0 : Fin 1) j) :=
  ⟨KV2Vect.directSumOneOne, rfl, KV2Vect.finrank_matrix_directSumOneOne_ι,
    KV2Vect.finrank_matrix_directSumOneOne_π⟩

end TwoVectorSpaces

section Additive

open Limits

attribute [local instance] MonoidalSingleObj.preadditiveHom

/-! ### Additive 2-categories -/

/-- Form. A bicategory whose categories of 1-morphisms are preadditive is an additive
2-category exactly when these categories have finite direct sums and composition with a
1-morphism, on either side, is an additive functor between them. -/
theorem isLocallyAdditive_iff_additive (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] :
    IsLocallyAdditive B ↔ (∀ a b : B, HasFiniteBiproducts (a ⟶ b)) ∧
      (∀ (a b c : B) (f : a ⟶ b), (precomp c f).Additive) ∧
      ∀ (a b c : B) (h : b ⟶ c), (postcomp a h).Additive :=
  ⟨fun hB => ⟨hB.homBiproducts, fun _ _ _ f => ⟨fun {_ _ _ _} => hB.whiskerLeft_add f _ _⟩,
      fun _ _ _ h => ⟨fun {_ _ _ _} => hB.add_whiskerRight _ _ h⟩⟩,
    fun ⟨h₁, h₂, h₃⟩ =>
      { homBiproducts := h₁
        whiskerLeft_add := fun {_ _ c} f _ _ _ _ => (h₂ _ _ c f).map_add
        add_whiskerRight := fun {a _ _} _ _ _ _ h => (h₃ a _ _ h).map_add }⟩

/-- Example. The abelian groups, composed by the tensor product, with the homomorphisms as
2-morphisms, form an additive 2-category with one object. -/
theorem isLocallyAdditive_moduleCat_int :
    IsLocallyAdditive (MonoidalSingleObj (ModuleCat.{0} ℤ)) :=
  MonoidalSingleObj.isLocallyAdditive _

/-- Example. The finite-dimensional vector spaces over a field, composed by the tensor product,
with the linear maps as 2-morphisms, form an additive 2-category with one object. -/
theorem isLocallyAdditive_fgModuleCat (k : Type) [Field k] :
    IsLocallyAdditive (MonoidalSingleObj (FGModuleCat.{0} k)) :=
  have : HasFiniteBiproducts (FGModuleCat.{0} k) := HasFiniteBiproducts.of_hasFiniteProducts
  MonoidalSingleObj.isLocallyAdditive _

/-- Example. The bicategory of copies of the 2-category of finite-dimensional vector spaces,
which has one object for every element of the index set, is an additive 2-category. -/
theorem isLocallyAdditive_vecCopies (k : Type) [Field k] {I : Type} (r : Setoid I) :
    IsLocallyAdditive (VecCopies k r) :=
  VecCopies.isLocallyAdditive

section Product

attribute [local instance] AbProductDeloop.preadditiveHom

/-- Non-example. The abelian groups, composed by the direct product, with the homomorphisms as
2-morphisms, do not form an additive 2-category: the composition `G × -` is not additive on
homomorphisms, as `𝟙 × 0` is not zero. -/
theorem not_isLocallyAdditive_abProductDeloop : ¬ IsLocallyAdditive AbProductDeloop := fun _ =>
  AbProductDeloop.whiskerLeft_zero_ne_zero (IsLocallyAdditive.whiskerLeft_zero _)

/-- In that bicategory the categories of 1-morphisms do have finite direct sums: it is the
additivity of the composition that fails, so additive categories of 1-morphisms do not make an
additive 2-category. -/
theorem hasFiniteBiproducts_hom_abProductDeloop_and_not_isLocallyAdditive :
    (∀ a b : AbProductDeloop, HasFiniteBiproducts (a ⟶ b)) ∧
      ¬ IsLocallyAdditive AbProductDeloop :=
  ⟨AbProductDeloop.hasFiniteBiproducts_hom, not_isLocallyAdditive_abProductDeloop⟩

end Product

/-- Property. In an additive 2-category, composing with a zero 2-morphism on either side gives
zero, and composing a 1-morphism with a zero 1-morphism on either side gives a zero
1-morphism. -/
theorem whiskerLeft_zero_and_isZero_comp {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B] {a b c : B} (f : a ⟶ b)
    (h : b ⟶ c) :
    (∀ g g' : b ⟶ c, f ◁ (0 : g ⟶ g') = 0) ∧ (∀ g g' : a ⟶ b, (0 : g ⟶ g') ▷ h = 0) ∧
      (IsZero h → IsZero (f ≫ h)) ∧ (IsZero f → IsZero (f ≫ h)) :=
  ⟨fun _ _ => IsLocallyAdditive.whiskerLeft_zero f,
    fun _ _ => IsLocallyAdditive.zero_whiskerRight h,
    IsLocallyAdditive.isZero_comp_of_isZero_right f,
    fun hf => IsLocallyAdditive.isZero_comp_of_isZero_left hf h⟩

/-- Link. For a linear 2-category over a field `k`, being an additive 2-category is the same
as being a locally additive 2-category over `k`
(`CategoryTheory.Bicategory.LocallyAdditive`). -/
theorem isLocallyAdditive_iff_locallyAdditive {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w₀) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] : IsLocallyAdditive B ↔ LocallyAdditive k B :=
  (LocallyAdditiveSanity.locallyAdditive_iff_isLocallyAdditive k B).symm

end Additive

section LocallySemisimple

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-! ### Locally semisimple 2-categories: first properties -/

/-- A locally semisimple 2-category is an additive 2-category. -/
theorem isLocallyAdditive_of_isLocallySemisimple [h : IsLocallySemisimple B] :
    IsLocallyAdditive B :=
  h.toIsLocallyAdditive

/-- In a locally semisimple 2-category every 1-morphism is a direct sum of finitely many simple
1-morphisms. -/
theorem isSemisimpleObject_of_isLocallySemisimple [IsLocallySemisimple B] {a b : B}
    (f : a ⟶ b) : IsSemisimpleObject f :=
  (IsLocallySemisimple.isSemisimpleCategory a b).isSemisimpleObject f

/-- In a locally semisimple 2-category the composite of two nonzero 2-morphisms between simple
1-morphisms is nonzero. -/
theorem comp_ne_zero_of_isLocallySemisimple [IsLocallySemisimple B] {a b : B}
    {f g l : a ⟶ b} [Simple f] [Simple g] [Simple l] {η : f ⟶ g} {θ : g ⟶ l} (hη : η ≠ 0)
    (hθ : θ ≠ 0) : η ≫ θ ≠ 0 :=
  have := (IsLocallySemisimple.isSemisimpleCategory a b).toIsPresemisimple
  CategoryTheory.IsPresemisimple.comp_ne_zero hη hθ

/-- In a locally semisimple 2-category every idempotent 2-endomorphism of a 1-morphism
splits. -/
theorem isIdempotentComplete_hom_of_isLocallySemisimple [IsLocallySemisimple B] (a b : B) :
    CategoryTheory.IsIdempotentComplete (a ⟶ b) :=
  (IsLocallySemisimple.isSemisimpleCategory a b).toIsIdempotentComplete

/-- In a linear 2-category over a field, where composition with a 1-morphism is linear on
2-morphisms, being locally semisimple says exactly that every category of 1-morphisms is a
semisimple category. -/
theorem isLocallySemisimple_iff_of_locallyLinear (k : Type w₀) [Field k]
    [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] :
    IsLocallySemisimple B ↔ ∀ a b : B, IsSemisimpleCategory (a ⟶ b) :=
  ⟨fun h => h.isSemisimpleCategory, fun h =>
    { homBiproducts := fun a b => (h a b).toHasFiniteBiproducts
      whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
      add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
      isSemisimpleCategory := h }⟩

/-- Link. For a linear 2-category over a field `k`, being locally semisimple is the same as being
a locally semisimple 2-category over `k` (`CategoryTheory.Bicategory.LocallySemisimple`). -/
theorem isLocallySemisimple_iff_locallySemisimple (k : Type w₀) [Field k]
    [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] :
    IsLocallySemisimple B ↔ LocallySemisimple k B :=
  isLocallySemisimple_iff_of_locallyLinear k

end LocallySemisimple

section LocallySemisimpleExamples

attribute [local instance] MonoidalSingleObj.preadditiveHom

/-! ### Locally semisimple 2-categories: examples -/

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional vector spaces
over a field, composed by the tensor product, is locally semisimple. -/
theorem isLocallySemisimple_deloopVect (K : Type u) [Field K] :
    IsLocallySemisimple (MonoidalSingleObj (FGModuleCat.{u} K)) :=
  haveI := FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat K
  MonoidalSingleObj.isLocallySemisimple _

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional rational vector
spaces is locally semisimple. -/
theorem isLocallySemisimple_deloopVect_rat :
    IsLocallySemisimple (MonoidalSingleObj (FGModuleCat.{0} ℚ)) :=
  isLocallySemisimple_deloopVect ℚ

/-- A 2-category of copies of the 2-category of finite-dimensional vector spaces, glued along
an equivalence relation, is locally semisimple. -/
theorem isLocallySemisimple_vecCopies (k : Type) [Field k] {I : Type} (r : Setoid I) :
    IsLocallySemisimple (VecCopies k r) :=
  VecCopies.isLocallySemisimple

/-- The 2-category with one object whose 1-morphisms are the abelian groups, composed by the
tensor product, is an additive 2-category that is not locally semisimple: the group of integers
is not a direct sum of simple abelian groups. -/
theorem not_isLocallySemisimple_moduleCat_int :
    ¬IsLocallySemisimple (MonoidalSingleObj (ModuleCat.{0} ℤ)) := fun h =>
  not_isSemisimpleCategory_moduleCat_int
    (h.isSemisimpleCategory (MonoidalSingleObj.star _) (MonoidalSingleObj.star _))

open Canon.PointedLineModel in
/-- The pointed line model on the two-element chain is not locally semisimple: in the category
of 1-endomorphisms of an object, the identity 1-morphism has no direct sum with itself. -/
theorem not_isLocallySemisimple_pointedLineModel : ¬IsLocallySemisimple (Pt ℚ Bool) := fun h =>
  not_isSemisimpleCategory_hom ⟨false⟩ (h.isSemisimpleCategory ⟨false⟩ ⟨false⟩)

end LocallySemisimpleExamples

section LocallySemisimpleTerminal

attribute [local instance] LocallyDiscrete.preadditiveHom

/-- The 2-category with one object, one 1-morphism and one 2-morphism is locally semisimple:
its category of 1-morphisms consists of one zero object. -/
theorem isLocallySemisimple_terminal :
    IsLocallySemisimple (LocallyDiscrete (Discrete PUnit.{1})) :=
  (LocallyDiscrete.isLocallyFiniteSemisimple
    fun _ _ => ⟨⟨eqToHom (Subsingleton.elim _ _)⟩⟩).toIsLocallySemisimple

end LocallySemisimpleTerminal

end CategoryTheory.Bicategory
