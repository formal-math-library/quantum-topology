/-
The clauses of a presemisimple 2-category, in terms of the classes for bicategories.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject

/-!
# The clauses of a presemisimple 2-category

A presemisimple 2-category over a field is a locally semisimple bicategory, each of its
1-morphisms is a left and a right adjoint, and the identity of a simple object is a simple
1-morphism.  In the other direction these three properties, with decompositions of the objects
into simple objects, give presemisimplicity.  The classes of simple objects of a finite
semisimple category form a finite type.

## Main results

* `CategoryTheory.Bicategory.Presemisimple.isLocallySemisimple`,
  `CategoryTheory.Bicategory.Presemisimple.isLeftAdjoint`,
  `CategoryTheory.Bicategory.Presemisimple.isRightAdjoint`,
  `CategoryTheory.Bicategory.Presemisimple.simple_id_of_isSimple`: the clauses.
* `CategoryTheory.Bicategory.Presemisimple.mk_of_isLocallySemisimple`: the converse.
* `CategoryTheory.Bicategory.exists_isDirectSum_of_isSimple`,
  `CategoryTheory.Bicategory.exists_isDirectSum_of_isZero`: a simple object is a direct sum of
  one simple object, and an object with zero identity is a direct sum of none.
* `CategoryTheory.Linear.IsFiniteSemisimple.finite_simpleClasses`,
  `CategoryTheory.Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses`: the finite type of
  classes of simple objects, and the converse.
-/

universe w' w v u

namespace CategoryTheory

open Limits

namespace Linear

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The simple objects of a finite semisimple category fall into finitely many isomorphism
classes. -/
theorem IsFiniteSemisimple.finite_simpleClasses (h : IsFiniteSemisimple k C) :
    Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out} := by
  obtain ⟨-, -, s, hs⟩ := h
  have hex : ∀ x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out},
      ∃ S : s, Nonempty (x.1.out ≅ S.1) := fun x =>
    let ⟨S, hS, hi⟩ := hs x.1.out x.2
    ⟨⟨S, hS⟩, hi⟩
  choose F hF using hex
  refine Finite.of_injective F fun x y hxy => ?_
  obtain ⟨ex⟩ := hF x
  obtain ⟨ey⟩ := hF y
  refine Subtype.ext ?_
  rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
  exact Quotient.sound ⟨ex ≪≫ eqToIso (congrArg Subtype.val hxy) ≪≫ ey.symm⟩

/-- A semisimple category with finite-dimensional spaces of morphisms and finitely many
isomorphism classes of simple objects is finite semisimple. -/
theorem IsFiniteSemisimple.mk_of_finite_simpleClasses (hss : IsSemisimpleCategory C)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hcl : Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}) :
    IsFiniteSemisimple k C := by
  classical
  have := Fintype.ofFinite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}
  refine ⟨hss, hfin, Finset.univ.image
    fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => x.1.out, fun T hT => ?_⟩
  obtain ⟨e⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T) :=
    Quotient.mk_out (s := isIsomorphicSetoid C) T
  exact ⟨_, Finset.mem_image.2 ⟨⟨⟦T⟧, Simple.of_iso e⟩, Finset.mem_univ _, rfl⟩, ⟨e.symm⟩⟩

end Linear

namespace Bicategory

section DirectSum

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- A simple object of a locally additive bicategory is a direct sum of finitely many simple
objects: of itself alone. -/
theorem exists_isDirectSum_of_isSimple [IsLocallyAdditive C] {X : C} (hX : IsSimple X) :
    ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y X :=
  ⟨1, fun _ => X, fun _ => hX, fun _ => 𝟙 X, fun _ => 𝟙 X, fun _ => ⟨λ_ (𝟙 X)⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
    ⟨biproductUniqueIso (fun _ : Fin 1 => 𝟙 X ≫ 𝟙 X) ≪≫ λ_ (𝟙 X)⟩⟩

/-- An object whose identity 1-morphism is zero is a direct sum of finitely many simple objects:
of none. -/
theorem exists_isDirectSum_of_isZero {X : C} (hX : IsZero (𝟙 X)) :
    ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y X :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0,
    { pt := 𝟙 X
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 },
    ⟨isBilimitOfTotal _ (hX.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

end DirectSum

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- A presemisimple 2-category is a locally semisimple bicategory. -/
theorem Presemisimple.isLocallySemisimple (h : Presemisimple k B) : IsLocallySemisimple B :=
  { homBiproducts := fun a b => (h.1 a b).toHasFiniteBiproducts
    whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
    add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
    isSemisimpleCategory := h.1 }

/-- Every 1-morphism of a presemisimple 2-category has a right adjoint. -/
theorem Presemisimple.isLeftAdjoint (h : Presemisimple k B) {a b : B} (f : a ⟶ b) :
    IsLeftAdjoint f :=
  let ⟨_, ⟨adj⟩⟩ := (h.2.1 f).1
  IsLeftAdjoint.mk adj

/-- Every 1-morphism of a presemisimple 2-category has a left adjoint. -/
theorem Presemisimple.isRightAdjoint (h : Presemisimple k B) {a b : B} (f : a ⟶ b) :
    IsRightAdjoint f :=
  let ⟨_, ⟨adj⟩⟩ := (h.2.1 f).2
  IsRightAdjoint.mk adj

/-- A simple object of a bicategory with linear structure over `k` and pointed categories of
1-morphisms is a simple object of the linear 2-category. -/
theorem IsSimple.isSimpleObject [LocallyPointed B] {X : B} (hX : IsSimple X) :
    IsSimpleObject k X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).2⟩

/-- A simple object of a linear 2-category is a simple object of the bicategory. -/
theorem IsSimpleObject.isSimple [LocallyPointed B] {X : B} (hX : IsSimpleObject k X) :
    IsSimple X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).1⟩

/-- The identity 1-morphism of a simple object of a presemisimple 2-category is simple. -/
theorem Presemisimple.simple_id_of_isSimple (h : Presemisimple k B) {X : B} (hX : IsSimple X) :
    Simple (𝟙 X) :=
  haveI := h.1.locallyPointed
  (h.2.2.2 X hX.isSimpleObject).2.2

/-- A locally semisimple linear 2-category in which every 1-morphism is a left and a right
adjoint, every object is a direct sum of finitely many simple objects and the identity of every
simple object is simple is presemisimple. -/
theorem Presemisimple.mk_of_isLocallySemisimple (hls : IsLocallySemisimple B)
    (hl : ∀ {a b : B} (f : a ⟶ b), IsLeftAdjoint f)
    (hr : ∀ {a b : B} (f : a ⟶ b), IsRightAdjoint f)
    (hsum : ∀ X : B, ∃ (n : ℕ) (Y : Fin n → B), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y X)
    (hid : ∀ {X : B}, IsSimple X → Simple (𝟙 X)) : Presemisimple k B := by
  have hls' : LocallySemisimple k B := hls.isSemisimpleCategory
  have := hls'.locallyPointed
  have hadj : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f := fun f =>
    haveI := hl f
    haveI := hr f
    ⟨⟨_, ⟨Adjunction.ofIsLeftAdjoint f⟩⟩, ⟨_, ⟨Adjunction.ofIsRightAdjoint f⟩⟩⟩
  refine ⟨hls', hadj, fun X => ?_,
    fun A hA => ⟨hls' A A, fun f => hadj f, hid hA.isSimple⟩⟩
  obtain ⟨n, Y, hY, hYX⟩ := hsum X
  exact ⟨n, Y, X, fun i => (hY i).isSimpleObject, hYX, 𝟙 X, isEquivalence_id X⟩

end Bicategory

end CategoryTheory
