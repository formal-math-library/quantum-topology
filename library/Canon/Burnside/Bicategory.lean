/-
The Burnside 2-category as a Mathlib bicategory.
-/
import Canon.Burnside.Correspondence
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The Burnside 2-category

Finite sets, finite correspondences and morphisms of correspondences form a bicategory.
The composition of correspondences is unital and associative only up to the canonical
bijections, so this is a weak 2-category.

A lax 2-functor from a small category `C` to the Burnside category is a Mathlib
`CategoryTheory.LaxFunctor (CategoryTheory.LocallyDiscrete C) Burnside.FiniteSet`, and a
strictly unitary one a `CategoryTheory.StrictlyUnitaryLaxFunctor`.

## Main definitions

* `Burnside.Correspondence.instCategory`: correspondences from `X` to `Y` form a category,
  in which every morphism is invertible.
* `Burnside.bicategory`: the Burnside category, as a bicategory structure on
  `Burnside.FiniteSet`.
-/

universe u

open CategoryTheory

namespace Burnside

namespace Correspondence

variable {W X Y Z : FiniteSet.{u}}

namespace Hom

variable {A B C : Correspondence X Y}

/-- Two morphisms of correspondences with the same underlying map are equal. -/
theorem ext' {f g : Hom A B} (h : ∀ a, f.toEquiv a = g.toEquiv a) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  have : f = g := Equiv.ext h
  subst this
  rfl

/-- The identity morphism of a correspondence. -/
def refl (A : Correspondence X Y) : Hom A A where
  toEquiv := Equiv.refl _
  source_comm _ := rfl
  target_comm _ := rfl

/-- Composition of morphisms of correspondences is composition of the bijections. -/
def trans (f : Hom A B) (g : Hom B C) : Hom A C where
  toEquiv := f.toEquiv.trans g.toEquiv
  source_comm a := by
    rw [Equiv.trans_apply, g.source_comm, f.source_comm]
  target_comm a := by
    rw [Equiv.trans_apply, g.target_comm, f.target_comm]

/-- The inverse of a morphism of correspondences. -/
def symm (f : Hom A B) : Hom B A where
  toEquiv := f.toEquiv.symm
  source_comm b := by
    have h := f.source_comm (f.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  target_comm b := by
    have h := f.target_comm (f.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

end Hom

/-- Correspondences from `X` to `Y` and their morphisms form a category. -/
instance instCategory : Category.{u} (Correspondence X Y) where
  Hom A B := Hom A B
  id A := Hom.refl A
  comp f g := Hom.trans f g

/-- Two morphisms of correspondences with the same underlying map are equal. -/
@[ext]
theorem hom_ext {A B : Correspondence X Y} {f g : A ⟶ B}
    (h : ∀ a, f.toEquiv a = g.toEquiv a) : f = g :=
  Hom.ext' h

@[simp]
theorem id_toEquiv_apply (A : Correspondence X Y) (a : A.carrier) :
    Hom.toEquiv (𝟙 A) a = a :=
  rfl

@[simp]
theorem comp_toEquiv_apply {A B C : Correspondence X Y} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.carrier) : Hom.toEquiv (f ≫ g) a = g.toEquiv (f.toEquiv a) :=
  rfl

/-- The isomorphism of correspondences given by a morphism: every morphism of
correspondences is invertible. -/
def isoOfHom {A B : Correspondence X Y} (f : Hom A B) : A ≅ B where
  hom := f
  inv := Hom.symm f
  hom_inv_id := by
    ext a
    exact f.toEquiv.symm_apply_apply a
  inv_hom_id := by
    ext b
    exact f.toEquiv.apply_symm_apply b

/-- Whiskering a morphism of correspondences `η : B ⟶ B'` by a correspondence `A` on the
side of the source: on `B ∘ A` it is `(b, a) ↦ (η b, a)`. -/
def whiskerSource (A : Correspondence X Y) {B B' : Correspondence Y Z} (η : B ⟶ B') :
    comp B A ⟶ comp B' A :=
  ⟨{ toFun := fun p => ⟨(η.toEquiv p.1.1, p.1.2), p.2.trans (η.source_comm p.1.1).symm⟩
     invFun := fun p =>
       ⟨(η.toEquiv.symm p.1.1, p.1.2), by
         have h1 := η.source_comm (η.toEquiv.symm p.1.1)
         rw [Equiv.apply_symm_apply] at h1
         exact p.2.trans h1⟩
     left_inv := fun p => Subtype.ext (Prod.ext (η.toEquiv.symm_apply_apply _) rfl)
     right_inv := fun p => Subtype.ext (Prod.ext (η.toEquiv.apply_symm_apply _) rfl) },
    fun _ => rfl, fun p => η.target_comm p.1.1⟩

/-- Whiskering a morphism of correspondences `η : A ⟶ A'` by a correspondence `B` on the
side of the target: on `B ∘ A` it is `(b, a) ↦ (b, η a)`. -/
def whiskerTarget {A A' : Correspondence X Y} (η : A ⟶ A') (B : Correspondence Y Z) :
    comp B A ⟶ comp B A' :=
  ⟨{ toFun := fun p => ⟨(p.1.1, η.toEquiv p.1.2), (η.target_comm p.1.2).trans p.2⟩
     invFun := fun p =>
       ⟨(p.1.1, η.toEquiv.symm p.1.2), by
         have h1 := η.target_comm (η.toEquiv.symm p.1.2)
         rw [Equiv.apply_symm_apply] at h1
         exact h1.symm.trans p.2⟩
     left_inv := fun p => Subtype.ext (Prod.ext rfl (η.toEquiv.symm_apply_apply _))
     right_inv := fun p => Subtype.ext (Prod.ext rfl (η.toEquiv.apply_symm_apply _)) },
    fun p => η.source_comm p.1.2, fun _ => rfl⟩

/-- The associativity bijection `C ∘ (B ∘ A) ≅ (C ∘ B) ∘ A`, `(c, (b, a)) ↦ ((c, b), a)`. -/
def compAssoc (A : Correspondence W X) (B : Correspondence X Y) (C : Correspondence Y Z) :
    comp C (comp B A) ≅ comp (comp C B) A :=
  isoOfHom
    ⟨{ toFun := fun p => ⟨(⟨(p.1.1, p.1.2.1.1), p.2⟩, p.1.2.1.2), p.1.2.2⟩
       invFun := fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl },
      fun _ => rfl, fun _ => rfl⟩

/-- The unit bijection `A ∘ Id ≅ A`, `(a, x) ↦ a`. -/
def compId (A : Correspondence X Y) : comp A (id X) ≅ A :=
  isoOfHom
    ⟨{ toFun := fun p => p.1.1
       invFun := fun a => ⟨(a, A.source a), rfl⟩
       left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm)
       right_inv := fun _ => rfl },
      fun p => p.2.symm, fun _ => rfl⟩

/-- The unit bijection `Id ∘ A ≅ A`, `(y, a) ↦ a`. -/
def idComp (A : Correspondence X Y) : comp (id Y) A ≅ A :=
  isoOfHom
    ⟨{ toFun := fun p => p.1.2
       invFun := fun a => ⟨(A.target a, a), rfl⟩
       left_inv := fun p => Subtype.ext (Prod.ext p.2 rfl)
       right_inv := fun _ => rfl },
      fun _ => rfl, fun p => p.2⟩

/-- The triangle identity for the unit and associativity bijections. -/
theorem triangle (A : Correspondence X Y) (B : Correspondence Y Z) :
    (compAssoc A (id Y) B).hom ≫ whiskerSource A (compId B).hom =
      whiskerTarget (idComp A).hom B :=
  hom_ext fun _ => rfl

end Correspondence

/-- Finite sets, with correspondences as morphisms, composed by fibre product: `f ≫ g` is
the composite `g ∘ f`. -/
instance instCategoryStruct : CategoryStruct.{u + 1} FiniteSet.{u} where
  Hom X Y := Correspondence X Y
  id X := Correspondence.id X
  comp f g := Correspondence.comp g f

/-- The Burnside 2-category: finite sets, finite correspondences and bijections of
correspondences form a bicategory. The identities and the associativity of the composition
of correspondences hold up to the canonical bijections `(a, x) ↦ a`, `(y, a) ↦ a` and
`(c, (b, a)) ↦ ((c, b), a)`.

Convention: Mathlib composes in diagrammatic order, so `f ≫ g` is the source's `g ∘ f`, the set of pairs `(b, a)` with `a` in `f`, `b` in `g` and `t(a) = s(b)`.

See more: lawson-lipshitz-sarkar-burnside p.26 -/
instance bicategory : Bicategory.{u, u + 1} FiniteSet.{u} where
  homCategory _ _ := Correspondence.instCategory
  whiskerLeft f _ _ η := Correspondence.whiskerSource f η
  whiskerRight η h := Correspondence.whiskerTarget η h
  associator f g h := Correspondence.compAssoc f g h
  leftUnitor f := Correspondence.compId f
  rightUnitor f := Correspondence.idComp f
  whiskerLeft_id _ _ := Correspondence.hom_ext fun _ => rfl
  whiskerLeft_comp _ _ _ _ _ _ := Correspondence.hom_ext fun _ => rfl
  id_whiskerLeft η := Correspondence.hom_ext fun p =>
    Subtype.ext (Prod.ext rfl (p.2.trans (η.source_comm p.1.1).symm))
  comp_whiskerLeft _ _ _ _ _ := Correspondence.hom_ext fun _ => rfl
  id_whiskerRight _ _ := Correspondence.hom_ext fun _ => rfl
  comp_whiskerRight _ _ _ := Correspondence.hom_ext fun _ => rfl
  whiskerRight_id η := Correspondence.hom_ext fun p =>
    Subtype.ext (Prod.ext (p.2.symm.trans (η.target_comm p.1.2).symm) rfl)
  whiskerRight_comp _ _ _ := Correspondence.hom_ext fun _ => rfl
  whisker_assoc _ _ _ _ _ := Correspondence.hom_ext fun _ => rfl
  whisker_exchange _ _ := Correspondence.hom_ext fun _ => rfl
  pentagon _ _ _ _ := Correspondence.hom_ext fun _ => rfl
  triangle f g := Correspondence.triangle f g

end Burnside
