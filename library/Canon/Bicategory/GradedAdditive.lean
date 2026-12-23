/-
Graded additive 2-categories, translation and graded additive 2-functors.
-/
import Canon.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Graded additive 2-categories

A grading `G` of a locally preadditive bicategory `B` (`CategoryTheory.Bicategory.Grading`)
makes every category of 1-morphisms of `B` a graded preadditive category and the composition
of `B` additive and compatible with degrees.  This file adds the direct sums.

* `CategoryTheory.Bicategory.Grading.IsAdditive G`: every category of 1-morphisms has a zero
  object and direct sums with homogeneous injections and projections.
* `CategoryTheory.Bicategory.Grading.IsAdditiveWithTranslation G`: moreover every 1-morphism
  is isomorphic to another one by an isomorphism of any given degree.
* `CategoryTheory.Bicategory.Grading.IsAdditivePseudofunctor G G' F`: the pseudofunctor `F` is
  additive on 2-morphisms, preserves their degrees, and its comparison isomorphisms have
  degree zero.

The gradings are explicit arguments: a bicategory may carry several.
-/

namespace CategoryTheory.Bicategory.Grading

universe w v u w' v' u'

open Bicategory Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A graded bicategory is graded additive: with its grading `G`, the bicategory `B` is a graded
additive 2-category.  The grading makes each category of 1-morphisms `a ⟶ b` graded
preadditive, composition of `B` additive in each variable and additive on degrees, and the
associativity and unit constraints of degree zero.  The condition asked here is that each
category of 1-morphisms is graded additive: it has a zero object, and any two 1-morphisms
`f g : a ⟶ b` have a direct sum, that is a 1-morphism with injections from `f` and `g` and
projections to `f` and `g` satisfying the equations of a biproduct, such that each of the
four 2-morphisms is homogeneous.  The degrees of the four are not asked to be zero.

See more: lauda-categorification-quantum-sl2 p.26
See more: lauda-categorification-quantum-sl2 p.25; lauda-categorification-quantum-sl2 p.25
Convention: stated for bicategories, the weak 2-categories, with associativity and unit constraints of degree zero; a strict 2-category is the case in which the constraints are identities. -/
structure IsAdditive (G : Grading B) : Prop where
  /-- Each category of 1-morphisms has a zero object. -/
  hasZeroObject (a b : B) : HasZeroObject (a ⟶ b)
  /-- Any two parallel 1-morphisms have a direct sum with homogeneous injections and
  projections. -/
  exists_bicone {a b : B} (f g : a ⟶ b) : ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
    (∃ s, c.inl ∈ G.deg f c.pt s) ∧ (∃ s, c.inr ∈ G.deg g c.pt s) ∧
      (∃ s, c.fst ∈ G.deg c.pt f s) ∧ ∃ s, c.snd ∈ G.deg c.pt g s

/-- A graded additive bicategory admits translation: with its grading `G`, the bicategory `B`
is a graded additive 2-category with translation.  Besides being graded additive, for every
1-morphism `f : a ⟶ b` and every integer `m` there are a 1-morphism `g : a ⟶ b`, the
translate `f{m}` of the sources, and an isomorphism from `f` to `g` that is homogeneous of
degree `m`.  So each category of 1-morphisms is a graded additive category with translation.
The 2-morphisms of degree `s` between parallel 1-morphisms `f` and `g` form the subgroup
`G.deg f g s`, and there are no 2-morphisms between 1-morphisms that are not parallel.

See more: lauda-categorification-quantum-sl2 p.26
See more: lauda-categorification-quantum-sl2 p.25
Convention: stated for bicategories, the weak 2-categories, with associativity and unit constraints of degree zero; the translate and the isomorphism are asked to exist and are not chosen. -/
structure IsAdditiveWithTranslation (G : Grading B) : Prop extends G.IsAdditive where
  /-- Every 1-morphism has a translate by every integer. -/
  exists_translation {a b : B} (f : a ⟶ b) (m : ℤ) :
    ∃ (g : a ⟶ b) (e : f ≅ g), e.hom ∈ G.deg f g m

variable {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- A pseudofunctor `F` between graded bicategories is a graded additive 2-functor, for the
gradings `G` of its source and `G'` of its target.  For all objects `a`, `b` the functor that
`F` gives from the category of 1-morphisms `a ⟶ b` to the category `F a ⟶ F b` is additive,
and it sends a 2-morphism that is homogeneous of degree `s` to one of degree `s`.  The
isomorphisms `F (𝟙 a) ≅ 𝟙 (F a)` and `F (f ≫ g) ≅ F f ≫ F g` of the pseudofunctor are
homogeneous of degree zero.  The coherence laws are those of a pseudofunctor.

See more: lauda-categorification-quantum-sl2 p.26
Convention: the composite f ≫ g is in diagrammatic order, first f and then g, so that the isomorphism from F (f ≫ g) to F f ≫ F g is the comparison of the source for g after f; the gradings need not be additive. -/
structure IsAdditivePseudofunctor (G : Grading B) (G' : Grading C) (F : Pseudofunctor B C) :
    Prop where
  /-- The functors between the categories of 1-morphisms are additive. -/
  additive (a b : B) : (F.mapFunctor a b).Additive
  /-- 2-morphisms of degree `s` are sent to 2-morphisms of degree `s`. -/
  map₂_mem {a b : B} {f g : a ⟶ b} {s : ℤ} {η : f ⟶ g} :
    η ∈ G.deg f g s → F.map₂ η ∈ G'.deg (F.map f) (F.map g) s
  /-- The comparison isomorphism of identities has degree zero. -/
  mapId_hom_mem (a : B) : (F.mapId a).hom ∈ G'.deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0
  /-- The comparison isomorphism of composites has degree zero. -/
  mapComp_hom_mem {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).hom ∈ G'.deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0

end CategoryTheory.Bicategory.Grading
