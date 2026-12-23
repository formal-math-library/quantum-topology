/-
Gradings of locally preadditive bicategories.
-/
import Canon.Bicategory.Preadditive
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Graded bicategories

A grading of a locally preadditive bicategory writes each group of 2-morphisms as a direct sum
of subgroups of homogeneous 2-morphisms of degree `n : ℤ`, in such a way that identities have
degree zero and vertical and horizontal composition add degrees.

* `CategoryTheory.Bicategory.Grading B`
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

/-- A `ℤ`-grading of a bicategory `B` whose categories of 1-morphisms are preadditive.  It makes
each category of 1-morphisms a graded preadditive category, that is a category enriched in graded
abelian groups, and makes horizontal composition a bilinear operation of degree zero.  In detail:
horizontal composition is additive in each variable; for 1-morphisms `f g : a ⟶ b` and an
integer `n` there is the subgroup `deg f g n` of 2-morphisms `f ⟶ g` that are homogeneous of
degree `n`, and the group of all 2-morphisms `f ⟶ g` is the direct sum of these subgroups;
identity 2-morphisms have degree zero; the vertical composite of 2-morphisms of degrees `m` and
`n` has degree `m + n`; whiskering by a 1-morphism on either side preserves the degree, so that
horizontal composition adds degrees; and the associativity and unit constraints have degree
zero.  The bicategory with such a grading is a graded preadditive bicategory.

Zero objects and direct sums of 1-morphisms are a further condition on a grading, the structure
`CategoryTheory.Bicategory.Grading.IsAdditive`, and translations are one more, the structure
`CategoryTheory.Bicategory.Grading.IsAdditiveWithTranslation`.

See more: rouquier-2-kac-moody p.34
See more: rouquier-2-kac-moody p.10
Convention: a graded 2-category is a preadditive 2-category enriched in graded abelian groups, as Rouquier's A•, with constraints of degree zero; sources differ here, and the direct sums and translations that some of them build into the term are the separate predicates Grading.IsAdditive and Grading.IsAdditiveWithTranslation. -/
class Grading (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    extends LocallyPreadditive B where
  /-- The subgroup of 2-morphisms from `f` to `g` that are homogeneous of degree `n`. -/
  deg : ∀ {a b : B} (f g : a ⟶ b), ℤ → AddSubgroup (f ⟶ g)
  /-- Each group of 2-morphisms is the direct sum of its homogeneous parts. -/
  isInternal : ∀ {a b : B} (f g : a ⟶ b), DirectSum.IsInternal (deg f g)
  /-- Identity 2-morphisms have degree zero. -/
  id_mem : ∀ {a b : B} (f : a ⟶ b), 𝟙 f ∈ deg f f 0
  /-- Vertical composition adds degrees. -/
  comp_mem : ∀ {a b : B} {f g h : a ⟶ b} {m n : ℤ} {η : f ⟶ g} {θ : g ⟶ h},
    η ∈ deg f g m → θ ∈ deg g h n → η ≫ θ ∈ deg f h (m + n)
  /-- Whiskering on the left by a 1-morphism preserves the degree. -/
  whiskerLeft_mem : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {n : ℤ} {η : g ⟶ h},
    η ∈ deg g h n → f ◁ η ∈ deg (f ≫ g) (f ≫ h) n
  /-- Whiskering on the right by a 1-morphism preserves the degree. -/
  whiskerRight_mem : ∀ {a b c : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (h : b ⟶ c),
    η ∈ deg f g n → η ▷ h ∈ deg (f ≫ h) (g ≫ h) n
  /-- The associativity constraint has degree zero. -/
  associator_hom_mem : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    (α_ f g h).hom ∈ deg ((f ≫ g) ≫ h) (f ≫ g ≫ h) 0
  /-- The left unit constraint has degree zero. -/
  leftUnitor_hom_mem : ∀ {a b : B} (f : a ⟶ b), (λ_ f).hom ∈ deg (𝟙 a ≫ f) f 0
  /-- The right unit constraint has degree zero. -/
  rightUnitor_hom_mem : ∀ {a b : B} (f : a ⟶ b), (ρ_ f).hom ∈ deg (f ≫ 𝟙 b) f 0

end CategoryTheory.Bicategory
