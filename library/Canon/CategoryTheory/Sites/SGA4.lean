/-
Grothendieck pretopologies, sites and continuous maps of sites.
-/
import Mathlib.CategoryTheory.Sites.Precoverage

/-!
# Grothendieck pretopologies given by covering families

A precoverage `K` on a category `C` assigns to every object `X` a set `K X` of families of
morphisms with target `X`, the coverings of `X`. `Precoverage.IsPretopology` says that these
coverings satisfy the three axioms of a Grothendieck pretopology; a `Site` is a precoverage
satisfying them, and `Functor.IsContinuousMapOfSites` is the notion of continuous map between
two categories with coverings.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

namespace Precoverage

variable {C : Type u₁} [Category.{v₁} C]

/-- The coverings of a precoverage `K` on a category `C` form a Grothendieck pretopology:
(i) for every isomorphism `f : Y ⟶ X` the family consisting of `f` alone is a covering of `X`;
(ii) if a family `(Uᵢ ⟶ U)` is a covering and a covering `(Vᵢⱼ ⟶ Uᵢ)` of every `Uᵢ` is given,
the family of composites `(Vᵢⱼ ⟶ U)`, indexed by the pairs `(i, j)`, is a covering;
(iii) if `(Uᵢ ⟶ U)` is a covering and `V ⟶ U` is a morphism, every fibre product `V ×_U Uᵢ`
exists and the family of projections `(V ×_U Uᵢ ⟶ V)`, for any choice of the fibre products, is a
covering.

Convention: a standard definition asks that the objects of `C` form a set; here `C` is any category.

Original citation: Poonen (2017), Rational points on varieties, p.181.
See more: Stacks Project, Tag 00VG; Vistoli, Notes on Grothendieck topologies, fibered categories and
descent theory, arXiv:math/0412512
Original citation: Poonen (2017), Rational points on varieties, p.182.
See more: Stacks Project, Tag 00VH; Vistoli, Notes on Grothendieck topologies, fibered categories and
descent theory, arXiv:math/0412512 -/
structure IsPretopology (K : Precoverage C) : Prop where
  /-- Axiom (iii), existence: a covering has fibre products along every morphism into its
  target. -/
  hasPullbacks : K.HasPullbacks
  /-- Axiom (iii), stability: the projections of the fibre products of a covering along a
  morphism form a covering. -/
  isStableUnderBaseChange : K.IsStableUnderBaseChange
  /-- Axiom (ii): coverings of the members of a covering compose to a covering. -/
  isStableUnderComposition : K.IsStableUnderComposition
  /-- Axiom (i): an isomorphism alone is a covering of its target. -/
  singleton_mem_of_isIso : ∀ ⦃X Y : C⦄ (f : Y ⟶ X) [IsIso f], Presieve.singleton f ∈ K X

/-- A precoverage is noetherian when every covering contains a covering with finitely many
members. -/
def IsNoetherian (K : Precoverage C) : Prop :=
  ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → ∃ R' ≤ R, R'.uncurry.Finite ∧ R' ∈ K X

end Precoverage

/-- A site on the category `C`: a precoverage whose coverings form a Grothendieck pretopology.

See more: standard textbooks -/
structure Site (C : Type u₁) [Category.{v₁} C] where
  /-- The coverings of the site. -/
  coverings : Precoverage C
  /-- The coverings form a Grothendieck pretopology. -/
  isPretopology : coverings.IsPretopology

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `u : C ⥤ D` is a continuous map of sites, for coverings `K` on `C` and `L` on `D`,
when it sends the fibre products of the members of a covering of `K` along any morphism to fibre
products, and every covering of `K` to a covering of `L`.

See more: standard textbooks -/
structure IsContinuousMapOfSites (u : C ⥤ D) (K : Precoverage C) (L : Precoverage D) :
    Prop where
  /-- The functor preserves the fibre products of the members of a covering. -/
  map_isPullback : ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → ∀ ⦃Y Z W : C⦄ (f : Y ⟶ X), R f →
    ∀ (g : Z ⟶ X) (p₁ : W ⟶ Z) (p₂ : W ⟶ Y), IsPullback p₁ p₂ g f →
      IsPullback (u.map p₁) (u.map p₂) (u.map g) (u.map f)
  /-- The image of a covering is a covering. -/
  map_mem : ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → R.map u ∈ L (u.obj X)

end Functor

end CategoryTheory
