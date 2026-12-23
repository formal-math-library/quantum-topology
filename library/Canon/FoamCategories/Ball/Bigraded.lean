/-
Bigraded modules with homogeneous maps of any bidegree.
-/
import Canon.Algebra.GradedModuleProjCat

/-!
# Bigraded modules

The category of bigraded modules over a commutative ring whose maps are the linear maps that are
homogeneous of some bidegree.  No scalar is divided out.

## Main definitions

* `FoamCat.BigradedModule k`: the category.
* `FoamCat.BigradedModule.Hom M N`: its maps.
-/

open CategoryTheory DirectSum

noncomputable section

namespace FoamCat

universe u

variable (k : Type u) [CommRing k]

/-- A bigraded module over `k`: the family of its parts of each bidegree.

* A morphism is a linear map of the sums of the parts that is homogeneous of some bidegree, which
  need not be zero.
* Composition and identities are those of linear maps; maps differing by a scalar differ.

See more: mww-invariants-4-manifolds p.12
Convention: the category `gr^{ℤ × ℤ}` of the source, over any commutative ring instead of the integers; a zero map has every bidegree. -/
structure BigradedModule : Type (u + 1) where
  /-- The part of a bidegree. -/
  part : ℤ × ℤ → ModuleCat.{u} k

variable {k}

namespace BigradedModule

/-- A map of bigraded modules: a linear map of the sums of the parts that is homogeneous of some
bidegree, which need not be zero.

See more: mww-invariants-4-manifolds p.12
Convention: a zero map has every bidegree; maps differing by a scalar differ. -/
@[ext]
structure Hom (M N : BigradedModule k) where
  /-- The linear map. -/
  toLinearMap : (⨁ p, M.part p) →ₗ[k] ⨁ p, N.part p
  /-- It has a bidegree. -/
  exists_degree' : ∃ d, GradedModule.IsHomogeneous toLinearMap d

instance : Category.{u} (BigradedModule k) where
  Hom := Hom
  id M := ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩
  comp {M N P} f g := ⟨g.toLinearMap.comp f.toLinearMap, by
    obtain ⟨d, hf⟩ := f.exists_degree'
    obtain ⟨e, hg⟩ := g.exists_degree'
    refine ⟨d + e, fun i x => ?_⟩
    obtain ⟨y, hy⟩ := hf i x
    obtain ⟨z, hz⟩ := hg (i + d) y
    rw [← add_assoc]
    exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩⟩

end BigradedModule

end FoamCat

end
