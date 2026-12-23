import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.InfinityCat.AccessibleFunctor
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes

/-!
# Accessible functors between DG categories

A functor between DG categories that need not preserve infinite sums is linear over the ground ring
when it commutes with tensoring by perfect complexes.  Those that are accessible and exact are the
morphisms of the infinity-category `DGCat`.

## Main definitions

* `ComplementaryLemmas.DGCat.maps C D`: the infinity-category of accessible exact linear functors.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DGCat

variable (k : Type u) [CommRing k]

/-- The perfect complexes, with their tensor product: the families in `Vect` all of whose members
are dualisable. -/
def perfectComplexes : (Vect k : SSet.{u + 1}).Subcomplex :=
  FurtherTheorems.PerfectStacks.familiesIn (vectProj k) {V | IsDualisable (vectProj k) V}

/-- The map of the perfect complexes to pointed finite sets, which gives their tensor product. -/
abbrev perfectProj : (perfectComplexes k : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  (perfectComplexes k).ι ≫ vectProj k

variable {k} (C : CocompleteDGCategory k)

/-- The families of perfect complexes together with an object of a DG category. -/
abbrev perfectFamilies : C.total.Subcomplex :=
  (perfectComplexes k).preimage C.toVect

/-- A DG category with the action of the perfect complexes alone, as a left module over them. -/
abbrev perfectAction : commutativeModuleRestriction ((perfectFamilies C).ι ≫ C.toBase) ⟶
    associativeMonoidalTotal (perfectProj k) :=
  commutativeModuleRestrictionToMonoidal (perfectProj k) ((perfectFamilies C).ι ≫ C.toBase)
    ((perfectComplexes k).fromPreimage C.toVect) (by
      rw [Category.assoc, ← C.isCommutativeModule.comp_eq]
      rfl)

variable (D : CocompleteDGCategory k)

/-- The infinity-category of morphisms from `C` to `D` in `DGCat`: the accessible exact functors
that are linear over `k`.  Linear means that the functor commutes, coherently, with tensoring by
perfect complexes.  Only a functor that preserves infinite sums commutes with tensoring by every
complex, so this is not asked.

See more: gaitsgory-sheaves-of-categories p.8
Convention: exact means that finite colimits are preserved; DG categories have small colimits, and the source's are presentable too; the source's `k` is a field of characteristic zero. -/
def maps : ((ihom (commutativeModuleRestriction ((perfectFamilies C).ι ≫ C.toBase))).obj
    (commutativeModuleRestriction ((perfectFamilies D).ι ≫ D.toBase))).Subcomplex :=
  InfinityCat.linearFunctors (associativeMonoidal (perfectProj k)) (perfectAction C)
      (perfectAction D) ⊓
    InfinityCat.fullSubcomplex _ {F | ∃ h : IsLinearFunctor (associativeMonoidal (perfectProj k))
      (perfectAction C) (perfectAction D) ((homVertexEquiv _ _).symm F),
        IsRightExact h.underlying ∧ IsAccessibleFunctor.{u} h.underlying}

end ComplementaryLemmas.DGCat
