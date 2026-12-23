import Canon.HigherCat.Duals
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Adjoints
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Generated

/-!
# Duals descend to small subdiagrams of Γ-objects

A Γ-object is a diagram on pairs of an object of Segal's category and a multi-index.  The bar
construction and the underlying n-uple simplicial space are reindexings of it, so their levels
have countable support, and duals descend to subdiagrams onto which countable diagrams retract.

## Main results

* `CobordismLurie.AnyUniverse.RetractsCountable.hasDuals`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ}

/-- The value at an object of Segal's category, as a construction from uncurried Γ-objects. -/
abbrev valueAt (a : SegalGamma) :
    (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry ⋙ (evaluation _ _).obj a

/-- The bar construction, as a construction from uncurried Γ-objects. -/
abbrev barAt :
    (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} n.succ :=
  Functor.curry ⋙ deloopingSpaceFunctor n

/-- The values of Γ-objects have countably supported levels. -/
theorem hasSupportedLevels_valueAt (a : SegalGamma) :
    HasSupportedLevels (valueAt.{u} (n := n) a) := fun K ↦
  isCountablySupportedSpace_evaluation (a, K)

/-- The bar constructions of Γ-objects have countably supported levels. -/
theorem hasSupportedLevels_barAt : HasSupportedLevels (barAt.{u} (n := n)) := fun K ↦
  isCountablySupportedSpace_evaluation
    (SegalGamma.ofSimplex.obj (op (K.unop 0)), op fun j : Fin n ↦ K.unop j.succ)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Adjoints for the cells of a value descend to retracting subdiagrams of the Γ-object. -/
theorem RetractsCountable.admitsAdjoints_curried {Y : SubDiagram (Functor.uncurry.obj C)}
    (hY : RetractsCountable Y) (a : SegalGamma) {j : ℕ}
    (h : HigherCat.AdmitsAdjoints j (C.obj a)) :
    HigherCat.AdmitsAdjoints j (Y.curried.obj a) := by
  rw [← Functor.curry_obj_uncurry_obj C] at h
  exact RetractsCountable.admitsAdjoints (hasSupportedLevels_valueAt a) hY h

/-- **Duals descend to retracting subdiagrams.** -/
theorem RetractsCountable.hasDuals {Y : SubDiagram (Functor.uncurry.obj C)}
    (hY : RetractsCountable Y) (hC : HasDuals C) : HasDuals Y.curried :=
  ⟨RetractsCountable.admitsAdjoints hasSupportedLevels_barAt hY
      (show HigherCat.AdmitsAdjoints 1
          (deloopingSpace (Functor.curry.obj (Functor.uncurry.obj C))) by
        rw [Functor.curry_obj_uncurry_obj]
        exact hC.1),
    fun j hj hjn ↦ hY.admitsAdjoints_curried (1 : ℕ) (hC.2 j hj hjn)⟩

end CobordismLurie.AnyUniverse

end
