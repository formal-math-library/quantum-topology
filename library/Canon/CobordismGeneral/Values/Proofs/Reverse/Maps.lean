import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Values.Proofs.Reverse.Target

/-!
# Maps read with one direction backwards

Maps out of a diagram with one direction read backwards into the model of a target are maps out of
the diagram into the model of the reversed target, up to weak equivalence and naturally.

## Main definitions

* `CobordismGeneral.Values.revAdjunction i`: reversing a direction is its own adjoint.
* `CobordismGeneral.Values.revComparison i`: the comparison of the two models.
* `CobordismGeneral.Values.revReading i W`: maps read backwards.

## Main results

* `CobordismGeneral.Values.isInjectivelyFibrant_revIndex`
* `CobordismGeneral.Values.precomp_revReading`
* `CobordismGeneral.Values.isWeakEquivalence_revReading`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n)

/-- Reversing a direction is adjoint to itself. -/
def revAdjunction : revIndex i ⊣ revIndex i :=
  (CategoryTheory.Equivalence.mk (revIndex i) (revIndex i) (revIndexInvolution i).symm
    (revIndexInvolution i)).toAdjunction

/-- A fibrant diagram read backwards is fibrant. -/
theorem isInjectivelyFibrant_revIndex {Z : Local.Diagram n} (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (revIndex i ⋙ Z) :=
  Canon.IsInjectivelyFibrant.of_adjunction ((revAdjunction i).whiskerLeft SSet.{0}) hZ

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The model read backwards, compared with the model of the reversed target. -/
def revComparison : revIndex i ⋙ Local.model C ⟶ Local.model ((revTarget i).obj C) :=
  Canon.InjectiveReplacement.reindex (revIndex i) (Functor.uncurry.obj C)

/-- The comparison of the models is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_revComparison :
    Canon.IsLevelwiseWeakEquivalence (revComparison i C) :=
  Bridge.isLevelwiseWeakEquivalence_reindex (revIndex i) (Functor.uncurry.obj C)

/-- Maps out of a diagram read backwards, as maps into the reversed target. -/
def revReading (W : Local.Diagram n) :
    mapSpace (revIndex i ⋙ W) (Local.model C) ⟶
      mapSpace W (Local.model ((revTarget i).obj C)) :=
  (Canon.mapSpace.adjointIso ((revAdjunction i).whiskerLeft SSet.{0}) W (Local.model C)).inv ≫
    Canon.mapSpace.postcomp W (revComparison i C)

/-- Reading backwards commutes with restriction. -/
theorem precomp_revReading {X Y : Local.Diagram n} (α : X ⟶ Y) :
    Canon.mapSpace.precomp (Functor.whiskerLeft (revIndex i) α) (Local.model C) ≫
        revReading i C X =
      revReading i C Y ≫ Canon.mapSpace.precomp α (Local.model ((revTarget i).obj C)) := by
  let adj : (Functor.whiskeringLeft (Local.Index n) (Local.Index n) SSet.{0}).obj (revIndex i) ⊣
      (Functor.whiskeringLeft (Local.Index n) (Local.Index n) SSet.{0}).obj (revIndex i) :=
    (revAdjunction i).whiskerLeft SSet.{0}
  let M := Local.model C
  have e : Canon.mapSpace.precomp α (revIndex i ⋙ M) ≫
        (Canon.mapSpace.adjointIso adj X M).hom =
      (Canon.mapSpace.adjointIso adj Y M).hom ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft (revIndex i) α) M :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      adj.homEquiv_naturality_left_symm _ φ
  have e' : (Canon.mapSpace.adjointIso adj Y M).inv ≫
        Canon.mapSpace.precomp α (revIndex i ⋙ M) =
      Canon.mapSpace.precomp (Functor.whiskerLeft (revIndex i) α) M ≫
        (Canon.mapSpace.adjointIso adj X M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e'.symm).trans rfl)

/-- **Reading backwards is a weak equivalence** for symmetric monoidal complete targets. -/
theorem isWeakEquivalence_revReading (hC : IsSymmetricMonoidalComplete C) (W : Local.Diagram n) :
    Canon.IsWeakEquivalence (revReading i C W) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (isLevelwiseWeakEquivalence_revComparison i C)
      (isInjectivelyFibrant_revIndex i
        (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)))
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
        (isSymmetricMonoidalComplete_revTarget i hC))) W)

end CobordismGeneral.Values
