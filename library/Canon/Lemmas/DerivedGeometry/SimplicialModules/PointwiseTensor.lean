import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# The tensor product of quasi-coherent sheaves

The tensor product of quasi-coherent sheaves on a prestack is formed on every affine over it.

## Main results

* `DerivedGeometry.Prestack.isSymmetricMonoidal_qcTensor`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The tensor product of quasi-coherent sheaves is that of their values.** The quasi-coherent
sheaves on `Y` are a symmetric monoidal infinity-category.  A morphism of tuples of sheaves is a
tensor product exactly when its value at every affine over `Y` is a tensor product of modules. -/
theorem isSymmetricMonoidal_qcTensor (Y : Prestack k) :
    IsSymmetricMonoidal (qcProj Y) ∧ ∀ e : (QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      IsCoCartesianEdge (qcProj Y) e ↔ ∀ y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌,
        IsCoCartesianEdge (familyFibreProj (simplicialModuleFamilyProj k) _)
          ((qcEvaluation Y y).app _ e) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  refine ⟨isSymmetricMonoidal_qcProj hq Y, fun e =>
    ⟨fun he y => (isSymMonFunctor_qcEvaluation hq Y y).2 e he, fun he => ?_⟩⟩
  refine (hq.1.isCoCartesianEdge_familiesProj_iff (g := simplicialPointsOf.algebra Y ▷ _) e).2
    fun y => ?_
  refine (congrArg (IsCoCartesianEdge (simplicialModuleFamilyProj k)) ?_).mp
    (hq.1.isCoCartesianEdge_app_of_isPullback (isPullback_familyFibre _ _) (he y))
  exact congrArg (fun z => (familiesMap (simplicialModuleFamilyProj k) _).app _ (z, e))
    (const_app_one (A := (QCTensor Y : SSet.{u + 1})) y e)

end DerivedGeometry.Prestack
