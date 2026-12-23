/-
The tensor product of quasi-coherent sheaves is formed point by point.
-/
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# The tensor product of quasi-coherent sheaves

* `DerivedGeometry.Prestack.qcProj_isSymmetricMonoidal_and_pointwise`: the map of `QC(Y)` to pointed
  finite sets makes it a symmetric monoidal infinity-category, whose tensor product is that of
  modules at every point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Quasi-coherent sheaves are symmetric monoidal**, and their tensor product is formed point by
point: an edge is coCartesian over pointed finite sets exactly when its values at the points are. -/
theorem qcProj_isSymmetricMonoidal_and_pointwise (Y : Prestack k) :
    IsSymmetricMonoidal (qcProj Y) ∧ ∀ e : (QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      IsCoCartesianEdge (qcProj Y) e ↔ ∀ y, IsCoCartesianEdge
        (familyFibreProj (simplicialModuleFamilyProj k) _) ((qcEvaluation Y y).app _ e) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  refine ⟨isSymmetricMonoidal_qcProj hq Y,
    fun e => ⟨fun h y => (isSymMonFunctor_qcEvaluation hq Y y).2 e h, fun h => ?_⟩⟩
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  refine (hq.1.isCoCartesianEdge_familiesProj_iff
    (g := simplicialPointsOf.algebra Y ▷ _) e).2 fun y => ?_
  have h' := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.1
    (isPullback_familyFibre _ _) _).2 (h y)
  refine (congrArg (IsCoCartesianEdge (simplicialModuleFamilyProj k)) ?_).mp h'
  exact congrArg (fun z => (familiesMap (simplicialModuleFamilyProj k) _).app _ (z, e))
    (const_app_one (A := (QCTensor Y : SSet.{u + 1})) y e)

end DerivedGeometry.Prestack
