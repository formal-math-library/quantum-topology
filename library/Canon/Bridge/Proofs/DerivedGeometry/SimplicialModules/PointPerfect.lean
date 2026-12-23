import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.PointGenerated
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# The point is a perfect stack over any ring

Over any commutative ring the point has affine diagonal, and when the tensor product of modules
over each simplicial algebra preserves small colimits in each variable, its sheaves are compactly
generated with the dualisable ones as compact objects (Ben-Zvi, Francis and Nadler, 3.19).

## Main results

* `DerivedGeometry.Prestack.point.isPerfectQC`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack.point

variable (k : Type u) [CommRing k]

/-- **The point is a perfect stack over any commutative ring**, given that the tensor product of
modules over each simplicial algebra preserves small colimits in each variable. -/
theorem isPerfectQC
    (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
          (familyFibreProj (simplicialModuleFamilyProj k) A)) :
    IsPerfectQC (point k) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨hst, hco, -⟩ := qc_stable_cocomplete hq (point k)
  have : Quasicategory (underlying (qcMonoidal hq (point k)).proj : SSet.{u + 1}) :=
    hst.quasicategory
  obtain ⟨hc, hd⟩ := compactlyGenerated_qc (k := k) hq fun T hT =>
    (qcMonoidal hq (point k)).preservesColimitsInEachVariable_of_compatible hco
      (fun K hK => isCompatibleWithColimitsOfShape_qcProj hq hmod (point k) K hK) hT
  exact isPerfectQC_iff.2 ⟨hasAffineDiagonal k, hc, hd⟩

end DerivedGeometry.Prestack.point
