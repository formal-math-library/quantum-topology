/-
The complex structure as a family over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The constant family at the complex structure

The complex structure of the symmetric product is nearly symmetric for all data, so it is a path of
structures and the constant family at it is a family over the triangle.

## Main results

* `FloerAnalysis.MultiAnalyticData.isNearlySymmetricPathFor_complexStructurePath`: the path.
* `FloerAnalysis.MultiAnalyticData.isTriangleFamily_complexStructure`: the family.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

include Δ in
/-- The complex structure is a path of the data. -/
theorem isNearlySymmetricPathFor_complexStructurePath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I Δ.data_conditions.2.1 Δ.metric

/-- The constant family at the complex structure is a family over the triangle. -/
theorem isTriangleFamily_complexStructure (i j l : Fin N) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) 1
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  exact ⟨(ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn,
    fun z _ => ⟨⟨(hJ i j).1, Δ.isNearlySymmetricPathFor_complexStructurePath⟩, (hJ j l).1,
      Δ.isNearlySymmetricPathFor_complexStructurePath⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end FloerAnalysis.MultiAnalyticData
