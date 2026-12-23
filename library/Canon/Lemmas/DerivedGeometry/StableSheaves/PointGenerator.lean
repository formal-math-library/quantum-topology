import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.FurtherTheory.InfinityCat.ShiftsGenerate
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated

/-!
# The structure sheaf of the point is a compact generator

Sheaves on the point are modules over the ground ring, which the ring generates.

## Main result

* `DerivedGeometry.StableSheaves.isCompactGenerator_structureSheaf_point`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.StableSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A semifree algebra is a compact generator of the modules over it. -/
theorem isCompactGenerator_unit (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsCompactGenerator.{u} (moduleObject R (SemifreeModule.unit R.1.obj)) :=
  have := FurtherNotions.PerfectModules.locallySmall_moduleCategory R
  FurtherTheory.isCompactGenerator_of_shifts
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
    (FurtherNotions.PerfectModules.isCocomplete_moduleCategory R)
    (FurtherNotions.PerfectModules.factorsFiniteSums_unit R)
    fun _ hX => FurtherNotions.PerfectModules.isZero_of_forall_isShift_unit R hX

/-- **The structure sheaf of the point is a compact generator.** -/
theorem isCompactGenerator_structureSheaf_point :
    IsCompactGenerator.{u} (Prestack.structureSheaf (Prestack.point k)) := by
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  have hE := Prestack.isEquivalence_underlyingEvaluation_of_isStronglyInitial (Prestack.point k)
    ((Prestack.isStronglyInitial_dgPoint_iff (Prestack.point k) Prestack.trivialFibrations_point
      y).1 (isStronglyInitial_groundSemifree k))
  have hO : (Prestack.underlyingEvaluation (Prestack.point k) y).app _
      (Prestack.structureSheaf (Prestack.point k)) =
        moduleObject (groundSemifree k) (SemifreeModule.unit (groundSemifree k).1.obj) :=
    Subtype.ext (Subtype.ext ((Prestack.evaluation_structureSheaf (Prestack.point k) y).trans
      (unitSection_algebraVertex (groundSemifree k))))
  obtain ⟨hP, hQ, G, hFG, hGF⟩ := hE
  have hG : InfinityCat.IsEquivalence G := ⟨hQ, hP, _, hGF.symm, hFG.symm⟩
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hFG
    (Prestack.structureSheaf (Prestack.point k))
  exact FurtherTheory.isCompactGenerator_of_isEquivalence hG
    (eqToIso (congrArg (fun z => hoObj (G.app _ z)) hO.symm) ≪≫ i.symm) (isCompactGenerator_unit _)

end DerivedGeometry.StableSheaves

end
