/-
The class of a degree-one ideal triangulation does not depend on it.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CycleValue
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EdgePoints
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.IdealCycle
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.IdealCycleVolume

/-!
# Independence of the degree-one ideal triangulation

The signed sum of the shapes of a degree-one ideal triangulation is the value of one linear map at a
relative cycle of the manifold, and its Bloch–Wigner function is the volume. The relative cycles
have one class up to multiples, so the sum is the same for all degree-one ideal triangulations. The
map of the glued space need not extend to the vertices: near the core of a filled cusp it does not.

## Main results

* `Hyperbolic.CompleteStructure.volume_ne_zero`
* `Hyperbolic.DegreeOneTriangulation.blochWignerHom_blochClass`
* `Hyperbolic.DegreeOneTriangulation.blochClass_eq`
-/

noncomputable section

open MeasureTheory
open scoped MatrixGroups

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The volume of a hyperbolic manifold is not zero. -/
theorem CompleteStructure.volume_ne_zero (S : CompleteStructure X) : S.volume ≠ 0 := by
  obtain ⟨F, -, -, hF, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, S.Γ.one_mem, trivial⟩
  have := FiniteTypeFoundations.countable_group S
  have := FiniteTypeFoundations.smulInvariantMeasure_group S
  rw [FiniteTypeFoundations.volume_eq_of_isFundamentalDomain hF]
  refine hF.measure_ne_zero fun h => ?_
  have := isOpen_univ.measure_pos (MeasureTheory.volume : Measure UpperHalfSpace)
    ⟨UpperHalfSpace.mk 0 1 one_pos, trivial⟩
  simp [h] at this

namespace DegreeOneTriangulation

/-- **The Bloch–Wigner function of the class of a degree-one ideal triangulation is the volume.** -/
theorem blochWignerHom_blochClass (R : DegreeOneTriangulation S.Γ) :
    FiniteTypeFoundations.blochWignerHom R.blochClass = S.volume.toReal :=
  CompleteStructure.sum_blochWignerHom_eq_volume R.sign R.idealization.point R.idealization.distinct
    R.degree_one

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The class does not depend on the degree-one ideal triangulation.** -/
theorem blochClass_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤)
    (R R' : DegreeOneTriangulation S.Γ) : R.blochClass = R'.blochClass := by
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_idealValue hΓ
  have hz (R : DegreeOneTriangulation S.Γ) := hW R.sign R.gluing.partner R.gluing.partner_partner
    R.isOrientation.2 R.idealization.point
    (fun t i j => R.idealization.lift t (stdSimplex.edgeMiddle i j))
    (R.idealization.exists_glue_edgeMiddle hΓ)
  obtain ⟨z, hz₁, hz₂⟩ := hz R
  obtain ⟨z', hz₁', hz₂'⟩ := hz R'
  have e (R : DegreeOneTriangulation S.Γ) :
      ∑ t, R.sign t • PreBloch.tupleSymbol (R.idealization.point t) = R.blochClass :=
    Finset.sum_congr rfl fun t _ => congrArg (R.sign t • ·)
      (PreBloch.tupleSymbol_of_injective (R.idealization.distinct t))
  rw [e] at hz₂ hz₂'
  rw [← hz₂, ← hz₂']
  refine h.value_eq_of_apply_eq hΓ W FiniteTypeFoundations.blochWignerHom hWe hWb z z' hz₁ hz₁' ?_
    ?_
  · rw [hz₂, hz₂', R.blochWignerHom_blochClass, R'.blochWignerHom_blochClass]
  · rw [hz₂, R.blochWignerHom_blochClass]
    exact (ENNReal.toReal_pos S.volume_ne_zero hvol.ne).ne'

end DegreeOneTriangulation

end Hyperbolic

end
