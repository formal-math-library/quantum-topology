/-
The infinite loop spaces of the shifts of an Ω-spectrum are its levels.
-/
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance

/-!
# The infinite loop spaces of an Ω-spectrum

For a spectrum `E` with weak equivalences `E_n ⟶ Ω E_{n+1}` the infinite loop space of the shift
`Σ^n E` has the homotopy type of the space `E_n`: the inclusion of the first stage of the colimit of
the loop spaces is a weak equivalence.
-/

namespace Checks.OmegaLevels

open CategoryTheory Limits HigherCat CobordismProgram

/-- **The infinite loop spaces of an Ω-spectrum.** If the adjoint structure maps of the singular
complex of `E` are weak equivalences, the singular complex of the space `E_n` maps by a weak
equivalence to the infinite loop space of the shift of `E` by `n`, as the first of the loop
spaces. -/
theorem isWeakEquivalence_firstStage (E : SequentialSpectrum.{0})
    (hE : ∀ n, IsWeakEquivalence ((singularSpectrum.obj E).adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence (TopCat.toSSet.map (stabilisation.toStageZero E n) ≫
      colimit.ι (loopSystem (spectrumShift E n)) 0) := by
  have := isIso_stabilisationBridge_app E n
  refine .of_comp_right (isWeakEquivalence_of_isIso ((stabilisationBridge.app E).app n)) ?_
  exact (congrArg (fun φ => IsWeakEquivalence (SSet.Spectrum.Hom.app φ n))
    (stabilisationUnit_bridge E)).mpr (SimplicialStabilisation.isWeakEquivalence_unit _
      (fun _ => TopCat.kanComplex_toSSet_obj _) hE n)

end Checks.OmegaLevels
