import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Delooping
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Assembly
import Canon.CobordismProgram.CobordismCategory.Statements
import Canon.CobordismProgram.Theta.Proofs.StableThom

/-!
# The theorem of Galatius, Madsen, Tillmann and Weiss: proof

The assembly of the proof through spaces of submanifolds and their deloopings by scanning.
-/

open CategoryTheory

namespace CobordismProgram

/-- The classifying space of `Cob_θ(d)` is weakly equivalent to `Ω^{∞-1} MTθ(d)`.

Route: not the sheaf route of Galatius, Madsen, Tillmann and Weiss but that of spaces of
submanifolds of Galatius and Randal-Williams, on simplicial sets throughout, so Milnor's theorem on
singular simplicial sets is not needed.  Their maps `γ` and `δ` between categories of cuts and of
cobordisms correspond to `LongManifold.isWeakEquivalence_diag_cutNerve` and
`LongManifold.isWeakEquivalence_diag_straightInclusion`; their map `α`, with the cocycle model of
the classifying space quoted from Madsen and Weiss, to
`CutsResolution.isWeakEquivalence_cutsToLong`, where Sard's theorem
(`Sard.volume_image_setOf_fderiv_eq_zero`) gives regular levels; smooth families compare with
continuous ones by `CutsResolution.isWeakEquivalence_restrictCuts`, through the smoothing
`Smoothing.exists_longSmoothing`.  Their Pontryagin–Thom theorem, which rests on the submersion
theorem of Phillips, is replaced by the deloopings `Delooping.isWeakEquivalence_scan`, the zoom to
planes `Stages.isWeakEquivalence_colimMap_planeToClosed` and the comparisons with the spectrum
`Stages.exists_span_thomSeq_planeSeq` and `Stages.isWeakEquivalence_colimMap_stageToThom`. -/
theorem cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop_proved {d : ℕ} (_hd : 1 ≤ d)
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
      ((Functor.const (Discrete PUnit.{1})).obj
        (infiniteLoop.obj (spectrumShift (madsenTillmann θ) 1))) :=
  Stages.areWeaklyEquivalent_of_scans θ
    (fun q ↦ Delooping.isScanWeakEquivalence θ (q + 1))
    (Stages.isWeakEquivalence_colimMap_stageToThom θ)

end CobordismProgram
