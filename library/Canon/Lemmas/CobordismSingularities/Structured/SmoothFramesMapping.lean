import Canon.CobordismSingularities.Structured.Smoothing
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Equivariant maps out of the frames and the smoothed frames

The orthogonal group acts freely on the frames of the bundle of the greatest codimension, hence on
the smoothed frames. So the equivariant maps out of either into a Kan complex form a Kan complex,
and in particular those into the theories with values in a complete target, whose levels are Kan
complexes: there the space of paths computes homotopy pullbacks.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.smulApp_smoothFrames_injective`: the action
  on smoothed frames is free.
* `CobordismSingularities.StructuredSingularityDatum.kanComplex_equivariantHom_smoothFrames`,
  `CobordismSingularities.StructuredSingularityDatum.kanComplex_equivariantHom_singularFrames`:
  equivariant maps out of them into a Kan complex form a Kan complex.
* `CobordismSingularities.kanComplex_coherentNat_of_isSymmetricMonoidalComplete`: coherent
  transformations into a complete target form a Kan complex.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord HigherCat

namespace CobordismSingularities

/-- Coherent transformations with values in a symmetric monoidal complete `n`-fold Segal space
form a Kan complex. -/
theorem kanComplex_coherentNat_of_isSymmetricMonoidalComplete {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    SSet.KanComplex (coherentNat P (Functor.uncurry.obj C)) :=
  coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop

namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The orthogonal group acts freely on the smoothed frames, as it does on the frames. -/
theorem smulApp_smoothFrames_injective (c : SimplexCategoryᵒᵖ) (p : X.smoothFrames.obj c) :
    Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c =>
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) X.smoothFrames g p := fun g g' h =>
  haveI := X.isModHom_forgetSmoothing
  CobordismLow.smulApp_frames_injective (E := (X.bundle (Fin.last (k + 1))).Fiber) c
    (X.forgetSmoothing.app c p)
    (((CobordismLow.app_smulApp X.forgetSmoothing g p).symm.trans
      (congrArg (X.forgetSmoothing.app c) h)).trans
          (CobordismLow.app_smulApp X.forgetSmoothing g' p))

/-- The equivariant maps out of the smoothed frames into a Kan complex form a Kan complex. -/
theorem kanComplex_equivariantHom_smoothFrames (Y : SSet.{0})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) Y] [SSet.KanComplex Y] :
    SSet.KanComplex (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) X.smoothFrames Y).toSSet :=
  CobordismLurie.Equivariant.kanComplex_equivariantHom X.smulApp_smoothFrames_injective

/-- The equivariant maps out of the frames into a Kan complex form a Kan complex. -/
theorem kanComplex_equivariantHom_singularFrames (Y : SSet.{0})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) Y] [SSet.KanComplex Y] :
    SSet.KanComplex (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) X.singularFrames Y).toSSet :=
  CobordismLurie.Equivariant.kanComplex_equivariantHom
    (CobordismLow.smulApp_frames_injective (E := (X.bundle (Fin.last (k + 1))).Fiber))

end StructuredSingularityDatum

end CobordismSingularities
