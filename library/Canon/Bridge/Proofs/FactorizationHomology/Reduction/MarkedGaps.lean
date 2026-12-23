/-
The gap models as models in layers over the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapCover
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapPaths

/-!
# The layer models of the gaps

The models of the gaps, their overlaps and the common parts of three of them, with their isotopies
to the standard layers, are models in layers over the surface marked at the puncture for the
families of planes of which the first is marked.  Compact families of maps of such families deform
into one of them.

* `FactorizationHomology.Bridge.markedGaps`: the models; `markedGapCover`: the deformations.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- **The gap models are models in layers.** -/
def markedGaps :
    LayerModels coveringClass.continuous_comp IsFirstMarkedFamily.{u} (markedOne (ofChart e))
      (markedLayers hr) ℕ where
  incl := gapIncl hr
  isEmbedding_incl D n := isEmbedding_gapIncl hr D.2.connectedSpace n
  fst _ _ h := gapFst S' h
  snd _ _ h := gapSnd hr h
  square _ _ h := gap_square hr h
  isEmbedding_two D _ _ h := isEmbedding_gapOverlap hr D.2.connectedSpace h
  exists_two D _ _ h _ _ w := exists_gapFactor_two hr D.2.connectedSpace h rfl w.symm
  fstPath _ _ h := Path.Homotopic.Quotient.mk (gapFstPath h S')
  sndPath _ _ h := Path.Homotopic.Quotient.mk (gapSndPath hr h)
  exists_three _ _ _ h h' :=
    ⟨gapQuadFirst h' S', gapQuadSecond hr h, gapQuadMiddle h h' S', gapQuad_fst h h',
      gapQuad_cross hr h h', gapQuad_snd hr h h',
      Path.Homotopic.Quotient.mk (gapFirstPath h' S'),
      Path.Homotopic.Quotient.mk (gapSecondPath hr h),
      Path.Homotopic.Quotient.mk (gapMiddlePath h h' S'),
      fun D _ hi hj hk => exists_gapFactor_three hr D.2.connectedSpace h h' hi hj hk,
      gapPaths_left hr h h', gapPaths_cross hr h h', gapPaths_right hr h h'⟩

/-- **Compact families of maps deform into one of the models.** -/
def markedGapCover (D : {X : coveringClass.{u}.Wide // IsFirstMarkedFamily X}) :
    DeformationCover fun n : ℕ =>
      range fun a : D.1 ⟶ markedPair (unmarked S') markedPlane => a ≫ (markedGaps hr).incl n :=
  gapCover hr D.2

end FactorizationHomology.Bridge

end
