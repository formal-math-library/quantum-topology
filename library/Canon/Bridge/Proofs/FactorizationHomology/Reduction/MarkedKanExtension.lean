/-
The coherent functors of the extension to marked surfaces send the tautological cocones to colimits.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingleTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlices

/-!
# The left Kan extension from marked discs

* `FamPseudoOn.isColimitCocone_markedExtension`: at a small marked surface the coherent functors
  of the extension send the tautological cocone of the unions of marked discs over it to a
  colimit cocone.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.LinearStructure

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  (hV : V.HasMarkedProjections)

include hV in
/-- The coherent functors of the extension send the tautological cocone of the unions of marked
discs over a small marked surface to a colimit cocone. -/
theorem isColimitCocone_markedExtension (N : CoveredSurface.{w + 1})
    [Small.{w} N.marked.surface]
    {m : (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}) _⦋0⦌} (hm : m.1 = pt _ _ N) :
    IsColimitCocone
      (subcomplexOverCocone (proj CoveredSurface.forget CoveredSurface.continuous_comp)
          (fullSubcomplex _ coveredDiscs) m ≫
        (markedExtension hV).coveredData.toUnderlying CoveredSurface.forget)
      (((markedExtension hV).coveredData.toUnderlying CoveredSurface.forget).app (op ⦋0⦌) m) :=
  isColimitCocone_toUnderlying_of_extendsCocone injective_coveredForget_map
    not_isLarge_coveredDiscs (markedExtension hV).coveredData
    (fun D => extendsCocone_markedTaut hV D) (V.isStrictId_markedFunctor _)
    pt_mem_coveredDiscs_iff (not_not.2 ‹Small.{w} N.marked.surface›)
    (extendsCocone_markedExtension hV N) rfl hm

end FamPseudoOn

end FactorizationHomology.Bridge

end
