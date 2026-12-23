import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.Test.Forget

/-!
# The framed bordisms under forgetting the stratum

For a datum of length one with the point as link, forgetting the stratum of codimension one
carries the framed bordisms, included with one label, to the framed bordisms included among those
with free boundary: both inclusions move a bordism to first coordinate one and leave the wall
empty.

## Main results

* `CobordismSingularities.Test.baseInclusion_forgetStratum`: the inclusions correspond.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n l : ℕ} {L : Type}

/-- Forgetting the labels commutes with the shift of the positions. -/
theorem image_unlabel_shift (a : ℝ) (G : Set (StratumGraph (n + 1) 0 L l)) :
    unlabel '' (GraphInf.shift a '' G) = GraphInf.shift a '' (unlabel '' G) := by
  rw [Set.image_image, Set.image_image]
  rfl

variable (X : SingularityDatum (n + 1) 1) (x : X.Label 0)

/-- Forgetting the label given to a framed bordism gives back the bordism. -/
theorem image_unlabel_labelGraph (G : Set (FrGraph n (n + 1) l)) :
    unlabel '' (X.below.labelGraph x '' G) = G := by
  rw [Set.image_image]
  exact Set.image_id G

/-- **The inclusions correspond**: forgetting the stratum carries the inclusion of the framed
bordisms in those of a datum with the point as link to their inclusion in those with free
boundary. -/
theorem baseInclusion_forgetStratum [Unique (X.Label 0)] [Unique (X.Label (0 : Fin 1).succ)]
    (hX : IsPointLink X.toShape) :
    X.baseInclusion x ≫ forgetStratum (X := X.toShape) hX =
      PBordFrBdryGamma.inclusion n (n + 1) := by
  ext M K S p : 8
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  refine (image_unlabel_shift 1 _).trans ?_
  exact congrArg (GraphInf.shift 1 '' ·) (image_unlabel_labelGraph X x _)

end CobordismSingularities.Test
