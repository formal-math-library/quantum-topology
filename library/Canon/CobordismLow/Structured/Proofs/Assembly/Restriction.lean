import Canon.CobordismLow.Structured.Proofs.Assembly.ExcisionBase
import Canon.CobordismLow.Structured.Proofs.Assembly.Locality
import Canon.CobordismLow.Structured.Proofs.Mapping.FieldModel
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Locality of the orbits of frames of a bundle

The frames of a bundle with inner product form a principal bundle, and the two models of the
bordisms with structure agree.  So, over a Hausdorff CW complex, the map from the orbits of
framed bordisms and frames is local when excision holds for the fields of classes of frames.

## Main results

* `CobordismLow.isLocal_frameOrbitsToBord_of_top`: locality for the frames of a bundle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set Canon.Bordism Topology

noncomputable section

namespace CobordismLow

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The projection of the frames of a bundle. -/
abbrev framesProjection : C(Bundle.OrthonormalFrameB n E, X) :=
  ⟨Bundle.OrthonormalFrameB.proj, Bundle.OrthonormalFrameB.continuous_proj⟩

/-- **Locality for the frames of a bundle.** If the last stage over the locally small bordisms
with classes over a subset covered by two open sets includes locally in all of them, then the map
from the orbits of framed bordisms and frames to the bordisms with structure is local. -/
theorem isLocal_frameOrbitsToBord_of_top
    (htop : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      Local.IsLocal (Stage.stageTower (Opens.locallySmallSub
        (fieldsOverType (framesProjection (n := n) E)
          (Bundle.OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E)).map_smul T)
        (coverValues (framesProjection (n := n) E)
          (Bundle.OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E)).map_smul U V)) n).ι) :
    Local.IsLocal (frameOrbitsToBord (n := n) E) :=
  (isLocal_frameOrbitsToBord_iff_frameFieldMap E).2
    (isLocal_frameFieldMap_of_excision (π := framesProjection (n := n) E)
      (Bundle.OrthonormalFrameB.isPrincipalBundle_proj (n := n) (E := E))
      fun T U V hU hV hT => isLocal_valuesOver_cover_le _ _ U V T (htop T U V hU hV hT))

end CobordismLow
