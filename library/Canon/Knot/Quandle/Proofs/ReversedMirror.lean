/-
The fundamental quandle of the reversed mirror image: proof.
-/
import Canon.Knot.Quandle.Proofs.Completeness
import Canon.Knot.Quandle.Proofs.SphereOrientation
import Canon.Knot.Quandle.Statements
import Canon.Lemmas.Knot.MirrorReflection

/-!
# The fundamental quandle of the reversed mirror image: proof

`Knot.fundamentalQuandle_reversedMirror_isIsomorphic_proved`: a knot and its reversed mirror
image have isomorphic fundamental quandles.
-/

open Metric Topology Manifold

namespace Knot

/-- **The fundamental quandle does not distinguish a knot from its reversed mirror image.**
Route: the mirror carries a neighbourhood with its circle reversed to a neighbourhood of the
reversed mirror image, the meridian to the meridian and the longitude to its inverse
(`Knot.IsTube.exists_mulEquiv_of_homeomorph_reverse`), so it respects the coset description
(`Knot.IsOrientedNeighbourhood.exists_augmentation`). Departure: the quandle of paths is used
instead of a diagram presentation. -/
theorem fundamentalQuandle_reversedMirror_isIsomorphic_proved
    (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_hk : IsEmbedding k)
    (_hkt : IsTameKnot (Set.range k))
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hρ : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ)
    (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood (ρ ∘ reverseCurve k) ν')
    (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h' p') (FundamentalQuandle h p) :=
  h.isIsomorphic_reversedMirror ρ (h.preservesOrientation.homeomorph_comp_neg hρ) h' p p'

end Knot
