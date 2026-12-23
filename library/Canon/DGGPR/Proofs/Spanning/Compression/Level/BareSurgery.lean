/-
The surgered cylinder as one over a surface without points.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Bare
import Canon.DGGPR.Proofs.Spanning.Compression.Surgery
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandSurgery

/-!
# The surgered cylinder over the bare surface

Surgery of the product of a decorated surface with the segment along a band is surgery of the
identity cylinder of the bare surface along the same band: the manifold, the tubes and the gluing
map are the same.  So the height and the middle level of that surgery are available.

## Main definitions

* `DGGPR.Spanning.BandSurgery.bare`.
-/

open scoped Manifold ContDiff
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S) {n : ℕ}
  (b : Fin n → S.surface.carrier)
  (hb : Bijective fun i => (ConnectedComponents.mk (b i) : ConnectedComponents S.surface.carrier))

/-- **The surgered cylinder as surgery over the bare surface**, on the same data. -/
@[reducible]
def bare (hoff : ∀ i, b i ∉ range B.band) :
    (bareSurface S.surface b hb).BandSurgery where
  band := B.band
  isAnnularBand := B.isAnnularBand
  range_band := fun y hy => by
    rintro (⟨i, -⟩ | ⟨i, rfl⟩)
    exacts [i.elim0, hoff i hy]
  tube := B.tube
  sign := B.sign
  tube_apply := B.tube_apply
  manifold := B.surgered
  newTube := B.newTube
  glue := B.glue
  isSurgery := B.isSurgery
  shrink := B.shrink
  shrink_pos := B.shrink_pos
  shrink_le := B.shrink_le
  inCollar_eq := B.inCollar_eq
  outCollar_eq := B.outCollar_eq

end DGGPR.Spanning.BandSurgery

end
