/-
Tubular neighbourhoods of framed links, along which patterns in the annulus form satellites.
-/
import Canon.Homfly.AnnulusStack
import Canon.Braid.Closure
import Canon.Knot.Framed

/-!
# Tubes for satellites

A satellite of a framed link is formed by putting an element of the skein of the annulus into a
copy of the thickened annulus around each component (`Homfly.ClosedSkein.pushMap`). Here such
systems of copies are described.

## Main definitions

* `Homfly.IsTubularFamily L E`: the maps `E i` are disjoint tubes around the components of the
  framed link `L` that follow its framing.
-/

noncomputable section

namespace Homfly

open Set

/-- The maps `E i` embed copies of the thickened annulus as disjoint tubular neighbourhoods of the
components of the framed link `L` of three-space, preserving the orientation: the core circle
`|w| = 3/2` at height `0`, run counterclockwise, goes to the component with its orientation, point
by point, and the vertical direction along it goes to the side of the component on which the
framing lies. With them `Homfly.ClosedSkein.pushMap` forms the satellites with companion `L`.

See more: aiston-morton-idempotents-hecke p.25
Convention: a tube is an orientation-preserving embedding of the open thickened annulus; the core is parametrised by the angle; the image of the vertical vector is a positive multiple of the framing plus a multiple of the velocity. -/
def IsTubularFamily {k : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k)
    (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsEmbeddingFamily (fun _ => Annulus.region) univ E ∧
    ∀ i t, E i (Braid.ClosedBraid.cyl (3 / 2, 0) t) = L.toFun i t ∧
      ∃ e b : ℝ, 0 < e ∧
        fderiv ℝ (E i) (Braid.ClosedBraid.cyl (3 / 2, 0) t) vertical =
          e • L.framing i t + b • deriv (L.toFun i) t

/-- A tubular family is a family of disjoint orientation-preserving embeddings. -/
theorem IsTubularFamily.isEmbeddingFamily {k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsTubularFamily L E) : IsEmbeddingFamily (fun _ => Annulus.region) univ E :=
  hE.1

end Homfly
