import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.TiltedLine

/-!
# Two framed bordisms of dimension one for tests of products with disks

A tilted line cut down to one interval, which is a one-dimensional bordism at the level `[0]`
whose position in `ℝ^∞` moves along the interval, and the identity bordism of the point, with
two intervals in the one direction.

## Main definitions

* `HigherBord.PBordFrGamma.tiltedPiece`: the part of the tilted line over its first interval.
* `HigherBord.PBordFrGamma.idPoint`: the identity of the point.
-/

open CategoryTheory Opposite Bundle
open scoped Simplicial

namespace HigherBord

namespace PBordFrGamma

/-- The part over the first interval of the framed line `v = t - 1/2`: a vertex of the level
`[0]` of the framed bordisms of dimension one. -/
noncomputable def tiltedPiece :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋0⦌)) _⦋0⦌ :=
  ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (Quiver.Hom.op fun _ => SimplexCategory.δ 1 :
    op (fun _ : Fin 1 => ⦋1⦌) ⟶ op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌))
      (PBordStrGamma.tilted (1 / 2))

/-- The identity of the point in dimension one: the open interval with two copies of the
interval `[0, 1]`. -/
noncomputable def idPoint :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
  ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (Quiver.Hom.op fun _ => SimplexCategory.σ 0 :
    op (fun _ : Fin 1 => ⦋0⦌) ⟶ op fun _ : Fin 1 => ⦋1⦌)).app (op ⦋0⦌)) (point 1)

end PBordFrGamma

end HigherBord
