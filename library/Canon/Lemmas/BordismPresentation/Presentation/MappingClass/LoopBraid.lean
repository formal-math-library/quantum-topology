/-
The tubes of a torus braid with its loop.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.HoleRotation

/-!
# The tubes braid with the loop

In an anomaly free modular object the twist `A` of a torus braids with the twists of its two
tubes and of the tubes joining it to its neighbours.

## Main results

* `BordismPresentation.MappingClass.leftTube_braid_loop`, `rightTube_braid_loop`.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- **The left tube braids with the loop.** -/
theorem leftTube_braid_loop (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) :
    leftTube D * b * leftTube D = b * leftTube D * b :=
  leftTube_braid_of_rotated hD.1.1 (isHoleValue hD hH) hb

/-- **The right tube braids with the loop.** -/
theorem rightTube_braid_loop (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) :
    rightTube D * b * rightTube D = b * rightTube D * b :=
  rightTube_braid hD.1.1
    (loop_mem_carriedRight hD.1.1 hb (isLinearLeft_dehnTwistIIInv hD.1.1))
    (leftTube_braid_loop hD hH hb)

end BordismPresentation.MappingClass
