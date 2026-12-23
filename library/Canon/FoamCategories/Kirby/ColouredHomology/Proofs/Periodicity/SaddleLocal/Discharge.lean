/-
The saddle relation in Khovanov homology of gl(2).
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Neck
import Canon.Lasagna.SphereProduct.Proofs.Shapes.SweptFields

/-!
# The saddle relation in Khovanov homology of gl(2)

The value of the standard handle gives the generators one map each and the parallels satisfy the
neck relation, so the saddle relation holds for every tube in the sphere.

## Main results

* `Lasagna.Theory.IsKhRTwo.hasSaddleRelation`: the saddle relation.
-/

open scoped Manifold ContDiff DirectSum
open Metric FoamCat.KirbyColour

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The saddle relation in Khovanov homology of gl(2)** holds for every tube and every dot. -/
theorem Theory.IsKhRTwo.hasSaddleRelation (hA : A.IsKhRTwo) (hx : A.IsDot x) (T : Knot.Tube L) :
    HasSaddleRelation A T x := by
  obtain ⟨_, -, hcap⟩ := exists_isHandleValue hA
  exact hasSaddleRelation_of_neck
    (fun S => Theory.ignoresSweptFields_of_ignoresFraming hA.ignoresFraming S.toSphere)
    (fun S => hasUniqueGeneratorShells_of_cap hA hcap S)
    (fun S l => hA.factorsThroughSymmetricGroups S.toSphere l)
    (fun y hy _ _ S _ _ _ ha => parallelDot_add_eq A S hA hy ha.le rfl _ _) hx T

end Lasagna

end
