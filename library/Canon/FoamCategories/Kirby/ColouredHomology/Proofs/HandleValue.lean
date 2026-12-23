/-
The maps of the generators in Khovanov–Rozansky algebras.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Generators
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.HandleValue

/-!
# One map for each generator

An algebra of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero ignores
framings and gives the standard handle the value of two dots, so its generators have one map each.

## Main results

* `FoamCat.KirbyColour.hasUniqueGeneratorShells_of_cap`: one map for each generator.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

/-- **The generators have one map each**, given the value of the standard handle. -/
theorem hasUniqueGeneratorShells_of_cap (hA : A.IsKhRTwo)
    {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hcap : IsHandleValue A x)
    {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) :
    HasUniqueGeneratorShells A T :=
  hasUniqueGeneratorShells_of A T hA.ignoresFraming fun _ a =>
    exists_totalMap_handle A (hA.ignoresFraming _) x 2 hcap a

end FoamCat.KirbyColour

end
