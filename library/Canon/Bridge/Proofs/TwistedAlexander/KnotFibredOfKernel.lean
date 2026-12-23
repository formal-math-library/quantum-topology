/-
A knot is fibred when a generator of the homomorphisms of its group has finitely generated kernel.
-/
import Canon.Bridge.Proofs.TwistedAlexander.FibredOfCommutator
import Canon.Lemmas.TwistedAlexander.Detection.KnotCondition

/-!
# Fibred knots from the kernel of the linking homomorphism

The knot half of the theorem of Friedl and Vidussi needs, beyond this file, only that the twisted
polynomials make the kernel of the generator finitely generated.

## Main results

* `TwistedAlexanderB.isFibred_of_fg_ker`: the criterion on an exterior.
-/

open Metric
open scoped Manifold

namespace TwistedAlexanderB

/-- A knot is fibred when a generator of the homomorphisms of the group of its exterior to the
integers has finitely generated kernel. -/
theorem isFibred_of_fg_ker
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) (h : φ.ker.FG) : Knot.IsFibred K := by
  rw [(surjective_and_ker_eq_commutator_of_zpowers_eq_top T x₀ φ hφ).2] at h
  exact Knot.isFibred_of_fg_commutator K (T.exteriorHomotopyEquiv x₀)
    ((FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x₀).fg_commutator h)

end TwistedAlexanderB
