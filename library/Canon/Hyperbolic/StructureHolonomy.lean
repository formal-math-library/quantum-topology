/-
The holonomy representation of a complete hyperbolic structure.
-/
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.PleatingLocus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The holonomy representation of a complete hyperbolic structure

A complete hyperbolic structure presents a space as an orbit space `H³/Γ`.  Once a point of `H³`
over the base point is chosen, lifting loops identifies the fundamental group with `Γ`; for an
oriented manifold this is the discrete faithful representation into `PSL(2, ℂ)`.

## Main definitions

* `Hyperbolic.CompleteStructure.IsHolonomy S r`: `r` is a holonomy representation of `S`.
-/

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The homomorphism `r : π₁(X, x) → PSL(2, ℂ)` is a **holonomy representation** of the complete
hyperbolic structure `S` of `X = H³/Γ`: the isometries of its values belong to `Γ` and, for some
point `q₀` of `H³` over `x`, the lift from `q₀` of every loop ends at the image of `q₀` under the
inverse of the isometry of the class of the loop.

See more: purcell-hyperbolic-knot-theory p.65 ; purcell-hyperbolic-knot-theory p.330
Convention: Mathlib's `p * q` runs `q` first, whence the inverse, as in `Hyperbolic.IsFibreHolonomy`; the developing map is fixed up to `Γ`, other points over `x` conjugating `r` by elements of `Γ`; values preserve orientation, so `S` has a holonomy representation only when it is oriented. -/
def CompleteStructure.IsHolonomy (S : CompleteStructure X)
    (r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ q₀ : UpperHalfSpace, S.proj q₀ = x ∧ ∀ γ : Path x x,
    pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∈ S.Γ ∧
    ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
      L 1 = (pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀

end Hyperbolic
