/-
The wheeling map of the spaces of Jacobi diagrams for links with two components.
-/
import Canon.Jacobi.Wheeling
import Canon.Jacobi.SymmetrizationAt

/-!
# The wheeling map `Φ_x = χ_x ∘ (∂_Ω)_x` for links with two components

For a link with two closed components `x` and `y` there are the space `B(x, y)` of open Jacobi
diagrams whose legs have the colours `x` and `y`, and the space `C(x | y)` of diagrams in which
the legs of colour `x` lie on an oriented circle and the legs of colour `y` stay free.  The
wheels element acts on `B(x, y)` through the legs of colour `x`, as the operator `(∂_Ω)_x`, and
the symmetrization map `χ_x` places the legs of colour `x` on the circle in all orders and
takes the average.  The wheeling map of these spaces is the operator followed by the
symmetrization.

## Main definitions

* `Jacobi.linkWheeling k`: the wheeling map `Φ_x = χ_x ∘ (∂_Ω)_x : B(x, y) → C(x | y)`.
-/

noncomputable section

namespace Jacobi

/-- The **wheeling map** `Φ_x = χ_x ∘ (∂_Ω)_x` from the space `B(x, y)` of open Jacobi
diagrams with legs of the two colours `x = 0` and `y = 1` to the space `C(x | y)` of diagrams
with the legs of colour `x` on an oriented circle and the legs of colour `y` free, over a field
`k` of characteristic zero.  It applies first the operator `(∂_Ω)_x` of the wheels element,
`Jacobi.wheelingMap` at the colour `x`, which glues the legs of the terms of `Ω` to legs of
colour `x` of a diagram in all possible ways, and then the symmetrization map `χ_x`,
`Jacobi.symmetrizationAt` at the colour `x`, which averages over the orders in which the legs of
colour `x` can be put on the circle.

See more: cdm-vassiliev-book p.337
See more: cdm-vassiliev-book p.327
See more: cdm-vassiliev-book p.337
Convention: the colours are `x = 0` and `y = 1`; both carry link relations, as the spaces of diagrams for links do in the book; a gluing that leaves a connected component without legs is not counted; only the terms of `Ω` with at most as many legs as the diagram has of colour `x` act. -/
def linkWheeling (k : Type*) [Field k] [CharZero k] :
    TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] →ₗ[k]
      TangleSpace k ![SiteKind.circle, SiteKind.circledAsterisk] :=
  symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
      ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) ∘ₗ
    wheelingMap k (0 : Fin 2) (Or.inr rfl)

end Jacobi

end
