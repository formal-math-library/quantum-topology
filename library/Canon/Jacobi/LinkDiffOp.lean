import Canon.Jacobi.Wheeling

/-!
# The diagrammatic differential operators for links with two components

The diagrams of a link with two closed components `x` and `y` are the open Jacobi diagrams whose
legs carry the two colours, subject to the link relations. An open diagram acts on them by gluing
all its legs to legs of the colour `x`.

## Main definitions

* `Jacobi.linkDiffOp k`: the operator `(C, D) ↦ (∂_C)_x D`, bilinear, on the space `B(x, y)`.
-/

namespace Jacobi

/-- The diagrammatic differential operators `(∂_C)_x` on the space `B(x, y)` of open Jacobi
diagrams with legs of two colours `x` and `y`, the space for links with two closed components,
as a bilinear map: `linkDiffOp k C` is the operator of an element `C` of the space `B` of open
diagrams with unlabelled legs. It is `Jacobi.diffOp` at the first of two colours that both carry
link relations. On the classes of an open diagram `C` and of a diagram `D` of `B(x, y)` its
value is the sum, over the ways of attaching every leg of `C` to a leg of `D` of the colour `x`,
different legs of `C` going to different legs of `D`, of the classes of the diagrams obtained;
a way of attaching that leaves a connected component without legs does not count. Legs of the
colour `y` are never used, and legs of the colour `x` may remain.

See more: cdm-vassiliev-book p.337
See more: cdm-vassiliev-book p.337

Convention: the colours x and y are the sites 0 and 1 of Fin 2, both circled asterisks, as the components are closed; the operator is taken linear in C as well, so C is any element of B; the empty diagram acts as the identity. -/
noncomputable def linkDiffOp (k : Type*) [CommRing k] [Invertible (2 : k)] :
    OpenSpace k →ₗ[k]
      TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] →ₗ[k]
        TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] :=
  diffOp k (0 : Fin 2) (Or.inr rfl)

end Jacobi
