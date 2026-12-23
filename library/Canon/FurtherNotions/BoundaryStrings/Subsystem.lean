/-
Families of plaquette curves that contain others.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.Subsystem

/-!
# Families of curves that contain others

A string that is laid on a lattice is drawn in a family of disjoint curves on the boundary surface
of the thickened one-skeleton that contains the curves of the two-cells.

## Main definitions

* `FurtherNotions.BoundaryStrings.IsSubsystem`: the curves of one family are among those of another.
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

/-- The curves of `L` are among those of `K`: the points of `L` on each side of each hexagon are
some of the points of `K` there, in the same order, they are joined alike, and the curve of `p` in
`L` is that of `i p` in `K`. -/
def IsSubsystem {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {P Q : Type*} (i : P → Q) (L : PlaquetteCurves Γ P)
    (K : PlaquetteCurves Γ Q)
    (f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
      Fin (Γ.sidePoints K.mid K.corner d c top)) : Prop :=
  (∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x)) ∧
    (∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x)) ∧
    ∀ p, mapPoint f (L.start p) = K.start (i p)

end FurtherNotions.BoundaryStrings
