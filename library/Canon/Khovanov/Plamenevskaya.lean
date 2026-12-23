/-
Plamenevskaya's element in the Khovanov complex of a closed braid.
-/
import Canon.Braid.ClosureDiagram
import Canon.Diagram.SeifertResolution
import Canon.Khovanov.CycleClass

/-!
# Plamenevskaya's element of a closed braid

In the oriented resolution of the diagram of a closed braid on `n` strands the circles are `n`
circles around the axis.  Plamenevskaya's element labels all of them by `x = v₋`.

## Main definitions

* `KhovanovB.plamenevskayaState w`: the enhanced state given by the oriented resolution of the
  closure of the braid word `w`, with `x` on every circle.
* `KhovanovB.plamenevskayaChain R w`: the element `ψ̃` of the Khovanov complex, the basis vector
  of this enhanced state.
-/

namespace KhovanovB

universe u

variable {n : ℕ}

/-- The enhanced state of the closed braid diagram of the word `w` given by the oriented
resolution, with the label `true`, that is `x = v₋`, on every circle. -/
def plamenevskayaState (w : List (Fin (n - 1) × Bool)) :
    EnhancedState (Braid.closureDiagram w) :=
  ⟨(Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w), fun _ => true⟩

/-- **Plamenevskaya's element** `ψ̃` of the closure of a braid word: in the Khovanov complex of
the closed braid diagram, oriented along the braid, the basis element of the oriented resolution
in which every circle is labelled `x = v₋`, the element `v₋ ⊗ ⋯ ⊗ v₋`.

See more: plamenevskaya-transverse-knots-khovanov p.6
Convention: chains are functions on enhanced states, with coefficients in any commutative ring (the source's is `ℤ`); the label `true` is `x = v₋`; the diagram and its orientation are those of `Braid.closureDiagram`. -/
def plamenevskayaChain (R : Type u) [CommRing R] (w : List (Fin (n - 1) × Bool)) :
    EnhancedState (Braid.closureDiagram w) → R :=
  Pi.single (plamenevskayaState w) 1

end KhovanovB
