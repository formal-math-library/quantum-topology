import Canon.LanglandsStatement.HeckeActionOperad

/-!
# Two Hecke colours beside the module

## Main definitions

* `LanglandsStatement.HeckeActionOperad.pairObject n m`: two Hecke colours, with `n + 1` and `m + 1`
  labels, and the module without labels.  Convolution and two Hecke functors in turn start from it.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

/-- Two Hecke colours with `n + 1` and `m + 1` labels, each in one cluster, and the module without
labels.  This tuple of colours is the input of two Hecke functors in turn: it indexes the triples of
a sheaf on the Hecke stack at `n + 1` points of the curve, a sheaf on the Hecke stack at `m + 1`
points and a sheaf on the stack of bundles.

See more: gaitsgory-outline-gl2 p.34 -/
def pairObject (n m : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 2, Fin.cons (FactorisationColour.whole n true)
    fun _ => FactorisationColour.whole m true⟩
  scalars := MarkedFin.of 0
  size := 0

end LanglandsStatement.HeckeActionOperad
