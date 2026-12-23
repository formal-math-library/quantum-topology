import Canon.LanglandsStatement.HeckeActionOperad

/-!
# The module colour alone

## Main definitions

* `LanglandsStatement.HeckeActionOperad.moduleObject n`: the module colour with `n` labels and no
  other colour; for `n = 0` it stands for the bundles without points.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

/-- The module colour with `n` labels and no other colour.  It stands for the bundles with `n`
points of the curve; the module of the source is the one without points, `n = 0`.

See more: gaitsgory-outline-gl2 p.34 -/
def moduleObject (n : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 0, Fin.elim0⟩
  scalars := MarkedFin.of 0
  size := n

end LanglandsStatement.HeckeActionOperad
