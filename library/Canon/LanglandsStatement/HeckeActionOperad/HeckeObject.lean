import Canon.LanglandsStatement.HeckeActionOperad

/-!
# One Hecke colour beside the module

## Main definitions

* `LanglandsStatement.HeckeActionOperad.heckeObject n`: one Hecke colour, with `n + 1` labels, and
  the module without labels. The Hecke functors start from it.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

/-- One Hecke colour with `n + 1` labels in one cluster and the module without labels. This tuple of
colours is the input of a Hecke functor: it indexes the pairs of a sheaf on the Hecke stack at
`n + 1` points of the curve and a sheaf on the stack of bundles.

See more: gaitsgory-outline-gl2 p.34
Convention: an index for the product `Hecke(G) × Bun_G` in the source's action diagram: the Hecke colour stands for `Hecke(G)` at `n + 1` points, the module for `Bun_G`. So it holds only numbers of colours and labels; points, bundles and modifications belong to the chains over `heckeMap n`. -/
def heckeObject (n : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => FactorisationColour.whole n true⟩
  scalars := MarkedFin.of 0
  size := 0

end LanglandsStatement.HeckeActionOperad
