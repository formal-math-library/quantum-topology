/-
Tubes that give a framed link of the 3-sphere its framings.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# Tubes of framed links

A framed link of the 3-sphere is cabled, and has handles attached, along a tube whose parallels
carry the framings.

## Main definitions

* `Knot.IntFramedLink.IsFramedBy L T`: the parallels of the tube `T` give the framings of `L`.
-/

open scoped Manifold
open Metric

namespace Knot.IntFramedLink

variable {n : ℕ}

/-- The tube `T` of the underlying link **frames** the framed link `L` of the 3-sphere: the linking
number of every component with its parallel `t ↦ T i (t, 1)` is the framing of that component.

See more: lyubashenko-invariants-mcg p.52
See more: hrw-kirby-color-khovanov p.67
Convention: only the parallels count, so the tube may keep or reverse the orientation of `S³`; a framed link with no components is framed by its only tube. -/
def IsFramedBy (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Tube L.toLink) : Prop :=
  ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i

end Knot.IntFramedLink
