/-
The LMO invariant of a closed oriented 3-manifold, as a relation between manifolds and series.
-/
import Canon.LMO.Universal

/-!
# The LMO invariant of a closed oriented 3-manifold

Le, Murakami and Ohtsuki attach to a closed oriented 3-manifold `M` a formal series of trivalent
graphs, `Z^LMO(M) = Ω(M) = 1 + Ω_1(M)^(1) + Ω_2(M)^(2) + ⋯`. It is computed from a framed link on
which surgery gives `M`, and that all such links give the same series is their theorem. The
definition of this file does not rest on that theorem: it says which series are values of the
invariant of `M`, namely the series computed from the surgery presentations of `M`.

## Main definitions

* `LMO.IsValue.ViaPresentation M L z`: the framed link `L` presents `M`, and `z` is the series
  computed from it. Whether two presentations give one series is the question of invariance; this
  relation is where a single presentation is read.
* `LMO.IsValue M z`: the series `z` is a value of the LMO invariant of the closed oriented
  3-manifold `M`.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

/-- The series `z` is the one that the presentation `L` gives for `M`: the framed link `L` of `ℝ³`
is in Morse position, surgery on its image in the 3-sphere gives `M` with its orientation, and
`z` is `Ω(M)` computed from `L`, with the terms `Ω_n(M)^(n)` normalised by the signature of the
linking matrix of `L`. -/
def IsValue.ViaPresentation (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (z : Space.Completed ℂ) : Prop :=
  ∃ (hL : L.toLink.IsMorse) (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
    omegaSeries M L hL hM = z

/-- The formal series `z` of trivalent graphs, an element of the completed algebra `Â(∅)`, is a
value of the invariant `Z^LMO(M)` of Le, Murakami and Ohtsuki of the closed oriented 3-manifold
`M`: for some framed link `L` on which surgery gives `M` with its orientation,

`z = Ω(M) = 1 + Ω_1(M)^(1) + Ω_2(M)^(2) + ⋯`,

where `Ω_n(M)^(n)` is the part of degree `n` of the element `Ω_n(M)` of `A(∅)/D_{>n}` computed
from `L`: the class of `ι_n(Ž(L))`, for the modified Kontsevich integral `Ž(L)`, divided by
those of `ι_n(Ž(U₊))` and `ι_n(Ž(U₋))` to the powers `σ₊` and `σ₋`, the numbers of positive and
of negative eigenvalues of the linking matrix of `L`; `U₊` and `U₋` are the unknots with
framings `1` and `-1`.

Surgery gives `M` with its orientation when the map of the surgery from the 3-sphere outside a
tube around `L` into `M` carries the orientation of the sphere to that of `M`. By the theorem of
the source all such links give the same series, the invariant of `M`; it is not used here.

See more: standard textbooks
See more: le-murakami-ohtsuki p.30
Convention: a relation, as independence of the link is a theorem; only results of surgery have a value, so the empty manifold has none; complex coefficients; `L` is a Morse link in `ℝ³`, as every link is up to isotopy, with surgery on its image in the 3-sphere; `Ω(M)` is `LMO.omegaSeries M L hL hM`. -/
def IsValue (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ) : Prop :=
  ∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
    IsValue.ViaPresentation M L z

end LMO

end
