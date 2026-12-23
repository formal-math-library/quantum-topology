/-
Cables of knots in the 3-sphere, iterated cables and iterated torus knots.
-/
import Canon.Knot.Framing
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Sphere

/-!
# Cables of knots

A knot `K` in the 3-sphere has a tubular neighbourhood, a solid torus around `K`.  A tube `T` of
`K` gives coordinates on the boundary torus of the solid torus: the meridian
`θ ↦ T 0 (0, e^{iθ})` and the parallel `t ↦ T 0 (t, 1)`.  When the tube is zero-framed the
parallel is the longitude of `K`, and when it preserves orientation the meridian turns around `K`
in the right-handed sense.  For coprime integers `p` and `q` the closed curve
`t ↦ T 0 (q t, e^{ipt})` on the boundary torus is then the `(p, q)`-cable of `K`: a knot that runs
`q` times along `K` while it turns `p` times around it.

Cabling can be repeated.  An iterated cable of `K` is obtained from `K` by finitely many
cablings, and an iterated torus knot is an iterated cable of a trivial knot.

## Main definitions

* `Knot.Tube.IsTorusCurve T p q C`: the knot `C` is the curve `t ↦ T 0 (q t, e^{ipt})` on the
  boundary torus of the tube `T`.
* `Knot.IsCable p q K C`: the knot `C` is a `(p, q)`-cable of the knot `K`.
* `Knot.IsIteratedCable l K C`: the knot `C` is the iterated cable of `K` with the list `l` of
  cabling parameters.
* `Knot.IsIteratedTorusKnot K`: the knot `K` is an iterated torus knot.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The knot `C` is the curve of type `(p, q)` on the boundary torus of the tube `T` of a knot:
at every time `t` it is at the point `T 0 (q t, e^{ipt})`.  While `t` runs once around the
circle, the curve runs `q` times along the core of the tube, in the direction of the parallel
`t ↦ T 0 (t, 1)`, and turns `p` times around the core, in the direction of the meridian
`θ ↦ T 0 (0, e^{iθ})`. -/
def IsTorusCurve (T : Tube K) (p q : ℤ)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ t : ℝ, C 0 t = T 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))

end Tube

/-- The knot `C` is a `(p, q)`-cable of the knot `K` in the 3-sphere: for some tube `T` of `K`
that is zero-framed and preserves orientation, `C` is isotopic to the curve
`t ↦ T 0 (q t, e^{ipt})` on the boundary torus of `T`.  The 3-sphere carries its standard
orientation, as the boundary of the unit ball of `ℝ⁴`.  In the first homology of that torus the curve is `p` times the
meridian plus `q` times the longitude of `K`: it runs `q` times along `K` and turns `p` times
around it.  Both knots are oriented, and `C` runs in the direction of `K` when `q` is positive.

The relation holds only for coprime `p` and `q`: for other pairs the curve on the torus is not a
simple closed curve, and no knot is a `(p, q)`-cable.

See more: kalfagianni-tran-knot-cabling p.2
See more: kalfagianni-tran-knot-cabling p.4
Convention: the slope `p/q` is `p` meridians plus `q` longitudes, so `q` is the number of times the cable runs along the knot; all coprime pairs are allowed, including the trivial cables with `|q| ≤ 1`. -/
def IsCable (p q : ℤ) (K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
    ∃ C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      T.IsTorusCurve p q C' ∧ C.IsotopicB C'

/-- Successive cablings: `IsCableChain [(p₁, q₁), …, (pₙ, qₙ)] K C` says that there are knots
`K = K₀, K₁, …, Kₙ = C` in the 3-sphere such that each `Kᵢ` is a `(pᵢ, qᵢ)`-cable of `Kᵢ₋₁`.  For
the empty list it says that `C` is `K`. -/
def IsCableChain : List (ℤ × ℤ) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → Prop
  | [], K, C => C = K
  | a :: l, K, C => ∃ J, IsCable a.1 a.2 K J ∧ IsCableChain l J C

/-- The knot `C` is the iterated cable of the knot `K` in the 3-sphere with the cabling
parameters `l = [(p₁, q₁), …, (pₙ, qₙ)]`: the list is not empty, every cabling is non-trivial,
that is `|qᵢ| > 1`, and `C` is obtained from `K` by taking a `(p₁, q₁)`-cable of `K`, then a
`(p₂, q₂)`-cable of the result, and so on through the list.  A knot is an iterated cable of `K`
when this holds for some list `l`.

See more: kalfagianni-tran-knot-cabling p.3
See more: kalfagianni-tran-knot-cabling p.2
Convention: the parameters are listed in the order in which the cablings are performed, starting from `K`; there is at least one cabling and each has `|q| > 1`. -/
def IsIteratedCable (l : List (ℤ × ℤ))
    (K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  l ≠ [] ∧ (∀ a ∈ l, 1 < |a.2|) ∧ IsCableChain l K C

/-- The knot `K` in the 3-sphere is an iterated torus knot: it is an iterated cable, for some
list of cabling parameters, of a trivial knot, that is, of a knot isotopic to the unknot.

See more: kalfagianni-tran-knot-cabling p.3
Convention: the trivial knot is any knot isotopic to the image in the 3-sphere of the round circle of `ℝ³`; every cabling in the sequence has `|q| > 1`. -/
def IsIteratedTorusKnot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (l : List (ℤ × ℤ)) (U : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
    U.IsotopicB unknot.toSphere ∧ IsIteratedCable l U K

end Knot
