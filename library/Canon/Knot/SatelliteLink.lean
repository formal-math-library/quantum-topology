/-
Satellites of framed links by patterns with any number of components, and parallels of knots.
-/
import Canon.Knot.Framing
import Canon.Manifold3.OrientedSurgery
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Satellite links

A pattern is a family of curves in solid tori `S¹ × D²`, written in the coordinates `ℝ × ℂ`, one
solid torus for each component of a framed link of the 3-sphere, the companion.  The satellite is
the image of the pattern under a tube of the companion along its framing.

## Main definitions

* `Knot.IsSatelliteLink o L f c P S`: the link `S` is the satellite of the link `L` with the
  framing `f`, the curve `P i` of the pattern decorating the component `c i`.
* `Knot.IsParallelLink o f K L`: the link `L` consists of parallel copies of the knot `K`, any two
  with linking number `f`.
-/

open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace Knot

/-- The oriented link `S` of the 3-sphere with the orientation `o` is the satellite of the
oriented framed link `(L, f)` by a pattern: each component of `L` is decorated by the curves `P i`
with `c i` that component.  The pattern consists of smooth curves `s ↦ (θ, w)` in the interiors of
solid tori `S¹ × D²`, one torus for each component, the circle coordinate `θ` being taken modulo
`2π`.  The solid tori are embedded disjointly by a tube `T` around `L` that preserves orientation,
runs along each component in its direction and sends `S¹ × {1}` on the component `j` to a curve
with linking number `f j` with it; `S` is isotopic to the image of the pattern, component by
component and with the directions of the curves.

The image being a link says that the pattern is one: closed curves with nowhere vanishing
velocity, injective and pairwise disjoint in each solid torus.

See more: przytycki-search-different-links p.4
Convention: a framing is one integer per component, the linking number with its push-off (the writhe there for a blackboard framing); the solid torus is oriented by `θ`, `Re w`, `Im w`; a relation, unique up to isotopy; components keep their numbers; a component with no curve is left out. -/
def IsSatelliteLink {l m : ℕ}
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (f : Fin l → ℤ)
    (c : Fin m → Fin l) (P : Fin m → ℝ → ℝ × ℂ)
    (S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  (∀ i, ContDiff ℝ ∞ (P i)) ∧ (∀ i s, ‖(P i s).2‖ < 1) ∧
    ∃ T : Tube L, (∀ j, T.HasFraming j (f j)) ∧ T.PreservesOrientation o ∧
      ∃ S' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
        (∀ i s, S' i s = T (c i) (P i s)) ∧ S.IsotopicB S'

/-- The pattern of `k` coherently directed copies of the core of the solid torus that turn `f`
times around it: the `i`-th is `s ↦ (s, (i / k) e^{ifs})`.  The one with `i = 0` is the core. -/
def parallelPattern (k : ℕ) (f : ℤ) (i : Fin k) (s : ℝ) : ℝ × ℂ :=
  (s, ((i : ℕ) : ℂ) / k * Complex.exp ((f : ℂ) * s * Complex.I))

/-- The oriented link `L` is the `k`-parallel of the knot `K` with framing `f` in the 3-sphere
with the orientation `o`: it is the satellite of the zero-framed `K` by `k` coherently directed
copies of the core that turn `f` times around it.  It is isotopic to `K` together with `k - 1` disjoint
push-offs of `K` that run in the direction of `K` along the framing `f`, so that every two of the
`k` components have linking number `f`.

See more: przytycki-search-different-links p.5
Convention: oriented numbered links without framings, as polynomials of parallels need none (sources differ: a cable seen as framed link has each copy framed `f`); `f` is the linking number of two copies, zero the Seifert framing; copies run alike; `k = 0`, outside the source, is the empty link. -/
def IsParallelLink {k : ℕ}
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) : Prop :=
  IsSatelliteLink o K 0 (fun _ => 0) (parallelPattern k f) L

/-- The satellites of a knot with framing zero are the images of the pattern in zero-framed tubes
that preserve orientation. -/
theorem isSatelliteLink_knot_iff {m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : Fin m → ℝ → ℝ × ℂ}
    {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} :
    IsSatelliteLink o K 0 (fun _ => 0) P S ↔
      (∀ i, ContDiff ℝ ∞ (P i)) ∧ (∀ i s, ‖(P i s).2‖ < 1) ∧
        ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation o ∧
          ∃ S' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
            (∀ i s, S' i s = T 0 (P i s)) ∧ S.IsotopicB S' := by
  simp only [IsSatelliteLink, Tube.IsZeroFramed, Tube.HasFraming, Pi.zero_apply, zpow_zero]

end Knot
