import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Elliptic, hyperbolic and parabolic isometries of the hyperbolic plane

The hyperbolic plane is taken in its upper half-plane model `ℍ` with the hyperbolic metric. A
matrix `g : SL(2, ℝ)` acts on it by the Möbius map `z ↦ (a z + b) / (c z + d)`, an
orientation-preserving isometry; this is the form in which such isometries are given here, `g` and
`-g` giving the same map. The boundary circle at infinity is the real projective line `ℝ ∪ {∞}`,
on which `g` acts by the same formula.

`UpperHalfPlane.IsometryKind g` is the type of the kinds of the isometry given by `g`: elliptic,
hyperbolic or parabolic, each with the proof of its condition.
-/

open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- The kinds of the orientation-preserving isometry `z ↦ g • z` of the hyperbolic plane `ℍ` given
by a matrix `g : SL(2, ℝ)`. A term of `IsometryKind g` is one of the three names *elliptic*,
*hyperbolic*, *parabolic*, together with a proof that `g` satisfies the condition of that name:

* elliptic: `g` fixes exactly one point of `ℍ`;
* hyperbolic: `g` maps exactly one geodesic line of `ℍ` onto itself, a geodesic line being the
  range of a distance-preserving map `ℝ → ℍ`;
* parabolic: `g` fixes exactly one point of the boundary at infinity `ℝ ∪ {∞}` (`OnePoint ℝ`, with
  the Möbius action of the matrix `g`).

The identity map satisfies none of the three conditions.

See more: thurston-gt3m-notes p.78 -/
inductive IsometryKind (g : SL(2, ℝ)) : Type
  /-- Exactly one point of the plane is fixed. -/
  | elliptic (h : ∃! z : ℍ, g • z = z)
  /-- Exactly one geodesic line is mapped onto itself. -/
  | hyperbolic (h : ∃! L : Set ℍ, (∃ γ : ℝ → ℍ, Isometry γ ∧ Set.range γ = L) ∧
      (fun z => g • z) '' L = L)
  /-- Exactly one point of the boundary at infinity is fixed. -/
  | parabolic (h : ∃! c : OnePoint ℝ, (g : GL (Fin 2) ℝ) • c = c)

end UpperHalfPlane
