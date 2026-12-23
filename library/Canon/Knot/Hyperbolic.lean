/-
Hyperbolic knots and links.
-/
import Canon.Knot.Complement
import Canon.Hyperbolic.Manifold

/-!
# Hyperbolic links

A knot in the 3-sphere is hyperbolic when its complement carries a complete hyperbolic structure
of finite volume: the complement is the orbit space of hyperbolic 3-space by a group of
orientation-preserving isometries, the Poincaré extensions of Möbius transformations, that acts
freely and properly discontinuously, and the orbit space has finite volume.  The same condition
makes sense for a link with any number of components in any Hausdorff manifold.

## Main definitions

* `Knot.Link.IsHyperbolic`: the complement of the link has a complete hyperbolic structure of
  finite volume whose group consists of orientation-preserving isometries.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The link `L` in the Hausdorff manifold `M` is hyperbolic: its complement `M − L` carries a
complete hyperbolic structure of finite volume.  In detail, the complement is homeomorphic to the
orbit space of hyperbolic 3-space by a group that acts freely and properly discontinuously, that
consists of orientation-preserving isometries (Poincaré extensions of Möbius transformations),
and whose orbit space has finite hyperbolic volume.

See more: murakami-intro-volume-conjecture p.16
Convention: the hyperbolic structure is oriented: its group lies in the image of `SL(2, ℂ)`, the group `PSL(2, ℂ)` of orientation-preserving isometries of hyperbolic 3-space; stated for a link with any number of components in any Hausdorff manifold, the source's case being a knot in the 3-sphere. -/
def IsHyperbolic [T2Space M] (L : Link I M n) : Prop :=
  ∃ S : Hyperbolic.CompleteStructure ↥L.complement,
    S.Γ ≤ Hyperbolic.orientationPreserving ∧
    S.volume < ⊤

end Link

end Knot
