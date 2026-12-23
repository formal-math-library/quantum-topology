/-
Complete hyperbolic structures on topological spaces and their volume.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Complete hyperbolic 3-manifolds

A complete hyperbolic 3-manifold is the orbit space `H³/Γ` of hyperbolic 3-space by a group `Γ`
of isometries that acts freely and properly discontinuously. This file records such a
uniformisation of a topological space `X` as a structure, and defines the covering projection
and the hyperbolic volume of the quotient.

## Main definitions

* `Hyperbolic.CompleteStructure X`: a group `Γ` of isometries of `H³` acting freely and properly
  discontinuously, with a homeomorphism from `X` onto the orbit space `H³/Γ`.
* `Hyperbolic.CompleteStructure.proj`: the projection `H³ → X`.
* `Hyperbolic.CompleteStructure.volume`: the hyperbolic volume of the quotient.
-/

open scoped ENNReal

namespace Hyperbolic

/-- The group of isometries of hyperbolic 3-space acts on it by evaluation: `g • p = g p`. -/
noncomputable instance UpperHalfSpace.instMulActionIsometryEquiv :
    MulAction (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace where
  smul g p := g p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A complete hyperbolic structure on a topological space `X`: a group `Γ` of isometries of
hyperbolic 3-space `H³` such that only the identity of `Γ` fixes a point of `H³` (the action is
free) and every closed ball meets only finitely many of its translates under `Γ` (the action is
properly discontinuous), together with a homeomorphism from `X` onto the orbit space `H³/Γ`.
The space `X` need not be orientable: it is orientable exactly when every isometry in `Γ` preserves
the orientation of `H³`, so that `Γ` is a subgroup of `PSL(2, ℂ)`.

See more: purcell-hyperbolic-knot-theory p.99
Convention: a complete hyperbolic 3-manifold is given as an orbit space of H³ by a group of isometries, which may reverse orientation, and not by an atlas; in the book transition maps may be any isometries (p.59, p.86), and the groups in PSL(2, ℂ) of p.99 are those of orientable manifolds (p.95), as here. -/
structure CompleteStructure (X : Type*) [TopologicalSpace X] where
  /-- The group of isometries of `H³` whose orbit space is `X`. -/
  Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- Only the identity of `Γ` has a fixed point. -/
  free : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1
  /-- Each closed ball meets only finitely many of its translates. -/
  properlyDiscontinuous : ∀ (c : UpperHalfSpace) (r : ℝ),
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite
  /-- The identification of `X` with the orbit space. -/
  homeomorph : X ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The projection `H³ → X` of a complete hyperbolic structure: a point of `H³` is sent to the
point of `X` that corresponds to its orbit under `Γ`. -/
noncomputable def proj (S : CompleteStructure X) : UpperHalfSpace → X :=
  fun p => S.homeomorph.symm (Quotient.mk _ p)

/-- The hyperbolic volume of a complete hyperbolic structure `X ≃ H³/Γ`: the supremum of the
hyperbolic volumes of the measurable sets `B ⊆ H³` that are disjoint from each of their
translates `g B`, `g ∈ Γ`, `g ≠ 1`. These are the measurable sets on which the projection to
`X` is injective, and a fundamental domain for `Γ` attains the supremum.

See more: purcell-hyperbolic-knot-theory p.106 ; thurston-gt3m-notes p.151
Convention: the volume of the quotient is given with no choice of a fundamental domain, as the supremum of the volumes of the measurable sets on which the projection is injective; this is the volume of every measurable fundamental domain. -/
noncomputable def volume (S : CompleteStructure X) : ℝ≥0∞ :=
  ⨆ B ∈ {B : Set UpperHalfSpace | MeasurableSet B ∧ ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B},
    MeasureTheory.volume B

end CompleteStructure

end Hyperbolic
