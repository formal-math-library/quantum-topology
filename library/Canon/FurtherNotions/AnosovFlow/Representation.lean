/-
Anosov representations of word-hyperbolic groups, over a flow space.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.FurtherNotions.AnosovFlow.FlowSpace
import Mathlib.Analysis.Seminorm

/-!
# Anosov representations over a flow space

A homomorphism `ρ` of a word-hyperbolic group to `PGL_m(ℝ)` gives a flat bundle with fibre `ℝ^m`
over the quotient of a flow space of the group.  Transverse complete flags at the two ends of each
orbit split the fibres into lines.  The homomorphism is Anosov when such flags depend continuously
on the ends and the flow contracts the lines one against the next.

## Main definitions

* `FurtherNotions.FlowSpace.IsBorelAnosov Φ ρ`: the homomorphism `ρ` is Anosov with respect to the Borel
  subgroup, over the flow space `Φ`.
-/

open FockGoncharov Matrix
open scoped MatrixGroups

namespace FurtherNotions

variable {m : ℕ}

/-- The member of dimension `a` of the complete flag `F`, for `a ≤ m`. -/
noncomputable def flagMember (F : RealFlag m) (a : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (flagFrame F '' {j | j < a})

namespace FlowSpace

variable {G : Type*} [Group G] {S : Set G}

/-- The norms `N u` on `ℝ^m`, one for each point `u` of the flow space, are an **equivariant metric**
of the flat bundle of `ρ`: they depend continuously on `u`, and the lifts of `ρ g` with the
determinant `1` or `-1` carry the norm at `u` to that at `g • u`. -/
def IsEquivariantMetric (Φ : FlowSpace S) (ρ : G →* RealPGL m)
    (N : Φ.Point → Seminorm ℝ (Fin m → ℝ)) : Prop :=
  (∀ u v, N u v = 0 → v = 0) ∧ Continuous (fun x : Φ.Point × (Fin m → ℝ) => N x.1 x.2) ∧
    ∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → |A.val.det| = 1 →
      ∀ u v, N (g • u) (A.val *ᵥ v) = N u v

/-- The line with the index `i`, from `0` to `m - 1`, in the fibre `ℝ^m` at the point `u`, for the
flags `ξ x` at the points `x` of the boundary: the intersection of the member of dimension `i + 1`
of the flag at the first end of the orbit with that of dimension `m - i` of the flag at the second
end. -/
noncomputable def line (Φ : FlowSpace S) (ξ : GromovBoundary S → RealFlag m) (u : Φ.Point) (i : ℕ) :
    Submodule ℝ (Fin m → ℝ) :=
  flagMember (ξ (Φ.ends u).1.1) (i + 1) ⊓ flagMember (ξ (Φ.ends u).1.2) (m - i)

/-- A homomorphism `ρ : G → PGL_m(ℝ)` is **Anosov with respect to the Borel subgroup**, over the flow
space `Φ` of the word-hyperbolic group `G`, when there are a continuous `ρ`-equivariant map `ξ` from
the Gromov boundary of `G` to the complete flags of `ℝ^m` that carries distinct points to transverse
flags, and an equivariant metric of the flat bundle of `ρ`, such that the flow contracts each of the
`m` lines in which the flags at the two ends of an orbit split the fibre exponentially against the
next line.

See more: Guichard–Wienhard, Anosov representations: domains of discontinuity and applications (2012), Definition 2.10
Convention: the lines are numbered from the flag at the end for positive times, which is the attracting flag; the metric is a continuous family of norms, preserved by the lifts to matrices of determinant ±1, of which each element of PGL_m(ℝ) has two for m ≥ 1, and they differ by the sign. -/
def IsBorelAnosov (Φ : FlowSpace S) (ρ : G →* RealPGL m) : Prop :=
  ∃ ξ : GromovBoundary S → RealFlag m, Continuous ξ ∧
    (∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ x, ξ (g • x) = A • ξ x) ∧
    (∀ x y, x ≠ y → HasRelativePosition (ξ x) (ξ y) Fin.revPerm) ∧
    ∃ N, Φ.IsEquivariantMetric ρ N ∧ ∃ c C : ℝ, 0 < c ∧ ∀ u t, 0 ≤ t → ∀ i, i + 1 < m →
      ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
        N (Φ.flow t u) v * N u w ≤ C * Real.exp (-c * t) * (N u v * N (Φ.flow t u) w)

end FlowSpace

end FurtherNotions
