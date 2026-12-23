/-
The boundary loop of a once-punctured closed surface.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Marking a once-punctured surface

The statement that the loop about a puncture of a closed orientable surface is, in a free basis
of the fundamental group of the punctured surface, the product of commutators.
-/

universe u

namespace Export.Manifold

open FundamentalGroup
open scoped commutatorElement

/-- Let `S` be a closed orientable surface whose fundamental group is nontrivial at every point.
There are `g`, a point `y`, an open embedding `φ` of `ℂ` with `φ 0 = y`, a point `x` of
`S ∖ {y}`, an isomorphism `θ` of the free group on letters `aᵢ`, `bᵢ`, `i < g`, with
`π₁(S ∖ {y}, x)` and a path `w` in the punctured surface from `x` to `φ 1`, such that `θ` sends
`[a₁, b₁] ⋯ [a_g, b_g]` to the class of `w · l · w⁻¹`, where `l t = φ (exp (2π i t))`.
Products of classes are concatenations in the order written.

Catalogue: qt-thm-w-export-exists-centremarking
Convention: the surface is nonempty; for the empty surface the hypothesis on the fundamental groups is empty and there is no point y, so our formalisation of the text would fail in Lean. -/
theorem exists_centreMarking {S : Type u} [TopologicalSpace S] [Nonempty S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    (hπ : ∀ z : S, Nontrivial (FundamentalGroup S z)) :
    ∃ (g : ℕ) (y : S) (φ : ℂ → S), Topology.IsOpenEmbedding φ ∧ φ 0 = y ∧
      ∃ (x b : ({y}ᶜ : Set S)) (θ : FreeGroup (Fin g ⊕ Fin g) ≃* Concat ({y}ᶜ : Set S) x)
        (w : Path x b) (l : Path b b),
        (b : S) = φ 1 ∧
        (∀ t : unitInterval,
          (l t : S) = φ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ)))) ∧
        θ (List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
            FreeGroup.of (Sum.inr i)⁆).prod = Concat.mk (w.trans (l.trans w.symm)) := sorry

end Export.Manifold
