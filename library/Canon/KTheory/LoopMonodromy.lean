/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The monodromy of a twisting along a loop fixed by a torus

A torus that fixes each point of a loop in the base of a twisting acts on the fibre over each
point through a central extension by the circle, which splits.  The splittings over a point form
a torsor for the characters of the torus, and going round the loop moves them by a character:
the monodromy of the twisting, the part of its class on the product of the loop with the
classifying space of the torus.

## Main definitions

* `KTheory.CompactOperatorBundle.HasLoopMonodromy`.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Fintype ι]

/-- Frames `p` along the loop `γ` together with splittings `u` of the action of the torus `a` on
them: for each `s` in `[0,1]` a strongly continuous unitary representation `u s` of `ℝ^ι`,
trivial on `ℤ^ι`, that moves the frame as the torus does, all continuous in `s`. -/
structure LoopSplitting (τ : CompactOperatorBundle G X H P) (a : (ι → ℝ) → G) (γ : ℝ → X) where
  /-- The frames along the loop. -/
  frame : ℝ → P
  /-- They are continuous. -/
  continuous_frame : ContinuousOn frame (Set.Icc 0 1)
  /-- They lie over the loop. -/
  proj_frame : ∀ s ∈ Set.Icc (0 : ℝ) 1, τ.proj (frame s) = γ s
  /-- The unitary representations. -/
  rep : ℝ → (ι → ℝ) → unitary (H →L[ℂ] H)
  /-- They are continuous in all variables, at each vector. -/
  continuous_rep : ∀ v : H, ContinuousOn (fun q : ℝ × (ι → ℝ) => (rep q.1 q.2 : H →L[ℂ] H) v)
    (Set.Icc 0 1 ×ˢ Set.univ)
  /-- They are representations of `ℝ^ι`. -/
  rep_add : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y y', rep s (y + y') = rep s y * rep s y'
  /-- They descend to the torus. -/
  rep_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m : ι → ℤ, rep s (fun i => (m i : ℝ)) = 1
  /-- They move the frames as the torus does. -/
  smul_frame : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, a y • frame s = τ.act (frame s) (rep s y)

/-- The twisting `τ` has **monodromy `ℓ`** along the loop `γ`, for the torus `a` that fixes it:
`γ` returns to its start, splittings exist along it, and for every one, with `p₁ = p₀ w` at its
ends, going round multiplies the splitting by the character `y ↦ exp (2 π i ∑ ℓ_i y_i)`:
`w u₁(y) w⁻¹ = exp (2 π i ⟨ℓ, y⟩) u₀(y)`.

See more: standard textbooks
Convention: the torus is given by a map from `ℝ^ι`, of which periodicity and additivity are asked only of the splittings; positive monodromy means that the splitting at the end of the loop, transported to its start, exceeds the initial one by that character. -/
def HasLoopMonodromy (τ : CompactOperatorBundle G X H P) (a : (ι → ℝ) → G) (γ : ℝ → X)
    (ℓ : ι → ℝ) : Prop :=
  γ 1 = γ 0 ∧ Nonempty (LoopSplitting τ a γ) ∧ ∀ (S : LoopSplitting τ a γ) (w : unitary (H →L[ℂ] H)),
    S.frame 1 = τ.act (S.frame 0) w → ∀ y : ι → ℝ,
      (w : H →L[ℂ] H) * S.rep 1 y =
        (Circle.exp (2 * Real.pi * ∑ i, ℓ i * y i) : ℂ) • ((S.rep 0 y : H →L[ℂ] H) * w)

end KTheory.CompactOperatorBundle
