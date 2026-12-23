import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Deleting the circles of a diagram that lie over discs

A diagram without crossings on a surface is a family of closed curves no two points of which
coincide.  Given finitely many disjoint closed discs in the surface, the circles of the diagram
that lie inside one of the discs may be deleted; the diagram that is left consists of the other
circles.

## Main definitions

* `Export.IsDiscFamily J D`: the sets `D j` are pairwise disjoint smooth closed discs.
* `Export.circlesOver γ D`: the circles of the diagram `γ` that lie over one of the discs.
* `Export.IsCrossingFree γ`: the closed curves `γ i` are simple and disjoint.
* `Export.IsDiscDeletion J γ γ' D`: `γ'` is the diagram `γ` without its circles over the discs.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The sets `D j` form a **family of disjoint discs** in the surface: they are pairwise disjoint
and each is a smoothly embedded closed disc, the preimage of the closed unit disc under smooth
coordinates whose image contains that disc.

See more: standard textbooks
Convention: discs are closed, smooth and in the interior of the surface; the family may be empty. -/
def IsDiscFamily (J : ModelWithCorners ℝ E H) {d : ℕ} (D : Fin d → Set F) : Prop :=
  (∀ j, ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn J (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) J ∞ e.symm e.target ∧
      Metric.closedBall 0 1 ⊆ e.target ∧ D j = e.symm '' Metric.closedBall 0 1) ∧
    Pairwise (Function.onFun Disjoint D)

omit [TopologicalSpace F] in
/-- The **circles of the diagram `γ` over the discs `D`**: the indices of the closed curves that
lie entirely in one of the discs.

See more: standard textbooks
Convention: a circle that touches the rim from inside lies over the closed disc; one that only passes through a disc does not. -/
def circlesOver {n d : ℕ} (γ : Fin n → ℝ → F) (D : Fin d → Set F) : Set (Fin n) :=
  {i | ∃ j, Set.range (γ i) ⊆ D j}

omit [TopologicalSpace F] in
/-- The diagram made of the closed curves `γ i` of period `1` has **no crossings**: two parameters
give the same point only if they belong to the same curve and differ by an integer.

See more: standard textbooks
Convention: smoothness and periodicity of the curves are asked where the diagram is used. -/
def IsCrossingFree {n : ℕ} (γ : Fin n → ℝ → F) : Prop :=
  ∀ i i' t t', γ i t = γ i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k

/-- The diagram `γ'` is obtained from `γ` by a change inside the discs `D` which **deletes the
circles over the discs**: the discs are disjoint, and `γ'` is a diagram without crossings whose
curves make up exactly the circles of `γ` that do not lie over a disc.  So the two diagrams agree
outside the discs.

See more: standard textbooks
Convention: diagrams are compared as unparametrised subsets of the surface, so the curves of `γ'` may be numbered and parametrised otherwise; smoothness and periodicity of both diagrams are asked where they are used. -/
def IsDiscDeletion (J : ModelWithCorners ℝ E H) {n n' d : ℕ} (γ : Fin n → ℝ → F)
    (γ' : Fin n' → ℝ → F) (D : Fin d → Set F) : Prop :=
  IsDiscFamily J D ∧ IsCrossingFree γ' ∧
    (⋃ i, Set.range (γ' i)) = ⋃ i ∈ (circlesOver γ D)ᶜ, Set.range (γ i)

end Export
