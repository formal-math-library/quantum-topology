import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.UnitInterval

open Set
open scoped Manifold

noncomputable section

namespace Manifold

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)

/-- `γ : [0, 1] → B` is a possibly broken flow-line of `-η` parametrised proportionally to the
height of `h`: `h (γ s) = (1 - s) h (γ 0) + s h (γ 1)` for every `s`, and at every interior `s`
with `η (γ s) ≠ 0` the extension of `γ` to `ℝ` has velocity `-C η(γ s)` for some `C > 0`. The
parameters with `η (γ s) = 0` (the critical points passed through) are exempt from the velocity
condition; these are the singular points of a broken line.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 32, prose.
Catalogue: ht-def-compactified-flow-line-spaces-d-m-a-m. -/
def IsHeightFlowLine (h : B → ℝ) (η : (b : B) → TangentSpace J b) (γ : C(unitInterval, B)) :
    Prop :=
  (∀ s : unitInterval, h (γ s) = (1 - (s : ℝ)) * h (γ 0) + (s : ℝ) * h (γ 1)) ∧
    ∀ s : unitInterval, (s : ℝ) ∈ Ioo 0 1 → η (γ s) ≠ 0 → ∃ C : ℝ, 0 < C ∧
      HasMFDerivAt 𝓘(ℝ) J (IccExtend (zero_le_one' ℝ) γ) s
        (ContinuousLinearMap.toSpanSingleton ℝ (-(C • η (γ s))))

/-- The compactified descending flow-line space `D̄_m(η)`: the possibly broken flow-lines of `-η`
starting at the critical point `m` (`η m = 0`), parametrised proportionally to the height of `h`,
as a subspace of `C(unitInterval, B)`; the terminal point is `γ 1`. Empty when `η m ≠ 0`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 32, prose.
Catalogue: ht-def-compactified-flow-line-spaces-d-m-a-m. -/
def compactifiedDescendingSpace (h : B → ℝ) (η : (b : B) → TangentSpace J b) (m : B) :
    Set C(unitInterval, B) :=
  {γ | η m = 0 ∧ γ 0 = m ∧ IsHeightFlowLine J h η γ}

/-- The compactified ascending flow-line space `Ā_m(η)`: the possibly broken flow-lines of `-η`
ending at the critical point `m` (`η m = 0`), parametrised proportionally to the height of `h`,
as a subspace of `C(unitInterval, B)`; the initial point is `γ 0`. Empty when `η m ≠ 0`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 32, prose.
Catalogue: ht-def-compactified-flow-line-spaces-d-m-a-m. -/
def compactifiedAscendingSpace (h : B → ℝ) (η : (b : B) → TangentSpace J b) (m : B) :
    Set C(unitInterval, B) :=
  {γ | η m = 0 ∧ γ 1 = m ∧ IsHeightFlowLine J h η γ}

/-- The singular points of a flow-line `γ` of `D̄_m(η)` or `Ā_m(η)`: the zeros `r ≠ m` of `η`
that `γ` passes through, the terminal (resp. initial) point included when it is a zero. Lemma 3.22
concerns the lines for which this set is `{r}`; the unbroken lines ending off the critical set
are those for which it is empty.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 32, prose.
Catalogue: ht-def-compactified-flow-line-spaces-d-m-a-m. -/
def flowLineSingularPoints (η : (b : B) → TangentSpace J b) (m : B) (γ : C(unitInterval, B)) :
    Set B :=
  {r | r ∈ range γ ∧ η r = 0 ∧ r ≠ m}

end Manifold
