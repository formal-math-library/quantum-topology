/-
Symplectic bases, periods and the Bergman kernel of a compact Riemann surface.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Cycles, periods and the Bergman kernel

A compact Riemann surface with a symplectic basis of cycles has a basis of holomorphic one-forms
dual to the `A` cycles, with its Riemann matrix, and a Bergman kernel normalised on these cycles.

A one-form `η` on a Riemann surface is a function here: `η p` is its coefficient in the chart
chosen at `p`.  A form in several points is a function of these points in the same way.

## Main definitions

* `TopologicalRecursion.IsMarking A B`: the cycles `A`, `B` are a symplectic basis.
* `TopologicalRecursion.IsPeriodData A B η τ`: the normalised holomorphic forms and their periods.
* `TopologicalRecursion.IsNormalised`: the Bergman kernel that is normalised on the `A` cycles.
* `TopologicalRecursion.dlog f`: the one-form `df / f`.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}

/-- The points where `u = log m` is a coordinate: `m` is finite, not zero and `dm ≠ 0`. -/
def logRegularSet (m : X → ℂ) : Set X :=
  {p | AnalyticAt ℂ (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧ m p ≠ 0 ∧
    deriv (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0}

/-- The velocity of the curve `γ` at `t`, in the chart at `γ t`. -/
def velocity (γ : ℝ → X) (t : ℝ) : ℂ :=
  deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t

/-- The one-form `η` is holomorphic: so is its coefficient in every chart. -/
def IsHolomorphicForm (η : X → ℂ) : Prop :=
  ∀ p, AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)

/-- On a compact connected Riemann surface the cycles `A i` and `B i` are a symplectic basis of
homology, `A i ∩ B j = δ i j`: they are simple closed curves of class `C¹`, two of them meet only if
they are `A i` and `B i`, these meet in one point, where `B i` crosses `A i` to the left, and `g` is
the genus, the dimension of the space of holomorphic one-forms. A basis of the first homology is
symplectic exactly when such cycles represent it:
`TopologicalRecursion.MarkingClasses.isSymplecticBasis_iff_exists_isMarking`. The classes of such
cycles always form a symplectic basis
(`TopologicalRecursion.MarkingClasses.exists_isSymplecticBasis_of_isMarking`), and their period
matrix is symmetric with positive definite imaginary part
(`FurtherTheory.Marking.isSymm_and_posDef`).

See more: borot-eynard-all-order-asymptotics p.16
Convention: every symplectic basis of homology has such representatives; `2 g` classes with these intersection numbers are a basis as `g` is the genus; left is for the complex orientation, so that periods have positive imaginary part. -/
structure IsMarking [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    (A B : Fin g → ℝ → X) : Prop where
  /-- The cycles are of class `C¹`. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (A i) ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (B i)
  /-- They are closed. -/
  periodic : ∀ i, Function.Periodic (A i) 1 ∧ Function.Periodic (B i) 1
  /-- They are simple. -/
  injOn : ∀ i, InjOn (A i) (Ico 0 1) ∧ InjOn (B i) (Ico 0 1)
  /-- Distinct `A` cycles are disjoint, so are distinct `B` cycles, and `A i`, `B j` for `i ≠ j`. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (A i)) (range (A j)) ∧
    Disjoint (range (B i)) (range (B j)) ∧ Disjoint (range (A i)) (range (B j))
  /-- `A i` meets `B i` exactly once. -/
  meet : ∀ i, ∃! q, q ∈ range (A i) ∧ q ∈ range (B i)
  /-- At this point the tangent of `B i` points to the left of that of `A i`. -/
  crossing : ∀ i s t, A i s = B i t →
    0 < (starRingEnd ℂ (velocity (A i) s) * velocity (B i) t).im
  /-- `g` is the genus: the space of holomorphic one-forms has a basis of `g` elements. -/
  genus : ∃ η : Fin g → X → ℂ, (∀ i, IsHolomorphicForm (η i)) ∧
    ∀ f, IsHolomorphicForm f → ∃! c : Fin g → ℂ, f = ∑ i, c i • η i

/-- For a symplectic basis of cycles `A`, `B` of a compact connected Riemann surface, the one-forms
`η i` are the holomorphic forms dual to the `A` cycles, and `τ` is the matrix of their periods on
the `B` cycles.  There is exactly one such pair: `FurtherTheory.Marking.exists_isPeriodData`,
`FurtherTheory.Marking.eq_of_isPeriodData`.  It depends only on the homology classes of the cycles,
as in the source (`TopologicalRecursion.MarkingClasses.existsUnique_isPeriodData`).  The matrix is
symmetric with positive definite imaginary part (`FurtherTheory.Marking.isSymm_and_posDef`).

See more: borot-eynard-all-order-asymptotics p.16
Convention: `τ j k` is the integral of the form `j` over `B k`, as on the page. -/
structure IsPeriodData [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    (A B : Fin g → ℝ → X) (η : Fin g → X → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop where
  /-- The cycles are a symplectic basis. -/
  isMarking : IsMarking A B
  /-- The forms are holomorphic. -/
  holomorphic : ∀ i, IsHolomorphicForm (η i)
  /-- They are dual to the `A` cycles. -/
  periodA : ∀ j k, integralAlong (η j) (A k) = if j = k then 1 else 0
  /-- Their periods on the `B` cycles. -/
  periodB : ∀ j k, integralAlong (η j) (B k) = τ j k

/-- For a symplectic basis of cycles `A`, `B` of a compact connected Riemann surface, `K` is the
Bergman kernel that is normalised on the `A` cycles: a symmetric form in two points, whose only pole
is a double one on the diagonal, with the coefficient `1` and without residue, and whose integrals
over the `A` cycles are zero. There is exactly one: `FurtherTheory.Marking.exists_isNormalised`,
`FurtherTheory.Marking.eq_of_isNormalised`. It is the same as a symmetric form on the square of the
surface, holomorphic in both points together off the diagonal, with this pole and these integrals
(`Checks.BergmanBidifferential.isNormalised_iff`). Its integrals over the `B` cycles are `2πi` times
the normalised holomorphic forms (`FurtherTheory.Marking.integralAlong_cycleB`), and every Bergman
kernel differs from it by a symmetric combination of products of these forms
(`FurtherTheory.Marking.exists_isSymm_eq_add`).

See more: borot-eynard-all-order-asymptotics p.17
Convention: the integrals are taken for points `p` off the cycle, as they diverge on it; the values on the diagonal, a pole, have no meaning. -/
structure IsNormalised [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    {A B : Fin g → ℝ → X} (_ : IsMarking A B) (K : X → X → ℂ) : Prop where
  /-- The form is symmetric. -/
  symm : ∀ p q, K p q = K q p
  /-- It has no pole off the diagonal. -/
  analyticAt : ∀ p q, p ≠ q → AnalyticAt ℂ (chartCoeff (K q) p) (extChartAt 𝓘(ℂ) p p)
  /-- It has a double pole without residue on the diagonal. -/
  diagonal : ∀ q, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q) ∧
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) q q),
      chartCoeff (K q) q z = 1 / (z - extChartAt 𝓘(ℂ) q q) ^ 2 + h z
  /-- Its integrals over the `A` cycles are zero. -/
  integralAlong_eq_zero : ∀ i, ∀ p ∉ range (A i), integralAlong (K p) (A i) = 0

/-- The one-form `df / f`. -/
def dlog (f : X → ℂ) (p : X) : ℂ :=
  logDeriv (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

end TopologicalRecursion

end
