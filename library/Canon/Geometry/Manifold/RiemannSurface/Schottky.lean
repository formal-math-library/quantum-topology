import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Algebra.Vertex.FreeBoson.Prym

open Complex Set Filter TopologicalRecursion
open scoped ContDiff Manifold

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A simple closed `C¹` loop on a surface charted over `ℂ`: a `1`-periodic map `γ : ℝ → X`,
continuously differentiable for the real structure, injective on one period `[0, 1)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
structure IsSimpleLoop (γ : ℝ → X) : Prop where
  /-- `γ (t + 1) = γ t`. -/ periodic : Function.Periodic γ 1
  /-- `γ` is `C¹`. -/ contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ
  /-- `γ` is injective on `[0, 1)`. -/ injOn : InjOn γ (Ico 0 1)

/-- The paths `α` and `β` cross positively at `α s = β t`: in the chart `ζ` at the crossing, the
tangent vectors `a = (ζ ∘ α)'(s)` and `b = (ζ ∘ β)'(t)` form a positively oriented real frame of
`ℂ`, `Im (conj a · b) > 0` (so the crossing is transversal and has local intersection number
`+1`; the real axis followed by the imaginary axis is positive).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
def IsPositiveCrossing (α β : ℝ → X) (s t : ℝ) : Prop :=
  α s = β t ∧ 0 < (starRingEnd ℂ (deriv (extChartAt 𝓘(ℂ) (α s) ∘ α) s) *
    deriv (extChartAt 𝓘(ℂ) (α s) ∘ β) t).im

/-- A geometric canonical system of loops `A_1, …, A_g, B_1, …, B_g`: simple closed loops, `A_i`
and `B_i` meeting in exactly one point where they cross positively, and `A_i, A_j`, `B_i, B_j`,
`A_i, B_j` disjoint for `i ≠ j`. On a genus-`g` surface their classes form a canonical homology
basis, `A_i · A_j = B_i · B_j = 0`, `A_i · B_j = δ_ij`. In genus zero the empty system.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
structure IsCanonicalLoopSystem {g : ℕ} (A B : Fin g → ℝ → X) : Prop where
  /-- Each `A_i` is a simple loop. -/ isSimpleLoop_A : ∀ i, IsSimpleLoop (A i)
  /-- Each `B_i` is a simple loop. -/ isSimpleLoop_B : ∀ i, IsSimpleLoop (B i)
  /-- `A_i ∩ A_j = ∅` for `i ≠ j`. -/ disjoint_A_A :
    ∀ i j, i ≠ j → Disjoint (range (A i)) (range (A j))
  /-- `B_i ∩ B_j = ∅` for `i ≠ j`. -/ disjoint_B_B :
    ∀ i j, i ≠ j → Disjoint (range (B i)) (range (B j))
  /-- `A_i ∩ B_j = ∅` for `i ≠ j`. -/ disjoint_A_B :
    ∀ i j, i ≠ j → Disjoint (range (A i)) (range (B j))
  /-- `A_i` meets `B_i`. -/ exists_crossing : ∀ i, ∃ s t, A i s = B i t
  /-- `A_i` meets `B_i` in only one point. -/ crossing_unique :
    ∀ i s t s' t', A i s = B i t → A i s' = B i t' → A i s = A i s'
  /-- Every crossing of `A_i` and `B_i` is positive. -/ isPositiveCrossing :
    ∀ i s t, A i s = B i t → IsPositiveCrossing (A i) (B i) s t

/-- A marked compact Riemann surface of genus `g`: a compact, connected, Hausdorff surface `Σ`
with holomorphic transition maps, a geometric canonical system of loops `A_i, B_i`, and the basis
`ω_1, …, ω_g` of holomorphic one-forms normalised on the `A`-cycles, `∮_{A_i} ω_j = δ_ij`, which
spans all holomorphic one-forms (up to the junk values of `IsFirstKind` on a discrete set). The
genus is `g` because the holomorphic forms have dimension `g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
structure MarkedRiemannSurface (g : ℕ) where
  /-- The surface `Σ`. -/ Carrier : Type
  /-- Its topology. -/ [topologicalSpace : TopologicalSpace Carrier]
  /-- Its complex charts. -/ [chartedSpace : ChartedSpace ℂ Carrier]
  /-- Its transitions are holomorphic. -/ [isManifold : IsManifold 𝓘(ℂ) ω Carrier]
  /-- `Σ` is compact. -/ [compactSpace : CompactSpace Carrier]
  /-- `Σ` is connected. -/ [connectedSpace : ConnectedSpace Carrier]
  /-- `Σ` is Hausdorff. -/ [t2Space : T2Space Carrier]
  /-- The `A`-cycles. -/ cycleA : Fin g → ℝ → Carrier
  /-- The `B`-cycles. -/ cycleB : Fin g → ℝ → Carrier
  /-- The cycles form a canonical system. -/ isCanonicalLoopSystem :
    IsCanonicalLoopSystem cycleA cycleB
  /-- The forms `ω_j`. -/ form : Fin g → Carrier → ℂ
  /-- Each `ω_j` is holomorphic. -/ isFirstKind_form : ∀ j, IsFirstKind (form j)
  /-- The `ω_j` span the holomorphic one-forms. -/ exists_eventuallyEq_sum :
    ∀ η : Carrier → ℂ, IsFirstKind η →
      ∃ c : Fin g → ℂ, ∀ᶠ p in codiscrete Carrier, η p = ∑ j, c j * form j p
  /-- `∮_{A_i} ω_j = δ_ij`. -/ integralAlong_cycleA :
    ∀ i j, integralAlong (form j) (cycleA i) = if i = j then 1 else 0

attribute [instance] MarkedRiemannSurface.topologicalSpace MarkedRiemannSurface.chartedSpace
  MarkedRiemannSurface.isManifold MarkedRiemannSurface.compactSpace
  MarkedRiemannSurface.connectedSpace MarkedRiemannSurface.t2Space

/-- The period matrix `τ = Π_B Π_A⁻¹` of a marked compact Riemann surface (`periodMatrix`); since
the forms are `A`-normalized it is `τ_ij = ∮_{B_i} ω_j`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
def MarkedRiemannSurface.periodMatrix {g : ℕ} (S : MarkedRiemannSurface g) :
    Matrix (Fin g) (Fin g) ℂ :=
  RiemannSurface.periodMatrix S.cycleA S.cycleB S.form

/-- The Schottky locus in genus `g`: the matrices `τ` of the Siegel upper half space (symmetric,
with positive definite imaginary part) which are the period matrix `τ_ij = ∮_{B_i} ω_j` of some
compact Riemann surface of genus `g` for some canonical homology basis. Only period matrices of
connected smooth surfaces are taken, with no closure, so for `g ≥ 2` the set is not closed and is
not itself a subvariety. For `g ≥ 2` it is already a proper subset of the Siegel space, since it
leaves out the decomposable (block-diagonal up to `Sp(2g, ℤ)`) matrices. Only its closure is a
subvariety, and that closure is proper only from `g ≥ 4` on. In genus `0` it is the one-point
Siegel space (realised by the Riemann sphere).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-schottky-locus. -/
def schottkyLocus (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | τ.IsSymm ∧ (τ.map im).PosDef ∧ ∃ S : MarkedRiemannSurface g, S.periodMatrix = τ}

end RiemannSurface
