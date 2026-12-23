/-
BV quantisations and their observables.
-/
import Canon.FieldTheory.BV.Parametrix
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# BV quantisations

A BV quantisation of a classical theory with a gauge fixing gives an effective interaction
`I[Φ]` for every parametrix `Φ`, a series in `ħ`, such that the interactions at two scales are
related by the renormalisation group flow, each satisfies the quantum master equation at its
scale, they become local for small parametrices and their part of order zero in `ħ` tends to the
classical interaction.  A quantum observable is a family of first order deformations of the
interactions compatible with the flow, with a support condition.

The flow `W(P, I) = ħ log (exp (ħ ∂_P) exp (I / ħ))` is written through its differential
equation: `γ t = W(t P, I)` is the only solution of `γ' = ħ ∂_P γ + ½ {γ, γ}_P` that starts
at `I`.

## Main definitions

* `BVTheory.IsRGFlow`, `BVTheory.IsObservableFlow`: the flow and its linearisation.
* `BVTheory.Quantisation`: BV quantisations.
* `BVTheory.Quantisation.IsObservable`, `BVTheory.Quantisation.IsObservableDifferential`,
  `BVTheory.Quantisation.IsObservableProduct`, `BVTheory.Quantisation.IsClassicalLimit`.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

section Flow

variable {E : FieldBundle n M}

/-- A series is an **effective interaction**: symmetric functionals of degree `0` with proper
support, without constant terms, at least cubic at order zero in `ħ`. The renormalisation group flow
takes every such series to exactly one (theorem `BVTheory.existsUnique_isRGFlow_of_isInteraction`).
The difference of the propagators of two parametrices is a kernel for this flow:
`BVTheory.IsPropagatorDifference.isContractionKernel`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello–Gwilliam, Factorization algebras in quantum field theory, Volume 2 (draft
of 27 October 2020), Definition 7.2.9.1(i), §7.2.6: interactions at least cubic modulo ħ)
Convention: interactions are taken modulo constants, so their constant terms are zero. -/
structure IsInteraction (A : Series E) : Prop where
  /-- The coefficients are functionals. -/
  isDistribution : ∀ i k, IsDistribution (A i k)
  /-- They are symmetric. -/
  isSymmetric : ∀ i k, IsSymmetric (A i k)
  /-- They have degree `0`. -/
  isOfDegree : ∀ i k, IsOfDegree (A i k) 0
  /-- They have proper support. -/
  hasProperSupport : ∀ i k, HasProperSupport (A i k)
  /-- There are no constants. -/
  apply_zero : ∀ i, A i 0 = 0
  /-- Modulo `ħ` it is at least cubic. -/
  apply_of_lt : ∀ k, k < 3 → A 0 k = 0

/-- The operator `ħ ∂_P` on series, for an operation `op` that lowers the polynomial degree by
two: the coefficient at `ħ^(i+1)` is `op` of that at `ħ^i`. -/
def hbarShift (op : (m : ℕ) → Functional E (2 + m) → Functional E m) (A : Series E) : Series E
  | 0 => 0
  | i + 1 => fun m => op m (A i (2 + m))

/-- `B = W(P, A)`: the **renormalisation group flow** with propagator `P` takes the interaction
`A` to `B`; there is a path of interactions from `A` to `B` with derivative
`ħ ∂_P γ + ½ {γ, γ}_P`.  On a Hausdorff manifold each interaction `A` has exactly one such `B`
(`BVTheory.existsUnique_isRGFlow_of_isInteraction`).  For compact supports it is, modulo constants,
`ħ log (exp (ħ ∂_P) exp (A / ħ))` (`Checks.ExponentialFlow.isRGFlow_iff_expSeries`).  In general
each value of `B` is the one that this formula gives for every interaction with compact supports
that agrees with `A` over a large compact set (`Checks.ExponentialFlow.isRGFlow_iff_forall_cutoff`).

See more: costello-gwilliam-factorization-algebra p.12
Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533,
§1.2 and §11.2; Rabinovich, Factorization algebras for bulk-boundary systems, arXiv:2111.01757,
Definition-Lemma 4.4.6)
Convention: the flow is given by its differential equation, with constants dropped; it equals ħ log (exp (ħ ∂_P) exp (A/ħ)) modulo constants. -/
def IsRGFlow (P : Kernel E 2) (A B : Series E) : Prop :=
  ∃ γ : ℝ → Series E, γ 0 = A ∧ γ 1 = B ∧ (∀ t, IsInteraction (γ t)) ∧
    ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t

/-- `B + ε R = W(P, A + ε O)` with `ε² = 0` holds for some `B`: the **linearised flow** with
propagator `P` along `A` takes the series `O` of compactly supported functionals to `R`; of
`O` only the values on test kernels matter.  Along an interaction `A` on a Hausdorff manifold there
is exactly one such `R` (`Checks.ExponentialFlow.existsUnique_isObservableFlow`).  For compact
supports of `A` it is the one for which the exponential of `ħ ∂_P` takes `exp (A / ħ)` to
`exp (B / ħ)` and `O exp (A / ħ)` to `R exp (B / ħ)`, up to the exponential of constants
(`Checks.ExponentialFlow.isObservableFlow_iff_expSeries`).  In general each coefficient of `R` is
the one that this formula gives for every interaction with compact supports that agrees with `A`
over a large compact set (`Checks.ExponentialFlow.isObservableFlow_iff_forall_cutoff`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, flow of observables) -/
def IsObservableFlow (P : Kernel E 2) (A O R : Series E) : Prop :=
  ∃ γ η : ℝ → Series E, γ 0 = A ∧ (∀ t, IsInteraction (γ t)) ∧
    (∀ i m (w : Kernel E m), IsTestKernel w → η 0 i m w = O i m w) ∧ η 1 = R ∧
    (∀ t i k, IsDistribution (η t i k) ∧ IsSymmetric (η t i k) ∧
      HasCompactSupportIn (η t i k) Set.univ) ∧
    (∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) ∧
    ∀ i m, ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t

/-- The bracket `{A, B}_K = -(cross terms of ∂_K)` of the BV Laplacian of a smooth kernel `K` of
odd degree, for series `A` and `B` of any degrees.  For series of observables it is what the
Laplacian `Δ_K` of a product leaves over, `Δ_K (A B) - (Δ_K A) B - (-1)^|A| A Δ_K B`
(`FurtherTheory.BV.regularisedBracket_eq_bvLaplacian`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello, Gwilliam, Factorization algebras in quantum field theory, Volume 2 (draft
of 27 October 2020), 7.2.8; Rabinovich, Factorization algebras for bulk-boundary systems,
arXiv:2111.01757, 4.4.28; Costello, A geometric construction of the Witten genus, II,
arXiv:1112.0816, §11.2)
Convention: {A, B}_K is the part of Δ_K (A B), Δ_K the `bvLaplacian`, with one derivative on each factor, so with that operator's minus sign and parity twist of the argument, as `bracketId` for A even; it is Δ_K (A B) - (Δ_K A) B - (-1)^|A| A Δ_K B; for A odd `bracketId` has a further -1. -/
def regularisedBracket (K : Kernel E 2) (A B : Series E) : Series E :=
  fun i m w => -seriesCross K A B i m (parity w)

end Flow

variable [MeasurableSpace M]

/-- A **BV quantisation** of a classical theory with a gauge fixing: an interaction `I[Φ]` for
each parametrix, with smooth first derivatives, related by the flow between any two scales,
solving `Q I + ħ Δ_Φ I + ½ {I, I}_Φ = 0` at each scale, supported near the small diagonal for
small parametrices, and tending to the classical interaction modulo `ħ` as `Φ` tends to zero. On a
second countable manifold every quantisation has such a sequence of parametrices
(`BVTheory.Quantisation.exists_tendsto_interaction`), so that it determines the classical
interaction (`BVTheory.Quantisation.eq_interaction_of_tendsto`). On a second countable manifold the
master equation says that `(Q + ħ Δ_Φ) exp (I / ħ) = 0`, with the exponential of the interactions
that have compact supports and agree with `I` over a large compact set
(`Checks.ExponentialFlow.exists_quantisation_iff`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, definition of a quantum field theory by parametrices)
Convention: the master equation (Q + ħ Δ_Φ) exp (I/ħ) = 0 is written as Q I + ħ Δ_Φ I + ½ {I, I}_Φ = 0 modulo constants; smooth first derivatives are part of Costello's locality axiom; the limit Φ → 0 is along parametrices tending to zero with propagators tending to zero; on a second countable manifold every gauge fixing has such sequences (`BVTheory.exists_tendsToZero_parametrices`). -/
structure Quantisation {T : ClassicalTheory n M} (G : GaugeFixing T) where
  /-- The effective interaction at each scale. -/
  interaction : Parametrix G → Series T.bundle
  /-- It is an interaction. -/
  isInteraction : ∀ Φ, IsInteraction (interaction Φ)
  /-- It has smooth first derivatives. -/
  exists_firstDerivative : ∀ Φ i k,
    ∃ δ, IsFirstDerivative T.density (interaction Φ i (1 + k)) δ
  /-- The renormalisation group equation. -/
  isRGFlow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
    IsRGFlow P (interaction Φ) (interaction Ψ)
  /-- The quantum master equation at every scale. -/
  master_equation : ∀ Φ K, IsRegularisedKernel Φ K → ∀ i m, 0 < m →
    ∀ w : Kernel T.bundle m, IsTestKernel w →
      opDerivation T.differential (interaction Φ i m) w +
        hbarShift (fun _ => bvLaplacian K) (interaction Φ) i m w +
          (1 / 2 : ℝ) * regularisedBracket K (interaction Φ) (interaction Φ) i m w = 0
  /-- Locality. -/
  locality : ∀ i k (W : Set (Fin k → M)), IsDiagonalNhd W →
    ∃ W', IsDiagonalNhd W' ∧ ∀ Φ : Parametrix G, Φ.IsWithin W' →
      distSupport (interaction Φ i k) ⊆ W
  /-- The classical limit. -/
  tendsto_interaction : ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
    ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
      Tendsto (fun j => interaction (Φ j) 0 k w) atTop (𝓝 (T.interaction k w))

namespace Quantisation

variable {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)

/-- A family of series, one for each parametrix. -/
abbrev Family (_I : Quantisation G) : Type u :=
  Parametrix G → Series T.bundle

/-- `O` is a **quantum observable of degree `d` on the open set `U`**: at every scale a series of
symmetric compactly supported functionals of degree `d` on all of `M`, compatible with the
linearised flow, which is that of the first-order deformations `I + ε O`
(`Checks.ExponentialFlow.isObservableFlow_iff_forall_cutoff`), such that for each order `i` in `ħ`
and degree `k` there is a compact `C ⊆ U` with the coefficient supported in `C` for all small enough
parametrices.  For `U = M` the value at any one scale is an arbitrary series of classical
observables, and determines the quantum observable (`BVTheory.Quantisation.bijOn_family`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables)
Convention: the coefficients may be any compactly supported distributions, as in the source, where observables lie in O(E(M))[[ħ]]; a smooth first derivative is asked of the interactions alone, since the kernel of the bracket at a scale is smooth. -/
structure IsObservable (U : Set M) (d : ℤ) (O : I.Family) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The coefficients are functionals. -/
  isDistribution : ∀ Φ i k, IsDistribution (O Φ i k)
  /-- They are symmetric. -/
  isSymmetric : ∀ Φ i k, IsSymmetric (O Φ i k)
  /-- They have degree `d`. -/
  isOfDegree : ∀ Φ i k, IsOfDegree (O Φ i k) d
  /-- They are functionals on the fields on `M`. -/
  hasCompactSupportIn : ∀ Φ i k, HasCompactSupportIn (O Φ i k) Set.univ
  /-- The renormalisation group equation. -/
  isObservableFlow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
    IsObservableFlow P (I.interaction Φ) (O Φ) (O Ψ)
  /-- The support condition. -/
  support : ∀ i k, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧
    ∀ Φ : Parametrix G, Φ.IsWithin W → distSupport (O Φ i k) ⊆ Set.univ.pi fun _ => C

/-- `O'` is the differential of `O`: `Q O + {I[Φ], O}_Φ + ħ Δ_Φ O` at each scale. Every observable
has exactly one that is an observable on the same open set
(`BVTheory.Quantisation.existsUnique_observableDifferential`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, differential of quantum observables) -/
def IsObservableDifferential (O O' : I.Family) : Prop :=
  ∀ Φ K, IsRegularisedKernel Φ K → ∀ i m, ∀ w : Kernel T.bundle m, IsTestKernel w →
    O' Φ i m w = opDerivation T.differential (O Φ i m) w +
      regularisedBracket K (I.interaction Φ) (O Φ) i m w +
        hbarShift (fun _ => bvLaplacian K) (O Φ) i m w

/-- `O` is the **product** of `O₁` and `O₂`: at a scale `Φ`, in each order and degree, it is the
flow to `Φ` of the product of their values at any small enough scale `Ψ`; small enough scales
exist and the flows from them exist. For observables on disjoint open sets this is the source's
definition, the limit of these flows as the scale `Ψ` tends to zero:
`BVTheory.Quantisation.isObservableProduct_iff_limit`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, prefactorisation structure on quantum observables) -/
def IsObservableProduct (O₁ O₂ O : I.Family) : Prop :=
  ∀ Φ i m, ∃ W, IsDiagonalNhd W ∧ (∃ Ψ : Parametrix G, Ψ.IsWithin W) ∧
    ∀ Ψ : Parametrix G, Ψ.IsWithin W →
      (∃ P R, IsPropagatorDifference Ψ Φ P ∧
        IsObservableFlow P (I.interaction Ψ) (seriesMul (O₁ Ψ) (O₂ Ψ)) R) ∧
      ∀ P, IsPropagatorDifference Ψ Φ P → ∀ R,
        IsObservableFlow P (I.interaction Ψ) (seriesMul (O₁ Ψ) (O₂ Ψ)) R →
          ∀ w : Kernel T.bundle m, IsTestKernel w → R i m w = O Φ i m w

/-- `o` is the **classical limit** of `O`: the limit of the coefficients of order zero in `ħ` as
the parametrix tends to zero.  It is the observable modulo `ħ`: every classical observable is the
limit of a quantum observable, and of those that differ from it by a multiple of `ħ`, but of no
others (`BVTheory.Quantisation.exists_isClassicalLimit_iff`).  Every observable has exactly one that
is a classical observable (`BVTheory.Quantisation.existsUnique_isClassicalLimit`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, quantum observables modulo ħ)
Convention: the limit Φ → 0 is the one of a quantisation: the propagators tend to zero too. -/
def IsClassicalLimit (O : I.Family) (o : Jet T.bundle) : Prop :=
  ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
    ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
    Tendsto (fun j => O (Φ j) 0 k w) atTop (𝓝 (o k w))

end Quantisation

end BVTheory
