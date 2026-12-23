/-
Perturbative classical field theories in the Batalin–Vilkovisky formalism and their observables.
-/
import Canon.FieldTheory.BV.Functional
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Classical field theories in the BV formalism

A classical theory on `M` is a graded bundle of fields with a pairing of degree `-1` with values
in densities, an elliptic differential `Q` skew for the pairing, and a local interaction `I` of
order at least three in the fields that solves the classical master equation
`Q I + ½ {I, I} = 0`.  Its observables on an open `U` are the functionals with compact support
in `U`, with differential `Q + {I, -}`.

## Main definitions

* `BVTheory.IsFirstDerivative`, `BVTheory.firstDerivative`: the smooth first derivative of a
  functional.
* `BVTheory.bracketId`: the antibracket of a functional with smooth first derivative and a
  functional, through the inverse of the pairing.
* `BVTheory.PairedBundle`, `BVTheory.ClassicalTheory`: fields with their pairing, classical
  theories.
* `BVTheory.IsClassicalObservable`, `BVTheory.ClassicalTheory.IsObservableDifferential`: the
  observables on an open and their differential.
-/

open scoped Manifold ContDiff
open MeasureTheory Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M}

/-- The restriction of an array on `M^(1+k)` to a first point and a first index. -/
def sliceFirst {k : ℕ} (x : M) (c : Fin E.size) (s : Kernel E (1 + k)) : Kernel E k :=
  fun z β => s (Fin.append ![x] z) (Fin.append ![c] β)

/-- `δ` is a **smooth first derivative** of `F`: for each point `x` and index `c` a functional
`δ x c` one degree lower, smooth in `x`, such that `F` is the integral over `x` of `δ x c`
applied to the argument in its first place.

This is the notion of the source: `BVTheory.exists_isFirstDerivative_iff_hasCompactSupport` proves
that a functional on the fields over `U` has such a `δ` exactly when its exterior derivative factors
through the smooth sections with compact support in `U` of the dual bundle and densities.  Along a
line of fields `δ` gives the ordinary derivative (`BVTheory.IsFirstDerivative.hasDerivAt`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, functionals with smooth first derivative) -/
structure IsFirstDerivative (μ : Measure M) {k : ℕ} (F : Functional E (1 + k))
    (δ : M → Fin E.size → Functional E k) : Prop where
  /-- Each value is a functional. -/
  isDistribution : ∀ x c, IsDistribution (δ x c)
  /-- It depends smoothly on the point. -/
  contMDiff_apply : ∀ c w, IsTestKernel w →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => δ x c w
  /-- It represents `F`. -/
  apply_eq : ∀ s, IsTestKernel s → F s = ∫ x, ∑ c, δ x c (sliceFirst x c s) ∂μ

/-- The smooth first derivative of a functional that has one. -/
def firstDerivative (μ : Measure M) {k : ℕ} (F : Functional E (1 + k)) :
    M → Fin E.size → Functional E k :=
  Classical.epsilon (IsFirstDerivative μ F)

/-- The cross terms of `∂_K (F G)`, times `(-1)^|F|`, for the kernel `K` with values `coev` on
the diagonal, where `F` has a smooth first derivative: the derivative of `G` in the direction of
the field that `coev` makes of the derivative of `F`. -/
def crossId (μ : Measure M) (coev : M → Matrix (Fin E.size) (Fin E.size) ℝ) {k l : ℕ}
    (F : Functional E (1 + k)) (G : Functional E (1 + l)) : Functional E (k + l) :=
  fun w => ∑ π ∈ shuffles k l, G fun y γ => ∑ c,
    coev (y (Fin.castAdd l 0)) c (γ (Fin.castAdd l 0)) *
      firstDerivative μ F (y (Fin.castAdd l 0)) c fun x α =>
        (-1 : ℝ) ^ (1 + E.degree (γ (Fin.castAdd l 0)) + E.degree (γ (Fin.castAdd l 0)) *
            E.wordDegree (γ ∘ Fin.natAdd 1) + E.wordDegree α * E.wordDegree (γ ∘ Fin.natAdd 1)) *
          reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α (γ ∘ Fin.natAdd 1))

/-- The **antibracket** `{A, B}` of Taylor sequences through the inverse `coev` of the pairing,
where `A` has smooth first derivatives: `(-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B` for the formal
Laplacian `Δ = -∂_K`. With it, and the product and the differential, the classical observables with
smooth first derivatives on an open set are a 1-shifted Poisson algebra
(`BVTheory.LInfinityTheory.smoothObservables_isP0AlgebraOn`). It is the limit of the brackets of
smooth kernels that tend to the inverse of the pairing, in particular of those of parametrices that
tend to zero: `BVTheory.LInfinityTheory.tendsto_bracketId`,
`BVTheory.ClassicalTheory.tendsto_bracketId`.

See more: costello-gwilliam-factorization-algebra p.12
Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Mnev, Lectures on Batalin-Vilkovisky formalism, arXiv:1707.08096, §4.5.1, Definition
4.69; the BV antibracket)
See more: standard notion (Getzler, Batalin-Vilkovisky algebras and two-dimensional topological field theories, section 1)
Convention: Getzler's sign: (-1)^|A| (Δ (A B) - (Δ A) B) - A Δ B for Δ = -∂_K, which is (-1)^|A| times Costello's, so the sum carries a minus; the first derivative is one chosen among the functional's, all with the same values on test kernels; with none, or coev no inverse of a pairing, it is unspecified. -/
def bracketId (μ : Measure M) (coev : M → Matrix (Fin E.size) (Fin E.size) ℝ) (A B : Jet E) :
    Jet E :=
  fun m => -∑ p : antidiagonal m, castFunctional (Finset.mem_antidiagonal.mp p.2)
    (crossId μ coev (A (1 + p.1.1)) (B (1 + p.1.2)))

/-- The integral `∫ u(x) ω(x) v(x)` of a pairing of two maps `M → ℝ^N`. -/
def pairingIntegral (μ : Measure M) (om : M → Matrix (Fin E.size) (Fin E.size) ℝ)
    (u v : M → Fin E.size → ℝ) : ℝ :=
  ∫ x, ∑ a, ∑ b, u x a * om x a b * v x b ∂μ

/-- `F` is a **local functional**: the integral over the diagonal of a differential operator on
`M^k` with scalar values.  The operator has one order on the whole manifold.  The results on
observables do not need this.  They hold as well if the order of the interaction is bounded near
each point only: the classical observables form a P₀ factorization algebra
(`BVTheory.ClassicalTheory.IsClassicalInteraction.observables_isP0FactorizationAlgebra`), the
quantum ones form a factorization algebra that deforms it flatly
(`BVTheory.ClassicalTheory.observables_isFlatDeformation_of_locallyFiniteOrder`), and for a
topological theory on `ℝⁿ` both are locally constant, the classical ones by
`BVTheory.ClassicalTheory.IsClassicalInteraction.classicalObservables_isLocallyConstantOnBalls` and
the quantum ones by
`BVTheory.ClassicalTheory.IsClassicalInteraction.observables_isLocallyConstantOnBalls`.  There are
such interactions whose order is not bounded, and they have quantisations
(`BVTheory.exists_quantisationOf_not_isLocalFunctional`).  On products of test fields the values of
`F` are finite sums of integrals of products of differential operators, one for each field
(`BVTheory.isLocalFunctional_iff_exists_sum_integral`).

See more: standard notion (Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533,
Definition 4.2.2: integrals of polydifferential operators; Costello and Gwilliam, Factorization
algebras in quantum field theory, Volume 2 (draft of 27 October 2020), Definition 3.5.1.1) -/
def IsLocalFunctional (μ : Measure M) {k : ℕ} (F : Functional E k) : Prop :=
  ∃ D : Kernel E k → (Fin k → M) → ℝ, (∃ r, IsDiffOpOfOrder (powModel n k) r D) ∧
    ∀ s, IsTestKernel s → F s = ∫ x, D s (fun _ => x) ∂μ

/-- A **bundle of fields with a pairing** of degree `-1` with values in densities, fibrewise
nondegenerate and graded antisymmetric: it is written as a smooth positive density and a matrix
on the fibres, with the inverse `coevaluation`.  On a σ-compact manifold every graded vector bundle
with such a pairing is one (`BVTheory.exists_pairedBundle`).  The density is a choice of notation:
every other smooth positive density does as well
(`BVTheory.ClassicalTheory.exists_scaleDensity_density_eq`), and pairing, antibracket and
observables stay the same (`BVTheory.pairingIntegral_scaleDensity`,
`BVTheory.bracketId_scaleDensity`,
`BVTheory.ClassicalTheory.isObservableDifferential_scaleDensity_iff`).

See more: costello-gwilliam-factorization-algebra p.12.
See more: standard notion (Elliott, Williams, Yoo, Asymptotic freedom in the BV formalism, arXiv:1702.05973,
Definition 2.2; Costello and Gwilliam, Factorization algebras in quantum field theory, Volume 2
(draft of 27 October 2020), Definition 8.1.0.1; Rabinovich, Factorization algebras for bulk-boundary
systems, arXiv:2111.01757, Definition 2.2.1)
Convention: the sign of the inverse is the one for which pairing its second factor with a field, with the Koszul sign of passing the first, gives the field back. -/
structure PairedBundle (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] where
  /-- The bundle of fields. -/
  bundle : FieldBundle n M
  /-- The density against which the pairing is written. -/
  density : Measure M
  /-- The measurable sets are the Borel sets, so that integrals of continuous functions mean
  what they should. -/
  borelSpace : BorelSpace M := by infer_instance
  /-- It is smooth and positive. -/
  isSmoothPositiveDensity : IsSmoothPositiveDensity n density
  /-- The pairing on the fibres. -/
  pairing : M → Matrix (Fin bundle.size) (Fin bundle.size) ℝ
  /-- Its inverse, an element of `E ⊗ E`. -/
  coevaluation : M → Matrix (Fin bundle.size) (Fin bundle.size) ℝ
  /-- The pairing is smooth. -/
  contMDiff_pairing : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => pairing x a b
  /-- The inverse is smooth. -/
  contMDiff_coevaluation : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => coevaluation x a b
  /-- The pairing lives on the fibres. -/
  pairing_eq : ∀ x, bundle.proj x * pairing x * bundle.proj x = pairing x
  /-- The inverse lives in the fibres. -/
  coevaluation_eq : ∀ x, bundle.proj x * coevaluation x * bundle.proj x = coevaluation x
  /-- The pairing has degree `-1`. -/
  pairing_eq_zero : ∀ x a b, bundle.degree a + bundle.degree b ≠ 1 → pairing x a b = 0
  /-- The pairing is graded antisymmetric. -/
  pairing_swap : ∀ x a b,
    pairing x b a = -((-1 : ℝ) ^ (bundle.degree a * bundle.degree b) * pairing x a b)
  /-- Nondegeneracy: pairing the second factor of the inverse with a field gives it back. -/
  coevaluation_pairing : ∀ x a c,
    ∑ b, (-1 : ℝ) ^ bundle.degree a * coevaluation x a b * pairing x b c = bundle.proj x a c
  /-- `M` is a smooth manifold. -/
  isManifold : IsManifold (𝓡 n) ∞ M := by infer_instance
  /-- It is Hausdorff. -/
  t2Space : T2Space M := by infer_instance
/-- A **perturbative classical field theory** on `M` in the BV formalism: a graded bundle of
fields with a pairing of degree `-1` into densities, a differential `Q` of degree `1`, skew for
the pairing, that makes an elliptic complex, and a local interaction `I` of degree `0`, at least
cubic, with `Q I + ½ {I, I} = 0`. It is the same as an elliptic local L∞ algebra with an invariant
pairing, the form in which Costello and Gwilliam state it:
`FurtherNotions.ClassicalObservables.exists_classicalTheory` and
`FurtherNotions.ClassicalObservables.interaction_toLInfinityTheory`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Williams, Renormalization for holomorphic field theories, arXiv:1809.02661,
Definition 2.3; Elliott, Williams and Yoo, Asymptotic freedom in the BV formalism, arXiv:1702.05973;
Costello and Gwilliam, Factorization algebras in quantum field theory 2, 4.4)
Convention: Costello's perturbative datum: Q is only the linear part and I the part at least cubic of S = ½⟨e, Qe⟩ + I, the vector field being {S, -} = Q + {I, -}, so {S, S} = 0 is written Q I + ½ {I, I} = 0, functionals modulo constants; the pairing is given by a density and a matrix, with its inverse. -/
structure ClassicalTheory (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M]
    extends PairedBundle n M where
  /-- The differential on the fields. -/
  differential : FieldOp bundle
  /-- It makes an elliptic complex. -/
  isEllipticComplex : IsEllipticComplex differential
  /-- It is skew for the pairing. -/
  pairing_differential : ∀ (p : ℤ) (u v : M → Fin bundle.size → ℝ),
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin bundle.size → ℝ) ∞ u → HasCompactSupport u →
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin bundle.size → ℝ) ∞ v → HasCompactSupport v →
    (∀ x a, bundle.degree a ≠ p → u x a = 0) →
      pairingIntegral density pairing (differential u) v =
        -((-1 : ℝ) ^ p * pairingIntegral density pairing u (differential v))
  /-- The interaction, by Taylor coefficients. -/
  interaction : Jet bundle
  /-- It is at least cubic. -/
  interaction_eq_zero : ∀ k, k < 3 → interaction k = 0
  /-- Its coefficients are functionals. -/
  isDistribution_interaction : ∀ k, IsDistribution (interaction k)
  /-- They are symmetric. -/
  isSymmetric_interaction : ∀ k, IsSymmetric (interaction k)
  /-- They have degree `0`. -/
  isOfDegree_interaction : ∀ k, IsOfDegree (interaction k) 0
  /-- They are local. -/
  isLocalFunctional_interaction : ∀ k, IsLocalFunctional density (interaction k)
  /-- The classical master equation. -/
  master_equation : ∀ (m : ℕ) (w : Kernel bundle m), IsTestKernel w →
    opDerivation differential (interaction m) w +
      (1 / 2 : ℝ) * bracketId density coevaluation interaction interaction m w = 0

/-- `O` is a **classical observable of degree `d` on `U`**, as an element of the graded algebra
underlying the complex of classical observables: the completed symmetric algebra on the continuous
dual of the fields over `U`, so given by Taylor coefficients that are symmetric functionals of
degree `d` with compact support in `U`. So each component is a continuous linear form on the smooth
sections over `U^k`, and every such form that is symmetric and of degree `d` occurs:
`BVTheory.exists_equiv_isClassicalObservable`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, classical observables)
Convention: this is one degree of the underlying graded algebra alone; the differential that makes it the cochain model of functions on solutions is the separate notion BVTheory.ClassicalTheory.IsObservableDifferential. -/
structure IsClassicalObservable (U : Set M) (d : ℤ) (O : Jet E) : Prop where
  /-- Each coefficient is a functional. -/
  isDistribution : ∀ k, IsDistribution (O k)
  /-- It is symmetric. -/
  isSymmetric : ∀ k, IsSymmetric (O k)
  /-- It has degree `d`. -/
  isOfDegree : ∀ k, IsOfDegree (O k) d
  /-- Its support is compact and inside `U`. -/
  hasCompactSupportIn : ∀ k, HasCompactSupportIn (O k) U

/-- `O'` is the **differential `Q O + {I, O}`** of the classical observable `O`: `Q` acts as a
derivation and the bracket is that of the pairing. It is the Chevalley–Eilenberg differential of the
local L∞ algebra of the theory (`FurtherNotions.ClassicalObservables.isObservableDifferential_iff`).

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (the Chevalley–Eilenberg differential of the fields shifted by one)
Convention: the two terms carry the same sign for the bracket convention of BVTheory.bracketId, so that the sum is the bracket with S = ½⟨e, Qe⟩ + I; equality is asked on test arrays, which determine an observable. -/
def ClassicalTheory.IsObservableDifferential (T : ClassicalTheory n M)
    (O O' : Jet T.bundle) : Prop :=
  ∀ (m : ℕ) (w : Kernel T.bundle m), IsTestKernel w →
    O' m w = opDerivation T.differential (O m) w +
      bracketId T.density T.coevaluation T.interaction O m w

end BVTheory
