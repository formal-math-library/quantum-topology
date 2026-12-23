/-
Gauge fixing operators, parametrices, propagators and regularised kernels.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FurtherTheory.BV.PairingTranspose
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Parametrices of a classical theory with a gauge fixing

A gauge fixing of a classical theory is an operator `Q^GF` of degree `-1` with square zero, self
adjoint for the pairing, such that `D = Q Q^GF + Q^GF Q` is a generalised Laplacian.  A
parametrix inverts `D` up to a smooth kernel; it gives the propagator
`P(Φ) = ½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF) Φ` and the smooth kernel `K_Φ = K_id - Q P(Φ)`.

A distributional section of `E ⊠ E` is written as a functional on test arrays on `M²`: a smooth
section `K` is the functional `t ↦ ∫∫ K t`, and an operator acts through its formal transpose:
`Q`, `Q^GF` and `D` have one, as `Q` and `Q^GF` are skew and self adjoint for the pairing, and any
two transposes agree on smooth maps.

## Main definitions

* `BVTheory.GaugeFixing`, `BVTheory.IsParametrix`, `BVTheory.Parametrix`.
* `BVTheory.propagator`, `BVTheory.IsPropagatorDifference`, `BVTheory.IsRegularisedKernel`.
* `BVTheory.TendsToZero`, `BVTheory.PropagatorsTendToZero`: parametrices and propagators tending
  to zero.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

section

variable {E : FieldBundle n M}

/-- `B` is the **formal transpose** of the operator `A` on the maps `M → ℝ^N`, the sections of
the trivial bundle that contains `E`, for the standard inner product on `ℝ^N` and the measure `μ`.

See more: standard notion (formal adjoint of a differential operator)
Convention: operators are those of the trivial bundle containing `E`, where the transpose is unique; an operator on `E` is one that factors through the orthogonal projector and has values in `E`, and then so is its transpose, which is the transpose on sections of `E`. -/
def IsTranspose (μ : Measure M) (A B : FieldOp E) : Prop :=
  (∃ r, IsDiffOpOfOrder (𝓡 n) r B) ∧
    ∀ u v : M → Fin E.size → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → HasCompactSupport u →
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → HasCompactSupport v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * B v x a ∂μ

/-- The formal transpose of an operator that has one. -/
def transpose (μ : Measure M) (A : FieldOp E) : FieldOp E :=
  Classical.epsilon (IsTranspose μ A)

/-- The formal transpose of an operator `A`, given that one exists: an operator together with the
proof that it is a formal transpose of `A`. -/
abbrev formalTranspose {μ : Measure M} {A : FieldOp E} (h : ∃ B, IsTranspose μ A B) :
    {B : FieldOp E // IsTranspose μ A B} :=
  ⟨transpose μ A, Classical.epsilon_spec h⟩

/-- The functional `t ↦ ∫∫ K t` of a two point kernel. -/
def kernelIntegral (μ : Measure M) (K : Kernel E 2) : Functional E 2 :=
  fun t => ∫ x, ∫ y, ∑ α : Fin 2 → Fin E.size, K ![x, y] α * t ![x, y] α ∂μ ∂μ

/-- The kernel of the identity: the functional of the inverse pairing on the diagonal. -/
def diagonalIntegral (μ : Measure M) (c : M → Matrix (Fin E.size) (Fin E.size) ℝ) :
    Functional E 2 :=
  fun t => ∫ x, ∑ a, ∑ b, c x a b * t ![x, x] ![a, b] ∂μ

/-- The array `(x, y) ↦ u x ⊗ v y` of two maps to `ℝ^N`. -/
def pairKernel (u v : M → Fin E.size → ℝ) : Kernel E 2 :=
  fun x α => u (x 0) (α 0) * v (x 1) (α 1)

end

/-- A **gauge fixing operator** for a classical theory: a differential operator `Q^GF` of degree
`-1` with square zero, self adjoint for the pairing, such that `[Q, Q^GF]` is a generalised
Laplacian.

See more: costello-gwilliam-factorization-algebra p.12
Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Elliott–Williams–Yoo, Asymptotic freedom in the BV formalism, arXiv:1702.05973,
§2.3; Rabinovich, Factorization algebras for bulk-boundary systems, arXiv:2111.01757, Definition
4.3.1; Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533, 11.1.1) -/
structure GaugeFixing (T : ClassicalTheory n M) where
  /-- The operator. -/
  op : FieldOp T.bundle
  /-- It is a differential operator of degree `-1` on the fields. -/
  isFieldOperator : IsFieldOperator (-1) op
  /-- It squares to zero. -/
  op_op : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → op (op u) = 0
  /-- It is self adjoint for the pairing. -/
  pairing_op : ∀ (p : ℤ) (u v : M → Fin T.bundle.size → ℝ),
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v → HasCompactSupport v →
    (∀ x a, T.bundle.degree a ≠ p → u x a = 0) →
      pairingIntegral T.density T.pairing (op u) v =
        (-1 : ℝ) ^ p * pairingIntegral T.density T.pairing u (op v)
  /-- Its commutator with the differential is a generalised Laplacian. -/
  isGeneralisedLaplacian :
    IsGeneralisedLaplacian fun u => T.differential (op u) + op (T.differential u)

variable {T : ClassicalTheory n M} (G : GaugeFixing T)

/-- The generalised Laplacian `D = [Q, Q^GF]`. -/
def GaugeFixing.laplacian : FieldOp T.bundle :=
  fun u => T.differential (G.op u) + G.op (T.differential u)

/-- The differential `Q` has a formal transpose: it is skew for the pairing. -/
theorem ClassicalTheory.exists_isTranspose_differential (T : ClassicalTheory n M) :
    ∃ B, IsTranspose T.density T.differential B :=
  FurtherTheory.BV.exists_transpose_of_pairing T.toPairedBundle
    T.isEllipticComplex.isFieldOperator (fun p => -(-1 : ℝ) ^ p)
    fun p u v hu huc hv hvc h => by rw [T.pairing_differential p u v hu huc hv hvc h]; ring

/-- The gauge fixing operator `Q^GF` has a formal transpose: it is self adjoint for the pairing. -/
theorem GaugeFixing.exists_isTranspose_op (G : GaugeFixing T) :
    ∃ B, IsTranspose T.density G.op B :=
  FurtherTheory.BV.exists_transpose_of_pairing T.toPairedBundle G.isFieldOperator
    (fun p => (-1 : ℝ) ^ p) G.pairing_op

/-- The Laplacian `D = [Q, Q^GF]` has a formal transpose. -/
theorem GaugeFixing.exists_isTranspose_laplacian (G : GaugeFixing T) :
    ∃ B, IsTranspose T.density G.laplacian B := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have := T.isSmoothPositiveDensity.isLocallyFiniteMeasure
  obtain ⟨A', hA⟩ := T.exists_isTranspose_differential
  obtain ⟨B', hB⟩ := G.exists_isTranspose_op
  exact FurtherTheory.BV.exists_transpose_anticommutator
    T.isEllipticComplex.isFieldOperator.isDiffOp G.isFieldOperator.isDiffOp hA hB

/-- `Φ` is a **parametrix**: a symmetric distributional section of `E ⊠ E` of degree `1` with
proper support, killed by `Q ⊗ 1 + 1 ⊗ Q`, such that `(D ⊗ 1) Φ - K_id` is smooth.  An operator
acts on a distribution through its formal transpose, which `Q` and `D` have.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, parametrices) -/
structure IsParametrix (Φ : Functional T.bundle 2) : Prop where
  /-- It is a distribution. -/
  isDistribution : IsDistribution Φ
  /-- It is symmetric. -/
  isSymmetric : IsSymmetric Φ
  /-- As a section it has degree `1`, as a functional on arrays degree `-1`. -/
  isOfDegree : IsOfDegree Φ (-1)
  /-- Its support is proper. -/
  hasProperSupport : HasProperSupport Φ
  /-- It is closed. -/
  closed : ∀ t, IsTestKernel t →
    ∑ i, Φ (applyAt 1 (formalTranspose T.exists_isTranspose_differential).1 i t) = 0
  /-- It inverts `D` up to a smooth kernel. -/
  exists_smooth : ∃ k : Kernel T.bundle 2, IsSmoothKernel k ∧ ∀ t, IsTestKernel t →
    Φ (applyAt 0 (formalTranspose G.exists_isTranspose_laplacian).1 0 t) -
      diagonalIntegral T.density T.coevaluation t = kernelIntegral T.density k t

/-- The parametrices of a gauge fixing.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, parametrices) -/
abbrev Parametrix : Type u :=
  {Φ : Functional T.bundle 2 // IsParametrix G Φ}

variable {G}

/-- The **propagator** `P(Φ) = ½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF) Φ`, a distributional kernel.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, propagator of a parametrix)
Convention: an operator acts on a distribution through its formal transpose; for a gauge fixing on a manifold one exists and any two agree on smooth maps, so the choice is immaterial on test arrays, the only ones that count; the value on other arrays is unspecified. -/
def propagator (Φ : Parametrix G) : Functional T.bundle 2 :=
  fun t => (1 / 2 : ℝ) * ∑ i, Φ.1 (applyAt 1 (formalTranspose G.exists_isTranspose_op).1 i t)

/-- `P` is the smooth kernel of `P(Ψ) - P(Φ)`, the propagator from the scale `Φ` to `Ψ`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, renormalisation group flow)
Convention: the arguments are written (scale the flow starts from, scale it ends at), so the kernel is the propagator of the second minus that of the first; Costello and Gwilliam write the same kernel P(Φ) - P(Ψ) for the flow from Ψ to Φ. -/
def IsPropagatorDifference (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2) : Prop :=
  IsSmoothKernel P ∧ ∀ t, IsTestKernel t →
    propagator Ψ t - propagator Φ t = kernelIntegral T.density P t

/-- `K` is the smooth kernel `K_Φ = K_id - Q P(Φ)`, whose contraction gives the BV Laplacian and
the bracket at the scale `Φ`.

See more: costello-gwilliam-factorization-algebra p.12
See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, BV Laplacian of a parametrix) -/
def IsRegularisedKernel (Φ : Parametrix G) (K : Kernel T.bundle 2) : Prop :=
  IsSmoothKernel K ∧ ∀ t, IsTestKernel t →
    diagonalIntegral T.density T.coevaluation t -
        ∑ j, propagator Φ (applyAt 1 (formalTranspose T.exists_isTranspose_differential).1 j t) =
      kernelIntegral T.density K t

/-- The parametrix is **within** `W`: its support lies in `W`.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, sufficiently small parametrices) -/
def Parametrix.IsWithin (Φ : Parametrix G) (W : Set (Fin 2 → M)) : Prop :=
  distSupport Φ.1 ⊆ W

/-- A set of `k`-tuples of points is an **open neighbourhood of the diagonal**: it is open and
holds every constant tuple.

See more: standard notion (neighbourhood of the small diagonal in a power of a manifold) -/
def IsDiagonalNhd {k : ℕ} (W : Set (Fin k → M)) : Prop :=
  IsOpen W ∧ ∀ x : M, (fun _ => x) ∈ W

/-- A sequence of parametrices **tends to zero**: over each compact set the supports shrink to
the diagonal.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 2, the limit of small parametrices)
Convention: shrinking is asked over compacts, as on a noncompact M no sequence ends inside every neighbourhood of the diagonal. -/
def TendsToZero (Φ : ℕ → Parametrix G) : Prop :=
  ∀ W K, IsDiagonalNhd W → IsCompact K →
    ∀ᶠ j in atTop, distSupport (Φ j).1 ∩ {x | x 0 ∈ K} ⊆ W

/-- The **propagators tend to zero** as operators from test fields to smooth fields: for every
test field `u` the field that `P(Φ_j)` makes of `u` is smooth and tends to zero with all
derivatives, uniformly on compact sets.

See more: standard notion (strong convergence of operators from test fields to the Fréchet space of smooth fields)
Convention: the limit is pointwise in `u`, in the smooth topology. It does not follow from shrinking supports, which leave the smooth part of a parametrix free. -/
def PropagatorsTendToZero (Φ : ℕ → Parametrix G) : Prop :=
  ∀ u : M → Fin T.bundle.size → ℝ,
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u → HasCompactSupport u →
    ∃ v : ℕ → M → Fin T.bundle.size → ℝ,
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ (v j)) ∧
      (∀ j u', ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u' → HasCompactSupport u' →
        propagator (Φ j) (pairKernel u' u) = ∫ x, ∑ a, u' x a * v j x a ∂T.density) ∧
      ∀ (r : ℕ) (L : (M → Fin T.bundle.size → ℝ) → M → ℝ), IsDiffOpOfOrder (𝓡 n) r L →
        ∀ C : Set M, IsCompact C → TendstoUniformlyOn (fun j => L (v j)) 0 atTop C

end BVTheory
