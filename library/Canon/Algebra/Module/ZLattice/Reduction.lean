import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.PFun
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

open scoped RealInnerProductSpace

noncomputable section

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

/-- The Gram–Schmidt coefficients `μᵢⱼ = (bᵢ, b*ⱼ)/(b*ⱼ, b*ⱼ)` of a family `b` in a real inner
product space, `b*ⱼ = gramSchmidt ℝ b j`, so that `bᵢ = b*ᵢ + Σ_{j<i} μᵢⱼ b*ⱼ`. Defined for all
`i, j`: `μᵢⱼ = 0` for `i < j` and `μᵢᵢ = 1` when `b*ᵢ ≠ 0`; the junk value for `b*ⱼ = 0`
(dependent families only) is `0`. The source works in `ℝⁿ` with `1 ≤ j < i ≤ n`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), equations (1.2)-(1.3), p. 516.
Catalogue: nt-con-gram-schmidt-process. -/
def gramSchmidtCoeff (b : ι → E) (i j : ι) : ℝ :=
  ⟪b i, gramSchmidt ℝ b j⟫ / ‖gramSchmidt ℝ b j‖ ^ 2

end InnerProductSpace

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `b` in a real inner product space is an LLL-reduced basis with parameter `δ`: it is
linearly independent (a basis of the lattice it spans), `|μᵢⱼ| ≤ 1/2` for `j < i` (1.4), and the
Lovász condition `|b*ᵢ + μᵢ,ᵢ₋₁ b*ᵢ₋₁|² ≥ δ |b*ᵢ₋₁|²` holds (1.5). The source's notion is
`δ = 3/4`; it allows any fixed `1/4 < δ < 1`, so `δ` is a parameter. Linear independence is part
of the notion: the dependent family `(0, v)` satisfies (1.4)–(1.5) with junk values.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), equations (1.4)-(1.5), pp. 516-517.
Catalogue: nt-def-lll-reduced-basis. -/
def IsLLLReduced {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (δ : ℝ) (b : ι → E) : Prop :=
  LinearIndependent ℝ b ∧ (∀ i j, j < i → |gramSchmidtCoeff b i j| ≤ 1 / 2) ∧
    ∀ i j, j ⋖ i → δ * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
      ‖gramSchmidt ℝ b i + gramSchmidtCoeff b i j • gramSchmidt ℝ b j‖ ^ 2

variable {n : ℕ}

/-- The Gram determinant `dᵢ = det((bⱼ, bₗ))_{j, l < i}` of the first `i` vectors of a family
`b₁, …, bₙ`; `d₀ = 1` (empty determinant), and for `i ≥ n` it is `dₙ`, which for a lattice basis
is `d(L)²`. For independent `b`, `dᵢ = ∏_{j ≤ i} |b*ⱼ|²`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), equations (1.23)-(1.25), p. 521.
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
def gramDet (b : Fin n → E) (i : ℕ) : ℝ :=
  (Matrix.gram ℝ fun j : {j : Fin n // (j : ℕ) < i} ↦ b j).det

/-- The product `D = ∏_{i=1}^{n-1} dᵢ` of the Gram determinants of a family `b₁, …, bₙ`, the
quantity that decreases by a factor `< 3/4` at each exchange step of the LLL algorithm.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), equations (1.23)-(1.25), p. 521.
Catalogue: nt-con-gram-determinant-sequence-d-i-and-the-product-d. -/
def gramDetProd (b : Fin n → E) : ℝ :=
  ∏ i ∈ Finset.Ioo 0 n, gramDet b i

namespace LLL

/-- The size-reduction step (*) of the LLL algorithm: if `|μₖₗ| > 1/2`, replace `bₖ` by
`bₖ - r bₗ` with `r` the integer nearest to `μₖₗ` (Mathlib's `round`, ties upwards); otherwise
leave `b` unchanged.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), §1, (1.15)-(1.22) and Fig. 1, pp. 518-521.
Catalogue: nt-con-lll-algorithm. -/
def sizeReduceStep (b : Fin n → E) (k l : Fin n) : Fin n → E :=
  if 1 / 2 < |gramSchmidtCoeff b k l| then
    Function.update b k (b k - (round (gramSchmidtCoeff b k l) : ℝ) • b l)
  else b

/-- Size reduction of `bₖ` against `b_{m-1}, b_{m-2}, …, b₀`, in this order (the step (*) for
`l = m - 1, …, 0`, recomputing `μ` after each step). With `m = k` this makes `|μₖⱼ| ≤ 1/2` for
all `j < k`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), §1, (1.15)-(1.22) and Fig. 1, pp. 518-521.
Catalogue: nt-con-lll-algorithm. -/
def sizeReduce (k : Fin n) : ℕ → (Fin n → E) → Fin n → E
  | 0, b => b
  | m + 1, b => sizeReduce k m (if h : m < n then sizeReduceStep b k ⟨m, h⟩ else b)

/-- One step of the LLL algorithm on a state `(b, k)`, where `k` is the source's current index
minus one. If `k ≥ n` the state is final. If `k = 0` (source `k = 1`), `k` becomes `1`. Otherwise
`bₖ` is size-reduced against `bₖ₋₁`; then if the Lovász condition with constant `δ` fails at `k`
(Case 1), `bₖ₋₁` and `bₖ` are exchanged and `k` decreases by `1`; else (Case 2) `bₖ` is
size-reduced against `bₖ₋₁, …, b₀` and `k` increases by `1`. The Gram–Schmidt data are
recomputed from `b` rather than updated by the source's formulas; the source takes `δ = 3/4`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), §1, (1.15)-(1.22) and Fig. 1, pp. 518-521.
Catalogue: nt-con-lll-algorithm. -/
def step (δ : ℝ) (s : (Fin n → E) × ℕ) : (Fin n → E) × ℕ :=
  if hk : s.2 < n then
    if s.2 = 0 then (s.1, 1) else
      let k : Fin n := ⟨s.2, hk⟩
      let l : Fin n := ⟨s.2 - 1, by omega⟩
      let b := sizeReduceStep s.1 k l
      if ‖gramSchmidt ℝ b k + gramSchmidtCoeff b k l • gramSchmidt ℝ b l‖ ^ (2 : ℕ) <
          δ * ‖gramSchmidt ℝ b l‖ ^ (2 : ℕ) then (b ∘ Equiv.swap l k, s.2 - 1)
      else (sizeReduce k k b, s.2 + 1)
  else s

/-- The LLL basis reduction algorithm with constant `δ`, as a `Part`-valued function: starting from
`(b, 1)` (the source's `k = 2`), iterate `LLL.step δ` until `k ≥ n` (the source's `k = n + 1`)
and return the current basis; undefined if this never happens. For `n ≤ 1` it returns `b`.
See more: Lenstra–Lenstra–Lovász 1982 (lll-1982), §1, (1.15)-(1.22) and Fig. 1, pp. 518-521.
Catalogue: nt-con-lll-algorithm. -/
def reduce (δ : ℝ) (b : Fin n → E) : Part (Fin n → E) :=
  PFun.fix (fun s : (Fin n → E) × ℕ ↦
    Part.some (if n ≤ s.2 then Sum.inl s.1 else Sum.inr (step δ s))) (b, 1)

end LLL

namespace LinearMap

variable {L : Type*} [AddCommGroup L]

/-- A `ℤ`-bilinear map `B : L × L → ℝ` on an abelian group `L` is a Euclidean structure: it is
symmetric and its extension to `L ⊗ ℝ` is positive definite, i.e. the Gram matrix
`(B(vᵢ, vⱼ))` of every `ℤ`-linearly independent finite family is positive definite. For `L`
finitely generated free (the source's setting) this is positive definiteness on `L ⊗ ℝ`;
positivity of `B(x, x)` on `L ∖ 0` alone is weaker. On `L = 0` the zero form qualifies.
See more: Lenstra, Algorithms in algebraic number theory (lenstra-algorithms-ant-bams), §2.6,
unnumbered.
Catalogue: nt-con-euclidean-structure-on-a-lattice-induced-by-a-symmetric-bili. -/
def IsEuclideanStructure (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∀ (m : ℕ) (v : Fin m → L), LinearIndependent ℤ v →
    (Matrix.of fun i j ↦ B (v i) (v j)).PosDef

/-- A `ℤ`-basis `b₁, …, bₙ` of `L` is reduced for the Euclidean structure `B`, in the sense of
Lenstra–Lenstra–Lovász with constant `δ`: some isometric embedding `φ : (L, B) → ℝⁿ` carries
`b` to an LLL-reduced family. The Gram–Schmidt data of `φ ∘ b` depend only on the Gram matrix
of `b`, so any isometric embedding gives the same answer; there is one iff `B` is Euclidean.
See more: Lenstra, Algorithms in algebraic number theory (lenstra-algorithms-ant-bams), §2.6,
unnumbered.
Catalogue: nt-def-reduced-basis-lattice-basis-reduction. -/
def IsReducedBasis (B : L →ₗ[ℤ] L →ₗ[ℤ] ℝ) (δ : ℝ) (b : Module.Basis (Fin n) ℤ L) : Prop :=
  ∃ φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin n), (∀ x y, ⟪φ x, φ y⟫ = B x y) ∧ IsLLLReduced δ (φ ∘ b)

end LinearMap

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The canonical Euclidean structure on a number field `K`: the symmetric `ℤ`-bilinear form
`(x, y) = Σ_σ Re(σ(x) · conj σ(y))`, `σ` over all field homomorphisms `K → ℂ`, so that
`(x, x) = Σ_σ |σx|² = T₂(x)`. Complex embeddings are counted individually (each conjugate pair
twice as a place); it restricts to a Euclidean structure on every finitely generated subgroup.
See more: Lenstra, Algorithms in algebraic number theory (lenstra-algorithms-ant-bams), §2.6,
unnumbered.
Catalogue: nt-con-t2-norm-canonical-embedding-euclidean-structure. -/
def t2Form : K →ₗ[ℤ] K →ₗ[ℤ] ℝ :=
  LinearMap.mk₂ ℤ (fun x y ↦ ∑ σ : K →+* ℂ, (σ x * (starRingEnd ℂ) (σ y)).re)
    (fun _ _ _ ↦ by simp only [map_add, add_mul, Complex.add_re, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_zsmul, smul_mul_assoc, Complex.smul_re, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, Complex.add_re, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_zsmul, mul_smul_comm, Complex.smul_re, Finset.smul_sum])

end NumberField
