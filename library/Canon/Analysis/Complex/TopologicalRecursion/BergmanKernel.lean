import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Analysis.Complex.TopologicalRecursion.PrimeForm
import Canon.Geometry.Manifold.RiemannSurface.Schottky
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `a` is a branch point of `f`: `f` is holomorphic at `a` and `df(a) = 0`, read in the chart at
`a`. Near a simple branch point the conjugate point `p̄` is `SimpleBranchChart.conj`.
See more: eynard-orantin-topological-recursion, §3.1.2, unnumbered, eq. (3-5).
Catalogue: qt-def-branch-point. -/
def IsBranchPoint (f : X → ℂ) (a : X) : Prop :=
  AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
    deriv (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) = 0

/-- The fibre of `f` over the finite value `x₀`: the points where `f` is holomorphic with value
`x₀` (the poles lie over `∞`).
See more: eynard-orantin-topological-recursion, §3.1.1, unnumbered, eq. (3-3).
Catalogue: qt-def-sheets-of-the-spectral-curve. -/
def xFibre (f : X → ℂ) (x₀ : ℂ) : Set X :=
  {p | AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ f p = x₀}

/-- A sheet structure of `f` with `n` sheets: over a dense open set of values `x₀`, continuous
branches `p_0(x₀), …, p_{n-1}(x₀)` enumerating the fibre of `f` over `x₀` without repetition.
See more: eynard-orantin-topological-recursion, §3.1.1, unnumbered, eq. (3-3).
Catalogue: qt-def-sheets-of-the-spectral-curve. -/
structure SheetLabelling (f : X → ℂ) (n : ℕ) where
  /-- The generic values. -/ domain : Set ℂ
  /-- They form an open set. -/ isOpen_domain : IsOpen domain
  /-- They are dense. -/ dense_domain : Dense domain
  /-- The sheets `p_i`. -/ sheet : Fin n → ℂ → X
  /-- Each sheet is continuous. -/ continuousOn_sheet : ∀ i, ContinuousOn (sheet i) domain
  /-- The sheets are distinct. -/
  injective_sheet : ∀ x₀ ∈ domain, Function.Injective fun i => sheet i x₀
  /-- The sheets exhaust the fibre. -/
  mem_xFibre_iff : ∀ x₀ ∈ domain, ∀ p, p ∈ xFibre f x₀ ↔ ∃ i, sheet i x₀ = p

/-- A classical spectral curve: a compact connected (Hausdorff, nonempty) Riemann surface `X`
with meromorphic `x, y` mapping `X` birationally onto an irreducible plane curve `E(x, y) = 0`,
every zero of `dx` simple, and near each branch point `a` of `x`, `y` behaves like a square root
of `x - x(a)`: `y` is holomorphic at `a` with `dy(a) ≠ 0`. Birationality is injectivity of
`p ↦ (x(p), y(p))` off a finite set.
Two other declarations carry a curve of the same source. `TopologicalRecursion.SpectralCurve`
(module `TopologicalRecursion.Basic`) is the input of the recursion: `x`, `y`, the branch points
with their square-root charts, and the kernel and the holomorphic forms stored against `dx`, on
any charted `X`, without the polynomial, compactness or cycles. `ExternalFieldModel.SpectralCurve`
is the leading-order curve of a matrix model with an external field: a compact connected surface
with `x`, `y` and a polynomial, without irreducibility and without a condition at the branch
points. This structure, with `IsBergmanKernel`, is the object as printed; no declaration says
that a curve of one of the three kinds comes from one of another kind.
See more: eynard-orantin-topological-recursion, §3, unnumbered, eq. (3-1)-(3-2).
Catalogue: qt-def-spectral-curve-2. -/
structure ClassicalSpectralCurve (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X] where
  /-- `x`. -/ x : X → ℂ
  /-- `y`. -/ y : X → ℂ
  /-- `x` is meromorphic. -/ meromorphicAt_x :
    ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `y` is meromorphic. -/ meromorphicAt_y :
    ∀ p, MeromorphicAt (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- The polynomial `E(x, y)`. -/ E : MvPolynomial (Fin 2) ℂ
  /-- `E` does not factorise. -/ irreducible_E : Irreducible E
  /-- `E(x(p), y(p)) = 0` wherever `x` and `y` are finite. -/ eval_E : ∀ p,
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
      AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
        MvPolynomial.eval ![x p, y p] E = 0
  /-- The branch points are simple zeros of `dx`. -/ simple_branchPoint : ∀ p, IsBranchPoint x p →
    deriv (deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm)) (extChartAt 𝓘(ℂ) p p) ≠ 0
  /-- `y` is holomorphic at the branch points. -/
  analyticAt_y_of_isBranchPoint : ∀ p, IsBranchPoint x p →
    AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `dy ≠ 0` at the branch points (`y - y(a) ~ c √(x - x(a))`, `c ≠ 0`). -/
  deriv_y_ne_zero_of_isBranchPoint : ∀ p, IsBranchPoint x p →
    deriv (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0
  /-- `(x, y)` is birational onto `E = 0`: injective off a finite set. -/
  exists_finite_injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (x p, y p)) sᶜ

/-- `B` is the Bergman kernel normalised on the cycles `A i`: for each `q`, `B(·, q)` is
holomorphic off `q`, `B(p, q) = dζ(p) dζ(q)/(ζ(p) - ζ(q))² + holomorphic` in the chart `ζ` at
`q` (a double pole without residue), and `∮_{A_i} B(·, q) = 0` for `q` off `A_i`.
This is the kernel of a `ClassicalSpectralCurve`, with `B` taken against the chart differentials.
The field `bergman` of `TopologicalRecursion.SpectralCurve` (module `TopologicalRecursion.Basic`)
is the kernel against `dx(p) dx(q)` and carries no cycles; no declaration passes from one to the
other.
See more: eynard-orantin-topological-recursion, §3.1.5, unnumbered, eq. (3-17)-(3-18).
Catalogue: qt-def-bergman-kernel. -/
def IsBergmanKernel {g : ℕ} (A : Fin g → ℝ → X) (B : X → X → ℂ) : Prop :=
  ∀ q, (∀ p, p ≠ q → AnalyticAt ℂ (chartCoeff (B · q) p) (extChartAt 𝓘(ℂ) p p)) ∧
    (∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) q q),
        chartCoeff (B · q) q z = ((z - extChartAt 𝓘(ℂ) q q) ^ 2)⁻¹ + h z) ∧
    ∀ i, q ∉ A i '' Set.Icc 0 1 → integralAlong (B · q) (A i) = 0

/-- The integral `∫_c η = Σ_γ c_γ ∫_γ η` of a one-form over a cycle `c` with complex coefficients.
See more: eynard-orantin-topological-recursion, §3.1.7, unnumbered, eq. (3-24).
Catalogue: qt-def-modified-cycles-with-parameter-kappa. -/
def integralAlongChain (η : X → ℂ) : ((ℝ → X) →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (integralAlong η)

variable {g : ℕ}

/-- The modified cycle `Ā_i = A_i - Σ_j κ_ij (B_j - Σ_l τ_jl A_l)`.
See more: eynard-orantin-topological-recursion, §3.1.7, unnumbered, eq. (3-24).
Catalogue: qt-def-modified-cycles-with-parameter-kappa. -/
def modifiedCycleA (A B : Fin g → ℝ → X) (τ κ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    (ℝ → X) →₀ ℂ :=
  Finsupp.single (A i) 1 -
    ∑ j, κ i j • (Finsupp.single (B j) 1 - ∑ l, τ j l • Finsupp.single (A l) 1)

/-- The modified cycle `B̄_i = B_i - Σ_j τ_ij A_j` (independent of `κ`).
See more: eynard-orantin-topological-recursion, §3.1.7, unnumbered, eq. (3-24).
Catalogue: qt-def-modified-cycles-with-parameter-kappa. -/
def modifiedCycleB (A B : Fin g → ℝ → X) (τ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    (ℝ → X) →₀ ℂ :=
  Finsupp.single (B i) 1 - ∑ j, τ i j • Finsupp.single (A j) 1

/-- The modified Bergman kernel `B̄(p, q) = B(p, q) + 2πi Σ_{i,j} du_i(p) κ_ij du_j(q)`.
See more: eynard-orantin-topological-recursion, §3.1.8, unnumbered, eq. (3-27).
Catalogue: qt-def-modified-bergmann-kernel. -/
def modifiedBergmanKernel (B : X → X → ℂ) (du : Fin g → X → ℂ)
    (κ : Matrix (Fin g) (Fin g) ℂ) (p q : X) : ℂ :=
  B p q + 2 * π * I * ∑ i, ∑ j, du i p * κ i j * du j q

/-- The modified third-kind differential `dS̄_{q₁,q₂}(p) = ∫_{q₂}^{q₁} B̄(p, q)`, along the path
`γ` from `q₂ = γ 0` to `q₁ = γ 1` (in the source, a path in the fundamental domain).
See more: eynard-orantin-topological-recursion, §3.1.10, unnumbered, eq. (3-31).
Catalogue: qt-def-modified-third-kind-differential. -/
def modifiedThirdKindDifferential (B : X → X → ℂ) (du : Fin g → X → ℂ)
    (κ : Matrix (Fin g) (Fin g) ℂ) (γ : ℝ → X) (p : X) : ℂ :=
  integralAlong (modifiedBergmanKernel B du κ p) γ

/-- The modified prime form `Ē(p, q) = E(p, q) exp(2πi u(p)ᵀ κ u(q))`.
It inherits the range of `primeForm`. At a zero of `dh_z` (`D.sqrtDh p = 0` or
`D.sqrtDh q = 0`) its value is `0`. There the source's prime form is finite and, for `p ≠ q`,
not zero (as the source states for the modified prime form, p. 16).
See more: eynard-orantin-topological-recursion, §3.1.9, unnumbered, eq. (3-30).
Catalogue: qt-def-modified-prime-form. -/
def PrimeFormData.modifiedPrimeForm [IsManifold 𝓘(ℂ) ω X] (D : PrimeFormData X g)
    (κ : Matrix (Fin g) (Fin g) ℂ) (p q : X) : ℂ :=
  D.primeForm p q * cexp (2 * π * I * ∑ i, ∑ j, D.abel p i * κ i j * D.abel q j)

/-- `g` normalised `A`-cycles of `X`: the loops `A_i` of a canonical system of loops `A_i, B_i`, for
which `A_i ∩ A_j = B_i ∩ B_j = 0` and `A_i ∩ B_j = δ_ij`, with holomorphic forms `du_i` that span
the holomorphic one-forms and satisfy `∮_{A_j} du_i = δ_ij`. So `g` is the genus. The system is a
geometric one, `RiemannSurface.IsCanonicalLoopSystem`: the loops are simple, and no two of the `A_i`
meet. `PrimeFormData` (module `TopologicalRecursion.PrimeForm`) has fields of the same names for its
`A`-cycles, but does not ask for a canonical system.
See more: eynard-orantin-topological-recursion, §3.1.3, unnumbered, eq. (3-6)-(3-7).
Catalogue: qt-def-bergman-kernel. -/
structure ANormalisedCycles (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (g : ℕ) where
  /-- The `A`-cycles. -/ cycleA : Fin g → ℝ → X
  /-- Each `A_i` is continuous. -/ continuous_cycleA : ∀ i, Continuous (cycleA i)
  /-- Each `A_i` is `C¹` on `[0, 1]` (`X` read as a real surface). -/ contMDiffOn_cycleA :
    ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (cycleA i) (Set.Icc 0 1)
  /-- Each `A_i` is closed on `[0, 1]`. -/ cycleA_zero : ∀ i, cycleA i 0 = cycleA i 1
  /-- With some `B_i` they are a canonical system of loops. -/ exists_cycleB :
    ∃ B : Fin g → ℝ → X, RiemannSurface.IsCanonicalLoopSystem cycleA B := by
      exact ⟨Fin.elim0, by constructor <;> exact fun i => i.elim0⟩
  /-- The forms `du_i`. -/ form : Fin g → X → ℂ
  /-- Each `du_i` is holomorphic. -/ isFirstKind_form : ∀ i, IsFirstKind (form i)
  /-- The `du_i` span the holomorphic one-forms (up to the junk values of `IsFirstKind` on a
  discrete set). -/ exists_eventuallyEq_sum_of_isFirstKind :
    ∀ η : X → ℂ, IsFirstKind η →
      ∃ c : Fin g → ℂ, ∀ᶠ p in Filter.codiscrete X, η p = ∑ i, c i * form i p
  /-- `∮_{A_j} du_i = δ_ij`. -/ integralAlong_cycleA :
    ∀ i j, integralAlong (form i) (cycleA j) = if i = j then 1 else 0

/-- A family of spectral curves `X v` over an open set of branch values `v ∈ ℂⁿ`: the curve at `v`
has branch points `a_i` (all simple, exactly the zeros of `dx`) with `x(a_i) = v_i`, their
square-root charts, and its Bergman kernel normalised on the cycles `A(v)` of a canonical system of
loops, eq. (3-6), depending holomorphically on `v`: read in the square-root charts `ζ` at `a_i`,
`B(v) - dζ dζ'/(ζ - ζ')²` is jointly analytic in `(v, ζ, ζ')` near each `(v₀, 0, 0)`.
The cycles are `ANormalisedCycles`, so `g` is the genus and no two of them cross; the kernel is
then symmetric at points off the cycles.
See more: eynard-orantin-topological-recursion, §3.1.11, unnumbered, eq. (3-39).
See more: eynard-orantin-topological-recursion, §3.1.5, unnumbered, eq. (3-17)-(3-18).
Catalogue: qt-def-bergman-tau-function. -/
structure BranchValueFamily (n g : ℕ) (X : (Fin n → ℂ) → Type*) [∀ v, TopologicalSpace (X v)]
    [∀ v, ChartedSpace ℂ (X v)] [∀ v, IsManifold 𝓘(ℂ) ω (X v)] [∀ v, T2Space (X v)]
    [∀ v, CompactSpace (X v)] [∀ v, ConnectedSpace (X v)] where
  /-- The branch values. -/ base : Set (Fin n → ℂ)
  /-- They form an open set. -/ isOpen_base : IsOpen base
  /-- The curve at `v`. -/ curve : ∀ v, ClassicalSpectralCurve (X v)
  /-- The normalised cycles `A_i` with their forms `du_i`. -/
  cycles : ∀ v, ANormalisedCycles (X v) g
  /-- The Bergman kernel. -/ bergman : ∀ v, X v → X v → ℂ
  /-- It is the Bergman kernel, normalised on the cycles `A_i`. -/
  isBergmanKernel : ∀ v ∈ base, IsBergmanKernel (cycles v).cycleA (bergman v)
  /-- The branch points `a_i`. -/ branchPoint : ∀ v, Fin n → X v
  /-- They are distinct. -/ injective_branchPoint : ∀ v ∈ base, Function.Injective (branchPoint v)
  /-- They are all the branch points. -/ isBranchPoint_iff : ∀ v ∈ base, ∀ p,
    IsBranchPoint (curve v).x p ↔ p ∈ Set.range (branchPoint v)
  /-- The chart `ζ` with `x = x(a_i) + ζ²`. -/
  branchChart : ∀ v i, SimpleBranchChart (curve v).x (branchPoint v i)
  /-- `x(a_i) = v_i`. -/ x_branchPoint : ∀ v ∈ base, ∀ i, (curve v).x (branchPoint v i) = v i
  /-- `B` depends holomorphically on `v`: its coefficient in the chart `ζ` at `a_i`, at
  `(ζ⁻¹(z), ζ⁻¹(w))`, minus `1/(z - w)²`, agrees off the diagonal with a function analytic in
  `(v, z, w)` at `(v₀, 0, 0)`. -/
  analyticAt_bergman : ∀ v₀ ∈ base, ∀ i, ∃ h : (Fin n → ℂ) × ℂ × ℂ → ℂ,
    AnalyticAt ℂ h (v₀, 0, 0) ∧ ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), u.2.1 ≠ u.2.2 →
      bergman u.1 ((branchChart u.1 i).chart.symm u.2.1) ((branchChart u.1 i).chart.symm u.2.2) *
          deriv (fun w => extChartAt 𝓘(ℂ) ((branchChart u.1 i).chart.symm u.2.1)
            ((branchChart u.1 i).chart.symm w)) u.2.1 *
          deriv (fun w => extChartAt 𝓘(ℂ) ((branchChart u.1 i).chart.symm u.2.2)
            ((branchChart u.1 i).chart.symm w)) u.2.2 =
        ((u.2.1 - u.2.2) ^ 2)⁻¹ + h u

namespace BranchValueFamily

variable {n : ℕ} {Y : (Fin n → ℂ) → Type*} [∀ v, TopologicalSpace (Y v)]
  [∀ v, ChartedSpace ℂ (Y v)] [∀ v, IsManifold 𝓘(ℂ) ω (Y v)] [∀ v, T2Space (Y v)]
  [∀ v, CompactSpace (Y v)] [∀ v, ConnectedSpace (Y v)] (F : BranchValueFamily n g Y)

/-- `Res_{p→a_i} B(p, p̄)/dx(p)` in the chart `ζ` at `a_i`: with `p = ζ⁻¹(z)`, `p̄ = ζ⁻¹(-z)`,
`B(p, p̄) = -b(z, -z) dz²` (`b` the coefficient in `ζ`) and `dx(p) = 2z dz`.
See more: eynard-orantin-topological-recursion, §3.1.11, unnumbered, eq. (3-39).
Catalogue: qt-def-bergman-tau-function. -/
def bergmanResidue (v : Fin n → ℂ) (i : Fin n) : ℂ :=
  let P := (F.branchChart v i).chart.symm
  let dP := fun w => deriv (fun w' => extChartAt 𝓘(ℂ) (P w) (P w')) w
  residue (fun z => -(F.bergman v (P z) (P (-z)) * dP z * dP (-z)) / (2 * z)) 0

/-- `τ` is a Bergman tau function: nonvanishing on the base, with
`∂ ln τ / ∂x(a_i) = Res_{p→a_i} B(p, p̄)/dx(p)`, i.e. `∂_i τ = τ · Res`.
See more: eynard-orantin-topological-recursion, §3.1.11, unnumbered, eq. (3-39).
Catalogue: qt-def-bergman-tau-function. -/
def IsBergmanTau (τ : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ v ∈ F.base, τ v ≠ 0 ∧
    ∀ i, HasDerivAt (fun s => τ (Function.update v i s)) (τ v * F.bergmanResidue v i) (v i)

end BranchValueFamily

end TopologicalRecursion
