import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Topological recursion

The recursion of Eynard and Orantin takes a spectral curve, a surface with two functions `x` and `y`
and a kernel, and gives its correlation functions and free energies by residues at the branch points
of `x`.

## Main definitions

* `TopologicalRecursion.SpectralCurve`
* `TopologicalRecursion.SpectralCurve.correlator`: the correlation functions.
* `TopologicalRecursion.SpectralCurve.freeEnergy`: the free energies.
* `TopologicalRecursion.SpectralCurve.logTauFunction`: the logarithm of the τ-function.
-/

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

/-- `p_K = (p_{i₁}, …, p_{i_k})`, the points of `p` indexed by `K = {i₁ < ⋯ < i_k}`, in order.
See more: eynard-orantin-topological-recursion, Eq. (4-5), unnumbered notation.
Catalogue: qt-not-notation-for-a-subset-of-marked-points. -/
def Finset.subtuple {α : Type*} {n : ℕ} (K : Finset (Fin n)) (p : Fin n → α) : Fin K.card → α :=
  p ∘ K.orderEmbOfFin rfl

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A simple branch point `b` of `f : X → ℂ` with its square-root coordinate: a holomorphic
chart `ζ` with `ζ(b) = 0`, target stable under `z ↦ -z`, and `f = f(b) + ζ²` on its source.
See more: eynard-orantin-topological-recursion, §C.1, p. 79, prose preceding Eq. (C-1).
Catalogue: qt-con-y-sheet-conjugate-point. -/
structure SimpleBranchChart (f : X → ℂ) (b : X) where
  /-- The coordinate `ζ`. -/ chart : OpenPartialHomeomorph X ℂ
  /-- `ζ` is a holomorphic chart. -/ mem_maximalAtlas : chart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  /-- `b` lies in the chart. -/ mem_source : b ∈ chart.source
  /-- `ζ(b) = 0`. -/ map_base : chart b = 0
  /-- The target is symmetric. -/ neg_mem_target : ∀ z ∈ chart.target, -z ∈ chart.target
  /-- `f = f(b) + ζ²`. -/ eq_sq : ∀ q ∈ chart.source, f q = f b + chart q ^ 2

/-- The conjugate point: the other point near `b` with the same value of `f`, `ζ(q̃) = -ζ(q)`.
For `f = y` this is `q̃`; for `f = x` it is `q̄`.
See more: eynard-orantin-topological-recursion, §C.1, p. 79, prose preceding Eq. (C-1).
Catalogue: qt-con-y-sheet-conjugate-point. -/
def SimpleBranchChart.conj {f : X → ℂ} {b : X} (C : SimpleBranchChart f b) (q : X) : X :=
  C.chart.symm (-C.chart q)

/-- The input of the recursion: a curve with a kernel. The functions `x, y` are meromorphic on `X`;
the branch points `a_i` are exactly the zeros of `dx`, each simple, with its square-root chart
`z_i`; `y` is holomorphic at each `a_i` with `y'(a_i) ≠ 0`; `B` is a symmetric bidifferential with
the double pole of (3-18) on the diagonal and no other pole; the `du_j` are holomorphic one-forms;
`Φ` is a primitive of `y dx` near each `a_i`. `B` and `du_j` are stored as their coefficients
against `dx(p) dx(q)` and `dx(p)`. All conditions are local.

At a branch point `y` is regular (`analyticAt_y_branchPoint`, `deriv_y_branchPoint_ne_zero`): it is
analytic in the coordinate `z_i = √(x − x(a_i))`, with non-zero derivative at `z_i = 0`. That
derivative is the `y'(a_i)` of (4-12), whose logarithm `F^{(1)}` takes. So no branch point is a pole
of `y`, and the case of such a pole in the source's list of the poles of `y dx` (§3.4.2, p. 19) does
not occur here (see `SpectralCurve.PoleLocalParameter`).

The conditions on the kernel (`bergman_diag`, `bergman_offDiag`) are read in the charts at two
points (`extChartAt`, coordinates `z, w`): the coefficient of `B` against `dz dw`, which is
`bergman · x'(z) · x'(w)`, is `1/(z − w)² + h(z, w)` near a point of the diagonal and `h(z, w)` near
a point off the diagonal, for a function `h` that is analytic at that point.
* The value of `bergman`, the coefficient of `B` against `dx(p) dx(q)`, has no meaning where `dx`
  vanishes or `x` has a pole. There `deriv (x ∘ ζ.symm)` is `0`, and nothing is asked; the values
  elsewhere determine `B` through the analytic `h`. The residues of the recursion are taken on
  circles that avoid the exceptional lines, and its integral meets them in a null set.
* `h` is analytic in the two variables jointly, because the recursion reads `B` at two arguments
  that tend together to a branch point (`B(q, q̄)`).
* One chart at each point is enough: under a holomorphic change of coordinate `dz dw/(z − w)²`
  changes by an analytic term.

The number `genus` is that of the forms `du_j`; their independence and normalisation (3-7) are not
conditions of this structure, and neither are the vanishing of the `A`-periods of `B`, the
compactness of `X` and a polynomial equation between `x` and `y`. The curve with all of these is
`ClassicalSpectralCurve` with `IsBergmanKernel`. The structure `ExternalFieldModel.SpectralCurve` is
the leading-order curve of a matrix model with an external field.
See more: eynard-orantin-topological-recursion, §3, Eq. (3-1)-(3-2), p. 11; §3.1.5,
Eq. (3-17)-(3-18), p. 14; Eq. (3-7), p. 13; the recursion on it is Definition 4.2, p. 21.
Catalogue: qt-def-eynard-orantin-topological-recursion. -/
structure SpectralCurve (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (ι : Type*) where
  /-- `x`. -/ x : X → ℂ
  /-- `y`. -/ y : X → ℂ
  /-- `x` is meromorphic. -/ meromorphicAt_x :
    ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `y` is meromorphic. -/ meromorphicAt_y :
    ∀ p, MeromorphicAt (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- The branch points `a_i`. -/ branchPoint : ι → X
  /-- They are distinct. -/ branchPoint_injective : Function.Injective branchPoint
  /-- They are the zeros of `dx`. -/ mem_range_branchPoint : ∀ p, p ∈ Set.range branchPoint ↔
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0
  /-- The square-root chart `z_i = √(x - x(a_i))`. -/
  branchChart : ∀ i, SimpleBranchChart x (branchPoint i)
  /-- `y` is holomorphic at `a_i`, in the coordinate `z_i`. -/
  analyticAt_y_branchPoint : ∀ i, AnalyticAt ℂ (y ∘ (branchChart i).chart.symm) 0
  /-- `y'(a_i) = dy/dz_i (a_i) ≠ 0`: near `a_i`, `y` behaves like a square root of `x - x(a_i)`. -/
  deriv_y_branchPoint_ne_zero : ∀ i, deriv (y ∘ (branchChart i).chart.symm) 0 ≠ 0
  /-- `B(p, q) / dx(p) dx(q)`. -/ bergman : X → X → ℂ
  /-- `B` is symmetric. -/ bergman_symm : ∀ p q, bergman p q = bergman q p
  /-- On the diagonal `B = dz dw/(z - w)² + finite`: a double pole without residue, (3-18). -/
  bergman_diag : ∀ q, ∃ h : ℂ × ℂ → ℂ,
    AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            bergman ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u
  /-- Off the diagonal `B` has no pole. -/
  bergman_offDiag : ∀ p q, p ≠ q → ∃ h : ℂ × ℂ → ℂ,
    AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            bergman ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u
  /-- The number of the forms `du_j`. -/ genus : ℕ
  /-- `du_j / dx`. -/ holomorphicForm : Fin genus → X → ℂ
  /-- Each `du_j` is holomorphic. -/
  holomorphicForm_analytic : ∀ j p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p) ∧
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) z ≠ 0 →
      holomorphicForm j ((extChartAt 𝓘(ℂ) p).symm z) * deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) z =
        h z
  /-- `Φ`, a primitive of `y dx`. -/ primitive : X → ℂ
  /-- `dΦ = y dx` near each branch point. -/ hasDerivAt_primitive : ∀ i, ∀ᶠ z in 𝓝[≠] 0,
    HasDerivAt (primitive ∘ (branchChart i).chart.symm)
      (y ((branchChart i).chart.symm z) * (2 * z)) z

/-- `Res_{z→z₀} f(z) dz := lim_{r→0⁺} (2πi)⁻¹ ∮_{|z-z₀|=r} f`.
See more: eynard-orantin-topological-recursion, Definition 4.2.
Catalogue: qt-def-eynard-orantin-topological-recursion. -/
def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => (2 * π * I)⁻¹ * circleIntegral f z₀ r

namespace SpectralCurve

variable [IsManifold 𝓘(ℂ) ω X] {ι : Type*} [Fintype ι] (S : SpectralCurve X ι)

/-- The modified Bergman kernel `B_κ(p,q) = B(p,q) + 2πi Σ_{i,j} du_i(p) κ_ij du_j(q)`.
See more: eynard-orantin-topological-recursion, Definition 4.2.
Catalogue: qt-def-eynard-orantin-topological-recursion. -/
def modifiedBergman (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (p q : X) : ℂ :=
  S.bergman p q + 2 * π * I * ∑ i, ∑ j, S.holomorphicForm i p * κ i j * S.holomorphicForm j q

/-- `ω_i(q) = (y(q) - y(q̄)) dx(q)` at the branch point `a_i`, at `q = z_i⁻¹(z)`, against `dz`.
See more: eynard-orantin-topological-recursion, Definition 4.1, Eq. (4-1), p. 20.
See more: eynard-orantin-topological-recursion, Appendix A, footnote 10.
Catalogue: qt-not-indexed-notation-for-branch-point-dependent-kernels. -/
def vertex (i : ι) (z : ℂ) : ℂ :=
  (S.y ((S.branchChart i).chart.symm z) - S.y ((S.branchChart i).chart.symm (-z))) * (2 * z)

/-- `dE_{i,q}(p) = ½ ∫_{q}^{q̄} B_κ(ξ, p)`, from `q = z_i⁻¹(z)` to `q̄` along the segment
`z_i(ξ) = s z`, `s` from `1` to `-1`, against `dx(p)`: `-z² ∫_{-1}^{1} s B_κ(z_i⁻¹(s z), p) ds`.
The integral runs from `q` to `q̄` (footnote 3 to Eq. (4-3)); on `x = p²`, `B = dp dq/(p-q)²` this
gives `dE_q(p) = q dp/(q² - p²)`, as in Eq. (10-87) and (10-108).
See more: eynard-orantin-topological-recursion, Definition 4.1, Eq. (4-3), p. 20.
See more: eynard-orantin-topological-recursion, Appendix A, footnote 10.
Catalogue: qt-not-indexed-notation-for-branch-point-dependent-kernels. -/
def arrowPropagator (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (i : ι) (z : ℂ) (p : X) : ℂ :=
  -(z ^ 2 *
    ∫ s in (-1 : ℝ)..1, (s : ℂ) * S.modifiedBergman κ ((S.branchChart i).chart.symm (s * z)) p)

/-- The correlation function `W_{k+1}^{(g)}(p₀, p_K)` against `dx(p₀) ⋯ dx(p_k)`: `W_1^{(0)} = 0`,
`W_2^{(0)} = B_κ`, and `W_{k+1}^{(g)}(p, p_K) = Σ_i Res_{q→a_i} dE_{i,q}(p)/ω_i(q) [Σ'_{m,J}
W^{(m)}(q, p_J) W^{(g-m)}(q̄, p_{K∖J}) + W_{k+2}^{(g-1)}(q, q̄, p_K)]`, where
`dE_{i,q}(p) = ½ ∫_{q}^{q̄} B_κ(ξ, p)` runs from `q` to `q̄` (`arrowPropagator`). `Σ'` omits the
two terms containing `W_1^{(0)} = 0`.
See more: eynard-orantin-topological-recursion, Definition 4.2.
Catalogue: qt-def-eynard-orantin-topological-recursion. -/
def correlator (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) : (g k : ℕ) → (Fin (k + 1) → X) → ℂ
  | 0, 0, _ => 0
  | 0, 1, p => S.modifiedBergman κ (p 0) (p 1)
  | g, k, p => ∑ i, residue (fun z =>
      S.arrowPropagator κ i z (p 0) * (2 * z) ^ 2 / S.vertex i z *
        ((∑ m : Fin (g + 1), ∑ J : Finset (Fin k),
          if h : (m.1 = 0 ∧ J.card = 0) ∨ (m.1 = g ∧ J.card = k) then 0 else
            correlator κ m J.card
                (Fin.cons ((S.branchChart i).chart.symm z) (J.subtuple (Fin.tail p))) *
              correlator κ (g - m) Jᶜ.card
                (Fin.cons ((S.branchChart i).chart.symm (-z)) (Jᶜ.subtuple (Fin.tail p)))) +
          if hg : g = 0 then 0 else
            correlator κ (g - 1) (k + 1) (Fin.cons ((S.branchChart i).chart.symm z)
              (Fin.cons ((S.branchChart i).chart.symm (-z)) (Fin.tail p))))) 0
termination_by g k _ => 2 * g + k
decreasing_by
  all_goals first
    | omega
    | (have := m.isLt; have := J.card_le_univ; simp only [Fintype.card_fin] at *; omega)
    | (have := m.isLt; have := J.card_le_univ; rw [Finset.card_compl]
       simp only [Fintype.card_fin] at *; omega)

/-- `F^{(g)}` for `g ≥ 2`: `(2 - 2g)⁻¹ Σ_i Res_{q→a_i} Φ(q) W_1^{(g)}(q)`.
See more: eynard-orantin-topological-recursion, Definition 4.3.
Catalogue: qt-def-free-energy-of-the-topological-recursion. -/
def freeEnergyResidue (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (g : ℕ) : ℂ :=
  (2 - 2 * g : ℂ)⁻¹ * ∑ i, residue (fun z => S.primitive ((S.branchChart i).chart.symm z) *
    S.correlator κ g 0 (fun _ => (S.branchChart i).chart.symm z) * (2 * z)) 0

/-- `F^{(1)} = -½ ln τ_{Bx} - (1/24) ln Π_i y'(a_i) - ln det κ`, `y'(a_i) = dy/dz_i (a_i)`; the
Bergman τ-function `τB` is an argument (defined only up to a constant).
See more: eynard-orantin-topological-recursion, Definition 4.3.
Catalogue: qt-def-free-energy-of-the-topological-recursion. -/
def freeEnergyOne (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (τB : ℂ) : ℂ :=
  -(1 / 2) * log τB - (1 / 24) * log (∏ i, deriv (S.y ∘ (S.branchChart i).chart.symm) 0) -
    log κ.det

/-- The free energies `F^{(g)}`: `F₀` at `g = 0`, `F^{(1)}`, and the residue formula for `g ≥ 2`. `F₀` is an argument, as `τB` is for the Bergman τ-function.
See more: eynard-orantin-topological-recursion, Definition 4.3.
Catalogue: qt-def-free-energy-of-the-topological-recursion. -/
def freeEnergy (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (τB F₀ : ℂ) : ℕ → ℂ
  | 0 => F₀
  | 1 => S.freeEnergyOne κ τB
  | g + 2 => S.freeEnergyResidue κ (g + 2)

/-- `W_0^{(g)} := -F^{(g)}`, set only for `g ≥ 2`.
See more: eynard-orantin-topological-recursion, p. 24, prose (remark following Theorem 4.7).
Catalogue: qt-def-zero-point-correlation-function-identified-with-the-free-ene. -/
def zeroPointCorrelator (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (g : ℕ) (_ : 2 ≤ g) : ℂ :=
  -S.freeEnergyResidue κ g

/-- `ln Z_N(E) = -Σ_g N^{2-2g} F^{(g)}`, a Laurent series in `u = N⁻²`; `u^{g-1}` has coefficient
`-F^{(g)}`. `F₀` is `F^{(0)}`, an argument as in `freeEnergy`.
See more: eynard-orantin-topological-recursion, Definition 4.4.
Catalogue: qt-def-tau-function-topological-recursion. -/
def logTauFunction (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (τB F₀ : ℂ) : HahnSeries ℤ ℂ :=
  HahnSeries.single (-1 : ℤ) (-1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (S.freeEnergy κ τB F₀))

/-- The unmodified correlation functions `W̄_{k+1}^{(g)} = W_{k+1}^{(g)}|_{κ=0}`.
The print marks the unmodified quantities with an underline (Eq. (4-15), p. 22: `W_k^{(g)}`
underlined `:= W_k^{(g)}|_{κ=0}`); the overbar of this docstring and of `unmodifiedFreeEnergy`
stands for that underline, not for the conjugate point `q̄` of Definition 4.1.
See more: eynard-orantin-topological-recursion, §4.2.4, unnumbered (Eq. 4-15 through 4-18).
Catalogue: qt-def-unmodified-0-correlation-functions-and-free-energies. -/
def unmodifiedCorrelator : (g k : ℕ) → (Fin (k + 1) → X) → ℂ := S.correlator 0

/-- The unmodified free energies: `Fbar₀` at `g = 0`, `F̄^{(1)}` without `ln det κ`, and
`F̄^{(g)} = F^{(g)}|_{κ=0}` for `g ≥ 2`.
See more: eynard-orantin-topological-recursion, §4.2.4, unnumbered (Eq. 4-15 through 4-18).
Catalogue: qt-def-unmodified-0-correlation-functions-and-free-energies. -/
def unmodifiedFreeEnergy (τB Fbar₀ : ℂ) : ℕ → ℂ
  | 0 => Fbar₀
  | 1 => -(1 / 2) * log τB - (1 / 24) * log (∏ i, deriv (S.y ∘ (S.branchChart i).chart.symm) 0)
  | g + 2 => S.freeEnergyResidue 0 (g + 2)

end SpectralCurve

/-- `γ_{α,β} = E(α,β) E(o,o') / (E(α,o') E(β,o))` (`α ≠ β`) for a prime form `E` in a fixed
coordinate and reference points `o, o'`; the half-form factors cancel.
See more: eynard-orantin-topological-recursion, Remark 5.1 (Eq. 5-52)-(5-53).
Catalogue: qt-not-the-quantity. -/
def primeFormGamma {Y : Type*} (E : Y → Y → ℂ) (o o' α β : Y) : ℂ :=
  E α β * E o o' / (E α o' * E β o)

end TopologicalRecursion
