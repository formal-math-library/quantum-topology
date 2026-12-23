import Canon.Probability.RandomMatrix.TwoMatrixModel.FreeEnergy
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Complex Filter Topology Manifold Asymptotics
open scoped ContDiff Real

namespace RandomMatrix

/-- `E_1MM(x, y) = D(x)² (y² - V'(x)²/4 + P(x))` for `V' = numer / denom`, `D = denom` and
`Q = D P`: `D(x)² y² - numer(x)²/4 + D(x) Q(x)`.
See more: eynard-orantin-topological-recursion, §10.1.2, unnumbered, eq. 10-10 - 10-12.
Catalogue: qt-def-classical-spectral-curve. -/
def oneMatrixSpectralPolynomial (numer denom Q : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (MvPolynomial.X 0) denom ^ 2 * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C (1 / 4) * Polynomial.aeval (MvPolynomial.X 0) numer ^ 2 +
    Polynomial.aeval (MvPolynomial.X 0) denom * Polynomial.aeval (MvPolynomial.X 0) Q

/-- The classical spectral curve of the formal 1-matrix model with semiclassical `V' = numer/denom`,
`D V' = Π_i (x - X_i)` with distinct zeros, at filling fractions `ε_i`. It is a compact Riemann
surface `X` with `(x, y)` birational onto `E_1MM = 0`, where `D ≠ 0` and `deg (D P) ≤ d - 1`.

The filling fraction `ε_i = (2πi)⁻¹ ∮_{A_i} y dx` is the integral around the cut that opens at the
zero `X_i` of `V'`. The cycle `A_i` is the loop that lies over a circle with centre `X_i`, run once,
on the sheet on which `y` is nearer to `V'/2` than to `-V'/2`. The circles bound disjoint discs
without poles of `V'`. As the model is formal, only curves near the curve `y² = V'²/4`, with the
filling fractions `0`, are meant: those for which there are such circles. On the sheet near `V'/2`
the circle is run clockwise, because `V'/2 - y = ε_i/(x - X_i) + ⋯` there.
See more: eynard-orantin-topological-recursion, §10.1.2, unnumbered, eq. 10-10 - 10-12.
Catalogue: qt-def-classical-spectral-curve. -/
structure OneMatrixSpectralCurve (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] where
  /-- `D V'`. -/ numer : Polynomial ℂ
  /-- `D`. -/ denom : Polynomial ℂ
  /-- `V'` is a rational function. -/ denom_ne_zero : denom ≠ 0
  /-- `d = deg (D V')`. -/ d : ℕ
  /-- The zeros `X_i` of `V'`. -/ saddle : Fin d → ℂ
  /-- `D V' = Π_i (x - X_i)`. -/ numer_eq : numer = ∏ i, (Polynomial.X - Polynomial.C (saddle i))
  /-- The filling fractions `ε_i`. -/ filling : Fin d → ℂ
  /-- `Q = D P`. -/ Q : Polynomial ℂ
  /-- `deg (D P) ≤ d - 1`. -/ degree_Q_lt : Q.degree < d
  /-- `x`. -/ x : X → ℂ
  /-- `y`. -/ y : X → ℂ
  /-- `x` is meromorphic. -/ meromorphicAt_x :
    ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `y` is meromorphic. -/ meromorphicAt_y :
    ∀ p, MeromorphicAt (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- Finite points lie on `E_1MM = 0`. -/ eval_E : ∀ p,
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
      AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
        MvPolynomial.eval ![x p, y p] (oneMatrixSpectralPolynomial numer denom Q) = 0
  /-- Every point of `E_1MM = 0` is hit by a finite point. -/ exists_eq : ∀ a b : ℂ,
    MvPolynomial.eval ![a, b] (oneMatrixSpectralPolynomial numer denom Q) = 0 → ∃ p,
      AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
        AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ x p = a ∧ y p = b
  /-- `(x, y)` is injective off a finite set. -/
  exists_finite_injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (x p, y p)) sᶜ
  /-- The radius `r_i` of the circle around `X_i`. -/ radius : Fin d → ℝ
  /-- `r_i > 0`. -/ radius_pos : ∀ i, 0 < radius i
  /-- The closed discs are disjoint. -/
  radius_add_lt : ∀ i j, i ≠ j → radius i + radius j < ‖saddle i - saddle j‖
  /-- `V'` has no pole in the discs. -/
  denom_eval_ne_zero : ∀ i z, ‖z - saddle i‖ ≤ radius i → denom.eval z ≠ 0
  /-- The cycles `A_i`. -/ cycle : Fin d → ℝ → X
  /-- Each `A_i` is continuous. -/ continuous_cycle : ∀ i, Continuous (cycle i)
  /-- Each `A_i` is closed on `[0, 1]`. -/ cycle_zero : ∀ i, cycle i 0 = cycle i 1
  /-- `A_i` avoids the poles of `x`. -/ analyticAt_x_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) (cycle i t)).symm) (extChartAt 𝓘(ℂ) (cycle i t) (cycle i t))
  /-- `A_i` avoids the poles of `y`. -/ analyticAt_y_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) (cycle i t)).symm) (extChartAt 𝓘(ℂ) (cycle i t) (cycle i t))
  /-- On `A_i`, `x` runs once round the circle, clockwise. -/
  x_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    x (cycle i t) = saddle i + radius i * exp (-(2 * π * I * t))
  /-- On `A_i`, `y` is nearer to `V'/2` than to `-V'/2`. -/
  norm_y_cycle_lt : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ‖y (cycle i t) - numer.eval (x (cycle i t)) / denom.eval (x (cycle i t)) / 2‖ <
      ‖y (cycle i t) + numer.eval (x (cycle i t)) / denom.eval (x (cycle i t)) / 2‖
  /-- `(2πi)⁻¹ ∮_{A_i} y dx = ε_i`. -/ period_cycle : ∀ i,
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, y (cycle i t) * deriv (x ∘ cycle i) t = filling i

namespace TwoMatrixModel

variable (m : TwoMatrixModel)

/-- `E_2MM(x, y) = D₁(x) D₂(y) ((V₁'(x) - y)(V₂'(y) - x) - P(x, y) + T)` with `R = D₁ D₂ P`:
`(numer₁(x) - D₁(x) y)(numer₂(y) - D₂(y) x) - R(x, y) + T D₁(x) D₂(y)`.
See more: eynard-orantin-topological-recursion, Eq. (10-25)-(10-27).
Catalogue: qt-def-classical-spectral-curve-two-matrix-model. -/
def classicalSpectralPolynomial (R : MvPolynomial (Fin 2) ℂ) (T : ℂ) : MvPolynomial (Fin 2) ℂ :=
  (Polynomial.aeval (MvPolynomial.X 0) m.numer₁ -
      Polynomial.aeval (MvPolynomial.X 0) m.denom₁ * MvPolynomial.X 1) *
    (Polynomial.aeval (MvPolynomial.X 1) m.numer₂ -
      Polynomial.aeval (MvPolynomial.X 1) m.denom₂ * MvPolynomial.X 0) - R +
    MvPolynomial.C T * Polynomial.aeval (MvPolynomial.X 0) m.denom₁ *
      Polynomial.aeval (MvPolynomial.X 1) m.denom₂

/-- The classical spectral curve of the two-matrix model `m` at coupling `T`: a compact Riemann
surface `X` with `(x, y)` birational onto `E_2MM = 0`. Here `D₁ D₂ P` is a combination of products
of `D₁(x) (V₁'(x) - V₁'(a))/(x - a)` and `D₂(y) (V₂'(y) - V₂'(b))/(y - b)`, so it has lower degree
in `x` than the fraction `V₁'` and lower degree in `y` than the fraction `V₂'`. The degree of a
fraction in lowest terms is the larger one of the degrees of its numerator and of its denominator.

The filling fraction `T n_I / n = (2πi)⁻¹ ∮_{A_I} y dx` is the integral around the cut that opens at
the saddle point `(X_I, Y_I)`. The cycle `A_I` is the loop over a circle with centre `X_I`, run
once, on the sheet on which `y` is nearest to `V₁'`. The circles bound disjoint discs without poles
of `V₁'`. As the model is formal, only curves near the curve `(V₁'(x) - y) (V₂'(y) - x) = 0` of
`T = 0` are meant: those for which there are such circles. They are run clockwise, because
`V₁'(x) - y = (T n_I / n)/(x - X_I) + ⋯` on that sheet. The curve has one condition for every saddle
point, so the model has to list all of them, with `n_I = 0` for those that it does not use.
See more: eynard-orantin-topological-recursion, Eq. (10-25)-(10-27).
Catalogue: qt-def-classical-spectral-curve-two-matrix-model. -/
structure ClassicalSpectralCurve (T : ℂ) (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] where
  /-- The model lists all saddle points. -/ exists_saddle_eq : ∀ a b,
    m.denom₁.eval a ≠ 0 → m.denom₂.eval b ≠ 0 → m.numer₁.eval a / m.denom₁.eval a = b →
      m.numer₂.eval b / m.denom₂.eval b = a → ∃ i, m.saddleX i = a ∧ m.saddleY i = b
  /-- `R = D₁ D₂ P`. -/ R : MvPolynomial (Fin 2) ℂ
  /-- `R` has lower degree in `x` than `V₁'`. -/ lt_of_mem_support_zero : ∀ s ∈ R.support,
    s 0 < max m.numer₁.natDegree m.denom₁.natDegree
  /-- `R` has lower degree in `y` than `V₂'`. -/ lt_of_mem_support_one : ∀ s ∈ R.support,
    s 1 < max m.numer₂.natDegree m.denom₂.natDegree
  /-- `x`. -/ x : X → ℂ
  /-- `y`. -/ y : X → ℂ
  /-- `x` is meromorphic. -/ meromorphicAt_x :
    ∀ p, MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `y` is meromorphic. -/ meromorphicAt_y :
    ∀ p, MeromorphicAt (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- Finite points lie on `E_2MM = 0`. -/ eval_E : ∀ p,
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
      AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
        MvPolynomial.eval ![x p, y p] (m.classicalSpectralPolynomial R T) = 0
  /-- Every point of `E_2MM = 0` is hit by a finite point. -/ exists_eq : ∀ a b : ℂ,
    MvPolynomial.eval ![a, b] (m.classicalSpectralPolynomial R T) = 0 → ∃ p,
      AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
        AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ x p = a ∧ y p = b
  /-- `(x, y)` is injective off a finite set. -/
  exists_finite_injOn : ∃ s : Set X, s.Finite ∧ Set.InjOn (fun p => (x p, y p)) sᶜ
  /-- The radius `r_I` of the circle around `X_I`. -/ radius : Fin m.d → ℝ
  /-- `r_I > 0`. -/ radius_pos : ∀ i, 0 < radius i
  /-- The closed discs are disjoint. -/
  radius_add_lt : ∀ i j, i ≠ j → radius i + radius j < ‖m.saddleX i - m.saddleX j‖
  /-- `V₁'` has no pole in the discs. -/
  denom_eval_ne_zero : ∀ i z, ‖z - m.saddleX i‖ ≤ radius i → m.denom₁.eval z ≠ 0
  /-- The cycles `A_I`. -/ cycle : Fin m.d → ℝ → X
  /-- Each `A_I` is continuous. -/ continuous_cycle : ∀ i, Continuous (cycle i)
  /-- Each `A_I` is closed on `[0, 1]`. -/ cycle_zero : ∀ i, cycle i 0 = cycle i 1
  /-- `A_I` avoids the poles of `x`. -/ analyticAt_x_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) (cycle i t)).symm) (extChartAt 𝓘(ℂ) (cycle i t) (cycle i t))
  /-- `A_I` avoids the poles of `y`. -/ analyticAt_y_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) (cycle i t)).symm) (extChartAt 𝓘(ℂ) (cycle i t) (cycle i t))
  /-- On `A_I`, `x` runs once round the circle, clockwise. -/
  x_cycle : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    x (cycle i t) = m.saddleX i + radius i * exp (-(2 * π * I * t))
  /-- No two sheets meet on `A_I`: there `y` is a simple zero of `E_2MM(x, y)`. -/
  pderiv_cycle_ne_zero : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    MvPolynomial.eval ![x (cycle i t), y (cycle i t)]
      (MvPolynomial.pderiv 1 (m.classicalSpectralPolynomial R T)) ≠ 0
  /-- The other zeros are farther from `V₁'`. -/
  norm_y_cycle_sub_lt : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b ≠ y (cycle i t),
    MvPolynomial.eval ![x (cycle i t), b] (m.classicalSpectralPolynomial R T) = 0 →
      ‖y (cycle i t) - m.numer₁.eval (x (cycle i t)) / m.denom₁.eval (x (cycle i t))‖ <
        ‖b - m.numer₁.eval (x (cycle i t)) / m.denom₁.eval (x (cycle i t))‖
  /-- `(2πi)⁻¹ ∮_{A_I} y dx = T n_I / n`. -/ period_cycle : ∀ i,
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, y (cycle i t) * deriv (x ∘ cycle i) t =
      T * m.filling i / m.size

/-- The connected expectation `⟨Π_i Tr 1/(x_i - M₁)⟩_c`, the joint cumulant
`Σ_σ (-1)^{|σ|-1} (|σ|-1)! Π_{B ∈ σ} ⟨Π_{i ∈ B} Tr 1/(x_i - M₁)⟩` over set partitions `σ`.
See more: eynard-orantin-topological-recursion, Eq. (10-29).
Catalogue: qt-def-multi-resolvent-correlation-functions-of-the-two-matrix-mode. -/
def connectedResolvent {k : ℕ} (x : Fin k → ℂ) : PowerSeries ℂ :=
  ∑ σ : Finpartition (Finset.univ : Finset (Fin k)),
    (-1) ^ (σ.parts.card - 1) * ((σ.parts.card - 1).factorial : PowerSeries ℂ) *
      ∏ B ∈ σ.parts, m.expectation fun K => ∏ i ∈ B, ∑ j, (m.resolventBlock (x i) j K).trace

/-- `W_k^{(g)}(x_1, …, x_k)` against `dx_1 ⋯ dx_k`: the coefficient of `n^{2-k-2g}` in
`⟨Π_i Tr 1/(x_i - M₁)⟩_c` at fixed filling ratios (fillings `N n_i`, `N → ∞`), order by order in
`T`. The `δ_{k,1}` term `n(V₁' - y)` is the whole genus-zero one-point function, so
`W_1^{(0)} = 0`, and the `δ_{k,2}` term gives `W_2^{(0)} = ⟨⋯⟩_c^{(0)} + 1/(x_1 - x_2)²`.
See more: eynard-orantin-topological-recursion, Eq. (10-29).
Catalogue: qt-def-multi-resolvent-correlation-functions-of-the-two-matrix-mode. -/
def resolventCorrelator (k g : ℕ) (x : Fin k → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => if k = 1 ∧ g = 0 then 0 else
    genusExpansionCoeff (fun N => ((m.scaleFilling N).size : ℂ)) (fun N =>
      ((m.scaleFilling N).size : ℂ) ^ k *
        PowerSeries.coeff j ((m.scaleFilling N).connectedResolvent x)) g +
    if h : k = 2 ∧ g = 0 ∧ j = 0 then ((x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2)⁻¹ else 0

end TwoMatrixModel

end RandomMatrix

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `a` is a `p/q` rational singularity of `(x, y)`: `x, y` are holomorphic at `a`, and in the chart
`z` at `a`, `x - x(a)` vanishes to order exactly `q` and `y - y(a)` to order exactly `p`.
In other words, `x ∼ x(a) + (z - a)^q` and `y ∼ y(a) + (z - a)^p` up to nonzero constants.
See more: eynard-orantin-topological-recursion, §8, unnumbered, eq. 8-2.
Catalogue: qt-def-p-q-cusp-singularity. -/
def HasRationalSingularity (x y : X → ℂ) (a : X) (p q : ℕ) : Prop :=
  AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
    AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
    analyticOrderAt (fun z => x ((extChartAt 𝓘(ℂ) a).symm z) - x a) (extChartAt 𝓘(ℂ) a a) = q ∧
    analyticOrderAt (fun z => y ((extChartAt 𝓘(ℂ) a).symm z) - y a) (extChartAt 𝓘(ℂ) a a) = p

/-- `a` is a singular point of the spectral curve `(x, y)` with a `p/q` singularity: a `p/q`
rational singularity with `p, q ≥ 2`, so the branch of the curve through `a` is singular (for the
two-matrix model, at the critical coupling `T = T_c`).
See more: eynard-orantin-topological-recursion, Eq. (10-30).
Catalogue: qt-def-p-q-singularity. -/
def IsPQSingularity (x y : X → ℂ) (a : X) (p q : ℕ) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧ HasRationalSingularity x y a p q

/-- The family `x(z, t), y(z, t)` (local coordinate `z`, `t = T - T_c > 0`) resolves a `p/q`
singularity at `(x₀, y₀)` with exponent `ν > 0`, where `Q` has degree `q` and `P` has degree `p`:
for every `ζ`, at `z = ζ t^ν`, `x = x₀ + t^{qν} Q(ζ) + o(t^{qν})` and
`y = y₀ + t^{pν} P(ζ) + o(t^{pν})` as `t → 0⁺`.
See more: eynard-orantin-topological-recursion, Eq. (10-31).
Catalogue: qt-def-resolution-of-the-p-q-singularity-under-deformation. -/
def IsPQResolution (x y : ℂ → ℝ → ℂ) (x₀ y₀ : ℂ) (p q : ℕ) (ν : ℝ) (Q P : Polynomial ℂ) :
    Prop :=
  0 < ν ∧ Q.degree = q ∧ P.degree = p ∧ ∀ ζ : ℂ,
    (fun t : ℝ => x (ζ * ((t ^ ν : ℝ) : ℂ)) t - x₀ - ((t ^ ((q : ℝ) * ν) : ℝ) : ℂ) * Q.eval ζ)
        =o[𝓝[>] 0] (fun t : ℝ => t ^ ((q : ℝ) * ν)) ∧
      (fun t : ℝ => y (ζ * ((t ^ ν : ℝ) : ℂ)) t - y₀ - ((t ^ ((p : ℝ) * ν) : ℝ) : ℂ) * P.eval ζ)
        =o[𝓝[>] 0] (fun t : ℝ => t ^ ((p : ℝ) * ν))

/-- The singular spectral curve `E_sing(ξ, η) = Res_ζ(Q(ζ) - ξ, P(ζ) - η)` of the resolved
singularity, the plane curve parametrised by `ξ = Q(ζ)`, `η = P(ζ)`.
See more: eynard-orantin-topological-recursion, §8, unnumbered, eq. 8-3 - 8-4.
See more: eynard-orantin-topological-recursion, Eq. (10-32).
Catalogue: qt-con-singular-spectral-curve-obtained-from-smoothing-a-p-q-singul,
qt-def-singular-spectral-curve-double-scaling-limit. -/
def singularSpectralCurve (Q P : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.resultant (Q.map MvPolynomial.C - Polynomial.C (MvPolynomial.X 0))
    (P.map MvPolynomial.C - Polynomial.C (MvPolynomial.X 1)) Q.natDegree P.natDegree

end TopologicalRecursion
