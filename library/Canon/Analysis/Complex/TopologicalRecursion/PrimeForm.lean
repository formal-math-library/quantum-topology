import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Mathlib.LinearAlgebra.Matrix.PosDef

open Complex Set Manifold Topology
open scoped ContDiff Real

noncomputable section

variable {g : ℕ}

/-- The point `z = (a + τ b)/2 ∈ ℂ^g` of the characteristic with integer vectors `a, b`.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-12).
Catalogue: qt-def-theta-characteristic. -/
def thetaCharacteristicPoint (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ) : Fin g → ℂ :=
  fun i => (a i + ∑ j, τ i j * b j) / 2

/-- `z ∈ ℂ^g` is a (theta) characteristic for `τ`: `z = (a + τ b)/2` for some `a, b ∈ ℤ^g`.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-12).
Catalogue: qt-def-theta-characteristic. -/
def IsThetaCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Prop :=
  ∃ a b : Fin g → ℤ, z = thetaCharacteristicPoint τ a b

/-- `z` is an odd characteristic: `z = (a + τ b)/2` with `Σ_i a_i b_i` odd. For `τ` with positive
definite imaginary part (a period matrix) `a, b` are determined by `z`, so the parity is too.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-13).
Catalogue: qt-def-odd-theta-characteristic. -/
def IsOddThetaCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Prop :=
  ∃ a b : Fin g → ℤ, z = thetaCharacteristicPoint τ a b ∧ Odd (∑ i, a i * b i)

/-- The genus-`g` Riemann theta function with characteristic `z = (a + τ b)/2`,
`θ_z(v) = Σ_{n ∈ ℤ^g} exp(iπ (n + b/2)·τ·(n + b/2) + 2iπ (n + b/2)·(v + a/2))`;
`a = b = 0` gives the Riemann theta function `θ(v | τ)`. E-O's printed eq. (3-14) has `(n - b/2)`
in the quadratic part; read literally that series is `e^{iπ a·b} e^{2iπ b·v} θ_z(v)`, which is not
odd, against the source's next sentence, so (3-14) is transcribed as the standard series with
`n + b/2` throughout (Dijkgraaf (7.8), `α = b/2`, `β = a/2`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1.1, eq. (7.8).
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-14).
Catalogue: qt-def-riemann-theta-function-with-characteristics. -/
def riemannThetaChar (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ) (v : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, cexp (π * I * ∑ i, ∑ j, (n i + b i / 2 : ℂ) * τ i j * (n j + b j / 2) +
    2 * π * I * ∑ i, (n i + b i / 2 : ℂ) * (v i + a i / 2))

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X]

/-- The fundamental domain: the curve cut along (the traces on `[0, 1]` of) the cycles `A_i` and
`B_i` of a canonical homology basis. For `g = 0` nothing is cut and it is the whole curve.
See more: eynard-orantin-topological-recursion, §3.1.3, unnumbered, Figure 2.
Catalogue: qt-def-fundamental-domain. -/
def fundamentalDomain (A B : Fin g → ℝ → X) : Set X :=
  (⋃ i, (A i '' Icc 0 1 ∪ B i '' Icc 0 1))ᶜ

/-- The holomorphic form `dh_z(p) = Σ_i du_i(p) ∂θ_z/∂v_i (0)` for the characteristic
`z = (a + τ b)/2` and one-forms `du_i` (the normalized holomorphic forms in the source); the
derivative in `v_i` is taken along the line `t ↦ t e_i`. For an even characteristic it vanishes.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-15).
Catalogue: qt-def-holomorphic-form-dh-z. -/
def holomorphicFormDh (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ) (du : Fin g → X → ℂ)
    (p : X) : ℂ :=
  ∑ i, du i p * deriv (fun t : ℂ => riemannThetaChar τ a b (Pi.single i t)) 0

variable [ChartedSpace ℂ X]

/-- The function `σ` is one holomorphic branch on `U` of a half-order differential, such as a square
root of a one-form. Its value at `p` is recorded against `(dζ_p)^{1/2}` for the chart `ζ_p` at `p`.
The sign of `(dζ_p)^{1/2}` is a choice, made alike for charts with the same differential: near each
`p ∈ U` the values of `σ` at the points `q` where `dζ_q = dζ_p` are those of one analytic function
of `ζ_p`. Charts with different differentials are not compared. If charts with equal differentials
lie round an annulus, as branches of the logarithm do, `U` may carry no such branch of the square
root of a given one-form; other charts of the same curve then do.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-16).
Catalogue: qt-def-prime-form. -/
def IsHolomorphicHalfForm (σ : X → ℂ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ s : ℂ → ℂ, AnalyticAt ℂ s (extChartAt 𝓘(ℂ) p p) ∧ ∀ᶠ q in 𝓝 p,
    deriv (extChartAt 𝓘(ℂ) p ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) = 1 →
      σ q = s (extChartAt 𝓘(ℂ) p q)

variable [IsManifold 𝓘(ℂ) ω X]

/-- The data of the prime form on a compact connected Hausdorff curve `X`: closed cycles `A_i, B_i`,
continuous and `C¹` on `[0, 1]` (so `∮` is a line integral and `τ` a matrix of periods), holomorphic
forms `du_i` spanning the holomorphic one-forms off a discrete set (so `g` is the genus) and
normalized on the `A`-cycles, with period matrix `τ_ij = ∮_{B_i} du_j` (symmetric, with positive
definite imaginary part), a non-singular odd characteristic `z = (a + τ b)/2` (`∇θ_z(0) ≠ 0`; at
a singular one `dh_z ≡ 0` and `E ≡ 0` on the fundamental domain), on the fundamental domain an Abel
map `u` (`du(u_i) = du_i`) and a holomorphic branch of the square root of `dh_z`.

The cycles are simple loops; `A_i` and `B_i` meet in one point, and no other two of them meet. With
the periods above this makes them a canonical homology basis, `A_i ∩ B_j = δ_ij`, and every
canonical homology basis has such loops (neither is proved here: the library has no intersection pairing of
loops). Loops that all pass through one point, another usual choice, are not allowed.
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-16).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-prime-form. -/
structure PrimeFormData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (g : ℕ) where
  /-- The curve is compact. -/ compactSpace : CompactSpace X
  /-- The curve is connected. -/ connectedSpace : ConnectedSpace X
  /-- The curve is Hausdorff (as a Riemann surface is). -/ t2Space : T2Space X
  /-- The `A`-cycles. -/ cycleA : Fin g → ℝ → X
  /-- The `B`-cycles. -/ cycleB : Fin g → ℝ → X
  /-- Each `A_i` is continuous. -/ continuous_cycleA : ∀ i, Continuous (cycleA i)
  /-- Each `B_i` is continuous. -/ continuous_cycleB : ∀ i, Continuous (cycleB i)
  /-- Each `A_i` is `C¹` on `[0, 1]` (`X` read as a real surface). -/ contMDiffOn_cycleA :
    ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (cycleA i) (Icc 0 1)
  /-- Each `B_i` is `C¹` on `[0, 1]` (`X` read as a real surface). -/ contMDiffOn_cycleB :
    ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (cycleB i) (Icc 0 1)
  /-- Each `A_i` is closed on `[0, 1]`. -/ cycleA_zero : ∀ i, cycleA i 0 = cycleA i 1
  /-- Each `B_i` is closed on `[0, 1]`. -/ cycleB_zero : ∀ i, cycleB i 0 = cycleB i 1
  /-- Each `A_i` is simple. -/ injOn_cycleA : ∀ i, InjOn (cycleA i) (Ico 0 1)
  /-- Each `B_i` is simple. -/ injOn_cycleB : ∀ i, InjOn (cycleB i) (Ico 0 1)
  /-- `A_i` and `B_i` meet in one point. -/ existsUnique_mem_inter :
    ∀ i, ∃! p, p ∈ cycleA i '' Icc 0 1 ∩ cycleB i '' Icc 0 1
  /-- Cycles of different index do not meet. -/ disjoint_cycles : ∀ i j, i ≠ j →
    Disjoint (cycleA i '' Icc 0 1 ∪ cycleB i '' Icc 0 1) (cycleA j '' Icc 0 1 ∪ cycleB j '' Icc 0 1)
  /-- The forms `du_i`. -/ form : Fin g → X → ℂ
  /-- Each `du_i` is holomorphic. -/ isFirstKind_form : ∀ i, IsFirstKind (form i)
  /-- The `du_i` span the holomorphic one-forms (up to the junk values of `IsFirstKind` on a
  discrete set). -/ exists_eventuallyEq_sum_of_isFirstKind :
    ∀ η : X → ℂ, IsFirstKind η →
      ∃ c : Fin g → ℂ, ∀ᶠ p in Filter.codiscrete X, η p = ∑ i, c i * form i p
  /-- `∮_{A_j} du_i = δ_ij`. -/ integralAlong_cycleA :
    ∀ i j, integralAlong (form i) (cycleA j) = if i = j then 1 else 0
  /-- The period matrix `τ`. -/ periodMatrix : Matrix (Fin g) (Fin g) ℂ
  /-- `τ_ij = ∮_{B_i} du_j`. -/ integralAlong_cycleB :
    ∀ i j, integralAlong (form j) (cycleB i) = periodMatrix i j
  /-- `τ` is symmetric. -/ isSymm_periodMatrix : periodMatrix.IsSymm
  /-- `Im τ` is positive definite. -/ posDef_im_periodMatrix :
    Matrix.PosDef (periodMatrix.map im)
  /-- The vector `a` of the characteristic. -/ charA : Fin g → ℤ
  /-- The vector `b` of the characteristic. -/ charB : Fin g → ℤ
  /-- The characteristic is odd. -/ odd : Odd (∑ i, charA i * charB i)
  /-- The characteristic is non-singular, `∇θ_z(0) ≠ 0`. A singular odd characteristic (one exists
  on every hyperelliptic curve of genus `≥ 5`) has `dh_z ≡ 0`, so `sqrtDh = 0` and `E ≡ 0` on the
  fundamental domain. -/ nonsingular :
    ∃ i, deriv (fun t : ℂ => riemannThetaChar periodMatrix charA charB (Pi.single i t)) 0 ≠ 0
  /-- The Abel map `u` on the fundamental domain. -/ abel : X → Fin g → ℂ
  /-- `du(u_i) = du_i` on the fundamental domain. -/ hasDerivAt_abel :
    ∀ i, ∀ p ∈ fundamentalDomain cycleA cycleB,
      HasDerivAt (fun z => abel ((extChartAt 𝓘(ℂ) p).symm z) i) (form i p) (extChartAt 𝓘(ℂ) p p)
  /-- The chosen square root `√(dh_z)`. -/ sqrtDh : X → ℂ
  /-- `(√(dh_z))² = dh_z` on the fundamental domain. -/ sqrtDh_sq :
    ∀ p ∈ fundamentalDomain cycleA cycleB,
      sqrtDh p ^ 2 = holomorphicFormDh periodMatrix charA charB form p
  /-- `√(dh_z)` is one holomorphic branch on the fundamental domain. -/
  isHolomorphicHalfForm_sqrtDh : IsHolomorphicHalfForm sqrtDh (fundamentalDomain cycleA cycleB)

namespace PrimeFormData

variable (D : PrimeFormData X g)

/-- The prime form `E(p, q) = θ_z(u(p) - u(q)) / √(dh_z(p) dh_z(q))`, a `(-1/2, -1/2)`-form
recorded against `(dζ_p)^{-1/2} (dζ_q)^{-1/2}` with the chosen square root. Meaningful only for
`p, q` in the fundamental domain and off the zeros of `dh_z`: at a zero of `dh_z` the formula
returns the junk value `θ_z/0 = 0`, not the removable-singularity value of the source. The square
root is one holomorphic branch; only between charts with different differentials does the sign of
`E(p, q)` depend on the choice of `(dζ_p)^{1/2}` and `(dζ_q)^{1/2}` (`IsHolomorphicHalfForm`).
See more: eynard-orantin-topological-recursion, §3.1.4, unnumbered, eq. (3-16).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-prime-form. -/
def primeForm (p q : X) : ℂ :=
  riemannThetaChar D.periodMatrix D.charA D.charB (D.abel p - D.abel q) / (D.sqrtDh p * D.sqrtDh q)

end PrimeFormData

/-- The data of the genus-zero prime form: a global coordinate `ζ` (an injective holomorphic
function on `X`) and
a holomorphic branch of the square root of `dζ`, recorded against `(dζ_p)^{1/2}` for the chart `ζ_p`
at `p`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-prime-form. -/
structure GenusZeroPrimeFormData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  /-- The global coordinate `ζ`. -/ coord : X → ℂ
  /-- `ζ` is holomorphic. -/ analyticAt_coord :
    ∀ p, AnalyticAt ℂ (coord ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `ζ` is injective. -/ injective_coord : Function.Injective coord
  /-- The chosen square root `√(dζ)`. -/ sqrtDCoord : X → ℂ
  /-- `(√(dζ))² = dζ`. -/ sqrtDCoord_sq : ∀ p,
    sqrtDCoord p ^ 2 = deriv (coord ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `√(dζ)` is one holomorphic branch. -/ isHolomorphicHalfForm_sqrtDCoord :
    IsHolomorphicHalfForm sqrtDCoord univ

/-- The genus-zero prime form `E(p, q) = (ζ(p) - ζ(q)) / √(dζ(p) dζ(q))` for a global coordinate
`ζ`, recorded against `(dζ_p)^{-1/2} (dζ_q)^{-1/2}` with the chosen branch of the square root (so up
to the choice of `(dζ_p)^{1/2}` between charts with different differentials); in the coordinate `ζ`
itself it is `ζ(p) - ζ(q)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §7.1, p.116, prose.
Catalogue: qt-def-prime-form. -/
def GenusZeroPrimeFormData.primeForm (D : GenusZeroPrimeFormData X) (p q : X) : ℂ :=
  (D.coord p - D.coord q) / (D.sqrtDCoord p * D.sqrtDCoord q)

end TopologicalRecursion
