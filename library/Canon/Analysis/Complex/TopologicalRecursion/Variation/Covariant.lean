import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Path

open Complex Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

/-- The variation `δ_Ω τ` of the period matrix: the entrywise derivative at `t = 0` of the family
`τ_t` of period matrices of the deformed curves.
See more: eynard-orantin-topological-recursion, Eq. (5-9).
Catalogue: qt-def-covariant-variation-operator-d. -/
def periodVariation {g : ℕ} (τ : ℂ → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j => deriv (fun t => τ t i j) 0

/-- The covariant variation `D_Ω F = δ_Ω F + tr(κ δ_Ω τ κ ∂/∂κ) F` of a `κ`-dependent quantity
`F t κ` along a deformation whose period matrix varies by `δτ = δ_Ω τ`: the `t`-derivative at
fixed `κ` plus the derivative of `F 0` at `κ` in the direction `κ δτ κ`. For a family `τ_t` of
period matrices, `δτ = periodVariation τ`.
See more: eynard-orantin-topological-recursion, Eq. (5-9).
Catalogue: qt-def-covariant-variation-operator-d. -/
def covariantVariation {g : ℕ} (δτ κ : Matrix (Fin g) (Fin g) ℂ)
    (F : ℂ → Matrix (Fin g) (Fin g) ℂ → ℂ) : ℂ :=
  deriv (fun t => F t κ) 0 + lineDeriv ℂ (F 0) κ (κ * δτ * κ)

namespace SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] (S : SpectralCurve X ι)

/-- `α` is a pole of `y dx`: the coefficient `y · (x ∘ ζ⁻¹)'` of `y dx` in the chart `ζ` at `α`
has negative order at `ζ(α)`.
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-27)-(5-29).
Catalogue: qt-def-variation-operator-for-a-pair-of-temperatures. -/
def IsPoleOfYdx (α : X) : Prop :=
  meromorphicOrderAt (fun z => S.y ((extChartAt 𝓘(ℂ) α).symm z) *
    deriv (S.x ∘ (extChartAt 𝓘(ℂ) α).symm) z) (extChartAt 𝓘(ℂ) α α) < 0

/-- Rauch's variation `δ_Ω τ = 2πi Σ_i Res_{r→a_i} Ω(r) du(r) du(r)ᵗ / (dx(r) dy(r))` of the
period matrix along the one-form `Ω = η dx` (`η` and `du_j` stored against `dx`). In the
square-root chart `z_i` at `a_i`, where `dx = 2z dz` and `dy = (y ∘ z_i⁻¹)'(z) dz`, the residue is
that of `η du_j du_k (2z)² / (y ∘ z_i⁻¹)'(z)`. The `du_j` are `S.holomorphicForm`, which
`SpectralCurve` does not normalise on `A`-cycles.
See more: eynard-orantin-topological-recursion, Eq. (5-6).
Catalogue: qt-def-covariant-variation-operator-d. -/
def rauchPeriodVariation (η : X → ℂ) : Matrix (Fin S.genus) (Fin S.genus) ℂ :=
  Matrix.of fun j k => 2 * π * I * ∑ i, residue (fun z =>
    η ((S.branchChart i).chart.symm z) * S.holomorphicForm j ((S.branchChart i).chart.symm z) *
      S.holomorphicForm k ((S.branchChart i).chart.symm z) * (2 * z) ^ 2 /
        deriv (S.y ∘ (S.branchChart i).chart.symm) z) 0

/-- Rauch's variation `δ_Ω B(p, q) = Σ_i Res_{r→a_i} Ω(r) B(r, p) B(r, q) / (dx(r) dy(r))` of
the kernel at fixed `x(p)`, `x(q)`, along `Ω = η dx`, against `dx(p) dx(q)`. In the square-root
chart `z_i` at `a_i` the residue is that of `η B(·, p) B(·, q) (2z)² / (y ∘ z_i⁻¹)'(z)`.
See more: eynard-orantin-topological-recursion, Eq. (5-6).
Catalogue: qt-def-covariant-variation-operator-d. -/
def rauchBergmanVariation (η : X → ℂ) (p q : X) : ℂ :=
  ∑ i, residue (fun z =>
    η ((S.branchChart i).chart.symm z) * S.bergman ((S.branchChart i).chart.symm z) p *
      S.bergman ((S.branchChart i).chart.symm z) q * (2 * z) ^ 2 /
        deriv (S.y ∘ (S.branchChart i).chart.symm) z) 0

/-- Rauch's variation `δ_Ω du_j(p) = Σ_i Res_{r→a_i} Ω(r) B(r, p) du_j(r) / (dx(r) dy(r))` of the
holomorphic form `du_j` at fixed `x(p)`, along `Ω = η dx`, against `dx(p)`. In the square-root
chart `z_i` at `a_i` the residue is that of `η B(·, p) du_j (2z)² / (y ∘ z_i⁻¹)'(z)`.
See more: eynard-orantin-topological-recursion, Eq. (5-6).
Catalogue: qt-def-covariant-variation-operator-d. -/
def rauchHolomorphicFormVariation (η : X → ℂ) (j : Fin S.genus) (p : X) : ℂ :=
  ∑ i, residue (fun z =>
    η ((S.branchChart i).chart.symm z) * S.bergman ((S.branchChart i).chart.symm z) p *
      S.holomorphicForm j ((S.branchChart i).chart.symm z) * (2 * z) ^ 2 /
        deriv (S.y ∘ (S.branchChart i).chart.symm) z) 0

/-- A deformation `E → E + δE` of `S` along the one-form `η` (stored against `dx`): a family
`t ↦ E_t` of spectral curves through `E_0 = S` (same branch point index and genus), with
`(x_t, y_t)` a holomorphic family whose variation form is `Ω = η` on a dense open set. At fixed
`x`, `δy|_x dx = -η`. A dense open set rather than a cofinite one, so that `η` may be junk on a
curve (the path of `temperatureForm`) where `Ω` is its analytic continuation. Since
`SpectralCurve` takes `B` and `du` as data, the source's condition on them is transcribed as
Rauch's law (5-6) for their variation at fixed `x`: along points `P t` of `E_t` moving
continuously with `x_t(P t) = x(P 0)`, away from the branch points (and the diagonal).
See more: eynard-orantin-topological-recursion, Eq. (5-9).
Catalogue: qt-def-covariant-variation-operator-d. -/
structure Deformation (η : X → ℂ) where
  /-- The deformed curves `E_t`. -/ curve : ℂ → SpectralCurve X ι
  /-- `E_0 = S`. -/ curve_zero : curve 0 = S
  /-- `E_t` has the genus of `S`. -/ genus_curve : ∀ t, (curve t).genus = S.genus
  /-- The family `t ↦ (x_t, y_t)`. -/ family : SpectralCurveDeformation X
  /-- `x_t` is the `x` of `E_t`. -/ x_curve : ∀ t, (curve t).x = family.x t
  /-- `y_t` is the `y` of `E_t`. -/ y_curve : ∀ t, (curve t).y = family.y t
  /-- `Ω = η` on a dense open set, compared against the chart at each point. -/
  variationForm_eq : ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ p ∈ U, family.variationForm p =
    η p * deriv (S.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- Rauch's law for the kernel: at fixed `x(p)`, `x(q)`, `δB(p, q)` is
  `rauchBergmanVariation η p q`. -/
  hasDerivAt_bergman : ∀ P Q : ℂ → X, ContinuousAt P 0 → ContinuousAt Q 0 →
    (∀ᶠ t in 𝓝 0, (curve t).x (P t) = S.x (P 0)) →
    (∀ᶠ t in 𝓝 0, (curve t).x (Q t) = S.x (Q 0)) →
    P 0 ∉ Set.range S.branchPoint → Q 0 ∉ Set.range S.branchPoint → P 0 ≠ Q 0 →
    HasDerivAt (fun t => (curve t).bergman (P t) (Q t))
      (S.rauchBergmanVariation η (P 0) (Q 0)) 0
  /-- Rauch's law for the holomorphic forms: at fixed `x(p)`, `δdu_j(p)` is
  `rauchHolomorphicFormVariation η j p` (`j` read on `E_t` through `genus_curve`). -/
  hasDerivAt_holomorphicForm : ∀ (j : Fin S.genus) (P : ℂ → X), ContinuousAt P 0 →
    (∀ᶠ t in 𝓝 0, (curve t).x (P t) = S.x (P 0)) → P 0 ∉ Set.range S.branchPoint →
    HasDerivAt (fun t => (curve t).holomorphicForm (Fin.cast (genus_curve t).symm j) (P t))
      (S.rauchHolomorphicFormVariation η j (P 0)) 0

/-- The variation form `Ω(p) = B_κ(p, q)` of the loop insertion operator, against `dx(p)` and
`dx(q)`.
See more: eynard-orantin-topological-recursion, §5.2, unnumbered (Eq. 5-16).
Catalogue: qt-def-loop-insertion-operator. -/
def loopInsertionForm (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (q : X) : X → ℂ :=
  fun p => S.modifiedBergman κ p q

/-- The loop insertion operator `D_B = D_{B(·,q)}` at a point `q` that is not a branch point: the
covariant variation along a deformation `E` of `S` with `Ω = B_κ(·, q)` (against `dx(q)`), with
`δ_Ω τ` given by Rauch's formula.
See more: eynard-orantin-topological-recursion, §5.2, unnumbered (Eq. 5-16).
Catalogue: qt-def-loop-insertion-operator. -/
def loopInsertion (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (q : X)
    (_hq : q ∉ Set.range S.branchPoint) (_E : S.Deformation (S.loopInsertionForm κ q))
    (F : ℂ → Matrix (Fin S.genus) (Fin S.genus) ℂ → ℂ) : ℂ :=
  covariantVariation (S.rauchPeriodVariation (S.loopInsertionForm κ q)) κ F

/-- The variation form `Ω = -2πi du_i` (against `dx`) varying only the filling fraction `ε_i`.
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-21)-(5-23).
Catalogue: qt-def-variation-operator-for-a-filling-fraction. -/
def fillingFractionForm (i : Fin S.genus) : X → ℂ :=
  fun p => -(2 * π * I) * S.holomorphicForm i p

/-- The variation `D_{-2πi du_i}` (`= ∂/∂ε_i`): the covariant variation along a deformation `E`
of `S` with `Ω = -2πi du_i`.
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-21)-(5-23).
Catalogue: qt-def-variation-operator-for-a-filling-fraction. -/
def fillingFractionVariation (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (i : Fin S.genus)
    (_E : S.Deformation (S.fillingFractionForm i))
    (F : ℂ → Matrix (Fin S.genus) (Fin S.genus) ℂ → ℂ) : ℂ :=
  covariantVariation (S.rauchPeriodVariation (S.fillingFractionForm i)) κ F

/-- The variation form `Ω(p) = -dS_{α,α'}(p) = ∫_α^{α'} B_κ(p, q)` along the path `γ` from `α`
to `α'`, against `dx(p)`: `∫₀¹ B_κ(p, γ(t)) (x ∘ γ)'(t) dt`.
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-27)-(5-29).
Catalogue: qt-def-variation-operator-for-a-pair-of-temperatures. -/
def temperatureForm (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {α α' : X} (γ : Path α α') :
    X → ℂ :=
  fun p => ∫ t in (0 : ℝ)..1, S.modifiedBergman κ p (γ.extend t) * deriv (S.x ∘ γ.extend) t

/-- The variation `D_{-dS_{α,α'}}` for two distinct poles `α ≠ α'` of `y dx` joined by a `C¹`
path `γ` avoiding the branch points: the covariant variation along a deformation `E` of `S` with
`Ω = ∫_α^{α'} B_κ(·, q)` taken along `γ`. It is `∂/∂t_α - ∂/∂t_{α'}` for `γ` in the source's
class (in the fundamental domain cut along the `A`/`B`-cycles); `γ` is any `C¹` path, and another
homotopy class adds an integer combination of the `∂/∂ε_i` (`∮_{B_i} B = 2πi du_i`).
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-27)-(5-29).
Catalogue: qt-def-variation-operator-for-a-pair-of-temperatures. -/
def temperatureVariation (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {α α' : X} (_h : α ≠ α')
    (_hα : S.IsPoleOfYdx α) (_hα' : S.IsPoleOfYdx α') (γ : Path α α')
    (_hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ.extend (Set.Icc 0 1))
    (_hγa : Disjoint (Set.range S.branchPoint) (Set.range γ))
    (_E : S.Deformation (S.temperatureForm κ γ))
    (F : ℂ → Matrix (Fin S.genus) (Fin S.genus) ℂ → ℂ) : ℂ :=
  covariantVariation (S.rauchPeriodVariation (S.temperatureForm κ γ)) κ F

/-- The variation form `Ω(p) = -B_{α,k}(p) = Res_{q→α} B_κ(p, q) z_α(q)^k`, against `dx(p)`, for
the local parameter `z_α = 1/ζ` given by a coordinate `ζ` centred at `α`; the residue is taken
in `ζ`, where `B_κ(p, q) dx(q) = B_κ(p, ζ⁻¹ w) (x ∘ ζ⁻¹)'(w) dw`.
Regime. The source's `z_α` is the local parameter fixed by the curve (§3.4.2, p. 19). Here `ζ`
is any partial homeomorphism: the form is the source's form (p. 37) when `1/ζ` is that `z_α`;
another coordinate centred at `α` gives in general another form (`z_α^k` is taken in the new
parameter).
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-33)-(5-35).
Catalogue: qt-def-variation-operator-for-the-moduli-t-k-at-a-pole. -/
def poleModulusForm (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (ζ : OpenPartialHomeomorph X ℂ)
    (k : ℕ) : X → ℂ :=
  fun p => residue (fun w => S.modifiedBergman κ p (ζ.symm w) * w⁻¹ ^ k *
    deriv (S.x ∘ ζ.symm) w) 0

/-- The variation `D_{-B_{α,k}}` (`= ∂/∂t_{α,k}`), `k ≥ 1`, at a pole `α` of `y dx` with local
parameter `z_α = 1/ζ` for a holomorphic coordinate `ζ` with `ζ(α) = 0`: the covariant variation
along a deformation `E` of `S` with `Ω = Res_{q→α} B_κ(·, q) z_α(q)^k`.
Regime. The source's reading of this variation as the derivative in a modulus (§5.3, p. 37) is
for its own local parameter `z_α`, the one of (3-55)–(3-57) (§3.4.2, p. 19), in which the
moduli are defined. Here `ζ` is any holomorphic coordinate centred at `α`: the operator is
`∂/∂t_{α,k}` when `1/ζ` is that `z_α`, and the reading is not claimed for another coordinate.
See more: eynard-orantin-topological-recursion, §5.3, unnumbered (Eq. 5-33)-(5-35).
Catalogue: qt-def-variation-operator-for-the-moduli-t-k-at-a-pole. -/
def poleModulusVariation (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {α : X}
    (_hα : S.IsPoleOfYdx α) (ζ : OpenPartialHomeomorph X ℂ)
    (_hζ : ζ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (_hαζ : α ∈ ζ.source) (_hζα : ζ α = 0)
    (k : ℕ) (_hk : 1 ≤ k) (_E : S.Deformation (S.poleModulusForm κ ζ k))
    (F : ℂ → Matrix (Fin S.genus) (Fin S.genus) ℂ → ℂ) : ℂ :=
  covariantVariation (S.rauchPeriodVariation (S.poleModulusForm κ ζ k)) κ F

end SpectralCurve

end TopologicalRecursion
