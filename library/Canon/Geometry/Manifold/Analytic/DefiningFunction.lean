import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section

/-- A fringed set `R ⊆ ℝ₊ⁿ⁺¹`, inductively: for `n + 1 = 1` an interval `(0, r)` with `r > 0`; for
`n + 2` a subset of the open positive orthant, open, whose projection forgetting the last
coordinate is fringed, and downward closed in the last coordinate (within `ℝ₊`).
See more: nadler-zaslow-constructible-fukaya, §5.2, unnumbered (a variant of the notion from [12]).
Catalogue: rt-def-fringed-set. -/
def IsFringedSet : (n : ℕ) → Set (Fin (n + 1) → ℝ) → Prop
  | 0, R => ∃ r, 0 < r ∧ R = {x | 0 < x 0 ∧ x 0 < r}
  | n + 1, R => (∀ x ∈ R, ∀ i, 0 < x i) ∧ IsOpen R ∧ IsFringedSet n (Fin.init '' R) ∧
      ∀ x ∈ R, ∀ t, 0 < t → t < x (Fin.last _) → Function.update x (Fin.last _) t ∈ R

namespace Manifold

section Functions

variable {M : Type*}

/-- `m : M → ℝ` is a defining function for `A ⊆ M`: it is continuous, `m ≥ 0`, and its zero set
`Z(m) = {x | m x = 0}` is `A`. So only closed sets have defining functions.

In the source a function is a morphism to `ℝ` of a fixed analytic-geometric category `C`, that is,
a continuous map whose graph belongs to `C(M × ℝ)` (§3.1). The condition on the graph is not part
of this definition, which names no category; it is a separate field of the structures over a
category, `SubmanifoldWithDefiningFunctions` and `OpenWithDefiningFunction`.
See more: nadler-zaslow-constructible-fukaya, §3.2.4, unnumbered.
See more: nadler-zaslow-constructible-fukaya, §3.1, unnumbered (functions, p. 11).
Catalogue: rt-def-defining-function. -/
structure IsDefiningFunction [TopologicalSpace M] (A : Set M) (m : M → ℝ) : Prop where
  /-- `m ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ m x
  /-- The zero set of `m` is `A`. -/
  preimage_zero : m ⁻¹' {0} = A
  /-- `m` is continuous. -/
  continuous : Continuous m

/-- The bump function of two defining functions `m₁, m₂` (of disjoint closed `A₁, A₂`):
`b = (g₁ + g₁g₂)/(g₁ + g₂)` with `gᵢ = mᵢ²/(1 + mᵢ²)`; then `Z(b) = A₁`, `Z(b - 1) = A₂`,
`0 ≤ b ≤ 1`. On `A₁ ∩ A₂` (excluded by hypothesis) the value is Lean's `0/0 = 0`.
See more: nadler-zaslow-constructible-fukaya, §3.2.4, unnumbered.
Catalogue: rt-con-bump-function. -/
def bumpFunction (m₁ m₂ : M → ℝ) (x : M) : ℝ :=
  let g₁ := m₁ x ^ 2 / (1 + m₁ x ^ 2)
  let g₂ := m₂ x ^ 2 / (1 + m₂ x ^ 2)
  (g₁ + g₁ * g₂) / (g₁ + g₂)

end Functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent cone of `S ⊆ M` at `x`, read in the preferred chart at `x` (a cone in
`E = T_xM`); for `x` on a `C¹` submanifold `S` it is `T_xS`.
See more: nadler-zaslow-constructible-fukaya, §6.1, p. 39, unnumbered.
Catalogue: rt-con-conical-lagrangian-associated-stratification. -/
def chartTangentCone (S : Set M) (x : M) : Set E :=
  tangentConeAt ℝ ((extChartAt I x).symm ⁻¹' S ∩ (extChartAt I x).target) (extChartAt I x x)

/-- The conical Lagrangian `Λ_S = ⋃_α T*_{S_α}M ⊆ T*M` of a stratification with strata `S α`: the
covectors at points of a stratum `S_α` vanishing on its tangent cone there.
See more: nadler-zaslow-constructible-fukaya, §6.1, p. 39, unnumbered.
Catalogue: rt-con-conical-lagrangian-associated-stratification. -/
def conicalLagrangian {ι : Type*} (S : ι → Set M) : Set (CotangentBundle I M) :=
  {p | ∃ α, p.proj ∈ S α ∧ ∀ v ∈ chartTangentCone I (S α) p.proj, (p.2 v : ℝ) = 0}

/-- `x` is a `Λ`-critical point of `f : M → ℝ` (for `Λ = Λ_S ⊆ T*M`): `f` is differentiable at
`x` and `df(x) ∈ Λ`.
See more: nadler-zaslow-constructible-fukaya, §3.2.2, unnumbered.
Catalogue: rt-def-stratified-critical-point-critical-value. -/
def IsStratifiedCriticalPoint (Λ : Set (CotangentBundle I M)) (f : M → ℝ) (x : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ, ℝ) f x ∧ (⟨x, mfderiv I 𝓘(ℝ, ℝ) f x⟩ : CotangentBundle I M) ∈ Λ

/-- `r` is a `Λ`-critical value of `f`: `r = f x` for a `Λ`-critical point `x`.
See more: nadler-zaslow-constructible-fukaya, §3.2.2, unnumbered.
Catalogue: rt-def-stratified-critical-point-critical-value. -/
def IsStratifiedCriticalValue (Λ : Set (CotangentBundle I M)) (f : M → ℝ) (r : ℝ) : Prop :=
  ∃ x, IsStratifiedCriticalPoint I Λ f x ∧ f x = r

/-- `r` is a `Λ`-regular value of `f`: it is not a `Λ`-critical value.
See more: nadler-zaslow-constructible-fukaya, §3.2.2, unnumbered.
Catalogue: rt-def-stratified-critical-point-critical-value. -/
def IsStratifiedRegularValue (Λ : Set (CotangentBundle I M)) (f : M → ℝ) (r : ℝ) : Prop :=
  ¬ IsStratifiedCriticalValue I Λ f r

/-- The set of `Λ_S`-critical values `{m x | dm(x) ∈ Λ_S}` of a (defining) function `m ≥ 0`.
See more: nadler-zaslow-constructible-fukaya, §6.3, p. 40, unnumbered.
Catalogue: rt-def-s-critical-point-s-critical-value-defining-function. -/
def stratifiedCriticalValues (Λ : Set (CotangentBundle I M)) (m : M → ℝ) : Set ℝ :=
  m '' {x | IsStratifiedCriticalPoint I Λ m x}

/-- The points flowing to `p` along integral curves of `v` defined on `s` (`l = atBot`,
`s = Iic 0`: the unstable manifold of `p`; `l = atTop`, `s = Ici 0`: the stable manifold).
See more: nadler-zaslow-constructible-fukaya, Definition 4.6.1.
Catalogue: rt-def-directed-pair. -/
def flowLimitSet (v : (x : M) → TangentSpace I x) (p : M) (l : Filter ℝ) (s : Set ℝ) : Set M :=
  {y | ∃ γ : ℝ → M, IsMIntegralCurveOn (I := I) γ v s ∧ γ 0 = y ∧ Tendsto γ l (𝓝 p)}

/-- `(f, v)` is Morse–Smale on `K`: critical points of `f` in `K` are nondegenerate (chart Hessian
injective), and at points of `K` the unstable manifold of a critical point `p ∈ K` and the stable
manifold of a critical point `q ∈ K` of the flow of `v` meet transversally.
See more: nadler-zaslow-constructible-fukaya, Definition 4.6.1.
Catalogue: rt-def-directed-pair. -/
def IsMorseSmaleOn (K : Set M) (f : M → ℝ) (v : (x : M) → TangentSpace I x) : Prop :=
  (∀ p ∈ K, mfderiv I 𝓘(ℝ, ℝ) f p = 0 →
    Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p))) ∧
  ∀ p ∈ K, ∀ q ∈ K, mfderiv I 𝓘(ℝ, ℝ) f p = 0 → mfderiv I 𝓘(ℝ, ℝ) f q = 0 → ∀ y ∈ K,
    y ∈ flowLimitSet I v p atBot (Iic 0) → y ∈ flowLimitSet I v q atTop (Ici 0) →
      Submodule.span ℝ (chartTangentCone I (flowLimitSet I v p atBot (Iic 0)) y) ⊔
        Submodule.span ℝ (chartTangentCone I (flowLimitSet I v q atTop (Ici 0)) y) = ⊤

variable [IsManifold I 1 M]

/-- `(f, g)` is a directed pair on the corner `W = {h₀ > 0, h₁ > 0}` with `Hᵢ = {hᵢ = 0}`: `f` is
smooth near `W̄ = {h₀ ≥ 0, h₁ ≥ 0}`, and its `g`-gradient `∇f` (`g(∇f, ·) = df`) is Morse–Smale
on `W̄`, inward pointing along `H₀` (`dh₀(∇f) > 0`) and outward along `H₁` (`dh₁(∇f) < 0`).
See more: nadler-zaslow-constructible-fukaya, Definition 4.6.1.
Catalogue: rt-def-directed-pair. -/
def IsDirectedPair (h₀ h₁ f : M → ℝ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x) : Prop :=
  (∀ x, 0 ≤ h₀ x → 0 ≤ h₁ x → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) ∧
  ∃ v : (x : M) → TangentSpace I x, (∀ x w, g.inner x (v x) w = mfderiv I 𝓘(ℝ, ℝ) f x w) ∧
    IsMorseSmaleOn I {x | 0 ≤ h₀ x ∧ 0 ≤ h₁ x} f v ∧
    (∀ x, 0 ≤ h₁ x → h₀ x = 0 → mfderiv I 𝓘(ℝ, ℝ) h₀ x (v x) ∈ Ioi (0 : ℝ)) ∧
    (∀ x, 0 ≤ h₀ x → h₁ x = 0 → mfderiv I 𝓘(ℝ, ℝ) h₁ x (v x) ∈ Iio (0 : ℝ))

/-- The pairs `(Uᵢ, fᵢ)`, `i ∈ ℤ/(d+1)`, `Uᵢ = {hᵢ > 0}` with smooth boundary `∂Uᵢ = {hᵢ = 0}`
(`dhᵢ ≠ 0` there), form a transverse collection: `∂Uᵢ ⋔ ∂Uᵢ₊₁`, and one metric `g` makes every
`(fᵢ₊₁ - fᵢ, g)` a directed pair on `Uᵢ ∩ Uᵢ₊₁` with `H₀ = ∂Uᵢ₊₁`, `H₁ = ∂Uᵢ` (inward along
`∂Uᵢ₊₁`, outward along `∂Uᵢ`: `fᵢ = log mᵢ → -∞` at `∂Uᵢ`, as in Lemma 4.6.2).
See more: nadler-zaslow-constructible-fukaya, Definition 4.6.4.
Catalogue: rt-def-transverse-collection. -/
def IsTransverseCollection {d : ℕ} (h f : ZMod (d + 1) → M → ℝ) : Prop :=
  (∀ i x, h i x = 0 → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (h i) x ∧ mfderiv I 𝓘(ℝ, ℝ) (h i) x ≠ 0) ∧
  (∀ i x, h i x = 0 → h (i + 1) x = 0 → LinearIndependent ℝ
    ![(mfderiv I 𝓘(ℝ, ℝ) (h i) x : E →L[ℝ] ℝ), mfderiv I 𝓘(ℝ, ℝ) (h (i + 1)) x]) ∧
  ∃ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x),
    ∀ i, IsDirectedPair I (h (i + 1)) (h i) (f (i + 1) - f i) g

end Manifold
