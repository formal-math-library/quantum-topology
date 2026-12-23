/-
The Wess–Zumino–Witten lines of curves in a Lie group.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.ChernSimons.Classical.Line
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Geometry.Manifold.QuasiHamiltonian
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The Wess–Zumino–Witten lines

For a closed oriented curve `S` and a map `γ : S → G` to a compact simply connected Lie group the
Wess–Zumino–Witten action of surfaces bounded by `S` takes values in a line `K_γ`. With a surface
`Y` bounded by `S` the elements of `K_γ` are functions of the extensions `Γ : Y → G` of `γ`.

## Main definitions

* `FurtherNotions.CoversBoundary`: a compact surface whose boundary lies in the image of a map.
* `FurtherTheory.WessZuminoWitten.line`: the line `K_γ`.
* `FurtherTheory.WessZuminoWitten.IsProduct`: the multiplication `K_γ₁ ⊗ K_γ₂ → K_γ₁γ₂`.
* `FurtherTheory.WessZuminoWitten.IsCocycle`: the element `c_Y(a, g)` of `K_∂g`.
-/

open Manifold LieGroup
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  (J : ModelWithCorners ℝ EY HY) {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y] {S : Type}

/-- The manifold `Y` is a compact surface, and the image of `i : S → Y` contains its boundary. -/
def CoversBoundary (i : S → Y) : Prop :=
  CompactSpace Y ∧ T2Space Y ∧ Module.finrank ℝ EY = 2 ∧ J.boundary Y ⊆ Set.range i

/-- On a closed surface there is no condition on the map. -/
instance {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    [CompactSpace Y] [T2Space Y] (i : S → Y) : Fact (CoversBoundary (𝓡 2) i) :=
  ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin, by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.empty_subset _⟩

/-- The boundary of a bordered field is the image of its circles. -/
instance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] (W : ChernSimons.BorderedField I G) : Fact (CoversBoundary W.IY W.incl) :=
  ⟨inferInstance, inferInstance, W.finrank_eq, W.isBoundary.2.2.1.ge⟩

end FurtherNotions

namespace FurtherTheory.WessZuminoWitten

open FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : LieGroup.InvariantQuadraticForm I G)

/-- The lagrangian `ω = -⅙ ⟨θ ∧ [θ ∧ θ]⟩`, with `θ = g⁻¹dg`: the Wess–Zumino three-form
`(1/48π²) ⟨θ ∧ [θ ∧ θ]⟩` times `-8π²`. -/
def form : (g : G) → TangentSpace I g [⋀^Fin 3]→L[ℝ] ℝ :=
  -(8 * Real.pi ^ 2) • P.wessZuminoThreeForm

/-- The number `exp (2πi x)`. -/
def phase (x : ℝ) : ℂ :=
  (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ)

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  (J : ModelWithCorners ℝ EY HY) {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y] {S : Type}

variable (I) in
/-- The smooth maps `Γ : Y → G` with boundary values `γ`. -/
abbrev Extension (i : S → Y) (γ : S → G) : Type :=
  {Γ : Y → G // ContMDiff J I ∞ Γ ∧ Γ ∘ i = γ}

variable {J} [IsManifold J ∞ Y]

/-- The two-form `⟨Ad_{g⁻¹} a ∧ g⁻¹dg⟩ = ⟨a ∧ dg g⁻¹⟩` of a one-form `a` with values in the Lie
algebra and a map `g` to the group. -/
def gaugeForm (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) (g : Y → G) :
    (y : Y) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeOne J P.trCLM a (pullback J I g (rightMaurerCartan I))

variable (o : Manifold.Orientation J Y) (i : S → Y)

/-- The Wess–Zumino–Witten line `K_γ` of a map `γ` of the boundary `i : S → Y` of an oriented
surface to `G`: the functions `τ` of the extensions `Γ : Y → G` of `γ` such that
`τ(Γ₁) = exp (2πi W(Γ₀ ∪ -Γ₁)) τ(Γ₀)`, where `W(Γ₀ ∪ -Γ₁)` is the integral of
`-⅙ ⟨θ ∧ [θ ∧ θ]⟩` over a three-chain that is bounded by the image of `Γ₀` less that of `Γ₁`. The
norm of `τ` is the modulus of its values.

These are the invariant sections of a functor with values in metrized lines. They form a line if the
functor has no holonomy, that is if the periods of the three-form are integers, as they are for an
integral form `⟨ , ⟩`; otherwise only zero is invariant.

See more: freed-classical-chern-simons p.46
See more: freed-classical-chern-simons p.15
See more: freed-classical-chern-simons p.16
Convention: in the source the form is integral and `G` compact and simply connected; outside this domain the value is a default, the invariant sections of the same functor, only zero for a form that is not integral, as p. 16 says of holonomy; `Y` is the surface fixed in the construction, any with the given boundary; surfaces and three-manifolds enter through the images of smooth fundamental cycles and chains; the norm is the supremum of the moduli, which are equal; without the source's hypotheses the space need not be a line. -/
def line [Fact (CoversBoundary J i)] (γ : S → G) :
    Submodule ℂ (lp (fun _ : Extension I J i γ => ℂ) ∞) where
  carrier := {τ | ∀ (Γ₀ Γ₁ : Extension I J i γ) (y : SmoothFundamentalCycle o 2)
    (c : SmoothSimplex I G 3 →₀ ℤ),
    chainBoundary 2 c = pushChain Γ₀.2.1 2 y.chain - pushChain Γ₁.2.1 2 y.chain →
      τ Γ₁ = phase (chainIntegral I (form P) c) * τ Γ₀}
  zero_mem' Γ₀ Γ₁ y c hc := by simp
  add_mem' {a b} ha hb Γ₀ Γ₁ y c hc := by
    simp [ha Γ₀ Γ₁ y c hc, hb Γ₀ Γ₁ y c hc, mul_add]
  smul_mem' z a ha Γ₀ Γ₁ y c hc := by
    simp [ha Γ₀ Γ₁ y c hc]
    ring

variable {o i} [Fact (CoversBoundary J i)]

/-- The element `κ` is the product of `κ₁` and `κ₂` under the multiplication
`K_γ₁ ⊗ K_γ₂ → K_γ` for the pointwise product `γ = γ₁γ₂`: for all extensions `Γ₁` and `Γ₂`,
`κ(Γ₁Γ₂) = exp (-2πi ∫_Y ⟨Γ₁^*θ ∧ Ad_{Γ₂} Γ₂^*θ⟩) κ₁(Γ₁) κ₂(Γ₂)`.

See more: freed-classical-chern-simons p.46
See more: freed-classical-chern-simons p.47
Convention: on closed surfaces `W(g₁g₂) = W(g₁) + W(g₂) + ∫σ` by (A.8), so with (A.6) the factor is `exp (-2πi ∫σ)`: the exponent has the sign for which the product does not depend on `Γ₁` and `Γ₂` and for which (A.10) and the cocycle identity (4.2) hold; (A.7) prints the opposite one. -/
def IsProduct {γ₁ γ₂ γ : S → G} (κ₁ : line P o i γ₁) (κ₂ : line P o i γ₂)
    (κ : line P o i γ) : Prop :=
  γ = γ₁ * γ₂ ∧ ∀ (Γ₁ : Extension I J i γ₁) (Γ₂ : Extension I J i γ₂) (Γ : Extension I J i γ)
    (y : SmoothFundamentalCycle o 2), Γ.1 = Γ₁.1 * Γ₂.1 →
      κ.1 Γ = phase (-chainIntegral J
        (gaugeForm P (pullback J I Γ₁.1 (leftMaurerCartan I)) Γ₂.1) y.chain) * (κ₁.1 Γ₁ * κ₂.1 Γ₂)

/-- The element `κ` of `K_∂g` is the cocycle
`c_Y(a, g) = exp (2πi ∫_Y ⟨Ad_{g⁻¹} a ∧ g^*θ⟩) exp (2πi W_Y(g))` of a one-form `a` on `Y` with
values in the Lie algebra and a map `g : Y → G`, where the value of `exp (2πi W_Y(g))` at an
extension `Γ` of `∂g` is `exp (2πi W(g ∪ -Γ))`.

See more: freed-classical-chern-simons p.28
See more: freed-classical-chern-simons p.47
Convention: the cocycle is given as the one element `κ` with these values; the source's `a` is smooth, and for another `a`, outside its domain, the integral and with it the relation is a default; `K_∂g` is taken with `Y` itself as the surface bounded by `∂Y`. -/
def IsCocycle (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) {g : Y → G}
    (hg : ContMDiff J I ∞ g) (κ : line P o i (g ∘ i)) : Prop :=
  ∀ (Γ : Extension I J i (g ∘ i)) (y : SmoothFundamentalCycle o 2)
    (c : SmoothSimplex I G 3 →₀ ℤ),
    chainBoundary 2 c = pushChain hg 2 y.chain - pushChain Γ.2.1 2 y.chain →
      κ.1 Γ = phase (chainIntegral J (gaugeForm P a g) y.chain) *
        phase (chainIntegral I (form P) c)

end FurtherTheory.WessZuminoWitten
