import Mathlib.GroupTheory.Index
import Mathlib.Topology.MetricSpace.Thickening
import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup

noncomputable section

open scoped MatrixGroups ENNReal NNReal Topology
open Filter

attribute [local instance] IsometryEquiv.applyMulAction

namespace Metric

variable {α : Type*} [PseudoEMetricSpace α]

/-- The *distance between two sets* `U` and `V`: the infimum of `d(u, v)` over `u ∈ U`, `v ∈ V`,
valued in `ℝ≥0∞`. It is `0` when `U` and `V` meet, and `⊤` when either is empty.
See more: thurston-gt3m-notes, §2.6, unnumbered (p. 20).
Catalogue: qt-def-distance-between-two-subsets-of-a-metric-space. -/
def infEDistSet (U V : Set α) : ℝ≥0∞ :=
  ⨅ u ∈ U, infEDist u V

/-- The *injectivity radius* `inj(x)`: half the infimum of the lengths of the non-trivial closed
loops through `x` (`Path x x` not homotopic to the constant loop, length `eVariationOn`); `⊤` if
every loop at `x` is trivial.
See more: thurston-gt3m-notes, §5.12, unnumbered (prose definition in Note, p. 120).
Catalogue: qt-def-injectivity-radius. -/
def injectivityRadius {X : Type*} [PseudoMetricSpace X] (x : X) : ℝ≥0∞ :=
  (⨅ (γ : Path x x) (_ : ¬γ.Homotopic (Path.refl x)), eVariationOn γ Set.univ) / 2

end Metric

namespace Matrix.SpecialLinearGroup

/-- The *translation length* `ρ(g)` of an isometry `g ∈ SL(2, ℂ)` of `H³`,
`2 arcosh((|tr g - 2| + |tr g + 2|) / 4)`. For `g = h · diag(μ, μ⁻¹) · h⁻¹` (a hyperbolic isometry
when `|μ| ≠ 1`) it is `2 |log |μ||`, the distance `g` moves points of its axis; it is `0` for
elliptic and parabolic `g` and for `±1`.
See more: thurston-gt3m-notes, §5.4, unnumbered (introduced in the proof of Proposition 5.4.3).
Catalogue: qt-not-translation-length. -/
def translationLength (g : SL(2, ℂ)) : ℝ :=
  2 * Real.arcosh ((‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace - 2‖ +
    ‖(g : Matrix (Fin 2) (Fin 2) ℂ).trace + 2‖) / 4)

end Matrix.SpecialLinearGroup

namespace Homeomorph

variable {X : Type*} [MetricSpace X]

/-- The *diametral distortion* of `f` on the sphere `S_r(z)`: the supremum over the infimum of
`d(f x, f y)` for `x, y ∈ S_r(z)` diametrically opposite, i.e. realising the diameter of the
sphere (`d(x, y) = diam S_r(z)`, which is `2r` in a normed space); `0` if there is no such pair.
See more: thurston-gt3m-notes, p. 110, prose.
Catalogue: qt-def-quasi-conformal-map. -/
def diametralDistortion (f : X ≃ₜ X) (z : X) (r : ℝ) : ℝ≥0∞ :=
  (⨆ (x ∈ Metric.sphere z r) (y ∈ Metric.sphere z r)
      (_ : dist x y = Metric.diam (Metric.sphere z r)), edist (f x) (f y)) /
    ⨅ (x ∈ Metric.sphere z r) (y ∈ Metric.sphere z r)
      (_ : dist x y = Metric.diam (Metric.sphere z r)), edist (f x) (f y)

/-- A homeomorphism `f` of a metric space is *`K`-quasi-conformal* if at every `z` the diametral
distortion on `S_r(z)` (over pairs realising the diameter of `S_r(z)`) has `limsup_{r → 0⁺} ≤ K`.
A conformal map is `1`-quasi-conformal; on a round sphere with its chordal metric the identity is
not `0`-quasi-conformal.
See more: thurston-gt3m-notes, p. 110, prose.
Catalogue: qt-def-quasi-conformal-map. -/
def IsQuasiconformalWith (K : ℝ≥0) (f : X ≃ₜ X) : Prop :=
  ∀ z : X, limsup (fun r => diametralDistortion f z r) (𝓝[>] 0) ≤ K

/-- A homeomorphism is *quasiconformal* if it satisfies `IsQuasiconformalWith K` for some
constant `K`.
See more: thurston-gt3m-notes, p. 110, prose.
Catalogue: qt-def-quasi-conformal-map. -/
def IsQuasiconformal (f : X ≃ₜ X) : Prop :=
  ∃ K : ℝ≥0, IsQuasiconformalWith K f

end Homeomorph

namespace MulAction

/-- An action of a group `G` on a space `X` is *discrete* if for every `x` some neighbourhood `U`
of `x` (hence every smaller one) is met by the orbit of `x` only finitely often: only finitely
many `g ∈ G` have `g • x ∈ U`.
See more: thurston-gt3m-notes, p. 64, prose.
Catalogue: qt-def-discrete-group-action. -/
def IsDiscrete (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, {g : G | g • x ∈ U}.Finite

end MulAction

/-- A *Bieberbach group*: a discrete group `Γ` of isometries of a Euclidean space `E` with an
abelian subgroup of finite index. Not required to be cocompact or torsion-free.
See more: thurston-gt3m-notes, p. 114, prose (implicit).
Catalogue: qt-def-bieberbach-group. -/
def IsBieberbachGroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Subgroup (E ≃ᵢ E)) : Prop :=
  MulAction.IsDiscrete Γ E ∧ ∃ A : Subgroup Γ, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.FiniteIndex

universe u v

/-- Two manifolds `M₁`, `M₂` are *commensurable* if they have finite-sheeted covers `M̃₁ → M₁`,
`M̃₂ → M₂` (surjective covering maps with finite fibres) with `M̃₁` homeomorphic to `M̃₂`.
See more: thurston-gt3m-notes, Definition 6.7.2.
Catalogue: qt-def-commensurable-manifolds. -/
def Manifold.Commensurable (M₁ : Type u) (M₂ : Type v) [TopologicalSpace M₁]
    [TopologicalSpace M₂] : Prop :=
  ∃ (N₁ : Type u) (N₂ : Type v) (_ : TopologicalSpace N₁) (_ : TopologicalSpace N₂)
    (p₁ : N₁ → M₁) (p₂ : N₂ → M₂),
    IsSurjectiveCoveringMap p₁ ∧ (∀ x, (p₁ ⁻¹' {x}).Finite) ∧
      IsSurjectiveCoveringMap p₂ ∧ (∀ x, (p₂ ⁻¹' {x}).Finite) ∧ Nonempty (N₁ ≃ₜ N₂)
