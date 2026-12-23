import Canon.Geometry.Manifold.Bordism.Framed
import Canon.AlgebraicTopology.Spectrum.StableStem
import Mathlib.Topology.Homotopy.Equiv

open Set Topology
open scoped Manifold ContDiff ContinuousMap

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

universe u

namespace Manifold

/-- The closed unit disk bundle `D(TSⁿ)` of `Sⁿ ⊂ ℝⁿ × ℝ`: pairs `(x, v)` with `‖x‖ = 1`,
`⟪x, v⟫ = 0` and `‖v‖ ≤ 1`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
def diskTangentBundle (n : ℕ) : Set ((𝔼 n × ℝ) × (𝔼 n × ℝ)) :=
  {p | ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1 ∧ inner ℝ p.1.1 p.2.1 + p.1.2 * p.2.2 = 0 ∧
    ‖p.2.1‖ ^ 2 + p.2.2 ^ 2 ≤ 1}

/-- The plumbing chart `Dⁿ × Dⁿ → D(TSⁿ)` over the cap around the north pole `(0, 1)`:
`(y, w) ↦ (x, Rₓ w)` with `x = (a, c)`, `a = y / 2`, `c = √(1 - ‖a‖²)`, and `Rₓ` the rotation in the
plane of `(0, 1)` and `x` taking `(0, 1)` to `x`: `Rₓ (w, 0) = (w - ⟪w, a⟫ / (1 + c) • a, -⟪w, a⟫)`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
def plumbingChart (n : ℕ) (y w : 𝔼 n) : (𝔼 n × ℝ) × (𝔼 n × ℝ) :=
  let a : 𝔼 n := (2 : ℝ)⁻¹ • y
  let c : ℝ := √(1 - ‖a‖ ^ 2)
  ((a, c), (w - (inner ℝ w a / (1 + c)) • a, -inner ℝ w a))

/-- The plumbing relation on `D(TSⁿ) ⊔ D(TSⁿ)`: the chart point `(y, w)` of the first copy is
related to the chart point `(w, y)` of the second (base and fibre coordinates exchanged).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
def plumbingRel (n : ℕ) :
    diskTangentBundle n ⊕ diskTangentBundle n → diskTangentBundle n ⊕ diskTangentBundle n → Prop
  | .inl p, .inr q => ∃ y w : 𝔼 n, ‖y‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ p.1 = plumbingChart n y w ∧
      q.1 = plumbingChart n w y
  | _, _ => False

/-- The Kervaire manifold `M⁴ᵏ⁺²`: two copies of `D(TS²ᵏ⁺¹)` plumbed together, with the quotient
topology.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
def KervaireManifold (k : ℕ) : Type :=
  Quot (plumbingRel (2 * k + 1))

/-- The quotient topology on the Kervaire manifold.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
instance (k : ℕ) : TopologicalSpace (KervaireManifold k) := by
  unfold KervaireManifold; infer_instance

/-- The Kervaire sphere `Σ⁴ᵏ⁺¹ = ∂M⁴ᵏ⁺²`: the points of the Kervaire manifold every representative
of which has a unit fibre vector. (A unit vector of one copy over the interior of the cap is
identified with an interior point of the other copy.)
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.3, construction.
Catalogue: ht-con-kervaire-manifold-and-kervaire-sphere. -/
def kervaireSphere (k : ℕ) : Set (KervaireManifold k) :=
  {q | ∀ a, (Quot.mk _ a : KervaireManifold k) = q →
    Sum.elim (fun p : diskTangentBundle (2 * k + 1) => ‖p.1.2.1‖ ^ 2 + p.1.2.2 ^ 2)
      (fun p : diskTangentBundle (2 * k + 1) => ‖p.1.2.1‖ ^ 2 + p.1.2.2 ^ 2) a = 1}

/-- A homotopy `n`-sphere: a closed (compact, Hausdorff, boundaryless) smooth `n`-manifold with a
homotopy equivalence to `Sⁿ`, the marking; the homotopy class of the marking is the orientation.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.4, prose.
Catalogue: ht-def-group-of-homotopy-n-spheres-kervaire-milnor-group. -/
structure HomotopySphere (n : ℕ) where
  /-- The underlying manifold. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (𝔼 n) carrier]
  [isManifold : IsManifold (𝓡 n) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The marking, a homotopy equivalence to `Sⁿ`. -/
  marking : carrier ≃ₕ 𝕊 n

namespace HomotopySphere

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space

/-- An oriented h-cobordism from `M₀` to `M₁`: a compact Hausdorff smooth `(n+1)`-manifold `W` with
boundary the disjoint union of smooth embeddings `i₀ : M₀ → W`, `i₁ : M₁ → W`, both homotopy
equivalences, and `g : W → Sⁿ` with `g ∘ iₜ` homotopic to the marking of `Mₜ`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.4, prose.
Catalogue: ht-def-group-of-homotopy-n-spheres-kervaire-milnor-group. -/
def HCobordant {n : ℕ} (M₀ M₁ : HomotopySphere.{u} n) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
    (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W) (_ : T2Space W)
    (i₀ : C(M₀.carrier, W)) (i₁ : C(M₁.carrier, W)) (g : C(W, 𝕊 n)),
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ i₀ ∧ IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ i₁ ∧
    Disjoint (range i₀) (range i₁) ∧ range i₀ ∪ range i₁ = (𝓡∂ (n + 1)).boundary W ∧
    (∃ e : M₀.carrier ≃ₕ W, e.toFun = i₀) ∧ (∃ e : M₁.carrier ≃ₕ W, e.toFun = i₁) ∧
    (g.comp i₀).Homotopic M₀.marking.toFun ∧ (g.comp i₁).Homotopic M₁.marking.toFun

end HomotopySphere

/-- The Kervaire–Milnor set `Θₙ` of h-cobordism classes of homotopy `n`-spheres (the quotient by the
equivalence relation generated by oriented h-cobordism). `Θₙ` is `KervaireMilnorGroup.{0} n`; its
group law, connected sum, is not defined here.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
Theorem 1.4, prose.
Catalogue: ht-def-group-of-homotopy-n-spheres-kervaire-milnor-group. -/
def KervaireMilnorGroup (n : ℕ) : Type (u + 1) :=
  Quot (HomotopySphere.HCobordant (n := n))

end Manifold
