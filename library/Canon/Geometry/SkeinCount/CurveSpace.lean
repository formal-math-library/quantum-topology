/-
Topological types of curves, and spaces of curves.
-/
import Canon.Geometry.SkeinCount.Curve

/-!
# Spaces of curves

## Main definitions

* `SkeinsOnBranes.NodalMap.topologicalType`: the type of a nodal domain.
* `SkeinsOnBranes.HasCurveTopology`: curves near a given one are close to it off its nodes.
* `SkeinsOnBranes.NodalMap.IsCurveAt`: curves of a relative class on a moving brane.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace NodalMap

variable (u : NodalMap E X)

/-- On the boundary of the smoothed domain, `q` comes after `p`: the boundary of the normalised
domain runs from `p`, with the surface on its left and without meeting a node on its way, to `q` or
to the point that a node identifies with `q`, after which the smoothed boundary goes on from `q`. -/
def IsBoundaryStep (p q : (𝓡∂ 2).boundary u.carrier) : Prop :=
  ∃ c : ℝ → u.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c ∧
    (∀ θ, c θ ∈ (𝓡∂ 2).boundary u.carrier ∧ 0 < BorderedRiemannSurface.boundarySpeed c univ θ) ∧
    c 0 = p ∧ (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ r, s(c θ, r) ∉ u.nodes) ∧
    (s(c 1, (q : u.carrier)) ∈ u.nodes ∨ c 1 = q ∧ ∀ r, s(c 1, r) ∉ u.nodes)

open Classical in
/-- The **topological type** of the domain, as the pair `(χ, h)`: the Euler characteristic of the
smoothed domain and the number of its boundary circles, of which each elliptic node gives one.  The
arithmetic genus `g` is that with `χ = 2 - 2g - h`. -/
def topologicalType : ℤ × ℕ :=
  (u.smoothedEuler, Nat.card (Quot u.IsBoundaryStep) + (u.nodes.filter Sym2.IsDiag).card)

end NodalMap

/-- The topology of a space `Ω` of curves **is one of smooth convergence away from nodes**: for a
point `c₀`, an open set `U` around the images of its nodes and any condition open in the first
derivatives on compact sets, every point near `c₀` has, after an orientation preserving
reparametrisation over an open set containing the part of `c₀` outside `U`, a map satisfying that
condition over that set, and sends the rest of its domain into `U`; and the Euler characteristic of
the smoothed domain is locally constant. -/
def HasCurveTopology {Ω : Type*} [TopologicalSpace Ω] (curve : Ω → NodalMap E X) : Prop :=
  IsLocallyConstant (fun c => (curve c).smoothedEuler) ∧
  ∀ (c₀ : Ω) (U : Set X), IsOpen U →
    (∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ U) →
    ∀ (k : ℕ) (K : Fin k → Set (TangentBundle (𝓡∂ 2) (curve c₀).carrier))
      (O : Fin k → Set (TangentBundle 𝓘(ℝ, E) X)),
      (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧
        tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun '' K i ⊆ O i) →
      ∀ᶠ c in 𝓝 c₀, ∃ (V : Set (curve c₀).carrier) (ψ : (curve c₀).carrier → (curve c).carrier),
        IsOpen V ∧ (curve c₀).toFun ⁻¹' Uᶜ ⊆ V ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V ∧ InjOn ψ V ∧
        (∀ p ∈ V, (curve c₀).orientation.PreservesAt (curve c).orientation ψ p ∧
          (p ∈ (𝓡∂ 2).boundary (curve c₀).carrier ↔ ψ p ∈ (𝓡∂ 2).boundary (curve c).carrier)) ∧
        (∀ i, ∀ v ∈ K i, v.proj ∈ V →
          tangentMap (𝓡∂ 2) 𝓘(ℝ, E) ((curve c).toFun ∘ ψ) v ∈ O i) ∧
        (curve c).toFun '' (ψ '' V)ᶜ ⊆ U

/-- The map is a curve in `(X, L_s)` of class `A`. -/
def NodalMap.IsCurveAt (u : NodalMap E X) (B : BraneFamily σ IM M) (A : B.RelativeClass)
    (s : ℝ) : Prop :=
  (∃ v : Curve (σ s) (range (B.map s)), v.toNodalMap = u) ∧ u.HasClass B s A

end SkeinsOnBranes
