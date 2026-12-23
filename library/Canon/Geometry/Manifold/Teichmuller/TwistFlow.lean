import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Geometry.Manifold.Teichmuller.Basic
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] CharacterVariety.homTopology

universe u

variable {S : Type u} [TopologicalSpace S] {α : Set S}

namespace SplitSurface

/-- The class `[p · j(ℓ) · p⁻¹] ∈ π₁(S, x)` of a loop `ℓ` of `S|α` at `c`, transported along a path
`p` from `x` to `j(c)`: the elements of the image of `π₁(C) → π₁(S)` for the component `C ∋ c`.
See more: goldman-invariant-functions, Definition 4.2.
Catalogue: qt-def-generalized-twist-flow. -/
def loopClass (σ : SplitSurface S α) {x : S} {c : σ.carrier} (p : Path x (σ.proj c))
    (ℓ : Path c c) : FundamentalGroup.Concat S x :=
  FundamentalGroup.Concat.mk ((p.trans (ℓ.map σ.proj.continuous)).trans p.symm)

variable (σ : SplitSurface S α) (x : S) (G : Type*) [Group G] [TopologicalSpace G]

/-- A generalized twist flow about `α` on `Hom(π, G)`: a flow `{Ξ_t}_{t ∈ ℝ}` such that, for each
`φ` and each component `C` of `S|α`, `Ξ_tφ` restricts on `π₁(C)` to a trivial deformation: there is
a path `g_t = g_t(φ)` in `G` with `Ξ_tφ(y) = g_t φ(y) g_t⁻¹` for all `y ∈ π₁(C)`.
See more: goldman-invariant-functions, Definition 4.2.
Catalogue: qt-def-generalized-twist-flow. -/
structure GeneralizedTwistFlow where
  /-- The flow `Ξ_t : Hom(π, G) → Hom(π, G)`, for the pointwise topology on `Hom(π, G)`. -/
  toFlow : Flow ℝ (FundamentalGroup.Concat S x →* G)
  /-- On each `π₁(C)` the deformation `Ξ_tφ` is conjugation by a path `g_t` in `G`. -/
  isTrivialOn : ∀ (φ : FundamentalGroup.Concat S x →* G) (c : σ.carrier)
    (p : Path x (σ.proj c)), ∃ g : C(ℝ, G), ∀ (t : ℝ) (ℓ : Path c c),
      toFlow t φ (σ.loopClass p ℓ) = g t * φ (σ.loopClass p ℓ) * (g t)⁻¹

/-- A normalized generalized twist flow: a generalized twist flow together with a chosen component
`C₀` of `S|α` (through `basepoint`, with `π₁(C₀) ⊂ π` fixed by `path`) on which `Ξ_tφ = φ`. For
nonseparating `α` (`S|α` connected) this is `Ξ_tφ(y) = φ(y)` on `π₁(S|α)`; for separating `α` it is
constancy on the fundamental group of the chosen one of the two components.
See more: goldman-invariant-functions, §4.1 (after Theorem 4.3), unnumbered.
Catalogue: qt-def-normalized-generalized-twist-flow. -/
structure NormalizedGeneralizedTwistFlow extends σ.GeneralizedTwistFlow x G where
  /-- A point of the chosen component `C₀`. -/
  basepoint : σ.carrier
  /-- The path from `x` to `j(basepoint)` embedding `π₁(C₀)` in `π`. -/
  path : Path x (σ.proj basepoint)
  /-- `Ξ_tφ(y) = φ(y)` for `y ∈ π₁(C₀)`. -/
  map_loopClass : ∀ (t : ℝ) (φ : FundamentalGroup.Concat S x →* G) (ℓ : Path basepoint basepoint),
    toFlow t φ (σ.loopClass path ℓ) = φ (σ.loopClass path ℓ)

variable {x G} {E HG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ E HG} [ChartedSpace HG G]

variable {σ} in
/-- For a Lie group `G`, `ξ` is a generalized twist field about `α`: `ξ = d/dt|_{t=0} Ξ_t` for a
generalized twist flow `Ξ`, the tangent vector at `φ` read as the right-translated velocities
`ξ(φ)(y) = (d/dt|_{t=0} Ξ_tφ(y)) φ(y)⁻¹ ∈ 𝔤` (a cocycle in `Z¹(π; 𝔤_{Ad φ})`).
See more: goldman-invariant-functions, Definition 4.2 (continued).
Catalogue: qt-def-generalized-twist-field. -/
def IsGeneralizedTwistField [LieGroup I ∞ G]
    (ξ : (FundamentalGroup.Concat S x →* G) → FundamentalGroup.Concat S x → GroupLieAlgebra I G) :
    Prop :=
  ∃ Ξ : σ.GeneralizedTwistFlow x G, ∀ φ y, HasMFDerivAt 𝓘(ℝ) I
    (fun t : ℝ => Ξ.toFlow t φ y * (φ y)⁻¹) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ φ y))

end SplitSurface

namespace HNNExtension

variable {K : Type*} [Group K] {A B : Subgroup K} {e : A ≃* B} {G : Type*} [Group G]

/-- The twist about a nonseparating curve, formula (4.6): for `π = π₁(S|α) *_{β α₊ β⁻¹ = α₋}`
(stable letter `t = β`, `A = ⟨α₊⟩`, `B = ⟨α₋⟩`) and `ζ` in the centralizer of `φ(A)`, the
homomorphism equal to `φ` on `π₁(S|α)` with `β ↦ φ(β) ζ`. The flow is `t ↦ twistHom φ (ζ_t)`.
See more: goldman-invariant-functions, §4.6, formula (4.6).
Catalogue: qt-con-explicit-formula-for-the-twist-flow-about-a-nonseparating-cu. -/
def twistHom (φ : HNNExtension K A B e →* G)
    (ζ : Subgroup.centralizer ((A.map (φ.comp of) : Subgroup G) : Set G)) :
    HNNExtension K A B e →* G :=
  lift (φ.comp of) (φ t * ζ) fun a => by
    have hζ : φ (of (a : K)) * ζ = ζ * φ (of (a : K)) :=
      Subgroup.mem_centralizer_iff.1 ζ.2 _ (Subgroup.mem_map_of_mem (φ.comp of) a.2)
    simp only [MonoidHom.comp_apply]
    rw [mul_assoc, ← hζ, ← mul_assoc, ← map_mul, t_mul_of, map_mul, mul_assoc]

end HNNExtension

namespace Monoid.PushoutI

variable {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)] {H : Type*} [Group H]
  {ψ : ∀ i, H →* K i} {G : Type*} [Group G]

/-- The twist about a separating curve, formula (4.4): for `π = π₁(S₁) *_{⟨α⟩} π₁(S₂)` (the
pushout of the `π₁(Sᵢ)` over `H = ⟨α⟩`) and `ζ i` in the centralizer of `φ(H)`, the homomorphism
`y ↦ ζ i φ(y) (ζ i)⁻¹` on `π₁(Sᵢ)`. Goldman's normalized formula is `ζ = ![1, ζ]`.
See more: goldman-invariant-functions, §4.4, formula (4.4).
Catalogue: qt-con-explicit-formula-for-the-twist-flow-about-a-separating-curve. -/
def twistHom (φ : PushoutI ψ →* G)
    (ζ : ι → Subgroup.centralizer ((φ.comp (base ψ)).range : Set G)) : PushoutI ψ →* G :=
  lift (fun i => (MulAut.conj (ζ i : G)).toMonoidHom.comp (φ.comp (of i))) (φ.comp (base ψ))
    fun i => by
      ext h
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        of_apply_eq_base]
      rw [← MonoidHom.comp_apply φ (base ψ) h,
        ← Subgroup.mem_centralizer_iff.1 (ζ i).2 _ (MonoidHom.mem_range.2 ⟨h, rfl⟩),
        mul_inv_cancel_right]

end Monoid.PushoutI
