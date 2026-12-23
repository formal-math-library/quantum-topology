import Canon.AlgebraicGeometry.HodgeStructure.Polarization
import Canon.AlgebraicGeometry.Group.ProAlgebraic.FundamentalGroup
import Mathlib.Analysis.Complex.Circle

noncomputable section

open TensorProduct TopologicalSpace Opposite
open scoped Manifold Topology

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} {w : ℤ}

/-- A polarization of a Hodge representation `V = ⊕_{p+q=w} V^{p,q}` whose real points act by the
`ρ g`: a Hermitian form `B` (`B x y = ⟨y, x⟩`) preserved by every `ρ g`, for which the
decomposition is orthogonal and the twisted form `(u, u) = (-1)^q ⟨u, u⟩` is positive on
`V^{p,q} ∖ 0`.
See more: Simpson, *Higgs bundles and local systems* (1992), §5, unnumbered, prose (p. 63).
Catalogue: rt-def-polarization. -/
def IsHodgePolarization (ρ : G → Module.End ℂ V)
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧ B.IsSymm ∧
    (∀ i j, i ≠ j → ∀ x ∈ hodge i, ∀ y ∈ hodge j, B x y = 0) ∧
    ∀ i, ∀ x ∈ hodge i, x ≠ 0 → 0 < ((-1 : ℂ) ^ i.1.2 * B x x).re

/-- The predicate that an `ℝ`-bilinear form `S` on `W` is a real polarization of weight `w`: the
form `⟨u, v⟩ = i^w S(u, v̄)` is a polarization of the Hodge representation.
See more: Simpson, *Higgs bundles and local systems* (1992), §5, unnumbered, prose (p. 63).
Catalogue: rt-def-real-polarization. -/
def BilinForm.IsRealHodgePolarization {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ρ : G → Module.End ℂ (ℂ ⊗[ℝ] W))
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ (ℂ ⊗[ℝ] W))
    (S : LinearMap.BilinForm ℝ W) : Prop :=
  ∃ B : (ℂ ⊗[ℝ] W) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] W) →ₗ[ℂ] ℂ,
    (∀ x y, B x y = Complex.I ^ w * S.baseChange ℂ y (TensorProduct.complexConj ℝ W x)) ∧
      IsHodgePolarization ρ hodge B

end LinearMap

namespace HopfAlgebra

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The Hodge representation of weight `w` on `V = ℂ ⊗_ℝ W` with coaction `δ` and decomposition
`V = ⊕_{p+q=w} V^{p,q}` is a real Hodge representation for the real form `σ` of `𝔊 = Spec H`: `δ`
is defined over `ℝ` (`p : 𝔊_ℝ → GL(W)`), i.e. for every `ℂ`-point `g` and its `σ`-conjugate
`g^σ = conj ∘ g ∘ σ`, `conj((id ⊗ g)(δ x)) = (id ⊗ g^σ)(δ(conj x))` (`δ ∘ conj = (conj ⊗ σ) ∘ δ`
on points; on a real point `g^σ = g`), and `conj V^{p,q} ⊆ V^{q,p}` (hence
`V^{p,q} = conj V^{q,p}`).
See more: Simpson, *Higgs bundles and local systems* (1992), §5, unnumbered, prose (p. 63).
Catalogue: rt-def-real-hodge-representation. -/
def IsRealHodgeRepresentation (σ : RealStructure H) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {w : ℤ} (coaction : ℂ ⊗[ℝ] W →ₗ[ℂ] (ℂ ⊗[ℝ] W) ⊗[ℂ] H)
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ (ℂ ⊗[ℝ] W)) : Prop :=
  (∀ g g' : H →ₐ[ℂ] ℂ, (∀ h, g' h = starRingEnd ℂ (g (σ h))) → ∀ x,
    TensorProduct.complexConj ℝ W
        (TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ (coaction x))) =
      TensorProduct.rid ℂ _
        (g'.toLinearMap.lTensor _ (coaction (TensorProduct.complexConj ℝ W x)))) ∧
  ∀ p q (hpq : p + q = w) x, x ∈ hodge ⟨(p, q), hpq⟩ →
    TensorProduct.complexConj ℝ W x ∈ hodge ⟨(q, p), (add_comm q p).trans hpq⟩

end HopfAlgebra

/-- A polarizable variation of `K`-Hodge structure on a complex manifold `S` (`K = ℚ, ℝ`): a locally
constant sheaf `V_K` of finite-dimensional `K`-spaces, `K`-Hodge structures `h_s` on the stalks
(`V^{p,q} = conj V^{q,p}` for the real structure `V_K ⊗ ℝ`) of locally constant weight, with
holomorphic Griffiths-transversal Hodge filtration, and a flat polarization defined over `K`.
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered, p. 46.
See more: Simpson, *Higgs bundles and local systems* (1992), §4 (Q-structure), unnumbered, p. 56.
Catalogue: rt-def-real-variation-hodge-structure, rt-def-rational-variation-hodge-structure. -/
structure PolarizableVariationOfHodgeStructure (K : Type) [Field K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*}
    [TopologicalSpace M] (I : ModelWithCorners ℂ E M) [I.Boundaryless] (S : TopCat.{0})
    [ChartedSpace M S] [IsManifold I ⊤ S] where
  /-- The local system `V_K`. -/
  sheaf : S.Sheaf (ModuleCat.{0} K)
  isLocallyConstant : sheaf.IsLocallyConstant
  finiteDimensional_stalk : ∀ s, FiniteDimensional K (sheaf.presheaf.stalk s)
  /-- The Hodge structure `h_s` on the stalk at `s`. -/
  hodge : ∀ s, HodgeStructure K (sheaf.presheaf.stalk s)
  /-- The weight of `h_s`. -/
  weight : S → ℤ
  isLocallyConstant_weight : IsLocallyConstant weight
  isOfWeight : ∀ s, (hodge s).IsOfWeight (weight s)
  /-- On a trivializing open `U`, `F^p` has holomorphic, Griffiths-transversal local frames. -/
  isVariation : ∀ U : Opens S,
    (∀ s (hs : s ∈ U), Function.Bijective (sheaf.presheaf.germ U s hs).hom) →
    ∀ p : ℤ, ∃ d : ℕ, ∀ s₀ ∈ U, ∃ e : Fin d → S → ℂ ⊗[K] sheaf.presheaf.obj (op U),
      ∀ᶠ s in 𝓝 s₀, ∃ hs : s ∈ U,
        LinearIndependent ℂ (fun j => (sheaf.presheaf.germ U s hs).hom.baseChange ℂ (e j s)) ∧
        Submodule.span ℂ (Set.range fun j =>
          (sheaf.presheaf.germ U s hs).hom.baseChange ℂ (e j s)) = (hodge s).filtration p ∧
        ∀ (φ : ℂ ⊗[K] sheaf.presheaf.obj (op U) →ₗ[ℂ] ℂ) (j : Fin d),
          MDifferentiableAt I 𝓘(ℂ) (fun t => φ (e j t)) s ∧
          ((∀ x, (sheaf.presheaf.germ U s hs).hom.baseChange ℂ x ∈ (hodge s).filtration (p - 1) →
            φ x = 0) → mfderiv I 𝓘(ℂ) (fun t => φ (e j t)) s = 0)
  /-- A flat polarization defined over `K`: forms `ψ_s` polarizing `h_s`, the pairing of any two
  sections being locally constant. -/
  exists_polarization : ∃ ψ : ∀ s, LinearMap.BilinForm K (sheaf.presheaf.stalk s),
    (∀ s, (hodge s).IsPolarization (weight s) (ψ s)) ∧
    ∀ (U : Opens S) (x y : sheaf.presheaf.obj (op U)), IsLocallyConstant fun s : U =>
      ψ s ((sheaf.presheaf.germ U s s.2).hom x) ((sheaf.presheaf.germ U s s.2).hom y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  (I : ModelWithCorners ℂ E M) [I.Boundaryless] (S : TopCat.{0}) [ChartedSpace M S]
  [IsManifold I ⊤ S]

/-- A real variation of Hodge structure on `S`: a complex variation with a flat real structure
`V_ℝ` such that `V^{p,q} = conj V^{q,p}`, polarized (as Simpson's complex variations are).
See more: Simpson, *Higgs bundles and local systems* (1992), §4, unnumbered, p. 46.
Catalogue: rt-def-real-variation-hodge-structure. -/
abbrev RealVariationOfHodgeStructure := PolarizableVariationOfHodgeStructure ℝ I S

/-- A `ℚ`-variation of Hodge structure on `S`: a complex variation with a local system `V_ℚ` of
flat sections, `V_ℂ = V_ℚ ⊗ ℂ`, `V^{p,q} = conj V^{q,p}`, and a polarization defined over `ℚ`.
See more: Simpson, *Higgs bundles and local systems* (1992), §4 (Q-structure), unnumbered, p. 56.
Catalogue: rt-def-rational-variation-hodge-structure. -/
abbrev RationalVariationOfHodgeStructure := PolarizableVariationOfHodgeStructure ℚ I S

namespace HopfAlgebra

variable (H : Type*) [CommRing H] [HopfAlgebra ℂ H]

/-- A pure nonabelian Hodge structure on the pro-algebraic group `𝔊 = Spec H`: a real form `σ`, a
finitely generated subgroup `Γ` of real points, and an action `t ↦ φ_t` of the abstract group `U(1)`
on the real group (comorphisms `φ_t^*` commuting with `σ`), such that `Γ` is Zariski dense in every
algebraic quotient, `U(1) × Γ → 𝔊^an` is continuous, and `C = φ_{-1}` is a Cartan involution of
`σ`: `τ = Cσ = σC` defines a compact real form meeting every path component.
See more: Simpson, *Higgs bundles and local systems* (1992), §5, unnumbered, prose (p. 61).
Catalogue: rt-def-pure-nonabelian-hodge-structure. -/
structure PureNonabelianHodgeStructure where
  /-- The real form `𝔊_ℝ`. -/
  σ : RealStructure H
  /-- The finitely generated subgroup `Γ`. -/
  Γ : Subgroup (Points ℂ H ℂ)
  fg : Γ.FG
  real_mem : ∀ γ ∈ Γ, (γ : WithConv (H →ₐ[ℂ] ℂ)).ofConv ∈ realPoints σ
  /-- The comorphism `φ_t^*` of the automorphism by `t ∈ U(1)`. -/
  act : Circle → H ≃ₐc[ℂ] H
  act_one : ∀ h, act 1 h = h
  act_mul : ∀ (s t : Circle) h, act (s * t) h = act s (act t h)
  /-- `U(1)` acts on the real group: every `φ_t^*` commutes with `σ`. -/
  act_comm : ∀ (t : Circle) h, act t (σ h) = σ (act t h)
  zariskiDense : ∀ h : H, (∀ γ ∈ Γ, (γ : WithConv (H →ₐ[ℂ] ℂ)).ofConv h = 0) → h = 0
  continuous_act : ∀ γ ∈ Γ, @Continuous Circle (H →ₐ[ℂ] ℂ) _ (proAnalyticTopology ℂ H)
    fun t => (γ : WithConv (H →ₐ[ℂ] ℂ)).ofConv.comp (act t).toAlgEquiv.toAlgHom
  isCartanInvolution : σ.IsCartanInvolution (act (-1))

end HopfAlgebra
