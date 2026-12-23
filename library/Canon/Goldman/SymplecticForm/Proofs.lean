/-
Proof of Goldman's theorem on the symplectic form on the smooth part of the character variety.
-/
import Canon.Goldman.SymplecticForm.Statements
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.Goldman.Representation.CurveLift

/-!
# Goldman's symplectic form: proof

The representations whose infinitesimal centraliser is the centre of the Lie algebra are a manifold
whose tangent spaces are the spaces of cocycles, a smooth quotient of an invariant open part has the
first cohomology as tangent space, and the cup product evaluated on the fundamental class is a
symplectic form on it.

## Main results

* `Goldman.symplecticForm_characterVariety_proved`: the theorem.
-/

open Set Filter Function LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology
open groupCohomology

noncomputable section

universe u

namespace Goldman

/-- A representation has the centre of the Lie algebra as infinitesimal centraliser exactly when it
lies in the locus of the centre written in the chart at the identity. -/
theorem setOf_centralizer_eq_center_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {π : Type} [Group π] :
    {φ : π →* G | ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
        (∀ γ, LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X = X) ↔
          X ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} =
      centralizerLocus G π (centerSubmodule 𝓘(ℝ, E) G) :=
  Set.ext fun φ => forall_congr' fun X => iff_congr
    (forall_congr' fun γ => Eq.congr_left (adRepresentation_apply (φ γ) X)) <|
    Iff.trans ⟨fun h Y => (lie_skew X Y).symm.trans (neg_eq_zero.2 (h Y)),
        fun h Y => (lie_skew Y X).symm.trans (neg_eq_zero.2 (h Y))⟩
      (mem_centerSubmodule_iff_bracket (G := G) X).symm

/-- **Goldman's theorem**: the cup product evaluated on the fundamental class is a symplectic form
on the smooth part of the character variety.

Route: the smooth points and the cocycles as their tangent spaces, which Goldman takes from Weil and
from his dimension count, are `Goldman.exists_localParametrization_of_fixed` (constant rank of the
differential of the relator) and `Goldman.IsLocalParametrization.exists_paramVariation_eq_of_fixed`;
the form is skew because `B` is symmetric and the cup product in degree one is skew
(`Goldman.cupSum_swap`); the quotient and its tangent spaces are
`Goldman.exists_isSmoothQuotient_of_dim` and
`Goldman.IsSmoothQuotient.exists_linearEquiv_H1_of_fixed`, all at the centre of the Lie algebra
(`Goldman.setOf_centralizer_eq_center_eq`). Departures: Poincaré duality with twisted coefficients
is replaced by the duality handle by handle on the relator chain
(`Goldman.exists_coboundary_of_forall_cupSum_eq_zero`) and its comparison with the fundamental class
through the intersection form on rational first cohomology
(`Goldman.exists_forall_linearCombination_eq_handleSum`); closedness, which Goldman takes from the
gauge theory of Atiyah and Bott, comes from the Maurer-Cartan equation along local sections of the
projection, where the exterior derivative of the form of a pair is a difference of cubic forms and
sums to zero on a cycle (`LieGroup.ChartCalculus.cyclic_fderiv_sum_cupForm_eq_zero`). -/
theorem symplecticForm_characterVariety_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type u} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hnondeg : B.Nondegenerate)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y) :
    let W : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G) := {φ | ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      (∀ γ, LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X = X) ↔
        X ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    ((∀ (h : G), ∀ φ ∈ W, (MulAut.conj h).toMonoidHom.comp φ ∈ W) ∧
      IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ G] W ∧
      ∀ φ ∈ W, IsSmoothPoint 𝓘(ℝ, E) φ) ∧
    (∀ U ⊆ W, IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ G] U →
      (∀ (h : G), ∀ φ ∈ U, (MulAut.conj h).toMonoidHom.comp φ ∈ U) →
      ActsFreelyProperlyModCenter U →
      ∃ (d : ℕ) (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
      (U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)) (p : U → M),
      U ⊆ W → IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p →
      ∃ Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
          TangentSpace (𝓡 d) (p φ),
        IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ ∧
        ∃ σ : SymplecticForm (𝓡 d) M,
          ∀ (φ : U) (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ),
            IsFundamentalGroupCycle oS x c →
            ∀ u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
              σ.toFun (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] =
                cupPairing 𝓘(ℝ, E) B φ.1 c u v := by
  intro W
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hB : ∀ (k : G) (a b : E),
      Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hsym : ∀ a b : E, Bc a b = Bc b a := fun a b => hsymm.eq a b
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := hnondeg.1
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  have hW : W = centralizerLocus G (FundamentalGroup S x)ᵐᵒᵖ (centerSubmodule 𝓘(ℝ, E) G) :=
    setOf_centralizer_eq_center_eq
  rw [hW]
  refine ⟨⟨fun h φ hφ => conjugate_mem_centralizerLocus
        (fun k _ hz => chartAd_mem_centerSubmodule 𝓘(ℝ, E) k hz) h hφ,
      isOpen_centralizerLocus e Bc hB hsym hnd le_rfl,
      fun φ hφ => isSmoothPoint_of_mem_centralizerLocus e Bc hB hsym hnd le_rfl hφ⟩,
    fun U hUW hUo hinvU hact => ⟨_, exists_isSmoothQuotient_of_dim U hUo hinvU hact e Bc hB hsym
      hnd le_rfl hUW rfl⟩,
    ⟨c₀, hc₀⟩, ?_⟩
  intro d M _ _ _ _ U p hUW hp
  choose Θ hΘ using fun φ =>
    hp.exists_linearEquiv_H1_of_fixed e Bc hB hsym hnd le_rfl hUW φ
  refine ⟨Θ, ⟨hp, hp.exists_curve_of_cocycle, fun c hc => ?_⟩, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hΘ (c 0) c 0 hc rfl 1
    refine ⟨u, fun γ => (hu γ).trans
      (velocity_eq_rightLogDeriv (c := fun t => (c t).1) γ (hc γ)).symm, ?_⟩
    refine ((hp.mdifferentiableAt_comp_of_fixed e Bc hB hsym hnd le_rfl hUW
      hc).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact hd.trans (one_smul ℝ (Θ (c 0) (H1π _ u))).symm
  · have hlc : ∀ (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
        (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ),
        Finsupp.linearCombination ℤ f c = ∑ ab ∈ c.support, (c ab : ℝ) * f ab := fun c f => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
    have hcyc : ∀ h : (FundamentalGroup S x)ᵐᵒᵖ → ℝ, ∑ ab ∈ c₀.support,
        (c₀ ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0 := fun h =>
      (hlc _ _).symm.trans (hc₀.linearCombination_coboundary oS hS h)
    obtain ⟨σ, ⟨h₁, h₂, h₃⟩, hσ⟩ := hp.exists_symplecticOver_of_fixed Θ hΘ e Bc hB hsym hnd
      le_rfl hUW hcyc hr fun f hf h1 =>
        (hlc _ fun ab => f ab.1 ab.2).symm.trans (hval c₀ hc₀ f hf h1)
    refine ⟨⟨σ, h₁, h₂, h₃⟩, fun φ c hc u v => ?_⟩
    rw [hσ, cupPairing_eq_cupSum B Bc (fun _ _ => rfl)]
    let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
      Bc (cocycleValues φ.1 u a) (chartAd 𝓘(ℝ, E) (φ.1 a) (cocycleValues φ.1 v b))
    have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b :=
      cup_cocycle hB (cocycleValues_mul u) (cocycleValues_mul v)
    have hf1 : f 1 1 = 0 := by
      show Bc (cocycleValues φ.1 u 1) _ = 0
      rw [adCocycle_one (cocycleValues_mul u), map_zero]
      rfl
    exact ((hlc c₀ _).symm.trans ((hval c₀ hc₀ f hf hf1).trans
      (hval c hc f hf hf1).symm)).trans (hlc c _)

end Goldman
