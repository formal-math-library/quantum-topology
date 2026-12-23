/-
A sum over the bundles with a fixed boundary value, in the lines of a cocycle, is an integral
over flat bundles, and for a bordism it is the amplitude.
-/
import Canon.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.RelativeBundleIntegral
import Canon.Lemmas.FiniteGauge.StateSpaceLine

/-!
# The sum over the bundles with a fixed boundary value

Let `Y₀` and `Y₁` be spaces mapped to a space `X`, with base chains `y₀` and `y₁`, and let a
family of linear maps from the line of the pull-back of a bundle `P` on `X` to `Y₀` to the
line of its pull-back to `Y₁` be given, with the values

`(A_P l) (S|Y₁, y₁) = ⟨P^*ω(S), w⟩ * l (S|Y₀, y₀)`

for a fixed singular `3`-chain `w` of `X`: the rule of the exponentiated action of a bundle on
a manifold with boundary.  This file computes the sum, over the isomorphism classes of the
pairs `(P, θ)` of a bundle on `X` and an identification `θ` of its pull-back to `Y₁` with a
bundle `Q`, of `(1 / #Aut (P, θ)) • L(θ) (A_P (v (P|Y₀)))`, for an invariant section `v`: its
value at a choice of points of `Q` and at `y₁` is the integral, over the flat bundles on `X`
that restrict to the path transport of `Q`, of the value of the cochain of the flat bundle on
`w` times the value of the section on the restriction to `Y₀`.  For a bordism, a chain that
represents its fundamental class and the section of a state, this is the amplitude of the
bordism applied to the state.

## Main results

* `FiniteGauge.lineEval`, `FiniteGauge.lineEval_injective`: evaluation at a choice of points
  and the base chain, an injective additive map on the line of a bundle.
* `FiniteGauge.finsum_lineBundle_map_apply_eq_bundleIntegral`: the sum is an integral over flat
  bundles.
* `FiniteGauge.finsum_lineBundle_map_toLineSections`: for a bordism and the section of a state
  the sum is the section of the amplitude applied to the state.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y₀ Y₁ : Type} [TopologicalSpace X] [TopologicalSpace Y₀]
  [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {ω : Γ → Γ → Γ → Circle}

/-- The value at a choice of points and the base chain, as an additive map from the line of a
bundle to the complex numbers. -/
def lineEval (hω : groupCohomology.IsMulCocycle₃B ω) (y₁ : singularChain Y₁ 2)
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (Q : PrincipalBundleB Γ Y₁) (Sec : ∀ y, Q.proj ⁻¹' {y}) :
    (cycleLineBundle ω hω y₁).obj Q →+ ℂ where
  toFun l := l.1 Sec (homologousChains.base y₁)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An element of the line of a bundle is determined by its value at one choice of points and
the base chain. -/
theorem lineEval_injective (hω : groupCohomology.IsMulCocycle₃B ω) (y₁ : singularChain Y₁ 2)
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (Q : PrincipalBundleB Γ Y₁) (Sec : ∀ y, Q.proj ⁻¹' {y}) :
    Function.Injective (lineEval hω y₁ Q Sec) :=
  (injective_iff_map_eq_zero _).2 fun l hl => Q.line_eq_zero_of_apply_eq_zero y₁ ω Sec l hl

/-- **The sum over the bundles with a fixed boundary value is an integral over flat bundles.**
For a family `A` of linear maps of lines with the values of the exponentiated action on the
chain `w`, and an invariant section `v` whose values at the base chain are given by a function
`g` of the path transports, the sum of `(1 / #Aut (P, θ)) • L(θ) (A_P (v (P|Y₀)))` over the
classes of the pairs `(P, θ)` takes, at a choice of points of `Q` and at the base chain, the
value of the integral of `⟨ρ^*ω, w⟩ * g (ρ|Y₀)` over the flat bundles `ρ` on `X` that restrict
to the path transport of `Q`. -/
theorem finsum_lineBundle_map_apply_eq_bundleIntegral [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) [LocallyPathConnectedSpace Y₁]
    (hι₁ : Function.Injective ι₁) (hω : groupCohomology.IsMulCocycle₃B ω)
    (y₀ : singularChain Y₀ 2)
    [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
    (y₁ : singularChain Y₁ 2)
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (w : singularChain X 3)
    (A : ∀ P : PrincipalBundleB Γ X, (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) →ₗ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁))
    (hA : ∀ (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
      (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)),
      (A P l).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) =
        (P.chainWeight ω S w : ℂ) * l.1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀))
    (v : ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (g : PathTransport Y₀ Γ → ℂ)
    (hv : ∀ (P₀ : PrincipalBundleB Γ Y₀) (S₀ : ∀ y, P₀.proj ⁻¹' {y}),
      (v.1 P₀ : P₀.line ω y₀).1 S₀ (homologousChains.base y₀) = g (P₀.toPathTransport S₀))
    (Q : PrincipalBundleB Γ Y₁) (Sec : ∀ y, Q.proj ⁻¹' {y})
    (hF : ∀ (ρ : PathTransport X Γ) (k : X → Γ), ρ.comap ι₁ = Q.toPathTransport Sec →
      (∀ x ∈ Set.range ι₁, k x = 1) →
        (chainPhase ((ρ.gauge k).cochain₃ ω) w : ℂ) * g ((ρ.gauge k).comap ι₀) =
          (chainPhase (ρ.cochain₃ ω) w : ℂ) * g (ρ.comap ι₀)) :
    (∑ᶠ c : Quotient (isIsomorphicSetoid
        (CostructuredArrow (PrincipalBundleB.pullbackFunctor Γ ι₁) Q)),
      ((Nat.card (Aut c.out) : ℂ)⁻¹ • (cycleLineBundle ω hω y₁).map c.out.hom
        (A c.out.left (v.1 (c.out.left.pullback ι₀))) : (cycleLineBundle ω hω y₁).obj Q)).1 Sec
        (homologousChains.base y₁) =
      bundleIntegral (Set.range ι₁) {ρ | ρ.comap ι₁ = Q.toPathTransport Sec} fun ρ =>
        (chainPhase (ρ.cochain₃ ω) w : ℂ) * g (ρ.comap ι₀) := by
  have h := AddMonoidHom.map_finsum_of_injective (lineEval hω y₁ Q Sec)
    (lineEval_injective hω y₁ Q Sec)
    (fun c : Quotient (isIsomorphicSetoid
        (CostructuredArrow (PrincipalBundleB.pullbackFunctor Γ ι₁) Q)) =>
      ((Nat.card (Aut c.out) : ℂ)⁻¹ • (cycleLineBundle ω hω y₁).map c.out.hom
        (A c.out.left (v.1 (c.out.left.pullback ι₀))) : (cycleLineBundle ω hω y₁).obj Q))
  refine h.trans ?_
  refine Eq.trans ?_ (finsum_isoClass_costructuredArrow_eq_bundleIntegral hX hι₁ Q Sec
    (fun ρ => (chainPhase (ρ.cochain₃ ω) w : ℂ) * g (ρ.comap ι₀)) hF
    (fun a => ((cycleLineBundle ω hω y₁).map a.hom
      (A a.left (v.1 (a.left.pullback ι₀)))).1 Sec (homologousChains.base y₁)) fun a S hS => ?_)
  · rfl
  · let θ : a.left.pullback ι₁ ⟶ Q := a.hom
    have hθ : PrincipalBundleB.Hom.mapPoints (inv θ) Sec = a.left.pullbackPoints ι₁ S :=
      (congrArg (PrincipalBundleB.Hom.mapPoints (inv θ)) hS.symm).trans
        (PrincipalBundleB.mapPoints_inv_mapPoints θ _)
    change (A a.left (v.1 (a.left.pullback ι₀))).1 (PrincipalBundleB.Hom.mapPoints (inv θ) Sec)
      (homologousChains.base y₁) = _
    rw [hθ, hA, hv, PrincipalBundleB.toPathTransport_pullbackPoints]
    rfl

/-- **The sum over the bundles on a bordism with a fixed boundary value is the amplitude.**
Let `W` be a bordism between closed oriented surfaces with fundamental cycles `y₀` and `y₁`,
`w` a chain that represents the fundamental class of `W` with `∂w = y₁ - y₀`, and `A` a family
of linear maps of lines with the values of the exponentiated action on `w`.  For a state `f` of
the incoming surface, the sum of `(1 / #Aut (P, θ)) • L(θ) (A_P (v (P|Y₀)))` over the classes
of the bundles on `W` with boundary value `Q`, `v` being the section of `f`, is the value at
`Q` of the section of the amplitude of `W` applied to `f`. -/
theorem finsum_lineBundle_map_toLineSections [Finite Γ] {hω : groupCohomology.IsMulCocycle₃B ω}
    {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁)
    {y₀ : singularChain Y₀.carrier 2}
    [Fact (singularChainBoundary Y₀.carrier 2 y₀ = 0)]
    {y₁ : singularChain Y₁.carrier 2}
    [Fact (singularChainBoundary Y₁.carrier 2 y₁ = 0)]
    (h₀ : Manifold.IsFundamentalCycle Y₀.orientation y₀)
    (h₁ : Manifold.IsFundamentalCycle Y₁.orientation y₁) {w : singularChain W.carrier 3}
    (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hb : singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y₁ - singularChainPush 2 W.inEnd y₀)
    (A : ∀ P : PrincipalBundleB Γ W.carrier, (cycleLineBundle ω hω y₀).obj (P.pullback W.inEnd) →ₗ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback W.outEnd))
    (hA : ∀ (P : PrincipalBundleB Γ W.carrier) (S : ∀ x, P.proj ⁻¹' {x})
      (l : (cycleLineBundle ω hω y₀).obj (P.pullback W.inEnd)),
      (A P l).1 (P.pullbackPoints W.outEnd S) (homologousChains.base y₁) =
        (P.chainWeight ω S w : ℂ) *
          l.1 (P.pullbackPoints W.inEnd S) (homologousChains.base y₀))
    (f : StateSpace₃ ω hω Y₀) (Q : PrincipalBundleB Γ Y₁.carrier) :
    (∑ᶠ c : Quotient (isIsomorphicSetoid
        (CostructuredArrow (PrincipalBundleB.pullbackFunctor Γ W.outEnd) Q)),
      ((Nat.card (Aut c.out) : ℂ)⁻¹ • (cycleLineBundle ω hω y₁).map c.out.hom
        (A c.out.left ((StateSpace₃.toLineSections h₀ f).1 (c.out.left.pullback W.inEnd))) :
        (cycleLineBundle ω hω y₁).obj Q)) =
      (StateSpace₃.toLineSections h₁ (amplitude ω hω W f)).1 Q := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) Y₁.carrier
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  have hι₁ : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  obtain ⟨Sec⟩ := Q.nonempty_points
  apply lineEval_injective hω y₁ Q Sec
  have key := finsum_lineBundle_map_apply_eq_bundleIntegral hX hι₁ hω y₀ y₁ w A hA
    (StateSpace₃.toLineSections h₀ f) (fun τ => f τ y₀) (fun _ _ => rfl) Q Sec fun ρ k _ hk =>
      amplitude_integrand_gauge hω W f w y₀ y₁ h₀ h₁ hb ρ k hk
  refine key.trans ?_
  exact (isAmplitude_amplitude W f (Q.toPathTransport Sec) w y₀ y₁ hw h₀ h₁ hb).symm

end FiniteGauge
