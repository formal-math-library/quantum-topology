/-
The path integral of a bordism, and the amplitude, from a class on the base of a universal bundle.
-/
import Canon.FiniteGauge.Amplitude
import Canon.FiniteGauge.PathIntegral
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingBoundary
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingStates
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.RelativeBundleIntegral

/-!
# The path integral from a universal bundle

Freed and Quinn integrate the exponentiated action of the bundles over a manifold `X` with boundary
over the bundles with a given boundary value `Q`: a finite sum over the classes of the pairs of a
bundle and an identification of its restriction with `Q`, each with the inverse of the order of its
group of automorphisms, whose value is an element of the line of `Q`.  For a bordism `W` the action
is a linear map of the lines of the two ends, and the sum sends an invariant section over the
incoming end to a section over the outgoing end, `Checks.GaugeTheory.universalIntegral`.  When the
incoming end is empty this is the formula for a manifold with boundary.

`FiniteGauge.IsAmplitude` is written with a group cocycle, path transports and cycles, and
`FiniteGauge.pathIntegral` with the lines of a group cocycle on surfaces.  Both agree with the sum
above, under the isometries of the spaces of states and of the lines.

## Main definitions

* `Checks.GaugeTheory.universalIntegral E α hα W v Q`: the path integral of a section.

## Main results

* `Checks.GaugeTheory.lineEquiv_universalIntegral`: its values, as integrals over flat bundles.
* `Checks.GaugeTheory.isAmplitude_iff`: a linear map of the state spaces is the amplitude exactly
  when it is the path integral of sections.
* `Checks.GaugeTheory.pathIntegral_lineBundleIso`: over a bordism of surfaces the path integral is
  `FiniteGauge.pathIntegral`.
-/

universe v

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology
open scoped Manifold

noncomputable section

namespace Checks.GaugeTheory

section Classes

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Sums over the bundles with a given boundary value.**  Let `K` be a function of the pairs of a
bundle `P` over `X` and an identification of its pull-back along `ι` with `Q` that depends only on
the path transport of `P` for points compatible with the points `S` of `Q`.  The sum of `K` over the
classes of `FiniteGauge.RelativeBundle`, with the inverse numbers of automorphisms, is the integral
over the flat bundles with the restriction of `Q`. -/
theorem finsum_relativeBundle_eq_bundleIntegral [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) [LocallyPathConnectedSpace Y] {ι : C(Y, X)}
    (hι : Function.Injective ι) (Q : PrincipalBundleB Γ Y) (S : ∀ y, Q.proj ⁻¹' {y})
    (F : PathTransport X Γ → ℂ)
    (hF : ∀ (ρ : PathTransport X Γ) (k : X → Γ), ρ.comap ι = Q.toPathTransport S →
      (∀ x ∈ Set.range ι, k x = 1) → F (ρ.gauge k) = F ρ)
    (K : ∀ P : PrincipalBundleB Γ X, ((pullbackFunctor Γ ι).obj P ⟶ Q) → ℂ)
    (hK : ∀ (P : PrincipalBundleB Γ X) (θ : (pullbackFunctor Γ ι).obj P ⟶ Q)
      (R : ∀ x, P.proj ⁻¹' {x}),
      Hom.mapPoints θ (P.pullbackPoints ι R) = S → K P θ = F (P.toPathTransport R)) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle ι Q)),
        (Nat.card (Aut c.out) : ℂ)⁻¹ * K c.out.left.of c.out.hom.iso.hom =
      bundleIntegral (Set.range ι) {ρ | ρ.comap ι = Q.toPathTransport S} F := by
  rw [← finsum_isoClass_costructuredArrow_eq_bundleIntegral hX hι Q S F hF
    (fun a => K a.left a.hom) fun a R hR => hK a.left a.hom R hR]
  have key := CostructuredArrow.finsum_isoClass_ofCore (pullbackFunctor Γ ι) Q
    (fun b : CostructuredArrow (pullbackFunctor Γ ι) Q =>
      (Nat.card (Aut b) : ℂ)⁻¹ * K b.left b.hom) fun a b ⟨e⟩ => by
        obtain ⟨R, hR⟩ := exists_mapPoints_pullbackPoints_eq hι a S
        have h := mapPoints_left_mapPoints_eq e.hom hR
        rw [Nat.card_congr e.conjAut.toEquiv, hK a.left a.hom R hR, hK b.left b.hom _ h]
        exact congrArg (fun ρ => _ * F ρ) (toPathTransport_mapPoints e.hom.left R).symm
  have hcard : ∀ a : CostructuredArrow (pullbackFunctor Γ ι).core (Core.mk Q), Nat.card (Aut a) =
      Nat.card (Aut ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj a)) := fun a =>
    Nat.card_congr (CostructuredArrow.autMulEquivOfCore (pullbackFunctor Γ ι) Q a).toEquiv
  refine Eq.trans (finsum_congr fun c => ?_) key
  exact congrArg (fun n : ℕ => (n : ℂ)⁻¹ * K c.out.left.of c.out.hom.iso.hom) (hcard c.out)

end Classes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {Y₀ Y₁ : ClosedOrientedManifold d}

/-- The isomorphism from the line of a cocycle on the base of a universal bundle to the line of a
group cocycle is compatible with the maps that a morphism `θ` of bundles induces. -/
theorem lineEquiv_universalLineMap {Y : ClosedOrientedManifold d}
    {ω : (Fin (d + 1) → Γ) → Circle} (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
    (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)
    {P Q : PrincipalBundleB Γ Y.carrier} (θ : P ⟶ Q) (l : metrizedLine E α hα P)
    (S : ∀ y, P.proj ⁻¹' {y}) (y : FundamentalCycle Y) :
    lineEquiv Q hα hω T β (universalLineMap θ l) (Hom.mapPoints θ S) y =
      lineEquiv P hα hω T β l S y := by
  have h := congrArg (fun f : (universalLineBundle E α hα Y).obj P ⟶
      (bundleLineFunctor ω hω Y).obj Q => (show nerveBundleLine ω hω Q from
        ConcreteCategory.hom f l) (Hom.mapPoints θ S) y)
    ((universalLineBundleIso Y hα hω T β hβ).hom.naturality θ)
  refine h.trans ?_
  exact congrArg (fun R => lineEquiv P hα hω T β l R y) (mapPoints_inv_mapPoints θ S)

variable (E α hα) in
/-- **The path integral over a bordism** `W`: the section over the outgoing end that an invariant
section `v` over the incoming end gives.  Its value at `Q` is the sum, over the classes of the pairs
of a bundle over `W` and an identification of its restriction to the outgoing end with `Q`, of the
action of the bundle applied to the value of `v` at its restriction to the incoming end, carried to
the line of `Q` and divided by the number of automorphisms of the pair. -/
def universalIntegral [Finite Γ] (W : BordismB Y₀ Y₁)
    (v : invariantSectionSpace Y₀ (universalLineBundle E α hα Y₀))
    (Q : PrincipalBundleB Γ Y₁.carrier) : metrizedLine E α hα Q :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)),
    (Nat.card (Aut c.out) : ℂ)⁻¹ • universalLineMap c.out.hom.iso.hom
      (boundaryAction E α hα W c.out.left.of (v (c.out.left.of.pullback W.inEnd)))

variable [Finite Γ] {ω : (Fin (d + 1) → Γ) → Circle}
  (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

/-- **The values of the path integral** in the line of a group cocycle: for points `S` in the fibres
of `Q` and a fundamental chain `w`, the value is the integral, over the flat bundles on `W` with the
restriction of `Q`, of the phase of `w` times the value of the state that belongs to `v`. -/
theorem lineEquiv_universalIntegral (W : BordismB Y₀ Y₁)
    (v : invariantSectionSpace Y₀ (universalLineBundle E α hα Y₀))
    (Q : PrincipalBundleB Γ Y₁.carrier) (S : ∀ y, Q.proj ⁻¹' {y})
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (w : W.FundamentalChain y₀ y₁) :
    lineEquiv Q hα hω T β (universalIntegral E α hα W v Q) S y₁ =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = Q.toPathTransport S} fun ρ =>
        (chainPhase (ρ.cochain ω) w.chain : ℂ) *
          stateIsometry Y₀ hα hω T β hβ v (ρ.comap W.inEnd) y₀.chain := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) Y₁.carrier
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have hι : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  rw [← finsum_relativeBundle_eq_bundleIntegral hX hι Q S _ (fun ρ k _ hk =>
    amplitude_integrand_gauge_of_eq_one hω W (stateIsometry Y₀ hα hω T β hβ v) w.chain y₀.chain
      y₁.chain y₀.isFundamentalCycle y₁.isFundamentalCycle w.boundary_eq ρ k hk)
    (fun P θ => lineEquiv Q hα hω T β (universalLineMap θ
      (boundaryAction E α hα W P (v (P.pullback W.inEnd)))) S y₁) fun P θ R hR => ?_]
  · let e : metrizedLine E α hα Q ≃ₗ[ℂ] ℂ :=
      (lineEquiv Q hα hω T β).trans (nerveBundleLine.evalEquiv S y₁)
    refine (e.toAddEquiv.map_finsum
      (fun c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)) =>
        (Nat.card (Aut c.out) : ℂ)⁻¹ • universalLineMap c.out.hom.iso.hom
          (boundaryAction E α hα W c.out.left.of (v (c.out.left.of.pullback W.inEnd))))).trans ?_
    exact finsum_congr fun c => e.map_smul _ _
  · subst hR
    refine (lineEquiv_universalLineMap hω T β hβ θ _ _ y₁).trans
      ((lineEquiv_boundaryAction hω T β hβ _ R w).trans ?_)
    have h := value_stateIsometry_eq_lineEquiv hω T β hβ v (P.pullback W.inEnd)
      (P.pullbackPoints W.inEnd R) y₀
    rw [toPathTransport_pullbackPoints] at h
    exact congrArg (fun z : ℂ => _ * z) h.symm

/-- **The amplitude is the path integral of sections**: a linear map of the state spaces of the two
ends is the amplitude of the bordism in the sense of `FiniteGauge.IsAmplitude` exactly when it
sends, under the isometries of the state spaces, every invariant section to its path integral. -/
theorem isAmplitude_iff (W : BordismB Y₀ Y₁)
    (Φ : StateSpace ω hω Y₀ →ₗ[ℂ] StateSpace ω hω Y₁) :
    IsAmplitude ω hω W Φ ↔ ∀ (v : invariantSectionSpace Y₀ (universalLineBundle E α hα Y₀))
      (Q : PrincipalBundleB Γ Y₁.carrier),
      (stateIsometry Y₁ hα hω T β hβ).symm (Φ (stateIsometry Y₀ hα hω T β hβ v)) Q =
        universalIntegral E α hα W v Q := by
  have key : ∀ (f : StateSpace ω hω Y₁) (Q : PrincipalBundleB Γ Y₁.carrier)
      (S : ∀ y, Q.proj ⁻¹' {y}) (y₁ : FundamentalCycle Y₁),
      f (Q.toPathTransport S) y₁.chain =
        lineEquiv Q hα hω T β ((stateIsometry Y₁ hα hω T β hβ).symm f Q) S y₁ := by
    intro f Q S y₁
    have h := value_stateIsometry_eq_lineEquiv hω T β hβ
      ((stateIsometry Y₁ hα hω T β hβ).symm f) Q S y₁
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  constructor
  · intro h v Q
    obtain ⟨S⟩ := Q.nonempty_points
    let y₀ : FundamentalCycle Y₀ := ⟨stateCycle Y₀, isFundamentalCycle_stateCycle Y₀⟩
    let y₁ : FundamentalCycle Y₁ := ⟨stateCycle Y₁, isFundamentalCycle_stateCycle Y₁⟩
    obtain ⟨w, hw, hb⟩ :=
      W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
    refine ((lineEquiv Q hα hω T β).trans (nerveBundleLine.evalEquiv S y₁)).injective ?_
    exact (key _ Q S y₁).symm.trans ((h _ _ w _ _ hw y₀.isFundamentalCycle y₁.isFundamentalCycle
      hb).trans (lineEquiv_universalIntegral hω T β hβ W v Q S ⟨⟨w, hb⟩, hw⟩).symm)
  · intro h f τ' w y y' hw hy hy' hb
    obtain ⟨v, rfl⟩ := (stateIsometry Y₀ hα hω T β hβ).surjective f
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) Y₁.carrier
    obtain ⟨Q, S, rfl⟩ := exists_toPathTransport_eq
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) Y₁.carrier) τ'
    refine (key _ Q S ⟨y', hy'⟩).trans ?_
    rw [h v Q]
    exact lineEquiv_universalIntegral (y₀ := ⟨y, hy⟩) (y₁ := ⟨y', hy'⟩) hω T β hβ W v Q S
      ⟨⟨w, hb⟩, hw⟩

section Surface

variable {Y₀ Y₁ : ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
  {α : singularCochain B (Additive Circle) 3}
  {hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0}
  {ω : Γ → Γ → Γ → Circle} (hω : IsMulCocycle₃B ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) 2)
  (hβ : α = E.transportCochain T (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) +
    singularCoboundary ℤ B (Additive Circle) 2 β)

/-- **The path integral of a bordism of surfaces**: the isomorphisms of the lines carry the path
integral of a section to `FiniteGauge.pathIntegral` of its image, for every fundamental chain. -/
theorem pathIntegral_lineBundleIso {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁}
    (w : W.FundamentalChain y₀ y₁)
    (v : invariantSectionSpace Y₀ (universalLineBundle E α hα Y₀))
    (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω w ⟨fun P => ConcreteCategory.hom
        ((lineBundleIso hα hω y₀ T β hβ).hom.app P) (v P),
      isInvariantSection_app (lineBundleIso hα hω y₀ T β hβ).hom v⟩ Q =
      ConcreteCategory.hom ((lineBundleIso hα hω y₁ T β hβ).hom.app Q)
        (universalIntegral E α hα W v Q) := by
  let e : metrizedLine E α hα Q ≃ₗᵢ[ℂ] (lineBundle ω hω y₁).obj Q :=
    ConcreteCategory.hom ((lineBundleIso hα hω y₁ T β hβ).hom.app Q)
  refine Eq.trans (finsum_congr fun c => ?_) (e.toLinearEquiv.toAddEquiv.map_finsum
    (fun c : Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q)) =>
      (Nat.card (Aut c.out) : ℂ)⁻¹ • universalLineMap c.out.hom.iso.hom
        (boundaryAction E α hα W c.out.left.of (v (c.out.left.of.pullback W.inEnd))))).symm
  refine Eq.trans ?_ (e.toLinearEquiv.map_smul _ _).symm
  refine congrArg (fun l : (lineBundle ω hω y₁).obj Q => (Nat.card (Aut c.out) : ℂ)⁻¹ • l) ?_
  refine (congrArg (fun l => (lineBundle ω hω y₁).map c.out.hom.iso.hom l)
    (chainAction_lineBundleIso hα hω T β hβ c.out.left.of w
      (v (c.out.left.of.pullback W.inEnd)))).trans ?_
  exact congrArg (fun f : (universalLineBundle E α hα Y₁).obj (c.out.left.of.pullback W.outEnd) ⟶
      (lineBundle ω hω y₁).obj Q => ConcreteCategory.hom f
        (boundaryAction E α hα W c.out.left.of (v (c.out.left.of.pullback W.inEnd))))
    ((lineBundleIso hα hω y₁ T β hβ).hom.naturality c.out.hom.iso.hom).symm

end Surface

end Checks.GaugeTheory
