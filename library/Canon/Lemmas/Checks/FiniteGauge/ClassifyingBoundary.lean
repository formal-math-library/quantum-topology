/-
The action of a bundle over a bordism, as a map of the lines of its two ends, from a class on the
base of a universal bundle.
-/
import Canon.FiniteGauge.BoundaryAction
import Canon.Lemmas.Checks.FiniteGauge.UniversalLine
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.ClassicalTheoryPhase

/-!
# The action on a manifold with boundary from a universal bundle

Let `P` be a principal `Γ`-bundle over an oriented manifold `X` with boundary and `α` a singular
cocycle on the base of a universal bundle.  Freed and Quinn integrate over `X` the pull-back of `α`
along a classifying map `F` of `P`; the number depends on `F`, in the way in which the elements of
the line of the boundary do, and so it is an element of that line.  For a bordism `W` from `Y₀` to
`Y₁` it is a linear map from the line of `P` over `Y₀` to the line over `Y₁`, the map
`Checks.GaugeTheory.boundaryAction`.

`FiniteGauge.PrincipalBundleB.chainAction` is written with a group cocycle `ω` and choices of a
point in every fibre.  When the singular cocycle that the universal bundle makes of `ω` differs
from `α` by a coboundary, the isomorphisms of the lines carry the one map to the other.

## Main definitions

* `Checks.GaugeTheory.boundaryAction E α hα W P`: the action of a bundle over a bordism as a map of
  the lines of the two ends.

## Main results

* `Checks.GaugeTheory.boundaryAction_apply`: its values, for every classifying map of the bundle.
* `Checks.GaugeTheory.lineEquiv_boundaryAction`: its values in the lines of a group cocycle.
* `Checks.GaugeTheory.chainAction_lineBundleIso`: over a bordism of surfaces it is
  `FiniteGauge.PrincipalBundleB.chainAction`.
-/

universe v

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology

noncomputable section

namespace Checks.GaugeTheory

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {Y₀ Y₁ : ClosedOrientedManifold d} {W : BordismB Y₀ Y₁}

section Action

variable (E α hα W) in
/-- **The action of a bundle over a bordism.**  The linear map, from the line of the bundle `P` over
the incoming end of `W` to the line of `P` over the outgoing end, that multiplies the value at the
restriction of a classifying map `F` by the value of the pulled back cocycle on a fundamental chain
of `W`.  One classifying map, which exists, fixes it, and the rule holds for all of them
(`Checks.GaugeTheory.boundaryAction_apply`). -/
def boundaryAction (P : PrincipalBundleB Γ W.carrier) :
    metrizedLine E α hα (P.pullback W.inEnd) →ₗ[ℂ] metrizedLine E α hα (P.pullback W.outEnd) :=
  let F : ClassifyingMap E P := Classical.choice (ClassifyingMap.nonempty E P)
  let y₀ : FundamentalCycle Y₀ := ⟨stateCycle Y₀, isFundamentalCycle_stateCycle Y₀⟩
  let y₁ : FundamentalCycle Y₁ := ⟨stateCycle Y₁, isFundamentalCycle_stateCycle Y₁⟩
  let hx := W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  (metrizedLine.evalEquiv (F.restrict W.outEnd) y₁).symm.toLinearMap ∘ₗ
    ((chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F.base α) hx.choose : ℂ) •
      (metrizedLine.evalEquiv (F.restrict W.inEnd) y₀).toLinearMap)

omit [ContractibleSpace E.TotalSpace] in
/-- The value on a fundamental chain of a bordism of the cocycle pulled back along a classifying map
changes with the map and with the chain by the values of the cocycle on the homotopies of the
restrictions of the maps to the two ends. -/
theorem chainPhase_fundamentalChain_mul
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    {P : PrincipalBundleB Γ W.carrier} {F F' : ClassifyingMap E P}
    (H : ClassifyingHomotopy F F') {y₀ y₀' : FundamentalCycle Y₀} {y₁ y₁' : FundamentalCycle Y₁}
    (x : W.FundamentalChain y₀ y₁) (x' : W.FundamentalChain y₀' y₁')
    (c₀ : ChainBetween
      (y₀.push ((ContinuousMap.const Y₀.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y₀.carrier)))
      (y₀'.push ((ContinuousMap.const Y₀.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y₀.carrier))))
    (c₁ : ChainBetween
      (y₁.push ((ContinuousMap.const Y₁.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y₁.carrier)))
      (y₁'.push ((ContinuousMap.const Y₁.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y₁.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F.base α) x.chain *
        chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) (H.restrict W.outEnd).base α)
          c₁.chain =
      chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) (H.restrict W.inEnd).base α)
          c₀.chain *
        chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F'.base α) x'.chain := by
  have hα' : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) (mapCoeff Circle.toUnits α) = 0 := by
    rw [singularCoboundary_mapCoeff, hα]
    exact funext fun σ => map_zero Circle.toUnits.toAdditive
  have hu : Function.Injective Circle.toUnits := fun a b h => Circle.ext (congrArg Units.val h)
  have e : ∀ {X : Type} [TopologicalSpace X] (g : C(X, B)) (z : singularChain X (d + 1)),
      chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) g (mapCoeff Circle.toUnits α)) z =
        Circle.toUnits (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) g α) z) :=
    fun g z => chainValue_mapCoeff Circle.toUnits
      (singularCochainMap ℤ (Additive Circle) (d + 1) g α) z
  have h := chainValue_fundamentalChain_mul hα' H x x' c₀ c₁
  rw [e, e, e, e, ← map_mul, ← map_mul] at h
  exact hu h

/-- **The values of the action of a bundle over a bordism**: for every classifying map `F` of `P`,
all fundamental cycles `y₀`, `y₁` of the two ends and every fundamental chain `x` between them, the
image of `l` has at the restriction of `F` to the outgoing end the value `⟨F^*α, x⟩ * l`, with `l`
taken at the restriction of `F` to the incoming end. -/
theorem boundaryAction_apply {P : PrincipalBundleB Γ W.carrier} (F : ClassifyingMap E P)
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (x : W.FundamentalChain y₀ y₁)
    (l : metrizedLine E α hα (P.pullback W.inEnd)) :
    boundaryAction E α hα W P l (F.restrict W.outEnd) y₁ =
      (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F.base α) x.chain : ℂ) *
        l (F.restrict W.inEnd) y₀ := by
  let F' : ClassifyingMap E P := Classical.choice (ClassifyingMap.nonempty E P)
  let z₀ : FundamentalCycle Y₀ := ⟨stateCycle Y₀, isFundamentalCycle_stateCycle Y₀⟩
  let z₁ : FundamentalCycle Y₁ := ⟨stateCycle Y₁, isFundamentalCycle_stateCycle Y₁⟩
  let hx := W.exists_isFundamentalCycle_boundary_eq z₀.isFundamentalCycle z₁.isFundamentalCycle
  let x' : W.FundamentalChain z₀ z₁ :=
    { chain := hx.choose
      boundary_eq := hx.choose_spec.2
      isFundamentalCycle := hx.choose_spec.1 }
  have h' : boundaryAction E α hα W P l (F'.restrict W.outEnd) z₁ =
      (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F'.base α) x'.chain : ℂ) *
        l (F'.restrict W.inEnd) z₀ :=
    (metrizedLine.evalEquiv (α := α) (hα := hα) (F'.restrict W.outEnd) z₁).apply_symm_apply _
  obtain ⟨H⟩ := ClassifyingHomotopy.nonempty F' F
  obtain ⟨c₀⟩ := nonempty_chainBetween_cylinder Y₀ z₀ y₀
  obtain ⟨c₁⟩ := nonempty_chainBetween_cylinder Y₁ z₁ y₁
  have key := congrArg (fun c : Circle => (c : ℂ)) (chainPhase_fundamentalChain_mul hα H x' x c₀ c₁)
  simp only [Circle.coe_mul] at key
  rw [metrizedLine.apply_eq_of_homotopy _ (H.restrict W.outEnd) c₁, h',
    metrizedLine.apply_eq_of_homotopy l (H.restrict W.inEnd) c₀]
  linear_combination (l (F'.restrict W.inEnd) z₀) * key

end Action

section Comparison

variable {ω : (Fin (d + 1) → Γ) → Circle} (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

/-- The cochain of the prisms between two choices of points is compatible with pull-back. -/
theorem chainPhase_prism_pullback {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (P : PrincipalBundleB Γ X) (ι : C(X', X)) (S S' : ∀ x, P.proj ⁻¹' {x})
    (y : singularChain X' d) :
    chainPhase ((P.toPathTransport S).prism ω (P.gaugeDiff S S')) (singularChainPush d ι y) =
      chainPhase (((P.pullback ι).toPathTransport (P.pullbackPoints ι S)).prism ω
        ((P.pullback ι).gaugeDiff (P.pullbackPoints ι S) (P.pullbackPoints ι S'))) y := by
  rw [chainPhase_singularChainPush, toPathTransport_pullbackPoints]
  congr 1
  funext σ
  exact ((P.toPathTransport S).prism_comap ι ω _ _ σ fun k =>
    P.gaugeDiff_pullbackPoints ι S S' _).symm

include hβ in
/-- **The action of a bundle over a bordism in the lines of a group cocycle**: the isomorphisms of
the lines turn it into the multiplication by the value, on a fundamental chain, of the singular
cocycle that a choice `S` of a point in every fibre makes of `ω`, for every `S`. -/
theorem lineEquiv_boundaryAction {P : PrincipalBundleB Γ W.carrier}
    (l : metrizedLine E α hα (P.pullback W.inEnd)) (S : ∀ x, P.proj ⁻¹' {x})
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (x : W.FundamentalChain y₀ y₁) :
    lineEquiv (P.pullback W.outEnd) hα hω T β (boundaryAction E α hα W P l)
        (P.pullbackPoints W.outEnd S) y₁ =
      (chainPhase (P.transportCochain S ω) x.chain : ℂ) *
        lineEquiv (P.pullback W.inEnd) hα hω T β l (P.pullbackPoints W.inEnd S) y₀ := by
  obtain ⟨F⟩ := ClassifyingMap.nonempty E P
  obtain ⟨S₀, hS₀⟩ := exists_isInduced T F
  have hb : singularChainBoundary W.carrier (d + 1) x.chain =
      singularChainPush d W.outEnd y₁.chain - singularChainPush d W.inEnd y₀.chain :=
    x.boundary_eq
  have h₀ : lineEquiv (P.pullback W.outEnd) hα hω T β (boundaryAction E α hα W P l)
        (P.pullbackPoints W.outEnd S₀) y₁ =
      (chainPhase (P.transportCochain S₀ ω) x.chain : ℂ) *
        lineEquiv (P.pullback W.inEnd) hα hω T β l (P.pullbackPoints W.inEnd S₀) y₀ := by
    have i₀ : IsInduced T (F.restrict W.inEnd) (P.pullbackPoints W.inEnd S₀) := fun y => hS₀ _
    have i₁ : IsInduced T (F.restrict W.outEnd) (P.pullbackPoints W.outEnd S₀) := fun y => hS₀ _
    have e : chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) F.base α) x.chain =
        chainPhase (P.transportCochain S₀ ω) x.chain *
          (chainPhase (singularCochainMap ℤ (Additive Circle) d (F.restrict W.outEnd).base β)
              y₁.chain /
            chainPhase (singularCochainMap ℤ (Additive Circle) d (F.restrict W.inEnd).base β)
              y₀.chain) := by
      rw [hβ, map_add, chainPhase_add_left, hS₀.transportCochain_eq,
        singularCochainMap_singularCoboundary, chainPhase_singularCoboundary, hb,
        chainPhase_sub_right]
      simp only [chainPhase_singularCochainMap, ← singularChainPush_comp]
      rfl
    rw [lineEquiv_apply hω T β hβ _ i₀, lineEquiv_apply hω T β hβ _ i₁, boundaryAction_apply F x, e]
    simp only [Circle.coe_mul, Circle.coe_div]
    have h1 := Circle.coe_ne_zero (chainPhase (singularCochainMap ℤ (Additive Circle) d
      (F.restrict W.outEnd).base β) y₁.chain)
    field_simp
  have h₁ := P.chainPhase_prism_boundary hω S₀ S x.chain
  rw [hb, chainPhase_sub_right, chainPhase_prism_pullback, chainPhase_prism_pullback,
    div_eq_div_iff_mul_eq_mul] at h₁
  have h₂ := congrArg (fun c : Circle => (c : ℂ)) h₁
  simp only [Circle.coe_mul] at h₂
  rw [nerveBundleLine.apply_points _ (P.pullbackPoints W.outEnd S₀), h₀,
    nerveBundleLine.apply_points (lineEquiv (P.pullback W.inEnd) hα hω T β l)
      (P.pullbackPoints W.inEnd S₀) (P.pullbackPoints W.inEnd S)]
  linear_combination (lineEquiv (P.pullback W.inEnd) hα hω T β l
    (P.pullbackPoints W.inEnd S₀) y₀) * h₂

end Comparison

section Surface

variable {Y₀ Y₁ : ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
  {α : singularCochain B (Additive Circle) 3}
  (hα : singularCoboundary ℤ B (Additive Circle) 3 α = 0)
  {ω : Γ → Γ → Γ → Circle} (hω : IsMulCocycle₃B ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) 2)
  (hβ : α = E.transportCochain T (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) +
    singularCoboundary ℤ B (Additive Circle) 2 β)

/-- **The action on a bordism of surfaces**: the isomorphisms of the lines of the ends carry the
action of a universal bundle to `FiniteGauge.PrincipalBundleB.chainAction`, for every fundamental
chain. -/
theorem chainAction_lineBundleIso (P : PrincipalBundleB Γ W.carrier)
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (x : W.FundamentalChain y₀ y₁)
    (l : metrizedLine E α hα (P.pullback W.inEnd)) :
    P.chainAction ω hω x.toChainBetween
        (ConcreteCategory.hom ((lineBundleIso hα hω y₀ T β hβ).hom.app (P.pullback W.inEnd)) l) =
      ConcreteCategory.hom ((lineBundleIso hα hω y₁ T β hβ).hom.app (P.pullback W.outEnd))
        (boundaryAction E α hα W P l) := by
  obtain ⟨S⟩ := P.nonempty_points
  refine line_ext (P.pullback W.outEnd) ω y₁.chain (P.pullbackPoints W.outEnd S) ?_
  refine (P.chainAction_apply (fun _ hc => Y₀.exists_boundary_eq hc)
    (fun _ hc => Y₁.exists_boundary_eq hc) hω x.toChainBetween S _).trans ?_
  exact (lineEquiv_boundaryAction hω.isMulCocycleOf T β hβ l S x).symm

end Surface

end Checks.GaugeTheory
