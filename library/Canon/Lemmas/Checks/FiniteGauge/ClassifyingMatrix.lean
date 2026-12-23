/-
The matrix elements of a bordism are the path integral of a manifold with boundary, for a class on
the base of a universal bundle.
-/
import Canon.Bordism.Bend
import Canon.FiniteGauge.MatrixElement
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingIntegral

/-!
# Matrix elements from a universal bundle

The boundary of a bordism `W` from `Y₀` to `Y₁` is the disjoint union of `Y₁` and of `Y₀` with the
opposite orientation.  The path integral of Freed and Quinn at a bundle `Q` over the whole boundary
is an element of the line of `Q`, here `Checks.GaugeTheory.boundaryIntegral`.  The numbers
`FiniteGauge.matrixElement` of a group cocycle and two path transports are the values of this
element in the trivialization that points in the fibres of `Q` and the cycles of the two ends give.

## Main definitions

* `Checks.GaugeTheory.boundaryIntegral E α hα W Q`: the path integral at a bundle over the boundary.

## Main results

* `Checks.GaugeTheory.matrixElement_eq_lineEquiv`, `Checks.GaugeTheory.matrixElement_eq`: its values
  are the matrix elements.
-/

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology
open scoped Manifold

noncomputable section

namespace Checks.GaugeTheory

/-- On an empty space every cochain has the value `1` on every chain. -/
theorem chainPhase_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] {n : ℕ}
    (φ : singularCochain X (Additive Circle) n) (z : singularChain X n) : chainPhase φ z = 1 := by
  have h : z = 0 := Finsupp.ext fun σ =>
    isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0) : X)
  rw [h, chainPhase_zero_right]

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {Y₀ Y₁ : ClosedOrientedManifold d}

variable (hα) in
/-- Over an empty manifold, the element of the line of a bundle with the value `1`. -/
def unitElement [IsEmpty Y₀.carrier] (Q : PrincipalBundleB Γ Y₀.carrier) : metrizedLine E α hα Q :=
  metrizedLine.mk (fun _ _ => 1)
    (fun _ _ _ _ => by rw [chainPhase_of_isEmpty, Circle.coe_one, one_mul])
    (fun _ _ _ _ _ _ => by rw [chainPhase_of_isEmpty, Circle.coe_one, one_mul])

variable (E α hα Y₀) in
/-- Over an empty manifold, the invariant section with the value `1`. -/
def unitSection [Finite Γ] [IsEmpty Y₀.carrier] :
    invariantSectionSpace Y₀ (universalLineBundle E α hα Y₀) :=
  invariantSectionSpace.mk (unitElement hα) ((ModuleCat.mem_sectionsSubmodule_iff
    (universalLineBundle E α hα Y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ))
      (unitElement hα)).mpr fun _ => rfl)

variable (E α hα) in
/-- **The path integral of a manifold with boundary**, for a bordism `W` whose boundary is the
outgoing end and the reversed incoming end: its value at a bundle `Q` over the boundary is the sum
of the actions of the bundles over `W` with an identification of the restriction with `Q`, divided
by the numbers of their automorphisms, an element of the line of `Q`. -/
def boundaryIntegral [Finite Γ] (W : BordismB Y₀ Y₁)
    (Q : PrincipalBundleB Γ (Y₁.sum Y₀.reverse).carrier) : metrizedLine E α hα Q :=
  universalIntegral E α hα W.bendIn (unitSection E α hα (ClosedOrientedManifold.empty d)) Q

variable [Finite Γ] {ω : (Fin (d + 1) → Γ) → Circle}
  (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

include hβ in
/-- Over an empty manifold, the state that belongs to the section with the value `1` has the value
`1`. -/
theorem stateIsometry_unitSection [IsEmpty Y₀.carrier] (τ : PathTransport Y₀.carrier Γ)
    (y : FundamentalCycle Y₀) :
    stateIsometry Y₀ hα hω T β hβ (unitSection E α hα Y₀) τ y.chain = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) Y₀.carrier
  obtain ⟨Q, S, rfl⟩ := exists_toPathTransport_eq
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) Y₀.carrier) τ
  obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
  obtain ⟨S', hS'⟩ := exists_isInduced T f
  have h : S = S' := funext fun x => isEmptyElim x
  refine (value_stateIsometry hω T β hβ (unitSection E α hα Y₀) Q (h ▸ hS') y).trans ?_
  rw [chainPhase_of_isEmpty, Circle.coe_one, inv_one, one_mul]
  rfl

include hβ in
/-- **The matrix elements are the values of the path integral at the boundary**: if the path
transport of a bundle `Q` over the boundary, for points `S` in its fibres, restricts to `τ'` on the
outgoing end and to `τ` on the incoming end, the matrix element between `τ` and `τ'` is the value at
`S`, in the line of the group cocycle, of the path integral at `Q`, for the cycle of the outgoing
end minus the cycle of the incoming end. -/
theorem matrixElement_eq_lineEquiv {W : BordismB Y₀ Y₁} {y₀ : FundamentalCycle Y₀}
    {y₁ : FundamentalCycle Y₁} (w : W.FundamentalChain y₀ y₁) {τ : PathTransport Y₀.carrier Γ}
    {τ' : PathTransport Y₁.carrier Γ} {Q : PrincipalBundleB Γ (Y₁.sum Y₀.reverse).carrier}
    {S : ∀ y, Q.proj ⁻¹' {y}} (hS : Q.toPathTransport S = PathTransport.sum τ' τ)
    {y : FundamentalCycle (Y₁.sum Y₀.reverse)}
    (hy : y.chain = singularChainPush d ContinuousMap.sumInl y₁.chain -
      singularChainPush d ContinuousMap.sumInr y₀.chain) :
    matrixElement ω hω w τ τ' =
      lineEquiv Q hα hω T β (boundaryIntegral E α hα W Q) S y := by
  let y' : FundamentalCycle (ClosedOrientedManifold.empty d) :=
    ⟨stateCycle _, isFundamentalCycle_stateCycle _⟩
  have hb : singularChainBoundary W.carrier (d + 1) w.chain =
      singularChainPush d W.bendIn.outEnd y.chain -
        singularChainPush d W.bendIn.inEnd y'.chain := by
    have h0 : y'.chain = 0 := Finsupp.ext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    have e₁ : singularChainPush d W.bendIn.outEnd (singularChainPush d
        (ContinuousMap.sumInl : C(Y₁.carrier, (Y₁.sum Y₀.reverse).carrier)) y₁.chain) =
          singularChainPush d W.outEnd y₁.chain :=
      (singularChainPush_comp d W.bendIn.outEnd ContinuousMap.sumInl y₁.chain).symm
    have e₂ : singularChainPush d W.bendIn.outEnd (singularChainPush d
        (ContinuousMap.sumInr : C(Y₀.carrier, (Y₁.sum Y₀.reverse).carrier)) y₀.chain) =
          singularChainPush d W.inEnd y₀.chain :=
      (singularChainPush_comp d W.bendIn.outEnd ContinuousMap.sumInr y₀.chain).symm
    rw [h0, map_zero, sub_zero, hy]
    exact w.boundary_eq.trans (((singularChainPush d W.bendIn.outEnd).map_sub _ _).trans
      (congrArg₂ (· - ·) e₁ e₂)).symm
  let w' : W.bendIn.FundamentalChain y' y := ⟨⟨w.chain, hb⟩, w.isFundamentalCycle⟩
  refine Eq.trans ?_ (lineEquiv_universalIntegral hω T β hβ W.bendIn (unitSection E α hα _)
    Q S w').symm
  have h₀ : ⇑W.bendIn.outEnd = Sum.elim W.outEnd W.inEnd := funext fun x => by
    rcases x with x | x <;> rfl
  have h₁ : Set.range W.bendIn.outEnd = Set.range W.inEnd ∪ Set.range W.outEnd :=
    (congrArg Set.range h₀).trans ((Set.Sum.elim_range W.outEnd W.inEnd).trans (Set.union_comm _ _))
  have h₂ : {ρ : PathTransport W.carrier Γ | ρ.comap W.bendIn.outEnd = Q.toPathTransport S} =
      {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'} := Set.ext fun ρ => by
    have e : ρ.comap W.bendIn.outEnd = PathTransport.sum (ρ.comap W.outEnd) (ρ.comap W.inEnd) :=
      PathTransport.eq_sum_comap _
    exact (iff_of_eq (congrArg₂ (· = ·) e hS)).trans
      (PathTransport.sum_eq_sum_iff.trans (and_comm (a := ρ.comap W.outEnd = τ')))
  have h₃ : ∀ ρ : PathTransport W.carrier Γ, (chainPhase (ρ.cochain ω) w'.chain : ℂ) *
      stateIsometry _ hα hω T β hβ (unitSection E α hα _) (ρ.comap W.bendIn.inEnd) y'.chain =
        (chainPhase (ρ.cochain ω) w.chain : ℂ) := fun ρ => by
    rw [stateIsometry_unitSection, mul_one]
  refine Eq.trans ?_ (congrArg (bundleIntegral (Set.range W.bendIn.outEnd)
    {ρ | ρ.comap W.bendIn.outEnd = Q.toPathTransport S}) (funext h₃)).symm
  exact (congrArg₂ (fun (A : Set W.carrier) (C : Set (PathTransport W.carrier Γ)) =>
    bundleIntegral A C fun ρ => (chainPhase (ρ.cochain ω) w.chain : ℂ)) h₁ h₂).symm

include hβ in
/-- **The matrix elements in the trivialization by a classifying map**: for a classifying map `f` of
a bundle `Q` over the boundary, and the path transports `τ`, `τ'` that belong to the points it
induces, the matrix element is, up to the phase of `β`, the value at `f` of the path integral. -/
theorem matrixElement_eq {W : BordismB Y₀ Y₁} {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁}
    (w : W.FundamentalChain y₀ y₁) {τ : PathTransport Y₀.carrier Γ}
    {τ' : PathTransport Y₁.carrier Γ} {Q : PrincipalBundleB Γ (Y₁.sum Y₀.reverse).carrier}
    {f : ClassifyingMap E Q} {S : ∀ y, Q.proj ⁻¹' {y}} (hf : IsInduced T f S)
    (hS : Q.toPathTransport S = PathTransport.sum τ' τ)
    {y : FundamentalCycle (Y₁.sum Y₀.reverse)}
    (hy : y.chain = singularChainPush d ContinuousMap.sumInl y₁.chain -
      singularChainPush d ContinuousMap.sumInr y₀.chain) :
    matrixElement ω hω w τ τ' =
      (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ)⁻¹ *
        boundaryIntegral E α hα W Q f y :=
  (matrixElement_eq_lineEquiv hω T β hβ w hS hy).trans (lineEquiv_apply hω T β hβ _ hf y)

/-- Fundamental cycles of the two ends of a bordism give one of its boundary, the cycle of the
outgoing end minus that of the incoming end. -/
theorem exists_fundamentalCycle_boundary (y₀ : FundamentalCycle Y₀) (y₁ : FundamentalCycle Y₁) :
    ∃ y : FundamentalCycle (Y₁.sum Y₀.reverse),
      y.chain = singularChainPush d ContinuousMap.sumInl y₁.chain -
        singularChainPush d ContinuousMap.sumInr y₀.chain := by
  have h : Manifold.IsFundamentalCycle Y₀.reverse.orientation (-y₀.chain) :=
    Manifold.IsFundamentalCycle.neg y₀.isFundamentalCycle
  exact ⟨⟨_, Manifold.IsFundamentalCycle.sum y₁.isFundamentalCycle h⟩,
    (congrArg (singularChainPush d ContinuousMap.sumInl y₁.chain + ·)
      (map_neg (singularChainPush d ContinuousMap.sumInr) y₀.chain)).trans
      (sub_eq_add_neg _ _).symm⟩

end Checks.GaugeTheory
