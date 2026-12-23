/-
The Dijkgraaf–Witten invariant in every degree: the action of a flat bundle on cycles, and the
invariant of a closed manifold as the integral of the action over the flat bundles.
-/
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Covering.TransportCochainDegree
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.ClosedAmplitude
import Canon.Lemmas.FiniteGauge.HolonomyAction
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.SingularCohomology.Constant

/-!
# The Dijkgraaf–Witten invariant in every degree

Let `α` be a cocycle of degree `n` of a group `G` with values in the circle group.  The cochain
of a path transport and `α` is a singular cocycle, and a gauge transformation changes it by a
singular coboundary; so the action of a flat bundle on a cycle depends only on the class of the
bundle, and is `1` on boundaries.  With this the lemmas on the Dijkgraaf–Witten invariant of a
closed oriented `3`-manifold hold in every dimension.

## Main results

* `FiniteGauge.chainPhase_cochain_gauge_of_boundary_eq_zero`: the action on a cycle is gauge
  invariant; `FiniteGauge.chainPhase_cochain_boundary`: the action on a boundary is `1`.
* `FiniteGauge.holonomyAction_eq_chainPhase_of_forall_loop`: the action of a homomorphism of
  the fundamental group is the action of every path transport with this holonomy.
* `FiniteGauge.bundleIntegral_chainPhase_cochain_finsum`: the integral of the action over the
  flat bundles is the product over the components of the sums over the homomorphisms.
* `FiniteGauge.isDijkgraafWittenInvariant_bundleIntegral_cochain`,
  `FiniteGauge.IsDijkgraafWittenInvariant.exists_eq_bundleIntegral`,
  `FiniteGauge.IsDijkgraafWittenInvariant.unique`: the invariant of a compact manifold is the
  integral of the action over the flat bundles, and no other number.
-/

open AlgebraicTopology BordismB groupCohomology
open scoped Manifold

namespace FiniteGauge

variable {G : Type*} [Group G]

section Phase

variable {X : Type} [TopologicalSpace X] {n : ℕ} {α : (Fin n → G) → Circle}

/-- The action of a path transport, for a cocycle, on a boundary is `1`. -/
theorem chainPhase_cochain_boundary (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (τ : PathTransport X G) (b : singularChain X (n + 1)) :
    chainPhase (τ.cochain α) (singularChainBoundary X (n + 1) b) = 1 := by
  rw [← chainPhase_singularCoboundary, mem_singularCocycles_iff.1
    (τ.cochain_mem_singularCocycles hα), chainPhase_zero_left]

/-- The value on a cycle of a singular coboundary is `1`. -/
theorem chainPhase_eq_one_of_mem_singularCoboundariesB
    {φ : singularCochain X (Additive Circle) n}
    (hφ : φ ∈ singularCoboundariesB ℤ X (Additive Circle) n) {w : singularChain X n}
    (hw : singularChainBoundary X n w = 0) : chainPhase φ w = 1 := by
  cases n with
  | zero =>
    rw [show φ = 0 from hφ, chainPhase_zero_left]
  | succ m =>
    obtain ⟨ψ, rfl⟩ := hφ
    rw [chainPhase_singularCoboundary, hw, chainPhase_zero_right]

/-- The action of a path transport, for a cocycle, on a chain without boundary is invariant
under gauge transformations. -/
theorem chainPhase_cochain_gauge_of_boundary_eq_zero
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (τ : PathTransport X G) (h : X → G)
    {w : singularChain X n} (hw : singularChainBoundary X n w = 0) :
    chainPhase ((τ.gauge h).cochain α) w = chainPhase (τ.cochain α) w := by
  have e : (τ.gauge h).cochain α = τ.cochain α + ((τ.gauge h).cochain α - τ.cochain α) := by
    abel
  rw [e, chainPhase_add_left, chainPhase_eq_one_of_mem_singularCoboundariesB
    (τ.cochain_gauge_sub_mem_singularCoboundaries hα h) hw, mul_one]

/-- On a path-connected space, two path transports with the same values on the loops at one
point have the same action, for a cocycle, on every chain without boundary. -/
theorem chainPhase_cochain_eq_of_forall_loop [PathConnectedSpace X]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (τ τ' : PathTransport X G) (x₀ : X)
    (hl : ∀ p : Path x₀ x₀, τ'.toFun p = τ.toFun p) {w : singularChain X n}
    (hw : singularChainBoundary X n w = 0) :
    chainPhase (τ'.cochain α) w = chainPhase (τ.cochain α) w := by
  obtain ⟨h, -, rfl⟩ := PathTransport.exists_eq_gauge_of_forall_loop τ τ' x₀ hl
  exact chainPhase_cochain_gauge_of_boundary_eq_zero hα τ h hw

/-- Two path transports with the same values on the loops at a point of a path-connected set
`S` have the same action, for a cocycle, on every chain without boundary carried by `S`. -/
theorem chainPhase_cochain_eq_of_forall_loop_of_mem
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (τ τ' : PathTransport X G) {S : Set X}
    (hS : IsPathConnected S) {x₀ : X} (hx₀ : x₀ ∈ S)
    (hl : ∀ p : Path x₀ x₀, τ'.toFun p = τ.toFun p) {w : singularChain X n}
    (hwS : w ∈ singularChainsIn X S n) (hw : singularChainBoundary X n w = 0) :
    chainPhase (τ'.cochain α) w = chainPhase (τ.cochain α) w := by
  obtain ⟨w₀, rfl⟩ := hwS
  let ι : C(S, X) := (ContinuousMap.id X).restrict S
  change chainPhase (τ'.cochain α) (singularChainPush n ι w₀) =
    chainPhase (τ.cochain α) (singularChainPush n ι w₀)
  have hw₀ : singularChainBoundary S n w₀ = 0 := by
    have h : singularChainBoundary X n (singularChainPush n ι w₀) = 0 := hw
    rw [singularChainBoundary_singularChainPush] at h
    exact Finsupp.mapDomain_injective (singularSimplexMap_injective (n - 1) Subtype.val_injective)
      (h.trans (map_zero (singularChainPush (n - 1) ι)).symm)
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 hS
  rw [chainPhase_singularChainPush, chainPhase_singularChainPush]
  exact chainPhase_cochain_eq_of_forall_loop hα (τ.comap ι) (τ'.comap ι) ⟨x₀, hx₀⟩
    (fun p => hl (p.map ι.continuous)) hw₀

/-- **The choice of the path transport is harmless**, in every degree.  For a cocycle and a
chain without boundary carried by a path-connected set which contains the base point, the
action of a homomorphism `γ` of the fundamental group is the action of every path transport
with holonomy `γ`. -/
theorem holonomyAction_eq_chainPhase_of_forall_loop
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (x : X) (γ : FundamentalGroup X x →* G)
    (τ : PathTransport X G)
    (hτ : ∀ p : Path x x,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹)
    {S : Set X} (hS : IsPathConnected S) (hx : x ∈ S) {w : singularChain X n}
    (hwS : w ∈ singularChainsIn X S n) (hw : singularChainBoundary X n w = 0) :
    holonomyAction α x γ w = chainPhase (τ.cochain α) w := by
  have h := exists_pathTransport_holonomy x γ
  exact chainPhase_cochain_eq_of_forall_loop_of_mem hα τ h.choose hS hx
    (fun p => inv_injective ((h.choose_spec p).symm.trans (hτ p))) hwS hw

/-- The action of the holonomy of a path transport at a point of a path-connected set is the
action of the path transport, for a cocycle, on the chains without boundary carried by the
set. -/
theorem holonomyAction_holonomyHom_of_mem (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (τ : PathTransport X G) {S : Set X} (hS : IsPathConnected S) {x₀ : X} (hx₀ : x₀ ∈ S)
    {w : singularChain X n} (hwS : w ∈ singularChainsIn X S n)
    (hw : singularChainBoundary X n w = 0) :
    holonomyAction α x₀ (τ.holonomyHom x₀) w = chainPhase (τ.cochain α) w :=
  holonomyAction_eq_chainPhase_of_forall_loop hα x₀ _ τ (fun _ => rfl) hS hx₀ hwS hw

/-- **The integral of the action over the flat bundles, by components**, in every degree.  On a
compact locally path-connected space, for base points `x c` and cycles `w c` in the connected
components `c`, the integral over all flat bundles of the action on the sum of the cycles is
the product, over the components, of the sums of the actions of the homomorphisms from the
fundamental group at `x c` to `G` on `w c`, divided by the order of `G`. -/
theorem bundleIntegral_chainPhase_cochain_finsum [CompactSpace X] [LocallyPathConnectedSpace X]
    [Finite G] (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (x : ConnectedComponents X → X) (hx : ∀ c, ConnectedComponents.mk (x c) = c)
    (hfin : ∀ c, Finite (FundamentalGroup X (x c) →* G))
    (w : ConnectedComponents X → singularChain X n)
    (hw : ∀ c, w c ∈ singularChainsIn X (connectedComponent (x c)) n)
    (hb : ∀ c, singularChainBoundary X n (w c) = 0) :
    bundleIntegral (∅ : Set X) Set.univ
        (fun ρ => (chainPhase (ρ.cochain α) (∑ᶠ c, w c) : ℂ)) =
      ∏ᶠ c, (Nat.card G : ℂ)⁻¹ *
        ∑ᶠ γ : FundamentalGroup X (x c) →* G, (holonomyAction α (x c) γ (w c) : ℂ) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have := fun c => Fintype.ofFinite (FundamentalGroup X (x c) →* G)
  have hsum : ∑ᶠ c, w c = ∑ c, w c := finsum_eq_sum_of_fintype _
  have hbsum : singularChainBoundary X n (∑ᶠ c, w c) = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun c _ => hb c
  have hconn : ∀ c, IsPathConnected (connectedComponent (x c)) := fun c => by
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  choose τ hτ using fun γ : ∀ c, FundamentalGroup X (x c) →* G =>
    PathTransport.exists_forall_holonomyHom_eq x hx γ
  have hterm : ∀ γ : ∀ c, FundamentalGroup X (x c) →* G,
      (chainPhase ((τ γ).cochain α) (∑ᶠ c, w c) : ℂ) =
        ∏ c, (holonomyAction α (x c) (γ c) (w c) : ℂ) := by
    intro γ
    rw [hsum, chainPhase_sum_right]
    change Circle.coeHom _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← hτ γ c, holonomyAction_holonomyHom_of_mem hα (τ γ) (hconn c) mem_connectedComponent
      (hw c) (hb c)]
    rfl
  rw [bundleIntegral_univ_eq_finsum_forall_holonomy x hx _
    (fun ρ k => by rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k hbsum]) τ hτ,
    finsum_congr hterm, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Nat.card_fun,
    ← Nat.card_eq_fintype_card (α := ConnectedComponents X)]
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum]
  push_cast
  rw [inv_pow]

/-- The value of the cochain of a path transport of a disjoint union on a chain is the product
of the values of the cochains of its restrictions on the parts of the chain. -/
theorem chainPhase_cochain_sum {Y : Type} [TopologicalSpace Y] (α : (Fin n → G) → Circle)
    (τ : PathTransport (X ⊕ Y) G) (a₁ : singularChain X n) (a₂ : singularChain Y n) :
    chainPhase (τ.cochain α)
        (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a₁ +
          singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) a₂) =
      chainPhase ((τ.comap ContinuousMap.sumInl).cochain α) a₁ *
        chainPhase ((τ.comap ContinuousMap.sumInr).cochain α) a₂ := by
  rw [chainPhase_add_right, chainPhase_singularChainPush, chainPhase_singularChainPush]
  rfl

end Phase

section PositiveDegree

variable {X : Type} [TopologicalSpace X] {m : ℕ} {α : (Fin (m + 1) → G) → Circle}

/-- The action of the trivial path transport, for a cocycle of positive degree, on a chain
without boundary is `1`: the cochain is constant, and a constant cocycle of positive degree is
a coboundary. -/
theorem chainPhase_cochain_trivial_of_boundary_eq_zero
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {w : singularChain X (m + 1)}
    (hw : singularChainBoundary X (m + 1) w = 0) :
    chainPhase ((PathTransport.trivial X G).cochain α) w = 1 :=
  chainPhase_eq_one_of_mem_singularCoboundariesB
    (const_mem_singularCoboundaries X (Additive Circle) m (Additive.ofMul (α fun _ => 1))
      ((PathTransport.trivial X G).cochain_mem_singularCocycles hα)) hw

/-- On a simply connected space the action of every path transport, for a cocycle of positive
degree, on a chain without boundary is `1`: every flat bundle is trivial. -/
theorem chainPhase_cochain_eq_one_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (τ : PathTransport X G)
    {w : singularChain X (m + 1)} (hw : singularChainBoundary X (m + 1) w = 0) :
    chainPhase (τ.cochain α) w = 1 := by
  obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
  rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα _ h hw,
    chainPhase_cochain_trivial_of_boundary_eq_zero hα hw]

/-- On a simply connected space the action of a homomorphism of the fundamental group, for a
cocycle of positive degree, on a chain without boundary is `1`. -/
theorem holonomyAction_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (x : X) (γ : FundamentalGroup X x →* G)
    {w : singularChain X (m + 1)} (hw : singularChainBoundary X (m + 1) w = 0) :
    holonomyAction α x γ w = 1 := by
  obtain ⟨τ, hτ⟩ := exists_pathTransport_holonomy x γ
  rw [holonomyAction_eq_chainPhase_of_forall_loop hα x γ τ hτ isPathConnected_univ
    (Set.mem_univ x) (mem_singularChainsIn_univ w) hw,
    chainPhase_cochain_eq_one_of_simplyConnectedSpace hα τ hw]

/-- The action of a homomorphism of the fundamental group on a chain without boundary does not
change when the cocycle is multiplied by the coboundary of a cochain `β` of the group. -/
theorem holonomyAction_mul_mulCoboundaryOf (α : (Fin (m + 1) → G) → Circle)
    (β : (Fin m → G) → Circle) (x : X) (γ : FundamentalGroup X x →* G)
    {w : singularChain X (m + 1)} (hw : singularChainBoundary X (m + 1) w = 0) :
    holonomyAction (α * mulCoboundaryOf (1 : G →* MulAut Circle) β) x γ w =
      holonomyAction α x γ w := by
  rw [holonomyAction, PathTransport.cochain_mul, chainPhase_add_left,
    chainPhase_eq_one_of_mem_singularCoboundariesB
      (PathTransport.cochain_mulCoboundaryOf_mem_singularCoboundaries _ β) hw, mul_one,
    holonomyAction]

end PositiveDegree

section Closed

variable [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- A fundamental cycle of a bordism between manifolds without points has no boundary. -/
theorem singularChainBoundary_eq_zero_of_isEmpty {S S' : ClosedOrientedManifold d}
    [IsEmpty S.carrier] [IsEmpty S'.carrier] (W : BordismB S S')
    {w : singularChain W.carrier (d + 1)} (hw : Manifold.IsFundamentalCycle W.orientation w) :
    singularChainBoundary W.carrier (d + 1) w = 0 := by
  refine eq_zero_of_mem_singularChainsIn_empty ?_ hw.2.1
  rw [W.boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- **The integral of the action over the flat bundles is the invariant**, in every dimension.
For a bordism whose carrier has a fundamental cycle `w₀` without boundary, a closed manifold,
the integral over all flat bundles, each with the mass `1 / #Aut`, of the action on `w₀` is a
Dijkgraaf–Witten invariant. -/
theorem isDijkgraafWittenInvariant_bundleIntegral_cochain {S S' : ClosedOrientedManifold d}
    (W : BordismB S S') {w₀ : singularChain W.carrier (d + 1)}
    (hw₀ : Manifold.IsFundamentalCycle W.orientation w₀)
    (hb : singularChainBoundary W.carrier (d + 1) w₀ = 0) :
    IsDijkgraafWittenInvariant α hα W.orientation
      (bundleIntegral (∅ : Set W.carrier) Set.univ
        fun ρ => (chainPhase (ρ.cochain α) w₀ : ℂ)) := by
  obtain ⟨w, hw, -, hsum, hcyc⟩ := exists_connectedComponents_decomposition w₀
  choose x hx using fun c : ConnectedComponents W.carrier =>
    ConnectedComponents.surjective_coe c
  have hset : ∀ c, ConnectedComponents.mk ⁻¹' {c} = connectedComponent (x c) := by
    intro c
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    conv_lhs => rw [← hx c]
    exact ConnectedComponents.coe_eq_coe'
  have hloc : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have hfin : ∀ c, Finite (FundamentalGroup W.carrier (x c) →* G) := fun c =>
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier) (x c)
  have hw' : ∀ c, w c ∈ singularChainsIn W.carrier (connectedComponent (x c)) (d + 1) :=
    fun c => by
      rw [← hset c]
      exact hw c
  refine ⟨x, w, hx, hw', hcyc hb, by rw [hsum]; exact hw₀, ?_⟩
  rw [← hsum, bundleIntegral_chainPhase_cochain_finsum hα x hx hfin w hw' (hcyc hb)]

/-- A Dijkgraaf–Witten invariant of the carrier of a bordism is the integral of the action over
the flat bundles, on a fundamental cycle without boundary. -/
theorem IsDijkgraafWittenInvariant.exists_eq_bundleIntegral {S S' : ClosedOrientedManifold d}
    {W : BordismB S S'} {z : ℂ} (hz : IsDijkgraafWittenInvariant α hα W.orientation z) :
    ∃ w₀ : singularChain W.carrier (d + 1), Manifold.IsFundamentalCycle W.orientation w₀ ∧
      singularChainBoundary W.carrier (d + 1) w₀ = 0 ∧
      z = bundleIntegral (∅ : Set W.carrier) Set.univ
        fun ρ => (chainPhase (ρ.cochain α) w₀ : ℂ) := by
  obtain ⟨x, w, hx, hw, hb, hfund, rfl⟩ := hz
  have hloc : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have hfin : ∀ c, Finite (FundamentalGroup W.carrier (x c) →* G) := fun c =>
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier) (x c)
  exact ⟨∑ᶠ c, w c, hfund, singularChainBoundary_finsum_eq_zero w hb,
    (bundleIntegral_chainPhase_cochain_finsum hα x hx hfin w hw hb).symm⟩

/-- **A compact manifold has at most one Dijkgraaf–Witten invariant**, in every dimension.  Two
fundamental cycles without boundary of the carrier of a bordism differ by a boundary, on which
the action of a flat bundle is `1`, so two invariants are the same integral. -/
theorem IsDijkgraafWittenInvariant.unique {S S' : ClosedOrientedManifold d} {W : BordismB S S'}
    {z z' : ℂ} (hz : IsDijkgraafWittenInvariant α hα W.orientation z)
    (hz' : IsDijkgraafWittenInvariant α hα W.orientation z') : z = z' := by
  obtain ⟨w₀, hw₀, hb₀, rfl⟩ := hz.exists_eq_bundleIntegral
  obtain ⟨w₁, hw₁, hb₁, rfl⟩ := hz'.exists_eq_bundleIntegral
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_sub hw₀ hw₁ (hb₀.trans hb₁.symm)
  have e : w₁ = w₀ + (w₁ - w₀) := by abel
  refine congrArg _ (funext fun ρ => ?_)
  have h1 : chainPhase (ρ.cochain α) (w₁ - w₀) = 1 := by
    rw [← hb]
    exact chainPhase_cochain_boundary hα ρ b
  rw [e, chainPhase_add_right, h1, mul_one]

/-- **Every closed oriented manifold has a Dijkgraaf–Witten invariant**, in every dimension:
a bordism between manifolds without points has a fundamental cycle without boundary. -/
theorem exists_isDijkgraafWittenInvariant_of_isEmpty {S S' : ClosedOrientedManifold d}
    [IsEmpty S.carrier] [IsEmpty S'.carrier] (W : BordismB S S') :
    ∃ z : ℂ, IsDijkgraafWittenInvariant α hα W.orientation z := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w₀, hw₀, hbd⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  rw [singularChain_eq_zero_of_isEmpty y, singularChain_eq_zero_of_isEmpty y', map_zero,
    map_zero, sub_zero] at hbd
  exact ⟨_, isDijkgraafWittenInvariant_bundleIntegral_cochain W hw₀ hbd⟩

/-- **The invariant of a disjoint union is the product of the invariants**, in every dimension.
If `z₁` and `z₂` are Dijkgraaf–Witten invariants of the carriers of two bordisms, closed
manifolds, then `z₁ * z₂` is an invariant of the disjoint union: a flat bundle on the disjoint
union is a pair of flat bundles, with the pairs of automorphisms as automorphisms and the
product of the actions as action. -/
theorem IsDijkgraafWittenInvariant.sum {S₁ S₁' S₂ S₂' : ClosedOrientedManifold d}
    {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'} {z₁ z₂ : ℂ}
    (h₁ : IsDijkgraafWittenInvariant α hα W₁.orientation z₁)
    (h₂ : IsDijkgraafWittenInvariant α hα W₂.orientation z₂) :
    IsDijkgraafWittenInvariant α hα (W₁.sum W₂).orientation (z₁ * z₂) := by
  obtain ⟨w₁, hw₁, hb₁, rfl⟩ := h₁.exists_eq_bundleIntegral
  obtain ⟨w₂, hw₂, hb₂, rfl⟩ := h₂.exists_eq_bundleIntegral
  have hb : singularChainBoundary (W₁.carrier ⊕ W₂.carrier) (d + 1)
      (singularChainPush (d + 1)
          (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier)) w₁ +
        singularChainPush (d + 1)
          (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier)) w₂) = 0 := by
    rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
      hb₁, hb₂, map_zero, map_zero, add_zero]
  have key := isDijkgraafWittenInvariant_bundleIntegral_cochain (α := α) (hα := hα) (W₁.sum W₂)
    (w₀ := singularChainPush (d + 1)
        (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier)) w₁ +
      singularChainPush (d + 1)
        (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier)) w₂)
    (hw₁.sum hw₂) hb
  have hloc₁ : LocallyPathConnectedSpace W₁.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W₁.carrier
  have hloc₂ : LocallyPathConnectedSpace W₂.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W₂.carrier
  have e := bundleIntegral_sum (G := G) (∅ : Set W₁.carrier) (∅ : Set W₂.carrier) Set.univ
    Set.univ (fun ρ => (chainPhase (ρ.cochain α) w₁ : ℂ))
    (fun ρ => (chainPhase (ρ.cochain α) w₂ : ℂ))
    (fun ρ k _ _ _ => by rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k hb₁])
    (fun ρ k _ _ _ => by rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k hb₂])
    (finite_quotient_gaugeSetoid_univ
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W₁.carrier))
    (finite_quotient_gaugeSetoid_univ
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W₂.carrier))
  simp only [Set.image_empty, Set.union_self, Set.mem_univ, and_self, Set.ofPred_true] at e
  have e' : bundleIntegral (∅ : Set (W₁.carrier ⊕ W₂.carrier)) Set.univ
      (fun ρ => (chainPhase (ρ.cochain α)
        (singularChainPush (d + 1)
            (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier)) w₁ +
          singularChainPush (d + 1)
            (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier)) w₂) : ℂ)) =
      bundleIntegral (∅ : Set W₁.carrier) Set.univ
          (fun ρ => (chainPhase (ρ.cochain α) w₁ : ℂ)) *
        bundleIntegral (∅ : Set W₂.carrier) Set.univ
          fun ρ => (chainPhase (ρ.cochain α) w₂ : ℂ) := by
    rw [← e]
    refine congrArg _ (funext fun ρ => ?_)
    rw [chainPhase_cochain_sum, Circle.coe_mul]
    rfl
  rw [← e']
  exact key

/-- **Equivalent closed manifolds have the same invariant**, in every dimension: an
orientation-preserving diffeomorphism carries the flat bundles, their automorphisms and the
fundamental cycles of one manifold to those of the other. -/
theorem IsDijkgraafWittenInvariant.of_equiv {S S' : ClosedOrientedManifold d}
    {W W' : BordismB S S'} (hW : W.Equiv W') {z : ℂ}
    (hz : IsDijkgraafWittenInvariant α hα W.orientation z) :
    IsDijkgraafWittenInvariant α hα W'.orientation z := by
  obtain ⟨φ, hφ, -, -⟩ := hW
  obtain ⟨w₀, hw₀, hb₀, rfl⟩ := hz.exists_eq_bundleIntegral
  have hw' := hw₀.push_diffeomorph φ hφ
  have hb' : singularChainBoundary W'.carrier (d + 1)
      (singularChainPush (d + 1) ⟨φ, φ.continuous⟩ w₀) = 0 := by
    rw [singularChainBoundary_singularChainPush, hb₀, map_zero]
  have key := isDijkgraafWittenInvariant_bundleIntegral_cochain (α := α) (hα := hα) W' hw' hb'
  let e : W'.carrier ≃ₜ W.carrier := φ.symm.toHomeomorph
  have h := bundleIntegral_comap_homeomorph e (∅ : Set W.carrier) Set.univ
    (fun ρ => (chainPhase (ρ.cochain α) w₀ : ℂ))
    (fun ρ k _ _ _ => by rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα ρ k hb₀])
  have hC : ({ρ' | ρ'.comap (e.symm : C(W.carrier, W'.carrier)) ∈
      (Set.univ : Set (PathTransport W.carrier G))} : Set (PathTransport W'.carrier G)) =
      Set.univ := Set.eq_univ_of_forall fun _ => Set.mem_univ _
  have hF : (fun ρ' : PathTransport W'.carrier G =>
      (chainPhase ((ρ'.comap (e.symm : C(W.carrier, W'.carrier))).cochain α) w₀ : ℂ)) =
      fun ρ' => (chainPhase (ρ'.cochain α)
        (singularChainPush (d + 1) ⟨φ, φ.continuous⟩ w₀) : ℂ) :=
    funext fun ρ' => by
      rw [chainPhase_singularChainPush]
      rfl
  rw [← h, Set.preimage_empty, hC, hF]
  exact key

end Closed

end FiniteGauge
