/-
Facts about the action of a homomorphism of the fundamental group, the Dijkgraaf–Witten
invariant and the amplitude: disjoint unions of simply connected spaces, the change of the model
of the charts, bordisms without points.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The action of a homomorphism and the model of the charts

* `FiniteGauge.holonomyAction₃_eq_chainPhase`: the action of a homomorphism is the action of
  every path transport with this holonomy; then its values on simply connected spaces, for the
  trivial cocycle and for a cohomologous cocycle.
* `FiniteGauge.finsum_holonomyAction₃_sum_of_simplyConnectedSpace`: on a disjoint union of two
  simply connected spaces the sum of the actions over the homomorphisms of the fundamental group
  of a component, divided by the order of the group, is `1 / |G|`; so the invariant of the
  disjoint union of two closed simply connected manifolds is `1 / |G|²`
  (`FiniteGauge.isDijkgraafWittenInvariant_sum_of_simplyConnectedSpace_iff`).
* `FiniteGauge.IsDijkgraafWittenInvariant₃.overHalfSpace`: an invariant of an oriented manifold
  charted over `ℝ³` is an invariant of the same manifold charted over the half-space.
* `FiniteGauge.amplitude_integral_of_isEmpty`, `FiniteGauge.boundary_eq_zero_of_isEmpty`: the
  integral in the amplitude of a bordism without points, and the boundary of a fundamental cycle
  of a bordism between surfaces without points.
-/

namespace FiniteGauge

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold

variable {G : Type*} [Group G] {α : G → G → G → Circle}

section HolonomyAction

variable {X : Type} [TopologicalSpace X]

/-- **The choice of the path transport is harmless.**  For a cocycle and a chain without
boundary carried by a path-connected set which contains the base point, the action of a
homomorphism `γ` of the fundamental group is the action of every path transport with holonomy
`γ`. -/
theorem holonomyAction₃_eq_chainPhase (hα : groupCohomology.IsMulCocycle₃B α) (x : X)
    (γ : FundamentalGroup X x →* G) (τ : PathTransport X G)
    (hτ : ∀ p : Path x x,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹)
    {S : Set X} (hS : IsPathConnected S) (hx : x ∈ S) {w : singularChain X 3}
    (hwS : w ∈ singularChainsIn X S 3) (hw : singularChainBoundary X 3 w = 0) :
    holonomyAction₃ α x γ w = chainPhase (τ.cochain₃ α) w := by
  have h := exists_pathTransport_holonomy x γ
  exact chainPhase_cochain₃_eq_of_forall_loop_of_mem hα τ h.choose hS hx
    (fun p => inv_injective ((h.choose_spec p).symm.trans (hτ p))) hwS hw

/-- On a simply connected space the action of the homomorphisms of the fundamental group is `1`
on every chain without boundary, for every cocycle: every flat bundle is trivial. -/
theorem holonomyAction₃_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (hα : groupCohomology.IsMulCocycle₃B α) (x : X) (γ : FundamentalGroup X x →* G)
    {w : singularChain X 3} (hw : singularChainBoundary X 3 w = 0) :
    holonomyAction₃ α x γ w = 1 :=
  chainPhase_cochain₃_eq_one_of_simplyConnectedSpace hα _ hw

/-- The action for the trivial cocycle is `1`: the untwisted theory counts bundles. -/
theorem holonomyAction₃_one (x : X) (γ : FundamentalGroup X x →* G) (w : singularChain X 3) :
    holonomyAction₃ (fun _ _ _ => (1 : Circle)) x γ w = 1 := by
  have e : ∀ τ : PathTransport X G, τ.cochain₃ (fun _ _ _ => (1 : Circle)) = 0 := fun _ => rfl
  rw [holonomyAction₃, e, chainPhase_zero_left]

/-- **The action depends on the class of the cocycle only.**  Multiplying the cocycle by the
coboundary of a function `ψ` of two group elements does not change the action on a chain
without boundary. -/
theorem holonomyAction₃_mul_coboundary (α : G → G → G → Circle) (ψ : G → G → Circle) (x : X)
    (γ : FundamentalGroup X x →* G) {w : singularChain X 3}
    (hw : singularChainBoundary X 3 w = 0) :
    holonomyAction₃
        (fun a b c => α a b c * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹)) x γ w =
      holonomyAction₃ α x γ w := by
  have e : ∀ τ : PathTransport X G, τ.cochain₃
        (fun a b c => α a b c * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹)) =
      τ.cochain₃ α + singularCoboundary ℤ X (Additive Circle) 2 (τ.cochain₂ ψ) := fun τ => by
    rw [PathTransport.singularCoboundary_cochain₂]
    rfl
  rw [holonomyAction₃, e, chainPhase_add_left, chainPhase_singularCoboundary, hw,
    chainPhase_zero_right, mul_one, holonomyAction₃]

end HolonomyAction

section Sum

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- The factor of a connected component in the invariant of a disjoint union of two simply
connected manifolds is `1 / |G|`, for every base point `q` and every cycle carried by the
component of `q`. -/
theorem finsum_holonomyAction₃_sum_of_simplyConnectedSpace [SimplyConnectedSpace M]
    [SimplyConnectedSpace M'] (hα : groupCohomology.IsMulCocycle₃B α) (q : M ⊕ M')
    {w : singularChain (M ⊕ M') 3}
    (hwS : w ∈ singularChainsIn (M ⊕ M') (connectedComponent q) 3)
    (hw : singularChainBoundary (M ⊕ M') 3 w = 0) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ᶠ γ : FundamentalGroup (M ⊕ M') q →* G, (holonomyAction₃ α q γ w : ℂ) =
      (Nat.card G : ℂ)⁻¹ := by
  obtain ⟨x₁⟩ : Nonempty M := inferInstance
  obtain ⟨x₂⟩ : Nonempty M' := inferInstance
  have hloop : ∀ (p : Path q q) (t : unitInterval), p t ∈ connectedComponent q := fun p t =>
    (isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ ⟨t, rfl⟩
  have main : ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (i : C(Y, M ⊕ M'))
      (r : C(M ⊕ M', Y)), Function.Injective i →
      (∀ x ∈ connectedComponent q, i (r x) = x) →
      (Nat.card G : ℂ)⁻¹ *
          ∑ᶠ γ : FundamentalGroup (M ⊕ M') q →* G, (holonomyAction₃ α q γ w : ℂ) =
        (Nat.card G : ℂ)⁻¹ := by
    intro Y _ _ i r hi hS
    have := subsingleton_fundamentalGroup_of_retract i r hS q hloop
    have : Unique (FundamentalGroup (M ⊕ M') q →* G) :=
      ⟨⟨1⟩, fun f => MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]⟩
    have h1 : ∀ γ, holonomyAction₃ α q γ w = 1 := fun γ =>
      chainPhase_cochain₃_eq_one_of_retract hα i r hi hS _ hwS hw
    rw [finsum_unique, h1, Circle.coe_one, mul_one]
  rcases q with p | p
  · refine main M ContinuousMap.sumInl ⟨Sum.elim id fun _ => x₁, by fun_prop⟩
      Sum.inl_injective fun x hx => ?_
    obtain ⟨y, rfl⟩ := isClopen_range_inl.connectedComponent_subset (Set.mem_range_self p) hx
    rfl
  · refine main M' ContinuousMap.sumInr ⟨Sum.elim (fun _ => x₂) id, by fun_prop⟩
      Sum.inr_injective fun x hx => ?_
    obtain ⟨y, rfl⟩ := isClopen_range_inr.connectedComponent_subset (Set.mem_range_self p) hx
    rfl

/-- **The invariant of the disjoint union of two closed simply connected manifolds** is
`1 / |G|²`, for every cocycle: the disjoint union has two connected components, and the factor
of each of them is `1 / |G|`. -/
theorem isDijkgraafWittenInvariant_sum_of_simplyConnectedSpace_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace H M']
    [IsManifold I 1 M'] [SimplyConnectedSpace M] [SimplyConnectedSpace M']
    (hα : groupCohomology.IsMulCocycle₃B α) {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I M'} {w₁ : singularChain M 3} {w₂ : singularChain M' 3}
    (hw₁ : Manifold.IsFundamentalCycle o w₁) (hb₁ : singularChainBoundary M 3 w₁ = 0)
    (hw₂ : Manifold.IsFundamentalCycle o' w₂) (hb₂ : singularChainBoundary M' 3 w₂ = 0)
    (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα (o.sum o') z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹ := by
  classical
  obtain ⟨x₁⟩ : Nonempty M := inferInstance
  obtain ⟨x₂⟩ : Nonempty M' := inferInstance
  have hl : ∀ p : M, connectedComponent (Sum.inl p : M ⊕ M') = Set.range Sum.inl := fun p =>
    Set.Subset.antisymm (isClopen_range_inl.connectedComponent_subset (Set.mem_range_self p))
      ((isPreconnected_range continuous_inl).subset_connectedComponent (Set.mem_range_self p))
  have hr : ∀ p : M', connectedComponent (Sum.inr p : M ⊕ M') = Set.range Sum.inr := fun p =>
    Set.Subset.antisymm (isClopen_range_inr.connectedComponent_subset (Set.mem_range_self p))
      ((isPreconnected_range continuous_inr).subset_connectedComponent (Set.mem_range_self p))
  let c₁ : ConnectedComponents (M ⊕ M') := ConnectedComponents.mk (Sum.inl x₁)
  let c₂ : ConnectedComponents (M ⊕ M') := ConnectedComponents.mk (Sum.inr x₂)
  have hne : c₁ ≠ c₂ := by
    intro h
    have h' : Sum.inl x₁ ∈ connectedComponent (Sum.inr x₂ : M ⊕ M') :=
      ConnectedComponents.coe_eq_coe'.1 h
    rw [hr] at h'
    obtain ⟨y, hy⟩ := h'
    exact Sum.inr_ne_inl hy
  have hall : ∀ c : ConnectedComponents (M ⊕ M'), c = c₁ ∨ c = c₂ := by
    intro c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases q with p | p
    · exact Or.inl (ConnectedComponents.coe_eq_coe'.2 (by rw [hl]; exact Set.mem_range_self p))
    · exact Or.inr (ConnectedComponents.coe_eq_coe'.2 (by rw [hr]; exact Set.mem_range_self p))
  have hprod : ∀ f : ConnectedComponents (M ⊕ M') → ℂ, ∏ᶠ c, f c = f c₁ * f c₂ := by
    intro f
    rw [finprod_eq_prod_of_mulSupport_subset f (s := {c₁, c₂}) (fun c _ => by
      rcases hall c with rfl | rfl <;> simp), Finset.prod_pair hne]
  have hsum : ∀ f : ConnectedComponents (M ⊕ M') → singularChain (M ⊕ M') 3,
      ∑ᶠ c, f c = f c₁ + f c₂ := by
    intro f
    rw [finsum_eq_sum_of_support_subset f (s := {c₁, c₂}) (fun c _ => by
      rcases hall c with rfl | rfl <;> simp), Finset.sum_pair hne]
  constructor
  · rintro ⟨x, w, -, hS, hb, -, rfl⟩
    rw [hprod, finsum_holonomyAction₃_sum_of_simplyConnectedSpace hα (x c₁) (hS c₁) (hb c₁),
      finsum_holonomyAction₃_sum_of_simplyConnectedSpace hα (x c₂) (hS c₂) (hb c₂)]
  · rintro rfl
    let x : ConnectedComponents (M ⊕ M') → M ⊕ M' := fun c =>
      if c = c₁ then Sum.inl x₁ else Sum.inr x₂
    let w : ConnectedComponents (M ⊕ M') → singularChain (M ⊕ M') 3 := fun c =>
      if c = c₁ then singularChainPush 3 ContinuousMap.sumInl w₁
      else singularChainPush 3 ContinuousMap.sumInr w₂
    have hx₁ : x c₁ = Sum.inl x₁ := if_pos rfl
    have hx₂ : x c₂ = Sum.inr x₂ := if_neg hne.symm
    have hwc₁ : w c₁ = singularChainPush 3 ContinuousMap.sumInl w₁ := if_pos rfl
    have hwc₂ : w c₂ = singularChainPush 3 ContinuousMap.sumInr w₂ := if_neg hne.symm
    have hS : ∀ c, w c ∈ singularChainsIn (M ⊕ M') (connectedComponent (x c)) 3 := by
      intro c
      rcases hall c with rfl | rfl
      · rw [hx₁, hwc₁, hl]
        exact singularChainPush_mem_singularChainsIn_of_forall 3
          (ContinuousMap.sumInl : C(M, M ⊕ M')) (T := Set.range Sum.inl) (fun x => ⟨x, rfl⟩) w₁
      · rw [hx₂, hwc₂, hr]
        exact singularChainPush_mem_singularChainsIn_of_forall 3
          (ContinuousMap.sumInr : C(M', M ⊕ M')) (T := Set.range Sum.inr) (fun x => ⟨x, rfl⟩) w₂
    have hb : ∀ c, singularChainBoundary (M ⊕ M') 3 (w c) = 0 := by
      intro c
      rcases hall c with rfl | rfl
      · rw [hwc₁, singularChainBoundary_singularChainPush, hb₁, map_zero]
      · rw [hwc₂, singularChainBoundary_singularChainPush, hb₂, map_zero]
    refine ⟨x, w, fun c => ?_, hS, hb, ?_, ?_⟩
    · rcases hall c with rfl | rfl
      · rw [hx₁]
      · rw [hx₂]
    · rw [hsum, hwc₁, hwc₂]
      exact hw₁.sum hw₂
    · rw [hprod, finsum_holonomyAction₃_sum_of_simplyConnectedSpace hα (x c₁) (hS c₁) (hb c₁),
        finsum_holonomyAction₃_sum_of_simplyConnectedSpace hα (x c₂) (hS c₂) (hb c₂)]

end Sum

/-- **The invariant does not depend on the model of the charts**: an invariant of an oriented
manifold charted over `ℝ³` is an invariant of the same manifold charted over the half-space,
with the corresponding orientation. -/
theorem IsDijkgraafWittenInvariant₃.overHalfSpace {hα : groupCohomology.IsMulCocycle₃B α}
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (h : IsDijkgraafWittenInvariant₃ α hα o z) :
    IsDijkgraafWittenInvariant₃ (M := Manifold.OverHalfSpace 3 M) α hα
      (Manifold.OverHalfSpace.orientation 3 o) z := by
  obtain ⟨x, w, hx, hS, hb, hw, hz⟩ := h
  refine ⟨x, w, hx, hS, hb, ?_, hz⟩
  have h1 := hw.overHalfSpace
  have hid : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋3⦌,
      ((TopCat.toSSet.map (TopCat.ofHom
        (Manifold.ModelChange.homeomorph (EuclideanHalfSpace.expChart 3) M
          (Manifold.chartAt_mem_source_expChart 3 M) :
            C(M, Manifold.OverHalfSpace 3 M)))).app (op ⦋3⦌)) σ =
        (show (TopCat.toSSet.obj (TopCat.of (Manifold.OverHalfSpace 3 M))) _⦋3⦌ from σ) :=
    fun σ => rfl
  rw [Finsupp.lmapDomain_apply,
    (Finsupp.mapDomain_congr fun σ _ => hid σ).trans Finsupp.mapDomain_id] at h1
  exact h1

section Empty

open BordismB

variable {hα : groupCohomology.IsMulCocycle₃B α}

/-- The integral in the amplitude of a bordism without points: one bundle, one automorphism,
action `1`. -/
theorem amplitude_integral_of_isEmpty {S S' : ClosedOrientedManifold 2} (W : BordismB S S')
    [IsEmpty W.carrier] [IsEmpty S.carrier] (f : StateSpace₃ α hα S)
    (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G)
    (w : singularChain W.carrier 3) (y : singularChain S.carrier 2) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
        (fun ρ => (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) = f τ y := by
  have hS' : IsEmpty S'.carrier := ⟨fun x => isEmptyElim (W.outEnd x)⟩
  have h₀ : PathTransport.trivial W.carrier G ∈
      ({ρ | ρ.comap W.outEnd = τ'} : Set (PathTransport W.carrier G)) :=
    PathTransport.eq_of_isEmpty _ _
  rw [bundleIntegral_eq_of_forall_gauge (Set.range W.outEnd) _ h₀
    (fun ρ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      PathTransport.eq_of_isEmpty _ _⟩)
    (fun ρ _ => by rw [PathTransport.eq_of_isEmpty ρ (PathTransport.trivial _ G)]),
    card_stabilizer_of_isEmpty, singularChain_eq_zero_of_isEmpty w, chainPhase_zero_right,
    PathTransport.eq_of_isEmpty (PathTransport.comap _ _) τ]
  simp

/-- A fundamental cycle of a bordism between surfaces without points has no boundary. -/
theorem boundary_eq_zero_of_isEmpty {S S' : ClosedOrientedManifold 2} [IsEmpty S.carrier]
    [IsEmpty S'.carrier] (W : BordismB S S') {w : singularChain W.carrier 3}
    (hw : Manifold.IsFundamentalCycle W.orientation w) :
    singularChainBoundary W.carrier 3 w = 0 := by
  refine eq_zero_of_mem_singularChainsIn_empty ?_ hw.2.1
  rw [W.boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

end Empty

end FiniteGauge
