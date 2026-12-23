/-
The integral over flat bundles sliced by the restriction to a connected closed piece.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.FiniteGauge.PointedBundles

/-!
# Slicing the integral over flat bundles by a connected piece

Let `i` be an injective map from a path-connected space `Y`, with a point `x`, to `X`, whose
image misses the set `B`, and let `τ γ` be one path transport on `Y` for every homomorphism `γ`
from the fundamental group of `Y` at `x` to the finite group `G`, with holonomy `γ`.  The
integral over the flat bundles on `X` relative to `B` is then `1 / |G|` times the sum over `γ` of
the integrals over the bundles which restrict to `τ γ`, relative to `B` and the image of `i`.
For a bordism, `B` the outgoing end and `Y` the incoming one, this expresses the amplitude by
its matrix elements between homomorphisms.

## Main results

* `FiniteGauge.bundleIntegral_eq_finsum_restriction`: the slicing.
* `FiniteGauge.bundleIntegral_amplitude_eq_finsum_matrix`: the amplitude in based matrix form.
-/

open Set Function AlgebraicTopology groupCohomology
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G]

/-- **The integral over flat bundles sliced by a connected piece.**  It is `1 / |G|` times the
sum, over the homomorphisms from the fundamental group of the piece, of the integrals over the
bundles with the chosen restriction to the piece. -/
theorem bundleIntegral_eq_finsum_restriction {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    [PathConnectedSpace Y] [Finite (ConnectedComponents X)] [Finite G]
    (B : Set X) (i : C(Y, X)) (hi : Injective i) (hdisj : ∀ y, i y ∉ B) (x : Y)
    [Finite (FundamentalGroup Y x →* G)]
    (τ : (FundamentalGroup Y x →* G) → PathTransport Y G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) (C : Set (PathTransport X G))
    (hC : ∀ ρ k, ρ ∈ C → (∀ a ∈ B, k a = 1) → ρ.gauge k ∈ C) (F : PathTransport X G → ℂ)
    (hF : ∀ ρ k, ρ ∈ C → (∀ a ∈ B, k a = 1) → F (ρ.gauge k) = F ρ)
    [Finite (Quotient (gaugeSetoid B C))] :
    bundleIntegral B C F = (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup Y x →* G,
      bundleIntegral (Set.range i ∪ B) {ρ | ρ.comap i = τ γ ∧ ρ ∈ C} F := by
  classical
  -- points in the components that miss `B` and the piece
  let P := {c : ConnectedComponents X // ∀ a ∈ Set.range i ∪ B, ConnectedComponents.mk a ≠ c}
  have hP : ∀ c : P, ∃ a : X, ConnectedComponents.mk a = c.1 := fun c =>
    ConnectedComponents.surjective_coe c.1
  choose pt hpt using hP
  have hptinj : Injective pt := fun c c' h => Subtype.ext (by rw [← hpt c, ← hpt c', h])
  have hptB : ∀ c : P, pt c ∉ Set.range i ∪ B := fun c h => c.2 _ h (hpt c)
  let q : Option P → X := fun o => o.elim (i x) pt
  have hqinj : Injective q := by
    rintro (_ | c) (_ | c') h
    · rfl
    · exact absurd (Or.inl ⟨x, h⟩) (hptB c')
    · exact absurd (Or.inl ⟨x, h.symm⟩) (hptB c)
    · exact congrArg some (hptinj h)
  have hqB : ∀ o, q o ∉ B := by
    rintro (_ | c)
    · exact hdisj x
    · exact fun h => hptB c (Or.inr h)
  have hmeet' : ∀ a, ∃ p ∈ (Set.range i ∪ B) ∪ Set.range pt, p ∈ connectedComponent a := by
    intro a
    by_cases h : ∃ p ∈ Set.range i ∪ B, ConnectedComponents.mk p = ConnectedComponents.mk a
    · obtain ⟨p, hp, hpa⟩ := h
      exact ⟨p, Or.inl hp, ConnectedComponents.coe_eq_coe'.1 hpa⟩
    · push Not at h
      exact ⟨pt ⟨_, h⟩, Or.inr ⟨_, rfl⟩, ConnectedComponents.coe_eq_coe'.1 (hpt ⟨_, h⟩)⟩
  have hmeet : ∀ a, ∃ p ∈ B ∪ Set.range q, p ∈ connectedComponent a := by
    intro a
    obtain ⟨p, (⟨y, rfl⟩ | hp) | ⟨c, rfl⟩, hpa⟩ := hmeet' a
    · refine ⟨i x, Or.inr ⟨none, rfl⟩, ?_⟩
      have h1 : i x ∈ connectedComponent (i y) :=
        i.continuous.image_connectedComponent_subset y ⟨x, by
          rw [PreconnectedSpace.connectedComponent_eq_univ]
          exact Set.mem_univ x, rfl⟩
      rwa [← connectedComponent_eq hpa] at h1
    · exact ⟨p, Or.inl hp, hpa⟩
    · exact ⟨pt c, Or.inr ⟨some c, rfl⟩, hpa⟩
  -- the bundles on the piece: the holonomy is a complete invariant of the based bundles
  have hrigid : ∀ (σ : PathTransport Y G) (h : Y → G), σ.gauge h = σ → h x = 1 → ∀ y, h y = 1 :=
    fun σ h e h1 => congrFun (PathTransport.eq_one_of_gauge_eq_self
      (fun a => ⟨x, Set.mem_singleton x, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ x⟩) σ e fun p hp => by rw [Set.mem_singleton_iff.1 hp, h1])
  have hbase : ∀ σ : PathTransport Y G,
      ∃ h : Y → G, h x = 1 ∧ σ.gauge h = τ (σ.holonomyHom x) := fun σ => by
    obtain ⟨h, h1, e⟩ := PathTransport.exists_eq_gauge_of_forall_loop_conj σ
      (τ (σ.holonomyHom x)) (fun _ => x)
      (fun c => Subsingleton.elim _ c)
      (fun _ => 1) fun c p => by
        have h2 := DFunLike.congr_fun (hτ (σ.holonomyHom x))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
        rw [PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk] at h2
        rw [inv_injective h2, inv_one, one_mul, mul_one]
    exact ⟨h, h1 (ConnectedComponents.mk x), e.symm⟩
  let C' : (FundamentalGroup Y x →* G) → Set (PathTransport X G) := fun γ =>
    {ρ | ρ.comap i = τ γ ∧ ρ ∈ C}
  have hC' : ∀ γ ρ k, ρ ∈ C' γ → (∀ a ∈ Set.range i ∪ B, k a = 1) → ρ.gauge k ∈ C' γ := by
    rintro γ ρ k ⟨h1, h2⟩ hk
    refine ⟨?_, hC ρ k h2 fun a ha => hk a (Or.inr ha)⟩
    have e : k ∘ i = fun _ => (1 : G) := funext fun y => hk _ (Or.inl ⟨y, rfl⟩)
    rw [PathTransport.comap_gauge, e, PathTransport.gauge_one, h1]
  have hsub : B ∪ Set.range q ⊆ (Set.range i ∪ B) ∪ Set.range pt := by
    rintro a (ha | ⟨o, rfl⟩)
    · exact Or.inl (Or.inr ha)
    · cases o with
      | none => exact Or.inl (Or.inl ⟨x, rfl⟩)
      | some c => exact Or.inr ⟨c, rfl⟩
  let D' := (Set.range i ∪ B) ∪ Set.range pt
  let Φ : (Σ γ, Quotient (gaugeSetoid D' (C' γ))) →
      Quotient (gaugeSetoid (B ∪ Set.range q) C) := fun p =>
    Quotient.lift (fun c : C' p.1 => Quotient.mk (gaugeSetoid (B ∪ Set.range q) C) ⟨c.1, c.2.2⟩)
      (fun a b (h : (gaugeSetoid D' (C' p.1)).r a b) => Quotient.sound
        (h.elim fun m hm => ⟨m, fun a ha => hm.1 a (hsub ha), hm.2⟩)) p.2
  have hΦ : Bijective Φ := by
    constructor
    · rintro ⟨γ, u⟩ ⟨γ', u'⟩ h
      induction u using Quotient.inductionOn with
      | _ c =>
      induction u' using Quotient.inductionOn with
      | _ c' =>
      obtain ⟨k, hk, e⟩ : (gaugeSetoid (B ∪ Set.range q) C).r ⟨c.1, c.2.2⟩ ⟨c'.1, c'.2.2⟩ :=
        Quotient.exact h
      have e' : c'.1 = c.1.gauge k := e
      have hx : k (i x) = 1 := hk _ (Or.inr ⟨none, rfl⟩)
      have e1 : τ γ' = (τ γ).gauge (k ∘ i) := by
        rw [← c.2.1, ← c'.2.1, ← PathTransport.comap_gauge, ← e']
      obtain rfl : γ = γ' := by
        refine MonoidHom.ext fun u => ?_
        have h2 := PathTransport.holonomyHom_gauge (τ γ) (k ∘ i) x u
        rw [← e1, hτ, hτ, Function.comp_apply, hx, inv_one, one_mul, mul_one] at h2
        exact h2.symm
      refine Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨k, ?_, e'⟩))
      rintro a ((⟨y, rfl⟩ | ha) | ⟨c₀, rfl⟩)
      · exact hrigid (τ γ) (k ∘ i) e1.symm hx y
      · exact hk a (Or.inl ha)
      · exact hk _ (Or.inr ⟨some c₀, rfl⟩)
    · intro u
      induction u using Quotient.inductionOn with
      | _ c =>
      obtain ⟨h, h1, e⟩ := hbase (c.1.comap i)
      let k : X → G := Function.extend i h fun _ => 1
      have hki : k ∘ i = h := Function.extend_comp hi h _
      have hkB : ∀ a ∈ B, k a = 1 := fun a ha =>
        Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hdisj y (hy ▸ ha)
      refine ⟨⟨(c.1.comap i).holonomyHom x, Quotient.mk _ ⟨c.1.gauge k,
        ⟨by rw [PathTransport.comap_gauge, hki, e], hC _ _ c.2 hkB⟩⟩⟩, ?_⟩
      refine Quotient.sound ((gaugeSetoid (B ∪ Set.range q) C).symm ⟨k, ?_, rfl⟩)
      rintro a (ha | ⟨o, rfl⟩)
      · exact hkB a ha
      · cases o with
        | none => exact (hi.extend_apply h _ x).trans h1
        | some c₀ => exact Function.extend_apply' _ _ _ fun hy => hptB c₀ (Or.inl hy)
  have hfin0 := finite_quotient_gaugeSetoid_pointed B q hqinj hqB C hC
  have hfinS : Finite (Σ γ, Quotient (gaugeSetoid D' (C' γ))) :=
    Finite.of_injective Φ hΦ.1
  have hfin1 : ∀ γ, Finite (Quotient (gaugeSetoid D' (C' γ))) := fun γ =>
    Finite.of_injective (Sigma.mk (β := fun γ => Quotient (gaugeSetoid D' (C' γ))) γ)
      sigma_mk_injective
  have hfin2 : ∀ γ, Finite (Quotient (gaugeSetoid (Set.range i ∪ B) (C' γ))) := fun γ =>
    have := hfin1 γ
    Finite.of_surjective (Quotient.map (sa := gaugeSetoid D' (C' γ))
      (sb := gaugeSetoid (Set.range i ∪ B) (C' γ)) id
      fun _ _ ⟨m, hm, e⟩ => ⟨m, fun a ha => hm a (Or.inl ha), e⟩) fun u => by
      induction u using Quotient.inductionOn with
      | _ c => exact ⟨Quotient.mk _ c, rfl⟩
  have hinner : ∀ γ, bundleIntegral (Set.range i ∪ B) (C' γ) F =
      (∑ᶠ u : Quotient (gaugeSetoid D' (C' γ)), F u.out.1) / (Nat.card (P → G) : ℂ) := fun γ =>
    have := hfin2 γ
    bundleIntegral_eq_finsum_pointed _ pt hptinj hptB hmeet' _ (hC' γ) F
      fun ρ k hρ hk => hF ρ k hρ.2 fun a ha => hk a (Or.inr ha)
  have hval : ∀ p, F (Φ p).out.1 = F p.2.out.1 := by
    rintro ⟨γ, u⟩
    induction u using Quotient.inductionOn with
    | _ c =>
    obtain ⟨k, hk, e⟩ : (gaugeSetoid (B ∪ Set.range q) C).r ⟨c.1, c.2.2⟩
        (Φ ⟨γ, Quotient.mk _ c⟩).out := Quotient.exact (Quotient.out_eq _).symm
    obtain ⟨m, hm, e'⟩ : (gaugeSetoid D' (C' γ)).r c (Quotient.mk _ c).out :=
      Quotient.exact (Quotient.out_eq _).symm
    rw [e, e', hF _ _ c.2.2 fun a ha => hk a (Or.inl ha),
      hF _ _ c.2.2 fun a ha => hm a (Or.inl (Or.inr ha))]
  rw [bundleIntegral_eq_finsum_pointed B q hqinj hqB hmeet C hC F hF,
    ← finsum_eq_of_bijective Φ hΦ (g := fun u => F u.out.1) fun p => (hval p).symm]
  have := Fintype.ofFinite (FundamentalGroup Y x →* G)
  have := fun γ => Fintype.ofFinite (Quotient (gaugeSetoid D' (C' γ)))
  change _ = (Nat.card G : ℂ)⁻¹ *
    ∑ᶠ γ, bundleIntegral (Set.range i ∪ B) (C' γ) F
  simp only [hinner, finsum_eq_sum_of_fintype, Fintype.sum_sigma, ← Finset.sum_div]
  have hcard : (Nat.card (Option P → G) : ℂ) = Nat.card G * Nat.card (P → G) := by
    rw [Nat.card_fun, Nat.card_fun, Finite.card_option, pow_succ', Nat.cast_mul]
  rw [hcard, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

open BordismB in
/-- **The amplitude in based matrix form.**  For a path-connected incoming end with a point `x`
and one path transport `τ γ` for every homomorphism `γ`, the integral of the amplitude is
`1 / |G|` times the sum over `γ` of the value of the state at `τ γ` times the integral of the
action over the bundles which restrict to `τ γ` and `τ'`, relative to both ends. -/
theorem bundleIntegral_amplitude_eq_finsum_matrix [Finite G] {d : ℕ}
    {α : (Fin (d + 1) → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {S S' : ClosedOrientedManifold d} [PathConnectedSpace S.carrier] (W : BordismB S S')
    (x : S.carrier) (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) (f : StateSpace α hα S)
    (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier (d + 1))
    (y : singularChain S.carrier d) (y' : singularChain S'.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hb : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup S.carrier x →* G,
        bundleIntegral (Set.range W.inEnd ∪ Set.range W.outEnd)
          {ρ | ρ.comap W.inEnd = τ γ ∧ ρ.comap W.outEnd = τ'}
          (fun ρ => (chainPhase (ρ.cochain α) w : ℂ)) * f (τ γ) y := by
  have : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  have : LocallyPathConnectedSpace S'.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S'.carrier
  have : Finite (FundamentalGroup S.carrier x →* G) :=
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) S.carrier) x
  have : Finite (Quotient (gaugeSetoid (Set.range W.outEnd)
      {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ'})) :=
    finite_quotient_gaugeSetoid
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier)
      W.outEnd τ' _ fun _ h => h
  have hinj : Injective W.inEnd := fun a b hab => (Prod.ext_iff.1 (W.injective_inCollar hab)).2
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    W.disjoint_range.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  rw [bundleIntegral_eq_finsum_restriction (Set.range W.outEnd) W.inEnd hinj
    (fun a h => Set.disjoint_left.1 hdisj ⟨a, rfl⟩ h) x τ hτ
    {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ'}
    (fun ρ k (hρ : ρ.comap W.outEnd = τ') hk => by
      have e : k ∘ W.outEnd = fun _ => (1 : G) := funext fun a => hk _ ⟨a, rfl⟩
      change (ρ.gauge k).comap W.outEnd = τ'
      rw [PathTransport.comap_gauge, e, PathTransport.gauge_one, hρ])
    _ fun ρ k _ hk => amplitude_integrand_gauge_of_eq_one hα W f w y y' hy hy' hb ρ k hk]
  congr 1
  refine finsum_congr fun γ => ?_
  rw [← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  rw [hρ.1]

end FiniteGauge
