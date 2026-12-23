/-
Holomorphic curves with boundary on a Lagrangian threefold, and limits of their components.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.Manifold.FieldExtension
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair

/-!
# Curves with boundary on a Lagrangian threefold

A holomorphic curve that lies in a Lagrangian threefold has area zero, so it is empty.  The
components of a family of curves with boundary on the threefold have limits.

## Main results

* `BareCurves.isEmpty_of_forall_mem_range`: no holomorphic curve lies in the threefold.
* `BareCurves.exists_tendsto_approach_componentAt`: components have limits.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The limit of maps with values in a closed set has its values there. -/
theorem forall_mem_of_tendsto {X : Type} [TopologicalSpace X] {L F : Set X} (hF : IsClosed F)
    {α : Type*} {l : Filter α} [l.NeBot] {u : α → BareMap L} {v : BareMap L}
    {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) (hu : ∀ᶠ k in l, ∀ q, (u k).toFun q ∈ F) (p : v.carrier) :
    v.toFun p ∈ F := by
  by_contra hp
  have := v.neBot_punctured
  obtain ⟨q, hq, hqF⟩ := (dense_univ.sdiff_finset P).exists_mem_open
    (hF.isOpen_compl.preimage v.continuous_toFun) ⟨p, hp⟩
  obtain ⟨k, hk, hk'⟩ := ((eventually_isCloseOff h (isOpen_compl_singleton (x := q))
    (fun x hx (h : x = q) => hq.2 (h ▸ hx))
    ((isOpen_compl_singleton.prod isOpen_univ).union (isOpen_univ.prod hF.isOpen_compl))
    fun x => (eq_or_ne x q).elim (fun h => .inr ⟨trivial, h ▸ hqF⟩) fun h => .inl ⟨h, trivial⟩).and
    hu).exists
  exact (hk.2.1 q (by simp)).elim (fun h => h.1 rfl) fun h => h.2 (hk' _)

/-- The component of the point `p` of the bare map `u`. -/
abbrev componentAt {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L) (p : u.carrier) :
    BareMap L :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  part u ⟨connectedComponent p, isOpen_connectedComponent⟩ isClosed_connectedComponent
    fun _ _ hq => u.mapsTo_boundary hq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}

section Lagrangian

variable {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The symplectic form is zero on maps into a Lagrangian submanifold. -/
theorem apply_mfderiv_of_eventually_mem_range (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) {p : S} (h : ∀ᶠ q in 𝓝 p, f q ∈ range i)
    (a b : TangentSpace (𝓡∂ 2) p) :
    σ.toFun (f p) ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p a, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p b] = 0 := by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  obtain ⟨U, r, hU, hmU, hr, hri⟩ := hi.1.exists_localRetraction m
  rw [hm] at hmU
  have h1 : f =ᶠ[𝓝 p] i ∘ r ∘ f := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hmU), h]
      with q hq ⟨m', hm'⟩
    rw [mem_preimage, ← hm'] at hq
    rw [Function.comp_apply, Function.comp_apply, ← hm', hri m' hq]
  have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡 3) (r ∘ f) p :=
    ((hr.contMDiffAt (hU.mem_nhds hmU)).comp p (hf p)).mdifferentiableAt (by simp)
  have h3 (x : X) (hx : x = i ((r ∘ f) p)) : σ.toFun x
      ![mfderiv (𝓡 3) 𝓘(ℝ, E) i ((r ∘ f) p) (mfderiv (𝓡∂ 2) (𝓡 3) (r ∘ f) p a),
        mfderiv (𝓡 3) 𝓘(ℝ, E) i ((r ∘ f) p) (mfderiv (𝓡∂ 2) (𝓡 3) (r ∘ f) p b)] = 0 := by
    subst hx
    exact hi.2.2 _ _ _
  rw [h1.mfderiv_eq, mfderiv_comp p ((hi.1.contMDiff _).mdifferentiableAt (by simp)) h2]
  exact h3 _ h1.self_of_nhds

/-- **No holomorphic curve lies in a Lagrangian submanifold.** -/
theorem isEmpty_of_forall_mem_range {J : EndoField E X} (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {u : BareMap (range i)}
    (hu : u.IsHolomorphic fun _ => J) (h : ∀ p, u.toFun p ∈ range i) : IsEmpty u.carrier := by
  refine ⟨fun p => ?_⟩
  obtain ⟨q, hq, hne⟩ := u.isBare p
  refine hne ((isLocallyConstant_of_mfderiv_eq_zero hu.1 fun x => ?_).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hq mem_connectedComponent)
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun x (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    by_contra h0
    have h2 := hσ _ _ h0
    rw [← hu.2 x] at h2
    exact h2.ne' (apply_mfderiv_of_eventually_mem_range hi hu.1 (.of_forall h) _ _)
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine (hu.2 x).trans ?_
    rw [h1, map_zero]
    rfl
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact h1

end Lagrangian

section Components

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}

/-- **Components have limits**: a family of components of tame maps has a limit. -/
theorem exists_tendsto_approach_componentAt (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C a : ℝ) (n : ℤ) {α : Type*} (l : Ultrafilter α)
    (u : α → BareMap (range i)) (hu : ∀ k, IsTameMap σ (u k) w C) (huK : ∀ k p, (u k).toFun p ∈ K)
    (ha : ∀ k, area (u k) σ ≤ a) (hn : ∀ k, n ≤ eulerCharacteristic (u k).carrier)
    (p : ∀ k, (u k).carrier) :
    ∃ (v : BareMap (range i)) (P : Finset v.carrier)
      (ψ : ∀ k, v.carrier → (componentAt (u k) (p k)).carrier), Nonempty v.carrier ∧
        Tendsto (fun k => (⟨componentAt (u k) (p k), ψ k⟩ :
          Σ v' : BareMap (range i), v.carrier → v'.carrier)) l (v.exactApproach P) ∧
        ∀ q, v.toFun q ∈ K := by
  obtain ⟨ħ, hħ, h1⟩ := exists_forall_mul_card_le hw hi hc hK C
  have (k : α) : Nonempty (componentAt (u k) (p k)).carrier := ⟨⟨p k, mem_connectedComponent⟩⟩
  obtain ⟨v, P, ψ, hψ, hv⟩ := exists_tendsto_approach hw hi hc hK C a (n - 2 * ⌊a / ħ⌋₊) l
    (fun k => componentAt (u k) (p k)) (fun k => isTameMap_part hw.contMDiff (hu k))
    (fun k q => huK k q.1) (fun k => (area_part_le (hu k)).trans (ha k)) fun k => by
      have h2 : Nat.card (ConnectedComponents (u k).carrier) ≤ ⌊a / ħ⌋₊ := Nat.le_floor (by
        rw [le_div_iff₀ hħ, mul_comm]
        exact (h1 (u k) (hu k) (huK k)).2.trans (ha k))
      have h3 := eulerCharacteristic_sub_le (p k)
      have h4 := hn k
      change n - 2 * ⌊a / ħ⌋₊ ≤ eulerCharacteristic (connectedComponent (p k))
      omega
  refine ⟨v, P, ψ, ?_, hψ, hv⟩
  obtain ⟨k, -, -, hk⟩ := (eventually_isCloseOff hψ isOpen_univ (subset_univ _) isOpen_univ
    fun _ => trivial).exists
  obtain ⟨q, -⟩ := hk ⟨p k, mem_connectedComponent⟩ (by
    rw [compl_univ, image_empty]
    exact notMem_empty _)
  exact ⟨q⟩

end Components

end BareCurves
