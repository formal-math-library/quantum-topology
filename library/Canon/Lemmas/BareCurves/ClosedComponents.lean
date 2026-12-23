/-
Closed components of holomorphic curves for small perturbations of an almost complex structure.
-/
import Canon.Lemmas.BareCurves.Compactness
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.TopManifold.Boundary

/-!
# Closed components

A curve that is holomorphic for a small perturbation of an almost complex structure can have closed
components.  They are near closed curves that are holomorphic for the structure itself.

## Main results

* `BareCurves.exists_forall_notMem`: a closed set that no closed curve meets is not met by the
  closed components.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The limit of maps of closed surfaces is a map of a closed surface. -/
theorem boundary_eq_empty_of_tendsto {X : Type} [TopologicalSpace X] {L : Set X} {α : Type*}
    {l : Filter α} [l.NeBot] {u : α → BareMap L} (hu : ∀ k, (𝓡∂ 2).boundary (u k).carrier = ∅)
    {v : BareMap L} {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) : (𝓡∂ 2).boundary v.carrier = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨p, hp, hpP⟩ := (Surface.infinite_boundary_of_mem hq).exists_notMem_finset P
  obtain ⟨k, ⟨O, hO, hψ, -⟩, -⟩ := (eventually_isCloseOff h isOpen_compl_singleton
    (fun x hx (h : x = p) => hpP (h ▸ hx)) isOpen_univ fun _ => trivial).exists
  have h2 := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hψ ⟨p, hO (by simp)⟩).2 (by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.boundary_open]
    exact hp)
  rw [TopManifold.boundary_eq_modelBoundary, hu] at h2
  exact h2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Closed components for small perturbations**: if the closed holomorphic curves do not meet the
closed set `F`, the closed components of curves for structures near `J` do not meet it. -/
theorem exists_forall_notMem (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {K : Set X} (hK : IsCompact K) {F : Set X} (hF : IsClosed F)
    (h : ∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) → ∀ p, u.toFun p ∉ F) (a : ℝ)
    (n : ℤ) : ∃ ε > 0, ∀ (u : BareMap (range i))
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ K) → area u σ ≤ a → n ≤ eulerCharacteristic u.carrier →
      ∀ p, (∀ q ∈ connectedComponent p, q ∉ (𝓡∂ 2).boundary u.carrier) → u.toFun p ∉ F := by
  obtain ⟨ε₁, hε₁, C, h1⟩ := exists_forall_isTameMap σ hJ ht hw.contMDiff hK
  obtain ⟨ε₂, hε₂, h2⟩ := isHolomorphic_of_tendsto hJ ht hi hK
  obtain ⟨ħ, hħ, h3⟩ := exists_forall_mul_card_le hw hi hc hK C
  by_contra! hne
  let ε (k : ℕ) : ℝ := min (min ε₁ ε₂) (1 / (k + 1))
  have hε (k : ℕ) : 0 < ε k := lt_min (lt_min hε₁ hε₂) (by positivity)
  choose u J' hJ' hwi hu huK ha hn p hp hpF using fun k => hne (ε k) (hε k)
  have hloc (k : ℕ) : LocallyConnectedSpace (u k).carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  let U (k : ℕ) : Opens (u k).carrier := ⟨connectedComponent (p k), isOpen_connectedComponent⟩
  let v (k : ℕ) : BareMap (range i) := part (u k) (U k) isClosed_connectedComponent
    fun q hq hb => absurd hb (hp k q hq)
  have hv (k : ℕ) : Nonempty (v k).carrier := ⟨⟨p k, mem_connectedComponent⟩⟩
  have hut (k : ℕ) : IsTameMap σ (u k) w C := h1 (u k) (J' k) (fun q => isWithin_mono ht (hε k).le
    ((min_le_left _ _).trans (min_le_left _ _)) (hwi k q)) (hu k) (huK k)
  have hχ (k : ℕ) : n - 2 * ⌊a / ħ⌋₊ ≤ eulerCharacteristic (v k).carrier := by
    have h4 : Nat.card (ConnectedComponents (u k).carrier) ≤ ⌊a / ħ⌋₊ := Nat.le_floor (by
      rw [le_div_iff₀ hħ, mul_comm]
      exact (h3 (u k) (hut k) (huK k)).2.trans (ha k))
    have h5 := eulerCharacteristic_sub_le (p k)
    have h6 := hn k
    change n - 2 * ⌊a / ħ⌋₊ ≤ eulerCharacteristic (connectedComponent (p k))
    omega
  obtain ⟨v₀, P, ψ, hψ, hv₀⟩ := exists_tendsto_approach hw hi hc hK C a (n - 2 * ⌊a / ħ⌋₊)
    (hyperfilter ℕ) v (fun k => isTameMap_part hw.contMDiff (hut k)) (fun k q => huK k q.1)
    (fun k => (area_part_le (hut k)).trans (ha k)) hχ
  have hb : (𝓡∂ 2).boundary v₀.carrier = ∅ := by
    refine boundary_eq_empty_of_tendsto (fun k => ?_) hψ
    exact (ModelWithCorners.boundary_open (I := 𝓡∂ 2) (u := U k)).trans
      (eq_empty_of_forall_notMem fun q hq => hp k q.1 q.2 hq)
  have hhol : v₀.IsHolomorphic fun _ => J := by
    refine h2 (hyperfilter ℕ) v (fun k q => J' k q.1) (fun k q => hJ' k q.1) (fun k q =>
      isWithin_mono ht (hε k).le ((min_le_left _ _).trans (min_le_right _ _)) (hwi k q.1))
      (fun k => isHolomorphic_part (hu k)) v₀ P ψ hψ hv₀ (fun _ => J) (fun _ => hJ.comp_self)
      (hJ.contMDiff.comp contMDiff_snd) fun O _ _ δ hδ => Nat.hyperfilter_le_atTop ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ] with k hk q _
    exact isWithin_mono ht (hε k).le ((min_le_right _ _).trans hk) (hwi k _)
  let v₁ : BareMap (∅ : Set X) := part v₀ ⊤ isClosed_univ fun q _ hq => by
    rw [hb] at hq
    exact hq
  have hF₀ (q : v₀.carrier) : v₀.toFun q ∉ F := h v₁ (isHolomorphic_part hhol) ⟨q, trivial⟩
  obtain ⟨k, -, -, hk⟩ := (eventually_isCloseOff hψ isOpen_univ (subset_univ _)
    (hF.isOpen_compl.preimage continuous_snd) hF₀).exists
  obtain ⟨q, -, hq⟩ := hk ⟨p k, mem_connectedComponent⟩ (by
    rw [compl_univ, image_empty]
    exact notMem_empty _)
  exact hq (hpF k)

end BareCurves
