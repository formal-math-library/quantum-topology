/-
The class and the Euler characteristic of a limit of bare maps.
-/
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.CloseEuler
import Canon.Lemmas.BareCurves.Components
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# The class and the Euler characteristic of a limit

A limit of tame maps off finitely many points has their class, since the rest of their domains lies
near the images of these points, and at least their Euler characteristic, since no component lies
there.

## Main result

* `BareCurves.hasClass_of_tendsto`: the class and the Euler characteristic.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] {L : Set X}

/-- **A bare map that is close to `v` off finitely many points**, and has no component with a small
image, has no component over small neighbourhoods of the points. -/
theorem exists_forall_exists_mem_of_isCloseOff {w : X → V} (hw : Continuous w) {δ : ℝ}
    (hδ : 0 < δ) (v : BareMap L) (P : Finset v.carrier) {N : Set v.carrier} (hN : IsOpen N)
    (hP : ↑P ⊆ N) :
    ∃ N' ⊆ N, IsOpen N' ∧ ↑P ⊆ N' ∧
      ∃ U : Set (v.carrier × X), IsOpen U ∧ (∀ p, (p, v.toFun p) ∈ U) ∧
        ∀ (u : BareMap L) (ψ : v.carrier → u.carrier), BareMap.IsExactOff N' U ψ →
          (∀ p, ∃ q ∈ connectedComponent p, δ ≤ ‖w (u.toFun q) - w (u.toFun p)‖) →
            ∀ C : Set u.carrier, IsClopen C → C.Nonempty → ∃ p ∉ N', ψ p ∈ C := by
  classical
  -- small disjoint neighbourhoods of the values at `P`
  let F : Set V := (fun p => w (v.toFun p)) '' P
  obtain ⟨G, hG, hGd⟩ := (P.finite_toSet.image fun p => w (v.toFun p)).t2_separation
  let B : V → Set V := fun x => G x ∩ Metric.ball x (δ / 2)
  have hB : ∀ x, IsOpen (B x) := fun x => (hG x).2.inter Metric.isOpen_ball
  have hxB : ∀ x, x ∈ B x := fun x => ⟨(hG x).1, Metric.mem_ball_self (half_pos hδ)⟩
  have hwv : Continuous fun p => w (v.toFun p) := hw.comp v.continuous_toFun
  have hO : IsOpen (⋃ x ∈ F, B x) := isOpen_biUnion fun x _ => hB x
  obtain ⟨N', hN', hPN, hNB⟩ := normal_exists_closure_subset P.finite_toSet.isClosed
    (hN.inter (hO.preimage hwv)) fun p hp =>
      ⟨hP hp, mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hp, hxB _⟩⟩
  refine ⟨N', fun p hp => (hNB (subset_closure hp)).1, hN', hPN,
    Prod.fst ⁻¹' (closure N')ᶜ ∪ (fun q => w q.2) ⁻¹' ⋃ x ∈ F, B x,
      (isClosed_closure.isOpen_compl.preimage continuous_fst).union
        (hO.preimage (hw.comp continuous_snd)), fun p => (em (p ∈ closure N')).symm.imp_right
          fun hp => (hNB hp).2, fun u ψ ⟨_, _, h2⟩ hu C hC ⟨q₀, hq₀⟩ => ?_⟩
  by_contra! hCN
  have hq : ∀ q ∈ C, w (u.toFun q) ∈ ⋃ x ∈ F, B x := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := h2 q fun ⟨p, hp, h⟩ => hCN p hp (h ▸ hq)
    exact hpq.resolve_left (not_not.2 (subset_closure hp))
  obtain ⟨x, hx, h0⟩ := mem_iUnion₂.1 (hq q₀ hq₀)
  have hsub : (fun q => w (u.toFun q)) '' connectedComponent q₀ ⊆ B x := by
    refine IsPreconnected.subset_left_of_subset_union (hB x)
      (isOpen_biUnion fun y (_ : y ∈ F \ {x}) => hB y) (disjoint_iUnion₂_right.2 fun y hy =>
        (hGd hx hy.1 (Ne.symm hy.2)).mono inter_subset_left inter_subset_left) ?_
          ⟨_, mem_image_of_mem _ mem_connectedComponent, h0⟩
            (isPreconnected_connectedComponent.image _
              (hw.comp u.continuous_toFun).continuousOn)
    rintro _ ⟨q, hq', rfl⟩
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hq q (hC.connectedComponent_subset hq₀ hq'))
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ h)
    · exact Or.inr (mem_iUnion₂.2 ⟨y, ⟨hy, hyx⟩, h⟩)
  obtain ⟨q, hq', hδq⟩ := hu q₀
  have h1' := (hsub (mem_image_of_mem _ hq')).2
  have h2' := h0.2
  rw [Metric.mem_ball, dist_eq_norm] at h1' h2'
  have := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun q)) x (w (u.toFun q₀))
  rw [norm_sub_rev x] at this
  linarith

/-- **A bare map that is close to `v` off finitely many points** has at most its Euler
characteristic if none of its components has a small image. -/
theorem exists_eulerCharacteristic_le_of_isCloseOff {w : X → V} (hw : Continuous w) {δ : ℝ}
    (hδ : 0 < δ) (v : BareMap L) (P : Finset v.carrier) :
    ∃ W : Set v.carrier, IsOpen W ∧ ↑P ⊆ W ∧
      ∃ U : Set (v.carrier × X), IsOpen U ∧ (∀ p, (p, v.toFun p) ∈ U) ∧
        ∀ (u : BareMap L) (ψ : v.carrier → u.carrier), BareMap.IsExactOff W U ψ →
          (∀ p, ∃ q ∈ connectedComponent p, δ ≤ ‖w (u.toFun q) - w (u.toFun p)‖) →
            eulerCharacteristic u.carrier ≤ eulerCharacteristic v.carrier := by
  obtain ⟨N, -, hN, hPN, U, hU, hv, h⟩ := exists_forall_exists_mem_of_isCloseOff hw hδ v P
    isOpen_univ (subset_univ _)
  obtain ⟨W, hW, hPW, hle⟩ := exists_eulerCharacteristic_le P hN hPN
  refine ⟨W ∩ N, hW.inter hN, subset_inter hPW hPN, U, hU, hv, fun u ψ hψ hu => ?_⟩
  obtain ⟨O, hO, hi, -⟩ := hψ.1
  exact hle ψ O ((compl_subset_compl.2 inter_subset_left).trans hO) hi
    (h u ψ (hψ.mono inter_subset_right) hu)

/-- Bare maps that tend to `v` are in the end close to it. -/
theorem eventually_isCloseOff {α : Type*} {l : Filter α} {u : α → BareMap L} {v : BareMap L}
    {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) {W : Set v.carrier} (hW : IsOpen W) (hP : ↑P ⊆ W)
    {U : Set (v.carrier × X)} (hU : IsOpen U) (hv : ∀ p, (p, v.toFun p) ∈ U) :
    ∀ᶠ k in l, BareMap.IsExactOff W U (ψ k) :=
  h (mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hP⟩ (mem_iInf_of_mem U (mem_iInf_of_mem ⟨hU, hv⟩
    (mem_principal_self _)))))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The limit of tame maps** in a compact set has the class of the family, and at least its Euler
characteristic. -/
theorem hasClass_of_tendsto {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C : ℝ) {α : Type*} (l : Filter α) (u : α → BareMap (range i))
    (hu : ∀ k, IsTameMap σ (u k) w C) (hu' : ∀ k p, (u k).toFun p ∈ K) {v : BareMap (range i)}
    {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
      (v.exactApproach P)) :
    ∀ᶠ k in l, eulerCharacteristic (u k).carrier ≤ eulerCharacteristic v.carrier ∧
      ∀ A, HasClass (range i) (u k).toFun A → HasClass (range i) v.toFun A := by
  have : TopologicalSpace.MetrizableSpace X := hw.isEmbedding.metrizableSpace
  obtain ⟨δ, hδ, hδ'⟩ := exists_le_norm_sub hw hi hc hK C
  obtain ⟨W, hW, hPW, U, hU, hv, hχ⟩ := exists_eulerCharacteristic_le_of_isCloseOff
    hw.isEmbedding.continuous hδ v P
  obtain ⟨W', hW', hPW', U', hU', hv', hA⟩ := exists_hasClass_of_isCloseOff E
    (EuclideanSpace ℝ (Fin 3)) ⟨hi.1.isEmbedding, hc⟩ v P
  filter_upwards [eventually_isCloseOff h hW hPW hU hv, eventually_isCloseOff h hW' hPW' hU' hv']
    with k hk hk'
  exact ⟨hχ (u k) (ψ k) hk (hδ' (u k) (hu k) (hu' k)), hA (u k) (ψ k) hk'⟩

end BareCurves
