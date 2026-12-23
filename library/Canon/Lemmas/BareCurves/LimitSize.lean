/-
Limits of nearly holomorphic maps have no small components.
-/
import Canon.Lemmas.BareCurves.AreaLimit

/-!
# Limits of nearly holomorphic maps have no small components

Let nearly holomorphic maps tend to `u` off the finite set `P`.  They map the frontier of a small
component of `u`, without small discs about the points of `P`, close to finitely many points.  Then
the area of this part, away from these points, is much smaller than the whole area, and the part
itself is close to these points.  So `u` would be constant on the component.

## Main results

* `BareCurves.exists_forall_measure_le_pow`: the area of a part far from its frontier.
* `BareCurves.exists_forall_forall_le_norm_sub`: limits have no small components over a compact set.
-/

open Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

variable (E X V) in
/-- **The area of a part far from its frontier** is a small multiple of the whole area. -/
theorem exists_forall_measure_le_pow {C : ℝ} (hC : 1 ≤ C) (m : ℕ) : ∃ θ ∈ Ioo (0 : ℝ) 1,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (u : BareMap L)
      (μ : Measure u.carrier) (O : Set u.carrier) (y : Fin m → V) (r : ℝ) (x : X) (n : ℕ) (t : ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsTameMap σ u w C → IsAreaMeasure u σ μ → IsOpen O → 0 < t →
    (∀ q ∈ frontier O, ∃ i, ‖w (u.toFun q) - y i‖ < t / 8 ^ n) → HasPrimitiveNear σ L w C r x →
    (∀ q ∈ O, ‖w (u.toFun q) - w x‖ < r) →
      μ.real {q | q ∈ O ∧ ∀ i, t < ‖w (u.toFun q) - y i‖} ≤ θ ^ n * μ.real univ := by
  obtain ⟨K, hK, hKV⟩ := exists_forall_measure_le E X V hC m
  refine ⟨K / (1 + K), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    fun σ L w u μ O y r x n => ?_⟩
  induction n with
  | zero =>
    intro t _ _ hμ _ _ _ _ _
    have := hμ.1
    simpa using measureReal_mono (subset_univ _)
  | succ n ih =>
    intro t hw hu hμ hO ht hfr hx hOx
    have h1 : t / 8 ^ (n + 1) = t / 8 / 8 ^ n := by
      rw [pow_succ]
      field_simp
    have h2 := ih (t / 8) hw hu hμ hO (by positivity) (h1 ▸ hfr) hx hOx
    have h3 := hKV σ L w u μ O y (t / 8) r x hw hu hμ hO (by positivity) (fun q hq =>
      (hfr q hq).imp fun i hi => (h1 ▸ hi).trans_le (div_le_self (by positivity)
        (one_le_pow₀ (by norm_num)))) hx hOx
    rw [mul_div_cancel₀ t (by norm_num)] at h3
    have h4 : μ.real {q | q ∈ O ∧ ∀ i, t < ‖w (u.toFun q) - y i‖} ≤
        K / (1 + K) * μ.real {q | q ∈ O ∧ ∀ i, t / 8 < ‖w (u.toFun q) - y i‖} := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    rw [pow_succ', mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {w : X → V}

/-- **Limits of nearly holomorphic maps have no small components** over a compact set.  The least
size does not depend on the symplectic form and the almost complex structure. -/
theorem exists_forall_forall_le_norm_sub (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hc : IsClosed (range i)) {K : Set X} (hK : IsCompact K) :
    ∃ r > 0, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X), IsAlmostComplexStructure J →
      σ.IsTamed J → σ.IsLagrangianEmbedding (𝓡 3) i →
        ∀ (u : BareMap (range i)) (P : Finset u.carrier), (nearly σ J u P).NeBot →
          ∀ p, u.toFun p ∈ K →
            ∃ q ∈ connectedComponent p, r ≤ ‖w (u.toFun q) - w (u.toFun p)‖ := by
  by_cases hi : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ h => (hi h.1).elim⟩
  obtain ⟨r, hr, hrK⟩ := exists_forall_forall_hasPrimitiveNear hw hi hc hK
  refine ⟨r, hr, fun σ J hJ hσ hi u P _ p hp => ?_⟩
  obtain ⟨C', hCK⟩ := hrK σ hi
  by_contra! hsmall
  obtain ⟨C, _, _, _, hCr⟩ := exists_forall_isApproach hw hJ hσ hi hc u
  obtain ⟨hF, hFt⟩ := hCr P
  obtain ⟨A, hA, hAF⟩ := hF.exists_eventually_measure_le (hFt.mono fun q hq => hq.2.1)
  obtain ⟨C₁, h1, hC, hC'⟩ : ∃ C₁, 1 ≤ C₁ ∧ C ≤ C₁ ∧ C' ≤ C₁ :=
    ⟨max 1 (max C C'), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨c, hc, hcV⟩ := exists_forall_exists_norm_le E X V C₁
  obtain ⟨θ, ⟨hθ, hθ1⟩, hθV⟩ := exists_forall_measure_le_pow E X V h1 P.card
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let f : u.carrier → V := fun q => w (u.toFun q)
  have hf : Continuous f := hw.contMDiff.continuous.comp u.continuous_toFun
  obtain ⟨r₀, hr₀, hfr₀⟩ : ∃ r₀ < r, ∀ q ∈ connectedComponent p, ‖f q - f p‖ ≤ r₀ := by
    obtain ⟨q, hq, hmax⟩ := isClosed_connectedComponent.isCompact.exists_isMaxOn
      ⟨p, mem_connectedComponent⟩ (hf.sub (continuous_const (y := f p))).norm.continuousOn
    exact ⟨_, hsmall q hq, fun q' hq' => hmax hq'⟩
  let y : Fin P.card → V := fun i => f (P.equivFin.symm i)
  -- the component is close to the images of the points of `P`
  have key : ∀ t > 0, 2 * t ≤ r - r₀ → ∀ q ∈ connectedComponent p, ∃ i, ‖f q - y i‖ ≤ 3 * t := by
    intro t ht htr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, θ ^ n * A < c * t ^ 2 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := θ) (x := c * t ^ 2 / (A + 1))
        (by positivity) hθ1
      rw [lt_div_iff₀ (by positivity)] at hn
      exact ⟨n, by linarith [pow_pos hθ n]⟩
    obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, δ = t / 8 ^ n := ⟨_, by positivity, rfl⟩
    have hδt' : δ ≤ t := hδt ▸ div_le_self ht.le (one_le_pow₀ (by norm_num))
    let W : Set u.carrier := ⋃ i, {x | ‖f x - y i‖ < δ / 2}
    have hW : IsOpen W := isOpen_iUnion fun i => isOpen_lt (hf.sub continuous_const).norm
      continuous_const
    have hPW : ↑P ⊆ W := fun z hz => mem_iUnion.2 ⟨P.equivFin ⟨z, hz⟩, by simpa [y] using hδ⟩
    obtain ⟨⟨v, ψ⟩, ⟨⟨Ω, hΩ, hψ, -⟩, hvψ, -⟩, ⟨-, hv, -⟩, hvA⟩ :=
      ((hF.eventually_isCloseOff hW hPW (half_pos hδ)).and (hFt.and hAF)).exists
    replace hψ : IsOpenEmbedding fun p : Ω => ψ p := hψ
    replace hvψ : ∀ x ∉ W, ‖w (v.toFun (ψ x)) - f x‖ < δ / 2 := hvψ
    -- the part of the component off small discs about the points of `P`
    let N : Set u.carrier := connectedComponent p ∩ ⋂ i, {x | δ / 2 < ‖f x - y i‖}
    have hN : IsOpen N := isOpen_connectedComponent.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (hf.sub continuous_const).norm)
    have hNW : N ⊆ Wᶜ := fun x hx h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (mem_iInter.1 hx.2 i).not_gt (show ‖f x - y i‖ < δ / 2 from hi)
    have hO : IsOpen (ψ '' N) := by
      have h2 := hψ.isOpenMap _ (hN.preimage continuous_subtype_val)
      rwa [← image_image ψ Subtype.val, image_preimage_eq_of_subset fun x hx =>
        ⟨⟨x, hΩ (hNW hx)⟩, rfl⟩] at h2
    have hfr : ∀ q ∈ frontier (ψ '' N), ∃ i, ‖w (v.toFun q) - y i‖ < δ := fun q hq => by
      have h2 : IsClosed (ψ '' (connectedComponent p ∩ Wᶜ)) :=
        ((isClosed_connectedComponent.inter hW.isClosed_compl).isCompact.image_of_continuousOn
          ((continuousOn_iff_continuous_domRestrict.2 hψ.continuous).mono
            (inter_subset_right.trans hΩ))).isClosed
      rw [hO.frontier_eq] at hq
      obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono (subset_inter inter_subset_left hNW)) h2
        hq.1
      have h3 : x ∉ N := fun h => hq.2 ⟨x, h, rfl⟩
      obtain ⟨i, hi⟩ : ∃ i, ‖f x - y i‖ ≤ δ / 2 := by
        by_contra! h
        exact h3 ⟨hx.1, mem_iInter.2 h⟩
      exact ⟨i, (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans_lt (by linarith [hvψ x hx.2])⟩
    have hclose : ∀ x ∈ N, ‖w (v.toFun (ψ x)) - w (u.toFun p)‖ < r₀ + t := fun x hx =>
      (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans_lt (by
        linarith [hvψ x (hNW hx), hfr₀ x hx.1])
    have hprim : HasPrimitiveNear σ (range i) w C₁ r (u.toFun p) :=
      (hCK _ hp).of_near hC' (by simp)
    have ht' : IsTameMap σ v w C₁ := ⟨hv.1, hv.2, fun q => (hv.3 q).trans
      (mul_le_mul_of_nonneg_right hC (hv.2 q))⟩
    obtain ⟨μ, hμ⟩ := hv.exists_isAreaMeasure
    have h2 := hθV σ (range i) w v μ (ψ '' N) y r (u.toFun p) n t hw.contMDiff ht' hμ hO ht
      (hδt ▸ hfr) hprim (forall_mem_image.2 fun x hx => (hclose x hx).trans_le (by linarith))
    have h3 := hcV σ (range i) w v μ (ψ '' N) P.card y t hw.contMDiff hw.isEmbedding.injective ht'
      hμ hO ht (fun q hq => (hfr q hq).imp fun i hi => hi.le.trans hδt')
      (forall_mem_image.2 fun x hx => hprim.of_near le_rfl (by linarith [hclose x hx]))
      (h2.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hvA μ hμ) (by positivity)) hn))
    intro q hq
    by_cases hqN : q ∈ N
    · obtain ⟨i, hi⟩ := h3 _ (mem_image_of_mem _ hqN)
      have h4 := hvψ q (hNW hqN)
      rw [norm_sub_rev] at h4
      exact ⟨i, (norm_sub_le_norm_sub_add_norm_sub _ (w (v.toFun (ψ q))) _).trans (by linarith)⟩
    · by_contra! h
      exact hqN ⟨hq, mem_iInter.2 fun i => (by linarith [h i] : δ / 2 < ‖f q - y i‖)⟩
  -- so the limit is constant on the component
  have hfy : f '' connectedComponent p ⊆ range y := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (finite_range y).isClosed.closure_eq, Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨t, ht, htr, htε⟩ : ∃ t > 0, 2 * t ≤ r - r₀ ∧ 3 * t < ε :=
      ⟨min ((r - r₀) / 2) (ε / 4), lt_min (by linarith) (by linarith),
        by linarith [min_le_left ((r - r₀) / 2) (ε / 4)],
        by linarith [min_le_right ((r - r₀) / 2) (ε / 4)]⟩
    exact (key t ht htr q hq).imp fun i hi => (dist_eq_norm _ _).trans_lt (hi.trans_lt htε)
  obtain ⟨q, hq, hqp⟩ := u.isBare p
  exact (isPreconnected_connectedComponent.image f hf.continuousOn).infinite_of_nontrivial
    ⟨f q, mem_image_of_mem f hq, f p, mem_image_of_mem f mem_connectedComponent, fun h =>
      hqp (hw.isEmbedding.injective h)⟩ ((finite_range y).subset hfy)

end BareCurves
