/-
The equation of the complex surfaces near a holomorphic curve at the ends of the curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndPhase
import Canon.Lemmas.EmbeddedContact.Nearby.TubeDiscs

/-!
# The equation at an end

The complex surfaces near a holomorphic curve are the solutions of an equation, for every almost
complex structure that differs from the official one in thin tubes about closed orbits.  At an end
of the curve the linear part of the equation converges to that of the cylinder over the orbit.  The
limit is read off the derivative of the structure along the orbit.

## Main results

* `EmbeddedContact.IsTubeEnd.exists_norm_add_le`: the linear part of the equation at an end.
* `EmbeddedContact.exists_framedLoop`: the same, with a phase and a frame for each end.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- A property that holds near each value of a function in a compact set. -/
private theorem exists_eventually_of_isCompact {Z R : Type*} [TopologicalSpace R] {F : Filter Z}
    {f : Z → R} {s : Set R} (hs : IsCompact s) {P : ℝ → Z → Prop}
    (h : ∀ t ∈ s, ∃ κ > 0, ∀ᶠ z in F ⊓ comap f (𝓝 t), P κ z)
    (hP : ∀ κ κ' z, κ ≤ κ' → P κ' z → P κ z) : ∃ κ > 0, ∀ᶠ z in F, f z ∈ s → P κ z := by
  refine hs.induction_on (p := fun s => ∃ κ > 0, ∀ᶠ z in F, f z ∈ s → P κ z)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨κ, hκ, h⟩ => ⟨κ, hκ, h.mono fun z hz hs => hz (hst hs)⟩)
    (fun s t ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩ => ⟨min κ κ', lt_min hκ hκ', ?_⟩) fun t ht => ?_
  · filter_upwards [h, h'] with z hz hz' hst
    exact hst.elim (fun hs => hP _ _ z (min_le_left _ _) (hz hs))
      fun ht => hP _ _ z (min_le_right _ _) (hz' ht)
  · obtain ⟨κ, hκ, h1⟩ := h t ht
    obtain ⟨t₁, ht₁, t₂, ⟨u, hu, hut⟩, h2⟩ := mem_inf_iff_superset.1 h1
    exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, κ, hκ, mem_of_superset ht₁ fun z hz hzu =>
      h2 ⟨hz, hut hzu⟩⟩

/-- The linear part of a smooth structure is continuous. -/
private theorem continuousAt_normalTerm {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s : ℝ}
    (hK : ContDiffAt ℝ ∞ K (s, 0)) : ContinuousAt (normalTerm K) s := by
  have h1 : ContinuousAt (fderiv ℝ K) (s, 0) := (hK.fderiv_right (m := ∞) le_rfl).continuousAt
  have h2 : ContinuousAt (fun t => fderiv ℝ K (t, 0)) s :=
    ContinuousAt.comp (g := fderiv ℝ K) (f := fun t => (t, (0 : ℂ))) h1 (by fun_prop)
  have h3 : Continuous fun A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ => A.flip (0, 1, 0) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous).clm_apply continuous_const
  exact continuousAt_const.clm_comp ((h3.continuousAt.comp h2).clm_comp continuousAt_const)

/-- **A smooth structure near a point of the axis** of a tube. -/
private theorem eventually_norm_structure_sub_le {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s : ℝ}
    (hK : ContDiffAt ℝ ∞ K (s, 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 (s, 0),
      DifferentiableAt ℝ K q ∧ ‖K q - K (s, 0)‖ ≤ ε ∧ ‖fderiv ℝ K q‖ ≤ ‖fderiv ℝ K (s, 0)‖ + 1 ∧
        ∀ h : ℂ, ‖(fderiv ℝ K q (0, h) (0, 1, 0)).2.2 - normalTerm K s h‖ ≤ ε * ‖h‖ := by
  have h0 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℂ), ContDiffAt ℝ 1 K q :=
    (hK.of_le (by simp)).eventually (by simp)
  have h1 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℂ), ‖K q - K (s, 0)‖ < ε := by
    simpa [dist_eq_norm] using hK.continuousAt.tendsto.eventually (ball_mem_nhds _ hε)
  have h2 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℂ), ‖fderiv ℝ K q - fderiv ℝ K (s, 0)‖ < min ε 1 := by
    simpa [dist_eq_norm] using (hK.fderiv_right (m := ∞) le_rfl).continuousAt.tendsto.eventually
      (ball_mem_nhds _ (lt_min hε one_pos))
  filter_upwards [h0, h1, h2] with q h3 h4 h5
  refine ⟨h3.differentiableAt (by simp), h4.le, ?_, fun h => ?_⟩
  · have h9 := norm_le_norm_add_norm_sub' (fderiv ℝ K q) (fderiv ℝ K (s, 0))
    linarith [min_le_right ε 1]
  · exact (norm_snd_snd_le (fderiv ℝ K q - fderiv ℝ K (s, 0)) h).trans
      (mul_le_mul_of_nonneg_right (h5.le.trans (min_le_left _ _)) (norm_nonneg h))

/-- Two linear equations in a turning frame. -/
private theorem framedLoop_sub_framedLoop (c θ : ℝ) (u : ℝ → ℂ) (B B' : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) :
    framedLoop c θ u B t - framedLoop c θ u B' t =
      (c * conj (u t)) • (B (c * t + θ) - B' (c * t + θ)).comp (u t • .id ℝ ℂ) := by
  refine ContinuousLinearMap.ext fun h => ?_
  rw [sub_apply, framedLoop_apply, framedLoop_apply]
  simp
  ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M}

/-- **The linear part of the equation at an end**, for a structure that is nearly that of the
cylinder over an orbit. -/
private theorem exists_forall_norm_fderiv_graphTerm_sub_le {Ψ : ℝ × ℂ → M} {F : Filter v.Domain}
    {s C : ℝ} {c u : ℂ} (hc : c ≠ 0) (hu : ‖u‖ = 1) {Q : v.Domain → ℂ → ℝ × ℂ}
    {G : v.Domain → ℂ → ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hQG : ∀ ε > 0, ∃ κ > 0, ∀ᶠ z in F, ∀ w, ‖w‖ < κ → ‖Q z w - (s, 0)‖ ≤ ε ∧
      ‖G z w - cylinderFrame c u‖ ≤ ε ∧ HasFDerivAt (Q z)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp ((G z w).comp (.inr ℝ ℂ ℂ))) w ∧
          DifferentiableAt ℝ (G z) w ∧ ‖fderiv ℝ (G z) w‖ ≤ C ∧
            ∀ X, normalStructure α J X E v e Y z w =
              (G z w).inverse.comp ((tubeStructure X Ψ (Q z w)).comp (G z w)))
    (hi : ∀ᶠ q in 𝓝 (s, 0), (tubeDeriv 1 Ψ q).IsInvertible)
    {K₀ : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK₀ : ∀ x, K₀ x = (-x.2.1, x.1, I * x.2.2)) (C' : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ r > 0, ∃ κ > 0, ∀ᶠ z in F, ∀ (X : M → ℝ × Space →L[ℝ] ℝ × Space)
      (B : ℂ → ℂ) (η : ℝ), (∀ x w, X x (X x w) = -w) → (∀ q : ℝ × ℂ, ‖q - (s, 0)‖ < r →
        let K := tubeStructure X Ψ
        DifferentiableAt ℝ K q ∧ ‖K q - K₀‖ ≤ δ ∧ ‖fderiv ℝ K q‖ ≤ C' ∧
          ∀ h : ℂ, ‖(fderiv ℝ K q (0, h) (0, 1, 0)).2.2 - B h‖ ≤ η * ‖h‖) →
      ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ → ∀ h P, ‖fderiv ℝ (graphTerm α J X E v e Y z) q (h, P) -
        (fderiv ℝ framedTerm (cylinderFrame c u, K₀, 0) (fderiv ℝ (G z) q.1 h, 0, P) -
          conj c * u⁻¹ * B (u * h))‖ ≤ ‖c‖ * η * ‖h‖ + ε * (‖h‖ + ‖P‖) := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_norm_fderiv_framedTerm_sub_le hc hu hK₀
    (le_max_right (max C C') 0) hε
  obtain ⟨r₀, hr₀, hi⟩ := Metric.eventually_nhds_iff.1 hi
  refine ⟨δ / 2, half_pos hδ, fun r hr => ?_⟩
  obtain ⟨κ, hκ, h2⟩ := hQG (min (δ / 2) (min r r₀ / 2)) (by positivity)
  refine ⟨min κ δ, lt_min hκ hδ, h2.mono fun z hz X B η hX hK q hq h P => ?_⟩
  have hq1 : ‖q.1‖ < κ := (norm_fst_le q).trans_lt (hq.trans_le (min_le_left _ _))
  obtain ⟨hQ, hG, hQ', hG', hGC, -⟩ := hz q.1 hq1
  have hQr : ‖Q z q.1 - (s, 0)‖ < min r r₀ :=
    (hQ.trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hr hr₀))
  obtain ⟨hK1, hK2, hK3, hK4⟩ := hK _ (hQr.trans_le (min_le_left _ _))
  have h3 := h1 (Q z) (G z) (tubeStructure X Ψ) (graphTerm α J X E v e Y z) q
    ((norm_snd_le q).trans_lt (hq.trans_le (min_le_right _ _))) hQ' hG'
    (hGC.trans (le_max_of_le_left (le_max_left _ _)))
    ((hG.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)) hK1
    (hK3.trans (le_max_of_le_left (le_max_right _ _))) (hK2.trans_lt (half_lt_self hδ)) ?_ ?_ h P
  · set D := (fderiv ℝ (tubeStructure X Ψ) (Q z q.1) (0, u * h) (0, 1, 0)).2.2
    set W := fderiv ℝ framedTerm (cylinderFrame c u, K₀, 0) (fderiv ℝ (G z) q.1 h, 0, P)
    have h4 : fderiv ℝ (graphTerm α J X E v e Y z) q (h, P) - (W - conj c * u⁻¹ * B (u * h)) =
        -(conj c * u⁻¹ * (D - B (u * h))) +
          (fderiv ℝ (graphTerm α J X E v e Y z) q (h, P) - (W - conj c * u⁻¹ * D)) := by ring
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add ?_ h3)
    rw [norm_neg, norm_mul, norm_mul, norm_inv, hu, inv_one, mul_one, norm_conj, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hK4 (u * h)).trans_eq ?_) (norm_nonneg c)
    rw [norm_mul, hu, one_mul]
  · have h4 : ∀ᶠ p in 𝓝 (Q z q.1), ‖p - (s, 0)‖ < r₀ :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
        (hQr.trans_le (min_le_right _ _))
    filter_upwards [h4] with p hp x
    have h5 := hi (by rwa [dist_eq_norm])
    simp only [tubeStructure, ContinuousLinearMap.comp_apply]
    rw [h5.self_apply_inverse, hX, map_neg, h5.inverse_apply_self]
  · filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hq1]
      with p hp
    rw [graphTerm, (hz p.1 hp).2.2.2.2.2 X]
    rfl

variable {ι : Type*} [Finite ι] {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Changed structures near a point of the axis** of a tube. -/
private theorem exists_forall_tubeStructure {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hα : IsContactForm o α) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hX : IsInvariantStructure X) (C : ℝ) (i : ι) (s : ℝ) : ∃ C' : ℝ, ∀ ε > 0, ∃ κ > 0, ∀ X',
      IsInvariantStructure X' → ∀ δ ∈ Ioo 0 κ, ∀ η ≥ 0, X' = X ∨ IsTubeChange Ψ C η δ X X' →
        ∀ q : ℝ × ℂ, ‖q - (s, 0)‖ < κ →
          let K := tubeStructure X (Ψ i)
          let K' := tubeStructure X' (Ψ i)
          DifferentiableAt ℝ K' q ∧ ‖K' q - K (s, 0)‖ ≤ ε ∧ ‖fderiv ℝ K' q‖ ≤ C' ∧
            ∀ h : ℂ, ‖(fderiv ℝ K' q (0, h) (0, 1, 0)).2.2 - normalTerm K s h‖ ≤
              (η + ε) * ‖h‖ := by
  set K := tubeStructure X (Ψ i)
  obtain ⟨r, ⟨hr, hrρ⟩, hinv⟩ := exists_forall_isInvertible_tubeDeriv hα (hΨ i) (hτ i)
  have hK : ContDiffAt ℝ ∞ K (s, 0) := contDiffAt_tubeStructure hX.contDiffOn (hΨ i).contMDiffOn
    ((hΨ i).norm_axis_lt s) (hinv (s, 0) (by simpa using hr.le))
  refine ⟨max C (‖fderiv ℝ K (s, 0)‖ + 1), fun ε hε => ?_⟩
  obtain ⟨κ₁, hκ₁, h1⟩ := Metric.eventually_nhds_iff.1
    (eventually_norm_structure_sub_le hK (half_pos hε))
  have h2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ((κ ≤ κ₁ ∧ κ ≤ r) ∧ |C| * κ < ε / 2) ∧ ∀ j, κ ≤ ρ j :=
    ((((eventually_le_nhds hκ₁).and (eventually_le_nhds hr)).and
      (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const
        (half_pos hε))).and (eventually_all.2 fun j =>
          eventually_le_nhds (hΨ j).radius_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ, ⟨⟨⟨hκκ₁, hκr⟩, hκC⟩, hκρ⟩, hκ : 0 < κ⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨κ, hκ, fun X' hX' δ hδ η hη h q hq => ?_⟩
  intro _ K'
  have hq2 : ‖q.2‖ < κ := by simpa using (norm_snd_le (q - (s, 0))).trans_lt hq
  have hq1 : ‖((q.1, 0) : ℝ × ℂ) - (s, 0)‖ < κ := by
    simpa using (norm_fst_le (q - (s, 0))).trans_lt hq
  have hK' : DifferentiableAt ℝ K' q :=
    (contDiffAt_tubeStructure hX'.contDiffOn (hΨ i).contMDiffOn ((hq2.trans_le hκr).trans hrρ)
      (hinv q (hq2.le.trans hκr))).differentiableAt (by simp)
  refine ⟨hK', ?_⟩
  rcases h with rfl | h
  · obtain ⟨-, h3, h4, h5⟩ := h1 (by rw [dist_eq_norm]; exact hq.trans_le hκκ₁)
    refine ⟨h3.trans (half_le_self hε.le), h4.trans (le_max_right _ _), fun a => (h5 a).trans ?_⟩
    gcongr
    linarith
  rcases lt_or_ge ‖q.2‖ δ with hqδ | hqδ
  · obtain ⟨-, h3, -, h4⟩ := h1 (by rw [dist_eq_norm]; exact hq1.trans_le hκκ₁)
    refine ⟨?_, (h.norm_fderiv_le i q hqδ).trans (le_max_left _ _), fun a => ?_⟩
    · have h5 := norm_tubeStructure_sub_le hX'.contDiffOn (hΨ i) hrρ hinv
        ((convex_ball (0 : ℂ) δ).linear_preimage (LinearMap.snd ℝ ℝ ℂ))
        (fun p hp => ((mem_ball_zero_iff.1 hp).trans hδ.2).le.trans hκr)
        (fun p hp => h.norm_fderiv_le i p (mem_ball_zero_iff.1 hp)) (mem_ball_zero_iff.2 hqδ)
        (mem_ball_self hδ.1)
      have h6 : K' (q.1, 0) = K (q.1, 0) := by simp only [K', K, tubeStructure, h.eq_zero]
      have h7 : C * ‖q.2‖ ≤ |C| * κ :=
        mul_le_mul (le_abs_self C) hq2.le (norm_nonneg _) (abs_nonneg C)
      rw [← h6] at h3
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
        (h.norm_sub_le i q a hqδ) (h4 a)).trans ?_)
      nlinarith [norm_nonneg a]
  · obtain ⟨h3, h4, h5, h6⟩ := h1 (by rw [dist_eq_norm]; exact hq.trans_le hκκ₁)
    have h7 : ∀ᶠ p in 𝓝 q, δ ≤ ‖p.2‖ → K' p = K p := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        ((hq2.trans_le hκr).trans hrρ)] with p hp hpδ
      exact h.tubeStructure_eq hΨ hd (fun j => hδ.2.le.trans (hκρ j)) hpδ hp
    rw [h7.self_of_nhds hqδ, fderiv_eq_of_le_norm hK' h3 hqδ h7]
    refine ⟨by linarith, h5.trans (le_max_right _ _), fun a => (h6 a).trans ?_⟩
    gcongr
    linarith

/-- **The linear part of the equation near one angle of an end.** -/
private theorem exists_forall_norm_endTurn_mul_fderiv_add_le [CompactSpace M] [T2Space M]
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} {ψ : (x : M) → TangentSpace (𝓡 3) x} {b : ℝ → ℂ}
    {k : v.Domain → ℤ} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {i : ι} (hΨJ : ∀ (t : ℝ) (w : ℂ),
      J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w))
    (hψ : IsEndFrame α J v σ ψ) (hframe : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (hb : Continuous b) (hb1 : ∀ t, ‖b t‖ = 1)
    (hbψ : ∀ t, modelDeriv (Ψ i) (t, 0) (0, b t) = ψ (Ψ i (t, 0))) {p : v.Domain}
    (hp : p ∈ v.punctures) {m : ℕ} (hi : v.IsEnd α p (σ p) (range fun t => Ψ i (t, 0)) m) {θ : ℝ}
    (hW : ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ((v.map (v.endPoint p (σ p) (r, t))).2, Ψ i (m * τ i * t + θ, 0)) ∈ W)
    (hA : A p = framedLoop (m * τ i) θ (fun t => b (m * τ i * t + θ) *
      exp (2 * Real.pi * k p * t * I)) (normalTerm (tubeStructure (complexStructure α J) (Ψ i))))
    (hX : IsInvariantStructure X) (hX₀ : ∀ t, X (Ψ i (t, 0)) = complexStructure α J (Ψ i (t, 0)))
    (C t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0,
      ∀ᶠ z in 𝓝[≠] p ⊓ comap (fun z => (endCoordinate v p (σ p) z).im) (𝓝 t), ∀ X',
        IsInvariantStructure X' → ∀ δ ∈ Ioo 0 κ, ∀ η ≥ 0, X' = X ∨ IsTubeChange Ψ C η δ X X' →
          ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ → ∀ h P,
            ‖endTurn v p (σ p) (l p) z * fderiv ℝ (graphTerm α J X' E v e Y z) q (h, P) +
              framedLoop (m * τ i) θ (fun t => b (m * τ i * t + θ) *
                exp (2 * Real.pi * k p * t * I)) (normalTerm (tubeStructure X (Ψ i)))
                  (endCoordinate v p (σ p) z).im h‖ ≤
              m * τ i * η * ‖h‖ + ε * (‖h‖ + ‖P‖) := by
  set K₁ := tubeStructure (complexStructure α J) (Ψ i)
  set K := tubeStructure X (Ψ i)
  set s := m * τ i * t + θ
  set u : ℝ → ℂ := fun t => b (m * τ i * t + θ) * exp (2 * Real.pi * k p * t * I)
  have hc : 0 < m * τ i := mul_pos (Nat.cast_pos.2 hi.1) (hτ i)
  obtain ⟨C₁, Q, G, hQG⟩ := exists_tubeDiscs hα hn hJ hE hv (hΨ i) (hτ i) hΨJ hψ hframe hbψ hp hi
    hW t
  obtain ⟨r, ⟨hr, hrρ⟩, hinv⟩ := exists_forall_isInvertible_tubeDeriv hα (hΨ i) (hτ i)
  have hi0 : (tubeDeriv 1 (Ψ i) (s, 0)).IsInvertible := hinv (s, 0) (by simpa using hr.le)
  have hstable := isStableStructure_of_isContactForm hα hJ
  have hK₁ : ContDiffAt ℝ ∞ K₁ (s, 0) := contDiffAt_tubeStructure hstable.contDiffOn_chartStructure
    (hΨ i).contMDiffOn ((hΨ i).norm_axis_lt s) hi0
  have hK : ContDiffAt ℝ ∞ K (s, 0) := contDiffAt_tubeStructure hX.contDiffOn (hΨ i).contMDiffOn
    ((hΨ i).norm_axis_lt s) hi0
  have hKK : K (s, 0) = K₁ (s, 0) := by simp only [K, K₁, tubeStructure, hX₀]
  have hu1 (t : ℝ) : ‖u t‖ = 1 := by
    simp only [u]
    rw [norm_mul, hb1, one_mul, norm_exp]
    simp
  set a : ℝ → ℂ := fun t => exp (2 * Real.pi * l p * t * I)
  have ha1 (t : ℝ) : ‖a t‖ = 1 := by
    simp only [a]
    rw [norm_exp]
    simp
  set c := ((m * τ i : ℝ) : ℂ) * a t
  have hc1 : ‖c‖ = m * τ i := by
    rw [norm_mul, ha1, mul_one, norm_real, Real.norm_of_nonneg hc.le]
  -- the two structures have the same errors
  have hφ : Tendsto (fun t' => framedLoop (m * τ i) θ u (normalTerm K) t' - A p t' -
      (a t' * (conj c * (u t)⁻¹)) • (normalTerm K s - normalTerm K₁ s).comp (u t • .id ℝ ℂ))
      (𝓝 t) (𝓝 0) := by
    have hu : Continuous u := (hb.comp (by fun_prop)).mul (by fun_prop)
    have ha : Continuous a := by fun_prop
    have h1 : a t * (conj c * (u t)⁻¹) = (m * τ i : ℝ) * conj (u t) := by
      have h2 : a t * conj (a t) = 1 := by simp [mul_conj', ha1]
      have h3 : (u t)⁻¹ = conj (u t) := by simp [inv_def, normSq_eq_norm_sq, hu1]
      rw [h3, map_mul, conj_ofReal]
      linear_combination (m * τ i : ℝ) * conj (u t) * h2
    have h2 {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : ContDiffAt ℝ ∞ K (s, 0)) :
        ContinuousAt (fun t' => normalTerm K (m * τ i * t' + θ)) t :=
      ContinuousAt.comp (g := normalTerm K) (f := fun t' => m * τ i * t' + θ)
        (continuousAt_normalTerm hK) (by fun_prop)
    have h3 : ContinuousAt (fun t' => ((m * τ i : ℝ) * conj (u t')) •
        (normalTerm K (m * τ i * t' + θ) - normalTerm K₁ (m * τ i * t' + θ)).comp
          (u t' • .id ℝ ℂ) - (a t' * (conj c * (u t)⁻¹)) •
            (normalTerm K s - normalTerm K₁ s).comp (u t • .id ℝ ℂ)) t :=
      ((continuousAt_const.mul (continuous_conj.comp hu).continuousAt).smul
        (((h2 hK).sub (h2 hK₁)).clm_comp (hu.continuousAt.smul continuousAt_const))).sub
          ((ha.continuousAt.mul continuousAt_const).smul continuousAt_const)
    have h4 := h3.tendsto
    rw [h1, sub_self] at h4
    refine h4.congr fun t' => ?_
    rw [hA, framedLoop_sub_framedLoop]
  obtain ⟨K₅, r₅, hK₅, hr₅, hT⟩ := exists_norm_fderiv_graphTerm_add_le hα hn hJ hE hv
  obtain ⟨C₂, hC₂⟩ := exists_forall_tubeStructure hα hτ hΨ hd hX C i s
  set ε₁ := ε / (2 * (m * τ i) + 5)
  have hε₁ : 0 < ε₁ := by positivity
  have hs : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℂ), (tubeDeriv 1 (Ψ i) q).IsInvertible := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖((s, 0) : ℝ × ℂ).2‖ < r by simpa)] with q hq
    exact hinv q hq.le
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_forall_norm_fderiv_graphTerm_sub_le (norm_pos_iff.1 (hc1 ▸ hc))
    (hu1 t) (fun ε hε => (hQG ε hε).imp fun κ h => ⟨h.1, h.2.mono fun z hz w hw => (hz w hw).2⟩) hs
    (tubeStructure_axis hα (hΨ i) hJ hΨJ s) (max C₂ (‖fderiv ℝ K₁ (s, 0)‖ + 1)) hε₁
  set ε₂ := min δ₁ ε₁
  have hε₂ : 0 < ε₂ := lt_min hδ₁ hε₁
  obtain ⟨κ₂, hκ₂, h2⟩ := hC₂ ε₂ hε₂
  obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_norm_structure_sub_le hK₁ hε₂)
  obtain ⟨κ₄, hκ₄, h4⟩ := h1 (min κ₂ r₃) (lt_min hκ₂ hr₃)
  have h5 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ((κ ≤ κ₂ ∧ κ ≤ κ₄) ∧ κ ≤ r₅) ∧ K₅ * κ < ε₁ :=
    ((((eventually_le_nhds hκ₂).and (eventually_le_nhds hκ₄)).and (eventually_le_nhds hr₅)).and
      (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const
        hε₁)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ, ⟨⟨⟨hκκ₂, hκκ₄⟩, hκr⟩, hκK⟩, hκ : 0 < κ⟩ := (h5.and self_mem_nhdsWithin).exists
  have hT1 : T1Space v.Domain := (hv.isCurve.2.1 : T2Space v.Domain).t1Space
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h4, (eventually_mem_interior p).filter_mono inf_le_left,
    ((hv.isSurfacePotential.tendsto p hp).eventually (ball_mem_nhds _ hε₁)).filter_mono inf_le_left,
    (hφ.comp (tendsto_comap.mono_left inf_le_right)).eventually (ball_mem_nhds _ hε₁)]
    with z hz hzi hzT hzφ X' hX' δ hδ η hη hXX' q hq h P
  have e1 := hz X' (normalTerm K s) (η + ε₂) hX'.apply_apply (fun q' hq' => by
    obtain ⟨h6, h7, h8, h9⟩ := h2 X' hX' δ ⟨hδ.1, hδ.2.trans_le hκκ₂⟩ η hη hXX' q'
      (hq'.trans_le (min_le_left _ _))
    refine ⟨h6, ?_, h8.trans (le_max_left _ _), h9⟩
    change ‖_ - K₁ (s, 0)‖ ≤ _
    exact hKK ▸ h7.trans (min_le_left _ _)) q
      (hq.trans_le hκκ₄) h P
  have e2 := hz (complexStructure α J) (normalTerm K₁ s) ε₂
    (complexStructure_apply_apply hstable) (fun q' hq' => by
    obtain ⟨h6, h7, h8, h9⟩ := h3 (by
      rw [dist_eq_norm]
      exact hq'.trans_le (min_le_right _ _))
    exact ⟨h6, h7.trans (min_le_left _ _), h8.trans (le_max_right _ _), h9⟩) q
      (hq.trans_le hκκ₄) h P
  have e3 := (hT z hzi q (hq.trans_le hκr)).2
  set D' := fderiv ℝ (graphTerm α J X' E v e Y z) q (h, P)
  set D₁ := fderiv ℝ (graphTerm α J (complexStructure α J) E v e Y z) q (h, P)
  have e4 : ‖D₁ + T z h‖ ≤ ε₁ * (‖h‖ + ‖P‖) := by
    refine ((ContinuousLinearMap.le_of_opNorm_le _ e3 (h, P))).trans
      (mul_le_mul ((mul_le_mul_of_nonneg_left hq.le hK₅).trans hκK.le)
        (max_le_add_of_nonneg (norm_nonneg h) (norm_nonneg P)) (norm_nonneg _) hε₁.le)
  have e5 : ‖endTurn v p (σ p) (l p) z * T z h - A p (endCoordinate v p (σ p) z).im h‖ ≤ ε₁ * ‖h‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (mem_ball_zero_iff.1 hzT).le h
  have e6 := ContinuousLinearMap.le_of_opNorm_le _ (mem_ball_zero_iff.1 hzφ).le h
  set g := endTurn v p (σ p) (l p) z
  have hg : ‖g‖ = 1 := norm_endTurn _ _
  set W := fderiv ℝ framedTerm (cylinderFrame c (u t), tubeStructure (complexStructure α J) (Ψ i)
    (s, 0), 0) (fderiv ℝ (G z) q.1 h, 0, P)
  set F := framedLoop (m * τ i) θ u (normalTerm K) (endCoordinate v p (σ p) z).im h
  set n := normalTerm K s (u t * h)
  set n₁ := normalTerm K₁ s (u t * h)
  change ‖F - A p _ h - g * (conj c * (u t)⁻¹) * (n - n₁)‖ ≤ _ at e6
  set a₁ := A p (endCoordinate v p (σ p) z).im h
  have e7 : g * D' + F = g * (D' - (W - conj c * (u t)⁻¹ * n)) -
      g * (D₁ - (W - conj c * (u t)⁻¹ * n₁)) + g * (D₁ + T z h) - (g * T z h - a₁) +
        (F - a₁ - g * (conj c * (u t)⁻¹) * (n - n₁)) := by ring
  have e8 {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : ‖g * x‖ ≤ r := by rwa [norm_mul, hg, one_mul]
  rw [e7]
  refine (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
    (e8 e1) (e8 e2)) (e8 e4)) e5) e6).trans ?_
  have e9 : ε = (2 * (m * τ i) + 5) * ε₁ := (mul_div_cancel₀ ε (by positivity)).symm
  have e10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right δ₁ ε₁) hc.le)
    (norm_nonneg h)
  rw [hc1, e9]
  nlinarith [mul_nonneg hε₁.le (norm_nonneg P), mul_nonneg (mul_pos hc hε₁).le (norm_nonneg P)]

/-- **The equation at an end**, in terms of its phase and its frame. -/
theorem IsTubeEnd.exists_norm_add_le [CompactSpace M] [T2Space M] {i : ι} {p : v.Domain} {m : ℕ}
    {θ : ℝ} {u : ℝ → ℂ} (he : IsTubeEnd α J v σ e (Ψ i) (m * τ i) θ u p) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w)) (hp : p ∈ v.punctures)
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} (hX : IsInvariantStructure X)
    (hX₀ : ∀ t, X (Ψ i (t, 0)) = complexStructure α J (Ψ i (t, 0))) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ z in 𝓝[≠] p, ∀ X' : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X' →
      ∀ δ ∈ Ioo 0 κ, ∀ η ≥ 0, X' = X ∨ IsTubeChange Ψ C η δ X X' →
        ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ → ∀ h P,
          ‖endTurn v p (σ p) (l p) z * fderiv ℝ (graphTerm α J X' E v e Y z) q (h, P) +
            framedLoop (m * τ i) θ u (normalTerm (tubeStructure X (Ψ i)))
              (endCoordinate v p (σ p) z).im h‖ ≤ m * τ i * η * ‖h‖ + ε * (‖h‖ + ‖P‖) := by
  obtain ⟨ψ, k, b, hψ, hframe, hb, -, hb1, hbψ, rfl, hA⟩ :=
    he.exists_eq_framedLoop hα hn hJ hv (hΨ i) (hτ i) hΨJ hp
  rw [← normalTerm_tubeStructure hα hJ (hΨ i) hΨJ] at hA
  obtain ⟨κ, hκ, h⟩ := exists_eventually_of_isCompact isCompact_Icc (fun t _ =>
    exists_forall_norm_endTurn_mul_fderiv_add_le hα hn hJ hE hv hτ hΨ hd hΨJ hψ hframe
      hb.continuous hb1 hbψ hp (he.isEnd (hΨ i) (hτ i) hp) he.1 hA hX hX₀ C t hε)
    fun κ κ' z hκ h X' hX' δ hδ η hη hXX' q hq => h X' hX' δ ⟨hδ.1, hδ.2.trans_le hκ⟩ η hη hXX' q
      (hq.trans_le hκ)
  exact ⟨κ, hκ, h.mono fun z hz => hz (im_endCoordinate_mem v p _ z)⟩

/-- **The equation at an end.** -/
theorem exists_framedLoop [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hΨJ : ∀ i (t : ℝ) (w : ℂ), J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w))
    {p : v.Domain} (hp : p ∈ v.punctures) {i : ι} {m : ℕ}
    (hi : v.IsEnd α p (σ p) (range fun t => Ψ i (t, 0)) m) :
    ∃ (θ : ℝ) (u : ℝ → ℂ), ContDiff ℝ ∞ u ∧ Function.Periodic u 1 ∧ (∀ t, ‖u t‖ = 1) ∧
      IsTubeEnd α J v σ e (Ψ i) (m * τ i) θ u p ∧
      A p = framedLoop (m * τ i) θ u (normalTerm (tubeStructure (complexStructure α J) (Ψ i))) ∧
      ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X →
        (∀ t, X (Ψ i (t, 0)) = complexStructure α J (Ψ i (t, 0))) → ∀ C : ℝ, ∀ ε > 0, ∃ κ > 0,
          ∀ᶠ z in 𝓝[≠] p, ∀ X' : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X' →
            ∀ δ ∈ Ioo 0 κ, ∀ η ≥ 0, X' = X ∨ IsTubeChange Ψ C η δ X X' →
              ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ → ∀ h P,
                ‖endTurn v p (σ p) (l p) z * fderiv ℝ (graphTerm α J X' E v e Y z) q (h, P) +
                  framedLoop (m * τ i) θ u (normalTerm (tubeStructure X (Ψ i)))
                    (endCoordinate v p (σ p) z).im h‖ ≤
                  m * τ i * η * ‖h‖ + ε * (‖h‖ + ‖P‖) := by
  obtain ⟨ψ, k, hψ, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨b, hb, hbp, hbψ⟩ := (hΨ i).exists_axisField hα hψ.contMDiff hψ.contact_apply
  obtain ⟨θ, hb1, hW, hA⟩ := exists_eq_framedLoop hα hn hJ hv (hΨ i) (hτ i) (hΨJ i) hψ hframe hb hbψ
    hp hi
  rw [← normalTerm_tubeStructure hα hJ (hΨ i) (hΨJ i)] at hA
  have he : IsTubeEnd α J v σ e (Ψ i) (m * τ i) θ
      (fun t => b (m * τ i * t + θ) * exp (2 * Real.pi * k p * t * I)) p :=
    ⟨hW, ψ, k, b, hψ, hframe, hbψ, fun t => rfl⟩
  refine ⟨θ, fun t => b (m * τ i * t + θ) * exp (2 * Real.pi * k p * t * I), ?_, fun t => ?_,
    fun t => ?_, he, hA, fun X hX hX₀ C ε hε =>
      he.exists_norm_add_le hα hn hJ hE hv hτ hΨ hd (hΨJ i) hp hX hX₀ C hε⟩
  · exact (hb.comp (by fun_prop)).mul
      ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
  · have h1 : m * τ i * (t + 1) + θ = m * τ i * t + θ + m * τ i := by ring
    have h2 : (2 * Real.pi * k p * (t + 1 : ℝ) * I : ℂ) =
        2 * Real.pi * k p * t * I + k p * (2 * Real.pi * I) := by
      push_cast
      ring
    simp only [h1, h2, hbp.nat_mul m _, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · rw [norm_mul, hb1, one_mul, norm_exp]
    simp

end EmbeddedContact
