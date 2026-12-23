/-
The distance of a holomorphic curve from closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds

/-!
# Distance from closed orbits

A holomorphic curve tends to closed orbits at its ends, exponentially in the height.  So if a point
of the curve, or of a small disc normal to it, lies in a thin tube about a closed orbit, then it is
exponentially close to the axis, up to the radius of the disc.

## Main results

* `EmbeddedContact.exists_forall_norm_comp_le_exp`: functions on the manifold that vanish on the
  orbits at the ends are exponentially small along the curve.
* `EmbeddedContact.exists_forall_norm_le_add_exp`: the distance from the axes of thin tubes.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- The axis of a tube is a closed orbit. -/
theorem Flat.IsContactTube.isReebOrbit {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (hT : 0 < T) : IsReebOrbit α (fun t => Ψ (t, 0)) T := by
  have h1 (a b : ℝ) : Ψ (a, 0) = Ψ (b, 0) ↔ ∃ k : ℤ, b = a + k * T := by
    simpa using h.eq_iff (a, 0) (b, 0) (h.norm_axis_lt a) (h.norm_axis_lt b)
  refine ⟨hT, h.isReebTrajectory, fun t => ((h1 _ _).2 ⟨1, by simp⟩).symm, fun a ha b hb hab => ?_⟩
  obtain ⟨k, rfl⟩ := (h1 a b).1 hab
  have h2 : |(k : ℝ) * T| < 1 * T := by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  rw [abs_mul, abs_of_pos hT, mul_lt_mul_iff_left₀ hT, ← Int.cast_abs] at h2
  have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, zero_mul, add_zero]

/-- The coordinate across the axis of a tube is a smooth function on the manifold near the axis. -/
theorem Flat.IsContactTube.exists_normalCoordinate [T2Space M] (hα : IsContactForm o α) {T ρ : ℝ}
    {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ} (h : IsContactTube α T ρ Ψ H) (hT : 0 < T) {U : Set M}
    (hU : IsOpen U) (hΨ : ∀ t, Ψ (t, 0) ∈ U) : ∃ (F : M → ℂ) (r : ℝ), 0 < r ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F ∧ (∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → F (Ψ p) = p.2) ∧
        ∀ x ∉ U, F x = 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_pos hT h.contDiff h.periodic h.apply_zero h.fderiv_zero
  obtain ⟨r, ⟨hrU, hr⟩, hr0⟩ := ((h.eventually_image_subset hT hU hΨ).and
    (Ioo_mem_nhdsGT (lt_min hs h.radius_pos))).and self_mem_nhdsWithin |>.exists
  replace hr0 : 0 < r := hr0
  have hrs : r < s := hr.2.trans_le (min_le_left _ _)
  have hrρ : r < ρ := hr.2.trans_le (min_le_right _ _)
  let f : ContDiffBump (0 : ℂ) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  obtain ⟨F, hF, hF', hF0⟩ := exists_contMDiff_of_periodic hT (r := r / 2) (ρ := ρ) (by linarith)
    h.contMDiffOn (fun p hp => h.bijective_mfderiv (hp.trans_lt (by linarith))
      (hα.1.differentiableWithinAt _) (hs' p (hp.trans_lt (by linarith))).1.ne') h.eq_iff
    (f := fun p => f p.2 • p.2) ((f.contDiff.comp contDiff_snd).smul contDiff_snd).contDiffOn
    (fun t z => rfl) fun p hp => by
      change f p.2 • p.2 = 0
      rw [f.zero_of_le_dist (by simpa using hp.le), zero_smul]
  refine ⟨F, r / 3, by positivity, hF, fun p hp => ?_, fun x hx => hF0 x fun hx' => hx ?_⟩
  · rw [hF' p (by linarith), f.one_of_mem_closedBall (by simpa using hp), one_smul]
  · exact hrU (image_mono (fun p hp => (mem_ofPred.1 hp).trans_lt (by linarith)) hx')

/-- **Functions that vanish on the orbits at the ends** of a curve are exponentially small along
it. -/
theorem exists_forall_norm_comp_le_exp [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F)
    (h0 : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m ∧ ∀ x ∈ C, F x = 0) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ z ∈ v.interior,
      ‖F (v.map z).2‖ ≤ K * Real.exp (-δ * |(v.map z).1|) := by
  obtain ⟨hcpt, hT2, -, hman, hvs, hvJ, -, -⟩ := hv
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuous.continuousOn
  replace hB (x : M) : ‖F x‖ ≤ B := hB x trivial
  let P (s : Set v.Domain) : Prop := ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ z ∈ s ∩ v.interior,
    ‖F (v.map z).2‖ ≤ K * Real.exp (-δ * |(v.map z).1|)
  obtain ⟨K, δ, -, hδ, h⟩ : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ fun z₀ _ => ?_
    · exact ⟨0, 1, le_rfl, one_pos, fun z hz => hz.1.elim⟩
    · rintro s t hst ⟨K, δ, hK, hδ, h⟩
      exact ⟨K, δ, hK, hδ, fun z hz => h z ⟨hst hz.1, hz.2⟩⟩
    · rintro s t ⟨K, δ, hK, hδ, h⟩ ⟨K', δ', hK', hδ', h'⟩
      refine ⟨K + K', min δ δ', add_nonneg hK hK', lt_min hδ hδ', ?_⟩
      have h1 {L a : ℝ} (hL : 0 ≤ L) (hL' : L ≤ K + K') (ha : min δ δ' ≤ a) (x : ℝ) :
          L * Real.exp (-a * |x|) ≤ (K + K') * Real.exp (-min δ δ' * |x|) := by
        gcongr
      rintro z ⟨hz | hz, hzi⟩
      · exact (h z ⟨hz, hzi⟩).trans (h1 hK (by linarith) (min_le_left _ _) _)
      · exact (h' z ⟨hz, hzi⟩).trans (h1 hK' (by linarith) (min_le_right _ _) _)
    rw [nhdsWithin_univ]
    by_cases hz₀ : z₀ ∈ v.interior
    · -- near a point of the surface the height is bounded
      have h1 := (continuous_fst.continuousAt.comp (hvs.continuousOn.continuousAt
        (isOpen_punctured.mem_nhds hz₀))).abs.eventually_lt continuousAt_const
          (lt_add_one |(v.map z₀).1|)
      refine ⟨_, h1, B * Real.exp (|(v.map z₀).1| + 1), 1, ?_, one_pos, fun z hz => ?_⟩
      · have := (norm_nonneg _).trans (hB (v.map z₀).2)
        positivity
      · rw [mul_assoc, ← Real.exp_add]
        refine (hB _).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hB (v.map z₀).2))
          (Real.one_le_exp ?_))
        have := hz.1
        simp only [Function.comp_apply, mem_ofPred] at this
        linarith
    · -- near a puncture the curve is close to a cylinder
      have hp : z₀ ∈ v.punctures := not_not.1 hz₀
      obtain ⟨σ, C, m, hend, h0⟩ := h0 z₀ hp
      obtain ⟨Ψ, w, T, t₀, c, s₀, δ, hT, hδ, hΨ, hΨC, hw, hvw⟩ :=
        exists_endCylinder hα hn hJ hvs hvJ hend
      have hG : ContDiff ℝ ∞ fun q => F (Ψ q) := (hF.comp hΨ).contDiff
      set Q : Set (ℝ × ℂ) := Icc (-t₀ - 1) (2 - t₀) ×ˢ closedBall 0 1
      obtain ⟨L, hL⟩ := (isCompact_Icc.prod
        (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
          (hG.continuous_fderiv (by simp)).continuousOn (s := Q)
      obtain ⟨K, hK, hKw⟩ := hw.isBigO_zero.exists_pos
      obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 (hKw.bound.and
        ((hw.tendsto hδ).eventually (closedBall_mem_nhds 0 one_pos))))
      have hex : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ z in 𝓝[≠] z₀,
          ‖F (v.map z).2‖ ≤ K' * Real.exp (-(δ / T) * |(v.map z).1|) := by
        have hL0 : 0 ≤ L :=
          (norm_nonneg _).trans (hL (-t₀, 0) ⟨by constructor <;> linarith, by simp⟩)
        refine ⟨L * K * Real.exp (δ * (|c| + 1)), by positivity,
          (eventually_nhdsNE_iff σ).2 ⟨max (max S s₀) 0, fun x hx t => ?_⟩⟩
        obtain ⟨t', ht', ht⟩ := Function.Periodic.exists_mem_Ico₀
          (halfCylinder_add_one (v := v) (p := z₀) (s := σ) x) one_pos t
        obtain ⟨hx1, hx0⟩ := max_lt_iff.1 hx
        obtain ⟨hxS, hxs⟩ := max_lt_iff.1 hx1
        obtain ⟨h1, h2⟩ := hS x hxS.le (x, t' - t₀) rfl
        have h3 : v.map (halfCylinder v z₀ σ x t') = ((σ : ℤ) * (T * (x + c + (w (x, t' - t₀)).1)),
            Ψ ((t' - t₀, 0) + (w (x, t' - t₀)).2)) := by
          rw [← hvw (x, t' - t₀) hxs, sub_add_cancel]
          congr 1
          rcases Int.units_eq_one_or σ with h | h
          · simp [halfCylinder, endMap, h]
          · rw [halfCylinder, endMap, h, Parametrisation.endPoint_neg]
            simp
        set q := w (x, t' - t₀)
        have h2' : ‖q‖ ≤ 1 := by simpa using h2
        have h4 : ‖F (Ψ ((t' - t₀, 0) + q.2)) - F (Ψ (t' - t₀, 0))‖ ≤ L * ‖q.2‖ := by
          have h5 := ((convex_Icc (-t₀ - 1) (2 - t₀)).prod
            (convex_closedBall (0 : ℂ) 1)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
              (fun y _ => hG.differentiable (by simp) y) hL (x := (t' - t₀, 0))
              (y := (t' - t₀, 0) + q.2) ?_ ?_
          · simpa using h5
          · exact ⟨by constructor <;> simp <;> linarith [ht'.1, ht'.2], by simp⟩
          · have h6 := abs_le.1 (((norm_fst_le q.2).trans (norm_snd_le q)).trans h2')
            refine ⟨by constructor <;> simp <;> linarith [ht'.1, ht'.2, h6.1, h6.2], ?_⟩
            simpa using ((norm_snd_le q.2).trans (norm_snd_le q)).trans h2'
        rw [h0 _ (hΨC _), sub_zero] at h4
        have h5 : δ / T * |(σ : ℤ) * (T * (x + c + q.1))| ≤ δ * (x + (|c| + 1)) := by
          have h6 : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with h | h <;> simp [h]
          rw [abs_mul, h6, one_mul, abs_mul, abs_of_pos hT, ← mul_assoc, div_mul_cancel₀ _ hT.ne']
          gcongr
          refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) ((norm_fst_le q).trans
            h2')).trans_eq ?_)
          rw [abs_of_pos hx0, add_assoc]
        rw [ht, h3, mul_assoc, ← Real.exp_add, mul_assoc]
        refine h4.trans (mul_le_mul_of_nonneg_left ((norm_snd_le q).trans (h1.trans ?_)) hL0)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        linarith
      obtain ⟨K', hK', h1⟩ := hex
      refine ⟨_, eventually_nhdsWithin_iff.1 h1, K', δ / T, hK', by positivity, fun z hz => hz.1 ?_⟩
      rintro rfl
      exact hz.2 hp
  exact ⟨K, δ, hδ, fun z hz => h z ⟨trivial, hz⟩⟩

variable {e : v.Domain → ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {ι : Type*} [Finite ι] {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
  {H : ι → ℝ × ℂ → ℝ}

/-- **Normal discs in thin tubes.**  The distance of the points of the normal discs from the axes of
thin tubes is exponentially small in the height, up to the radius of the disc. -/
theorem exists_forall_norm_le_add_exp [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hE : Manifold.IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) :
    ∃ K r δ₀ δ₁ : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < δ₁ ∧ ∀ z ∈ v.interior, ∀ w : ℂ, ‖w‖ < r →
      ∀ (i : ι) (p : ℝ × ℂ), ‖p.2‖ ≤ δ₀ → Ψ i p = ((constantMove α J E v e w).map z).2 →
        ‖p.2‖ ≤ K * (‖w‖ + Real.exp (-δ₁ * |(v.map z).1|)) := by
  have h1 (i : ι) : ∃ (F : M → ℂ) (δ₀ : ℝ), 0 < δ₀ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ δ₀ → F (Ψ i p) = p.2) ∧
        ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m ∧ ∀ x ∈ C, F x = 0 := by
    set D := range fun t => Ψ i (t, 0)
    have hD : D ∈ reebOrbits α := ⟨_, _, (hΨ i).isReebOrbit (hτ i), rfl⟩
    choose s C m hC using fun p : v.punctures => hv.isCurve.2.2.2.2.2.2.1 p p.2
    have hC' (p : v.punctures) : C p ∈ reebOrbits α := by
      obtain ⟨-, γ, T, -, hγ, h, -⟩ := hC p
      exact ⟨γ, T, hγ, h⟩
    have hU : IsOpen (⋂ p, {x | x ∈ C p → C p = D}) := isOpen_iInter_of_finite fun p => by
      by_cases h : C p = D
      · simp [h]
      · simpa [h, compl_def] using (isCompact_of_mem_reebOrbits hα (hC' p)).isClosed.isOpen_compl
    obtain ⟨F, δ, hδ, hF, hF', hF0⟩ := (hΨ i).exists_normalCoordinate hα (hτ i) hU fun t =>
      mem_iInter.2 fun p hp => eq_of_mem_reebOrbits hα (hC' p) hD hp (mem_range_self t)
    refine ⟨F, δ, hδ, hF, hF', fun p hp => ⟨_, _, _, hC ⟨p, hp⟩, fun x hx => ?_⟩⟩
    by_cases h : C ⟨p, hp⟩ = D
    · obtain ⟨t, rfl⟩ := h ▸ hx
      exact hF' (t, 0) (by simpa using hδ.le)
    · exact hF0 x fun hx' => h (mem_iInter.1 hx' ⟨p, hp⟩ hx)
  choose F δ₀ hδ₀ hF hFΨ hF0 using h1
  choose K δ₁ hδ₁ hK using fun i =>
    exists_forall_norm_comp_le_exp hα hn hJ hv.isCurve (hF i) (hF0 i)
  choose r L hr hL using fun i => exists_forall_norm_constantMove_sub_le hα hn hJ hE hv (hF i)
  obtain ⟨δ, hδ, hδ0 : 0 < δ⟩ := ((eventually_all.2 fun i =>
    Ioo_mem_nhdsGT (lt_min (hr i) (lt_min (hδ₀ i) (hδ₁ i)))).and self_mem_nhdsWithin).exists
  have hδ' (i : ι) := lt_min_iff.1 (hδ i).2
  obtain ⟨K', hK'⟩ := (finite_range K).bddAbove
  obtain ⟨L', hL'⟩ := (finite_range L).bddAbove
  refine ⟨max (max K' L') 0, δ, δ, δ, hδ0, hδ0, hδ0, fun z hz w hw i p hp hpz => ?_⟩
  have h1 := (norm_snd_le _).trans (hL i z hz w (hw.trans (hδ' i).1))
  rw [← hpz, hFΨ i p (hp.trans ((hδ' i).2.le.trans (min_le_left _ _)))] at h1
  refine (norm_le_norm_sub_add p.2 (F i (v.map z).2)).trans ?_
  rw [mul_add]
  refine add_le_add (h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)))
    ((hK i z hz).trans ?_)
  · exact (hL' (mem_range_self i)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · refine mul_le_mul ((hK' (mem_range_self i)).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ((hδ' i).2.le.trans
        (min_le_right _ _))) (abs_nonneg _))) (Real.exp_pos _).le (le_max_right _ _)

end EmbeddedContact
