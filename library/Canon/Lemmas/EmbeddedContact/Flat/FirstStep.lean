/-
The first step of the change of a contact form near closed Reeb orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FlattenedFrame
import Canon.Lemmas.EmbeddedContact.Flat.FrameGluing
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.SameOrbits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The first step of the change near closed Reeb orbits

Let finitely many closed Reeb orbits of a contact form be given, with holomorphic discs across them.
In narrow tubes we change the form until its flow is linear there, and the frame until the discs are
planes near the orbits.  The short closed orbits stay the same.

## Main result

* `EmbeddedContact.Flat.exists_forall_eventually_isTubeChange`: the new form and its frame.
-/

open Complex Filter Manifold3 SeibergWitten.VortexSurface Set Topology
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- **The first step**: the flow near the orbits becomes linear, and the planes those of the
coordinates. -/
theorem exists_forall_eventually_isTubeChange [T2Space M] [CompactSpace M]
    (h : IsReebFrame o he α v) (hn : IsNondegenerateReeb α) {ρ : ι → ℝ} {H : ι → ℝ × ℂ → ℝ}
    (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (he0 : ∀ i t, e 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      e 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      e 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) {r C₀ : ℝ} (hr : 0 < r)
    {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ}
    (hG : ∀ i, HasNormalDiscs (tubeStructure (leftMul he v) (Ψ i)) (T i) r C₀ (G i)) {L : ℝ}
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) :
    ∃ r > 0, ∃ C, ∀ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
      IsReebFrame o he' α' v' ∧
      (∀ i, IsFramedTube e' α' (T i) δ (Ψ i) (quadratic (hessian (H i)))) ∧
      IsTubeChange Ψ C η (2 * δ) (leftMul he v) (leftMul he' v') ∧
      IsFrameChange Ψ C (2 * δ) e e' α α' v v' ∧
      (∀ i, ∃ G', HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r C G' ∧
        (∀ p, ‖G' p - G i p‖ ≤ η) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < δ → G' p = (0, p)) ∧
      ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  have hα := h.isContactForm
  choose s hs hsρ E₀ hE₀ hE₀p hE₀0 hE₀f hE₀' using fun i => (hΨ i).exists_isTubeFrame h (hT i)
    fun t k => by
      obtain ⟨h1, h2, h3⟩ := he0 i t
      fin_cases k
      exacts [h1, h2, h3]
  have hX₀ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < s i) :
      tubeStructure (leftMul he v) (Ψ i) p = frameMul (E₀ i p) (v (Ψ i p)) :=
    tubeStructure_eq_frameMul (hE₀' i p hp).1.1 (hE₀' i p hp).2
  choose r₁ hr₁ C₁ h₁ using fun i => exists_forall_eventually_isFlattenedFrame (hT i)
    (hΨ i).contDiff (hΨ i).periodic (hΨ i).apply_zero (hΨ i).fderiv_zero (hE₀ i) (hE₀p i) (hE₀0 i)
    (hs i) (hE₀f i) hr (hG i) (hX₀ i)
  choose C₂ h₂ using fun i => exists_norm_flatDisc_sub_le (hT i) (hG i)
  choose C₃ hC₃ _ h₃ using fun i => exists_bounds (hT i) (hΨ i).contDiff (hΨ i).periodic
    (hΨ i).apply_zero (hΨ i).fderiv_zero
  obtain ⟨r', hr', hr'0⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hr₁ i)).and
    self_mem_nhdsWithin).exists
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => max (C₁ i) (max 1 (2 * C₃ i))
  have hC1 (i : ι) : C₁ i ≤ C := (le_max_left _ _).trans (hC i)
  have hC2 (i : ι) : 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (hC i))
  have hC3 (i : ι) : 2 * C₃ i ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (hC i))
  refine ⟨r', hr'0, C, fun η hη => ?_⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 4 * δ < s i ∧ C₂ i * δ < η ∧ C₁ i * δ < η ∧ 4 * δ < 1 :=
    eventually_all.2 fun i => (eventually_lt_of_eq_zero (by fun_prop) (by simp) (hs i)).and
      ((eventually_lt_of_eq_zero (by fun_prop) (by simp) hη).and
        ((eventually_lt_of_eq_zero (by fun_prop) (by simp) hη).and
          (eventually_lt_of_eq_zero (by fun_prop) (by simp) one_pos)))
  filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂,
    eventually_exists_isContactForm hα hT hΨ hd, eventually_isReebOrbit_iff hα hn hT hΨ hL, hsmall,
    self_mem_nhdsWithin] with δ h₁ h₂ ⟨α', hα', hΨ', heq⟩ h₄ hδ (hδ0 : 0 < δ)
  choose E V hEV hdisc using h₁
  have h4 : 0 < 4 * δ := by positivity
  have h24 : 2 * δ < 4 * δ := mul_lt_mul_of_pos_right (by norm_num) hδ0
  have hδρ (i : ι) : 4 * δ < ρ i := (hδ i).1.trans (hsρ i)
  obtain ⟨e', he', v', hR, hE', hoff⟩ := exists_isReebFrame_of_isTubeFrame (ρ := 4 * δ) h hα' hT h24
    (fun i => (hΨ' i).mono h4 (hδρ i).le) (fun i j hij => (hd hij).mono
      (image_mono fun p hp => lt_trans hp (hδρ i)) (image_mono fun p hp => lt_trans hp (hδρ j)))
    heq hE₀ hE₀p (fun i p hp => hE₀' i p (hp.trans (hδ i).1)) (fun i => (hEV i).toIsTubeFrame)
    (fun i => (hEV i).periodic) fun i p hp hp' => (hEV i).eq_of_le p hp hp'
  have hX (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < 4 * δ) :
      tubeStructure (leftMul he' v') (Ψ i) p = frameMul (E i p) (V i p) := by
    rw [tubeStructure_eq_frameMul (hE₀' i p (hp.trans (hδ i).1)).1.1 (hE' i p hp).2, (hE' i p hp).1]
  have hnear {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < s) : ∀ᶠ q : ℝ × ℂ in 𝓝 p, ‖q.2‖ < s :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
  have hv0 (i : ι) (t : ℝ) : v (Ψ i (t, 0)) = ![1, 0, 0] := (hE₀f i).field_axis (hs i)
    (hΨ i).contDiff ((hΨ i).apply_zero t) ((hΨ i).fderiv_zero t) (hE₀0 i t)
  refine ⟨e', he', α', v', hR, fun i => ?_, ⟨fun x hx => ?_, fun i t => ?_, fun i p hp => ?_,
    fun i p w hp => ?_⟩, ⟨fun x hx => ?_, fun i => ?_, fun i p hp w => ?_⟩, fun i => ?_,
    h₄ α' hα' hΨ' heq⟩
  · have hH := (hΨ i).contDiff
    have hQ : ContDiff ℝ ∞ (quadratic (hessian (H i))) := contDiff_quadratic (contDiff_hessian hH)
    have h5 (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) : quadratic (hessian (H i)) p = flattened δ (H i) p := by
      change _ = quadraticPart (H i) p + cutoff δ p.2 * _
      rw [cutoff_eq_zero hδ0 hp.le, zero_mul, add_zero, quadraticPart_eq hH]
      rfl
    have h6 {p : ℝ × ℂ} (hp : ‖p.2‖ < δ) : ‖p.2‖ < 4 * δ := hp.trans_le
        (le_mul_of_one_le_left hδ0.le (by norm_num))
    refine ⟨((hΨ' i).mono hδ0 ((le_mul_of_one_le_left hδ0.le (by norm_num)).trans (hδρ i).le)).congr
        hQ (fun t z => by
      simp only [quadratic, periodic_hessian (hΨ i).periodic t]) h5, fun p hp => ?_, fun p hp => ?_,
      fun p hp => ?_⟩
    · refine ((hE' i p (h6 hp)).2 0).trans (congrArg (modelDeriv (Ψ i) p) ?_)
      have h7 : quadratic (hessian (H i)) =ᶠ[𝓝 p] flattened δ (H i) := (hnear hp).mono h5
      rw [((hEV i).eq_of_lt p hp).1, reebField_eq hQ, h7.fderiv_eq, h5 p hp]
      exact reebField_eq (contDiff_flattened hH δ) p
    · refine ((hE' i p (h6 hp)).2 1).trans (congrArg (modelDeriv (Ψ i) p) ?_)
      rw [((hEV i).eq_of_lt p hp).1]
      rfl
    · refine ((hE' i p (h6 hp)).2 2).trans (congrArg (modelDeriv (Ψ i) p) ?_)
      rw [((hEV i).eq_of_lt p hp).1]
      rfl
  · exact leftMul_congr (hoff x hx).2 (hoff x hx).1
  · have h5 : ‖((t, 0) : ℝ × ℂ).2‖ < 4 * δ := by simpa using h4
    refine leftMul_congr (fun k => ?_) ?_
    · rw [(hE' i _ h5).2, (hEV i).apply_zero, ← hE₀0 i t, (hE₀' i _ (h5.trans (hδ i).1)).2]
    · rw [(hE' i _ h5).1, hv0, ((hEV i).eq_of_lt _ (by simpa using hδ0)).2]
  · have h5 := (hnear (hp.trans h24)).mono (hX i)
    rw [Filter.EventuallyEq.fderiv_eq h5]
    exact ((hEV i).norm_fderiv_le p (hp.trans h24)).trans (hC1 i)
  · have h5 := (hnear (hp.trans h24)).mono (hX i)
    have h6 : ‖((p.1, 0) : ℝ × ℂ).2‖ < s i := by simpa using hs i
    have h7 := (hnear h6).mono (hX₀ i)
    rw [Filter.EventuallyEq.fderiv_eq h5, Filter.EventuallyEq.fderiv_eq h7,
      (hE₀f i).fderiv_frameMul (hs i) (hΨ i).contDiff (hΨ i).fderiv_zero (hE₀0 i _) (hv0 i _)]
    refine ((hEV i).norm_sub_le p (hp.trans h24) w).trans ?_
    gcongr
    exact (hδ i).2.2.1.le
  · refine ⟨?_, hoff x hx⟩
    by_cases hx' : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}
    · obtain ⟨i, p, hp, rfl⟩ := hx'
      have hp4 : ‖p.2‖ < 4 * δ := lt_of_le_of_lt hp h24
      exact (hΨ i).form_eq (hΨ' i) (hp4.trans (hδρ i)) (hE₀' i p (hp4.trans (hδ i).1)).1.2
        (flattened_eq hδ0 (not_lt.1 fun h => hx i ⟨p, h, rfl⟩))
    · exact heq x (not_exists.1 hx')
  · have h5 {p : ℝ × ℂ} (hp : ‖p.2‖ < 2 * δ) : ‖p.2‖ < 4 * δ := hp.trans h24
    have h6 (k : Fin 3) : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ × ℂ) k‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact norm_le_pi_norm x k
    refine ⟨fun k p => E i p k, {2 * δ}, by simpa using hC2 i, by simpa using hδ0, fun t => ?_,
      fun k p hp => (hE' i p (h5 hp)).2 k, fun k => ((hEV i).hasTubeBounds_frame.mono_singleton
        (by positivity) h24.le (hC1 i)).clm_comp (h6 k), ((hEV i).hasTubeBounds_field.mono_singleton
        (by positivity) h24.le (hC1 i)).congr fun p hp => (hE' i p (h5 hp)).1,
      ((hEV i).hasTubeBounds_form.mono_singleton (by positivity) h24.le (hC1 i)).congr fun p hp =>
        funext fun k => ?_⟩
    · simp only [(hEV i).apply_zero]
      exact ⟨rfl, rfl, rfl⟩
    · rw [(hE' i p (h5 hp)).2]
      exact (hΨ' i).form_apply p (E i p k) ((h5 hp).trans (hδρ i))
  · have hp4 : ‖p.2‖ < ρ i := (hp.trans h24).trans (hδρ i)
    have hp1 : ‖p.2‖ ≤ 1 := (hp.trans (h24.trans (hδ i).2.2.2)).le
    have h5 := (h₃ i δ hδ0 p.1 p.2 hp1).1
    have h6 : |H i p| ≤ C₃ i * ‖p.2‖ ^ 2 := by
      rcases eq_or_ne p.2 0 with h0 | h0
      · rw [← Prod.mk.eta (p := p), h0, (hΨ i).apply_zero]
        simp
      · have h7 : 0 < ‖p.2‖ / 2 := by positivity
        have h8 := (h₃ i (‖p.2‖ / 2) h7 p.1 p.2 hp1).1
        rwa [flattened_eq h7 (mul_div_cancel₀ _ two_ne_zero).le] at h8
    rw [(hΨ' i).form_apply p w hp4, (hΨ i).form_apply p w hp4]
    have h7 : (1 - flattened δ (H i) p) * w.1 + ⟪I * p.2, w.2⟫ / 2 -
        ((1 - H i p) * w.1 + ⟪I * p.2, w.2⟫ / 2) = (H i p - flattened δ (H i) p) * w.1 := by ring
    rw [h7, abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ((add_le_add h6 h5).trans ?_)) (norm_fst_le w)
      (abs_nonneg _) ?_
    · rw [← two_mul, ← mul_assoc]
      gcongr
      exact hC3 i
    · have := hC2 i
      positivity
  · refine ⟨flatDisc (G i) δ, (hdisc i _ (hX i) fun q hq hq' => ?_).mono (hr' i).2 (hC1 i),
      fun p => ((h₂ i).1 p).trans (hδ i).2.1.le, fun p hp => flatDisc_eq_of_le hδ0 hp.le⟩
    have h5 (j : ι) : Ψ i q ∉ Ψ j '' {p | ‖p.2‖ < 2 * δ} := by
      rintro ⟨p, hp, hpq⟩
      by_cases hij : i = j
      · subst hij
        have h6 := ((hΨ i).eq_iff p q (lt_trans hp (h24.trans (hδρ i))) (hq'.trans (hsρ i))).1 hpq
        exact absurd (h6.1 ▸ hp : ‖q.2‖ < 2 * δ) (not_lt.2 hq)
      · exact (hd hij).le_bot ⟨⟨q, hq'.trans (hsρ i), rfl⟩, p, lt_trans hp (h24.trans (hδρ j)), hpq⟩
    rw [tubeStructure, leftMul_congr (hoff _ h5).2 (hoff _ h5).1]
    rfl

end EmbeddedContact.Flat
