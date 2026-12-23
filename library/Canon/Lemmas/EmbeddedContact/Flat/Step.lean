/-
One step towards the normal form of the Reeb flow near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Narrowed
import Canon.Lemmas.EmbeddedContact.Flat.NearLinear
import Canon.Lemmas.EmbeddedContact.Flat.SameOrbits
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# One step towards the normal form

Let the Reeb flow near finitely many closed orbits be linear.  In narrow tubes it can be replaced by
a nearby linear flow, such that the short closed orbits stay the same.

## Main results

* `EmbeddedContact.Flat.exists_isReebFrame_of_eq`: frames for contact forms which differ only in
  tubes.
* `EmbeddedContact.Flat.exists_pos_eventually_exists_isReebFrame`: the step.
-/

open Complex Filter Topology Set Manifold3 SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- In a framed tube the first vector is the Reeb vector. -/
theorem IsFramedTube.frame_zero_eq (hα : IsContactForm o α) {T ρ : ℝ} {Ψ : ℝ × ℂ → M}
    {H : ℝ × ℂ → ℝ} (h : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (hc : 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 ≠ 0) :
    e 0 (Ψ p) = Reeb.field hα (Ψ p) :=
  (h.frame_zero p hp).trans (Reeb.eq_field hα (h.isReebVector hp rfl hc))

/-- In a framed tube the Reeb vector has the components `(1, 0, 0)`. -/
theorem IsFramedTube.field_eq (hα : IsReebFrame o he α v) {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (hc : 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 ≠ 0) :
    v (Ψ p) = ![1, 0, 0] := by
  have h1 : ∑ k, v (Ψ p) k • e k (Ψ p) = ∑ k, (![1, 0, 0] : Fin 3 → ℝ) k • e k (Ψ p) := by
    rw [Reeb.eq_field hα.isContactForm (hα.isReebVector (Ψ p)),
      ← h.frame_zero_eq hα.isContactForm hp hc]
    simp [Fin.sum_univ_three]
  exact funext (Fintype.linearIndependent_iffₛ.1 (he.linearIndependent (mem_univ _)) _ _ h1)

/-- **Frames for contact forms which differ only in tubes.**  In the tubes the first vector is
replaced by the new Reeb vector. -/
theorem exists_isReebFrame_of_eq [T2Space M] (h : IsReebFrame o he α v) (hT : ∀ i, 0 < T i)
    {H K : ι → ℝ × ℂ → ℝ} (hΨ : ∀ i, IsFramedTube e α (T i) (ρ i) (Ψ i) (H i))
    (hα' : IsContactForm o α') (h' : ∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (K i))
    (hH : ∀ i (p : ℝ × ℂ), ‖p.2‖ < ρ i →
      1 - H i p + ⟪p.2, gradient (fun w => H i (p.1, w)) p.2⟫ / 2 ≠ 0)
    (hK : ∀ i (p : ℝ × ℂ), ‖p.2‖ < ρ i →
      1 - K i p + ⟪p.2, gradient (fun w => K i (p.1, w)) p.2⟫ / 2 ≠ 0) {r : ℝ} (hr : ∀ i, r < ρ i)
    (heq : ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) → α' x = α x) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      IsReebFrame o he' α' v ∧ (∀ i, IsFramedTube e' α' (T i) (ρ i) (Ψ i) (K i)) ∧
        ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) → ∀ k, e' k x = e k x := by
  have hα := h.isContactForm
  let e' (k : Fin 3) : (x : M) → TangentSpace (𝓡 3) x :=
    e k + (Pi.single 0 1 : Fin 3 → ℝ) k • (Reeb.field hα' - Reeb.field hα)
  have hs (k : Fin 3) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e' k x⟩ : TangentBundle (𝓡 3) M) :=
    (contMDiffOn_univ.1 (he.contMDiffOn k)).add_section ((Reeb.contMDiff_reebField hα').sub_section
      (Reeb.contMDiff_reebField hα)).const_smul_section
  have he0 (x : M) : e' 0 x = e 0 x + (Reeb.field hα' x - Reeb.field hα x) :=
    congrArg (e 0 x + ·) (one_smul ℝ _)
  have he1 (k : Fin 3) (hk : k ≠ 0) (x : M) : e' k x = e k x := by
    have h1 : (Pi.single 0 1 : Fin 3 → ℝ) k = 0 := Pi.single_eq_of_ne hk _
    exact (congrArg (fun c : ℝ => e k x + c • (Reeb.field hα' x - Reeb.field hα x)) h1).trans
      ((congrArg (e k x + ·) (zero_smul ℝ _)).trans (add_zero _))
  -- the forms are the same off the tubes
  have hoff (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) : ∀ᶠ y in 𝓝 x, α' y = α y := by
    have h2 (i : ι) : ∀ᶠ y in 𝓝 x, y ∉ Ψ i '' {p | ‖p.2‖ ≤ r} :=
      ((h' i).isClosed_image (hT i) (hr i)).isOpen_compl.mem_nhds (hx i)
    filter_upwards [eventually_all.2 h2] with y hy using heq y hy
  have hfield (x : M) : IsReebVector α' x (Reeb.field hα' x) :=
    (Reeb.existsUnique_isReebVector hα' x).choose_spec.1
  have hoff' (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) (k : Fin 3) : e' k x = e k x := by
    by_cases hk : k = 0
    · have h1 : IsReebVector α x (Reeb.field hα' x) := by
        refine ⟨?_, fun w => ?_⟩
        · rw [← (hoff x hx).self_of_nhds]
          exact (hfield x).1
        · rw [← Manifold.extDeriv_congr_of_eventuallyEq (hoff x hx)]
          exact (hfield x).2 w
      rw [hk, he0, Reeb.eq_field hα h1, sub_self, add_zero]
    · exact he1 k hk x
  have hin (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ i) : e' 0 (Ψ i p) = Reeb.field hα' (Ψ i p) := by
    rw [he0, (hΨ i).frame_zero_eq hα hp (hH i p hp), add_sub_cancel]
  have hv (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ i) := (hΨ i).field_eq h hp (hH i p hp)
  have h1 (x : M) : α' x (fun _ => ∑ k, v x k • e' k x) = 1 := by
    by_cases hx : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ r}
    · obtain ⟨i, p, hp, rfl⟩ := hx
      have hp' := lt_of_le_of_lt hp (hr i)
      have h2 : ∑ k, v (Ψ i p) k • e' k (Ψ i p) = Reeb.field hα' (Ψ i p) := by
        rw [hv i p hp', ← hin i p hp']
        simp [Fin.sum_univ_three]
      rw [h2]
      exact (hfield _).1
    · have hx' := not_exists.1 hx
      simp only [hoff' x hx', (hoff x hx').self_of_nhds]
      exact h.form_apply x
  have h2 (x : M) (i j : Fin 3) : Manifold.extDeriv (𝓡 3) α' x ![e' i x, e' j x] =
      v x ⬝ᵥ (Pi.single i 1 ⨯₃ Pi.single j 1) := by
    by_cases hx : ∃ i, x ∈ Ψ i '' {p | ‖p.2‖ ≤ r}
    · obtain ⟨l, p, hp, rfl⟩ := hx
      have hp' := lt_of_le_of_lt hp (hr l)
      let η : Reeb.E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α' (Ψ l p)
      let f (k : Fin 3) : Reeb.E3 := e' k (Ψ l p)
      have h3 (w : Reeb.E3) : Reeb.bilinearForm η (f 0) w = 0 :=
        (Reeb.bilinearForm_apply η _ _).trans
          ((congrArg (fun u => η ![u, w]) (hin l p hp')).trans ((hfield _).2 w))
      have h4 : Reeb.bilinearForm η (f 1) (f 2) = 1 := by
        have h4 := (h' l).extDeriv_apply hp' (hα'.1.differentiableWithinAt _) (0, 1) (0, I)
        have h5 : f 1 = _ := (he1 1 one_ne_zero _).trans ((hΨ l).frame_one p hp')
        have h6 : f 2 = _ := (he1 2 (by decide) _).trans ((hΨ l).frame_two p hp')
        rw [Reeb.bilinearForm_apply, h5, h6]
        exact h4.trans (by simp)
      have h5 (u : Reeb.E3) : Reeb.bilinearForm η u u = 0 := by
        linarith [Reeb.bilinearForm_swap η u u]
      rw [hv l p hp']
      refine (Reeb.bilinearForm_apply η (f i) (f j)).symm.trans ?_
      fin_cases i <;> fin_cases j <;>
        simp [h3, h4, h5, Reeb.bilinearForm_swap η (f 0), Reeb.bilinearForm_swap η (f 1) (f 2),
          cross_apply]
    · have hx' := not_exists.1 hx
      rw [hoff' x hx', hoff' x hx', Manifold.extDeriv_congr_of_eventuallyEq (hoff x hx')]
      have h3 := h.extDeriv_apply x (Pi.single i 1) (Pi.single j 1)
      simpa [Pi.single_apply] using h3
  obtain ⟨he', hR⟩ := exists_isReebFrame_of_extDeriv hα' hs h.contMDiff h.dotProduct_self h1 h2
  refine ⟨e', he', hR, fun i => ⟨h' i, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, hoff'⟩
  · exact (hin i p hp).trans (Reeb.eq_field hα' ((h' i).isReebVector hp rfl (hK i p hp))).symm
  · exact (he1 1 one_ne_zero _).trans ((hΨ i).frame_one p hp)
  · exact (he1 2 (by decide) _).trans ((hΨ i).frame_two p hp)

/-- The linear fields of a path of loops are near each other for near parameters. -/
private theorem eventually_norm_sub_le {T : ℝ} (hT : 0 < T) {C : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (hC : Continuous C) (hp : ∀ τ, Function.Periodic (fun t => C (τ, t)) T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ κ →
      ∀ t, ‖C (τ, t) - C (τ', t)‖ ≤ ε := by
  have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T))
    |>.uniformContinuousOn_of_continuous hC.continuousOn
  obtain ⟨κ, hκ, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 ε hε
  filter_upwards [Ioc_mem_nhdsGT hκ] with κ' hκ' τ hτ τ' hτ' h3 t
  obtain ⟨s, hs, h4⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun t => (C (τ, t), C (τ', t))) (fun t => Prod.ext (hp τ t) (hp τ' t)) hT t
  rw [(Prod.mk.inj h4).1, (Prod.mk.inj h4).2, ← dist_eq_norm]
  refine h2 (τ, s) ⟨hτ, Ico_subset_Icc_self hs⟩ (τ', s) ⟨hτ', Ico_subset_Icc_self hs⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, Real.dist_eq]
  exact h3.trans hκ'.2

/-- **One step**: in narrow tubes the flow is replaced by a nearby one. -/
theorem exists_pos_eventually_exists_isReebFrame [T2Space M] (hT : ∀ i, 0 < T i)
    {C : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} (hC : ∀ i, ContDiff ℝ ∞ (C i))
    (h : ∀ i τ, IsNondegenerateLoop (T i) fun t => C i (τ, t)) (L : ℝ) : ∃ η > 0,
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ η →
      ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v : M → Fin 3 → ℝ) (ρ : ι → ℝ),
      IsReebFrame o he α v →
      (∀ i, IsFramedTube e α (T i) (ρ i) (Ψ i) (quadratic fun t => C i (τ, t))) →
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) →
      (∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
        IsReebFrame o he' α' v' ∧
        (∀ i, IsFramedTube e' α' (T i) (ρ i) (Ψ i)
          (narrowed δ (quadratic fun t => C i (τ, t)) (quadratic fun t => C i (τ', t)))) ∧
        (∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}) →
          (∀ k, e' k x = e k x) ∧ α' x = α x ∧ v' x = v x) ∧
        ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  obtain ⟨c, hc, hb⟩ := exists_narrowed_bounds
  choose N hN using fun i => exists_nat_ge (2 * L / T i)
  choose ε hε hz using fun i => exists_pos_forall_eq_zero (hT i) (hC i) (h i) (N i)
  have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ' - τ| ≤ κ →
      ∀ t, ‖C i (τ, t) - C i (τ', t)‖ ≤ ε i / c := eventually_all.2 fun i =>
    eventually_norm_sub_le (hT i) (hC i).continuous (fun τ => (h i τ).periodic)
      (div_pos (hε i) hc)
  obtain ⟨η, h1, hη⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun τ hτ τ' hτ' hττ' e he α v ρ hR hΨ hd hL => ?_⟩
  let B (i : ι) (t : ℝ) := C i (τ, t)
  let B' (i : ι) (t : ℝ) := C i (τ', t)
  have hB (i : ι) : IsNondegenerateLoop (T i) (B i) := h i τ
  have hB' (i : ι) : IsNondegenerateLoop (T i) (B' i) := h i τ'
  have hBB' (i : ι) (t : ℝ) : ‖B i t - B' i t‖ ≤ ε i / c := h1 i τ hτ τ' hτ' hττ' t
  choose S hS using fun i => ((hB i).periodic.isBounded_of_continuous (hT i).ne'
    (hB i).contDiff.continuous).exists_norm_le
  have hS0 (i : ι) : 0 ≤ S i := (norm_nonneg _).trans (hS i _ (mem_range_self 0))
  -- the tubes are narrow
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 2 * (2 * δ) < ρ i ∧ ε i * δ ^ 2 < 1 / 2 ∧
      2 * δ * Real.exp ((S i + ε i) * ((N i + 2) * T i)) < ρ i := eventually_all.2 fun i => by
    have h3 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {a : ℝ} (ha : 0 < a) :
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < a :=
      ((hf.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds).eventually_lt_const ha
    exact (h3 (by fun_prop) (by simp) (hΨ i).radius_pos).and ((h3 (by fun_prop) (by simp)
      one_half_pos).and (h3 (by fun_prop) (by simp) (hΨ i).radius_pos))
  filter_upwards [h2, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  let K (i : ι) := narrowed δ (quadratic (B i)) (quadratic (B' i))
  have hK (i : ι) (p : ℝ × ℂ) :
      ‖gradient (fun w => K i (p.1, w)) p.2 - B i p.1 p.2‖ ≤ ε i * ‖p.2‖ ∧
      1 / 2 ≤ 1 - K i p + ⟪p.2, gradient (fun w => K i (p.1, w)) p.2⟫ / 2 := by
    obtain ⟨h3, h4⟩ := hb (hB i).inner_right (hB' i).inner_right hδ0 p.1 (hBB' i p.1) p.2
    rw [mul_div_cancel₀ _ hc.ne'] at h3 h4
    refine ⟨h3, ?_⟩
    have h5 := (abs_le.1 h4).1
    have h6 := (hδ i).2.1
    change _ ≤ _ - K i p at h5
    linarith
  have hH (i : ι) (p : ℝ × ℂ) :
      1 - quadratic (B i) p + ⟪p.2, gradient (fun w => quadratic (B i) (p.1, w)) p.2⟫ / 2 = 1 := by
    rw [gradient_quadratic (hB i).inner_right]
    exact sub_add_cancel _ _
  have hKs (i : ι) : ContDiff ℝ ∞ (K i) := contDiff_narrowed (contDiff_quadratic (hB i).contDiff)
    (contDiff_quadratic (hB' i).contDiff) δ
  have hKp (i : ι) (t : ℝ) (z : ℂ) : K i (t + T i, z) = K i (t, z) := by
    simp only [K, narrowed, quadratic, (hB i).periodic t, (hB' i).periodic t]
  have hK0 (i : ι) (t : ℝ) : K i (t, 0) = 0 := by
    simp [K, narrowed, quadratic]
  have hK1 (i : ι) (t : ℝ) : fderiv ℝ (K i) (t, 0) = 0 := by
    have h3 : K i =ᶠ[𝓝 (t, 0)] quadratic (B' i) := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((t, 0) : ℝ × ℂ).2‖ < δ by simpa using hδ0)] with p hp
      exact narrowed_eq_of_norm_le hδ0 (le_of_lt hp)
    rw [h3.fderiv_eq, fderiv_quadratic (hB' i).contDiff]
  obtain ⟨α', hα', h', heq⟩ := exists_isContactForm_of_eq hR.isContactForm hT
    (fun i => (hΨ i).toIsContactTube) hd (r := 2 * δ) (by positivity) (fun i => (hδ i).1)
    (fun i p _ => by rw [hH]; exact one_pos) hKs hKp hK0 hK1
    (fun i p _ => one_half_pos.trans_le (hK i p).2) fun i p hp => narrowed_eq hδ0 hp
  have hδρ (i : ι) : 2 * δ < ρ i := by linarith [(hδ i).1]
  obtain ⟨e', he', hR', hΨ', hee'⟩ := exists_isReebFrame_of_eq hR hT hΨ hα' h'
    (fun i p _ => by rw [hH]; exact one_ne_zero)
    (fun i p _ => (one_half_pos.trans_le (hK i p).2).ne') hδρ heq
  refine ⟨e', he', α', v, hR', hΨ', fun x hx => ⟨hee' x hx, heq x hx, rfl⟩, fun γ T' hT' =>
    isReebOrbit_iff_of_forall hR.isContactForm hT (fun i => (hΨ i).toIsContactTube) h' hδρ heq hL
      (fun i γ T' hγ hT' u p hup hp => ?_) hT'⟩
  refine (h' i).exists_eq_axis hα' (hT i) (K := S i + ε i) le_rfl (add_nonneg (hS0 i) (hε i).le)
    (fun p _ => ?_) (fun p _ => (hK i p).2) ((div_le_iff₀ (hT i)).1 (hN i)) hγ hT' hup
    (lt_of_le_of_lt (by gcongr) (hδ i).2.2) fun z hz' _ => hz i τ hτ z _ fun t ht => ⟨hz' t ht, ?_⟩
  · have h3 := norm_le_norm_add_norm_sub' (gradient (fun w => K i (p.1, w)) p.2) (B i p.1 p.2)
    have h4 := (B i p.1).le_of_opNorm_le (hS i _ (mem_range_self p.1)) p.2
    linarith [(hK i p).1]
  · rw [← mul_sub, norm_mul, norm_I, one_mul]
    exact (hK i (t, z t)).1

end EmbeddedContact.Flat
