/-
Convergence of structures that are changed in thinner and thinner tubes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.Nearby.ThinChange

/-!
# Convergence of thin changes

A contact form and an almost complex structure are changed in thinner and thinner tubes about
closed orbits, by less and less and with bounded derivatives of the structures. Then the changed
ones tend to the first ones.

## Main results

* `EmbeddedContact.exists_forall_norm_formInChartB_sub_le`: in a chart the change of the form is
  small.
* `EmbeddedContact.tendstoStructure_of_isThinChange`: the convergence.
-/

open EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace EmbeddedContact

/-- **Uniform Lipschitz constants** from bounds near a compact set. -/
theorem exists_forall_lipschitzOnWith {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K L : Set E} (hK : IsCompact K) (hL : L ∈ 𝓝ˢ K)
    (B : ℝ) : ∃ C : ℝ≥0, ∀ f : E → F,
      (∀ x ∈ L, DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B) →
        LipschitzOnWith C f K := by
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hL)
  refine ⟨(|B| + 2 * |B| / ε).toNNReal, fun f hf => LipschitzOnWith.of_dist_le_mul
    fun x hx y hy => ?_⟩
  have hC : 0 ≤ 2 * |B| / ε := by positivity
  rw [Real.coe_toNNReal _ (add_nonneg (abs_nonneg B) hC), dist_comm, dist_comm x]
  rcases lt_or_ge (dist y x) ε with hd | hd
  · have h1 (z : E) (hz : z ∈ ball x ε) : z ∈ L :=
      interior_subset (h (mem_thickening_iff.2 ⟨x, hx, hz⟩))
    have h2 := (convex_ball x ε).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := |B|)
      (fun z hz => (hf z (h1 z hz)).1) (fun z hz => (hf z (h1 z hz)).2.2.trans (le_abs_self B))
      (mem_ball_self hε) hd
    rw [dist_eq_norm, dist_eq_norm]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (norm_nonneg _))
  · have hKL (z : E) (hz : z ∈ K) : ‖f z‖ ≤ |B| :=
      (hf z (subset_of_mem_nhdsSet hL hz)).2.1.trans (le_abs_self B)
    rw [dist_eq_norm (f y)]
    refine (norm_sub_le _ _).trans ((add_le_add (hKL y hy) (hKL x hx)).trans ?_)
    rw [← two_mul, add_mul]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left hd (by positivity)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

/-- Vectors in a chart are vectors of bounded length in the coordinates of a tube. -/
theorem exists_forall_exists_modelDeriv_eq {Ψ : ℝ × ℂ → M} {ρ : ℝ}
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ}) {P : Set (ℝ × ℂ)} (hP : IsCompact P)
    (hPρ : ∀ p ∈ P, ‖p.2‖ < ρ ∧ Ψ p ∈ (extChartAt (𝓡 3) x₀).source ∧
      (tubeDeriv 1 Ψ p).IsInvertible) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ P, ∀ v : Space, ∃ w : ℝ × ℂ, ‖w‖ ≤ B * ‖v‖ ∧
      modelDeriv Ψ p w = tangentCoordChange (𝓡 3) x₀ (Ψ p) (Ψ p) v := by
  have hopen : IsOpen {p : ℝ × ℂ | ‖p.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let g (q : ℝ × ℂ) : Space := extChartAt (𝓡 3) x₀ (Ψ q)
  let O := {p : ℝ × ℂ | ‖p.2‖ < ρ} ∩ Ψ ⁻¹' (extChartAt (𝓡 3) x₀).source
  have hO : IsOpen O := hΨ.continuousOn.isOpen_inter_preimage hopen (isOpen_extChartAt_source x₀)
  have hg : ContDiffOn ℝ ∞ g O := fun q hq => by
    have h1 : Ψ q ∈ (extChartAt (𝓡 3) x₀).source := hq.2
    rw [extChartAt_source] at h1
    exact ((contMDiffAt_extChartAt' h1).comp q
      (hΨ.contMDiffAt (hopen.mem_nhds hq.1))).contDiffAt.contDiffWithinAt
  have hD : ContDiffOn ℝ ∞ (chartTubeDeriv x₀ Ψ) O :=
    (ContinuousLinearMap.prodMapL ℝ ℝ ℝ (ℝ × ℂ) Space).contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (hg.fderiv_of_isOpen hO le_rfl))
  have hd (p : ℝ × ℂ) (hp : p ∈ P) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p :=
    (hΨ.contMDiffAt (hopen.mem_nhds (hPρ p hp).1)).mdifferentiableAt (by simp)
  have hi (p : ℝ × ℂ) (hp : p ∈ P) : (chartTubeDeriv x₀ Ψ p).IsInvertible :=
    (isInvertible_chartTubeDeriv_iff (hd p hp) (hPρ p hp).2.1).2 (hPρ p hp).2.2
  have hI (p : ℝ × ℂ) (hp : p ∈ P) :
      ContDiffAt ℝ ∞ (fun q => (chartTubeDeriv x₀ Ψ q).inverse) p :=
    (hi p hp).contDiffAt_map_inverse.comp p (hD.contDiffAt (hO.mem_nhds
      ⟨(hPρ p hp).1, (hPρ p hp).2.1⟩))
  obtain ⟨B, hB⟩ := hP.exists_bound_of_continuousOn
    fun p hp => (hI p hp).continuousAt.continuousWithinAt
  refine ⟨|B|, abs_nonneg B, fun p hp v => ⟨((chartTubeDeriv x₀ Ψ p).inverse (0, v)).2, ?_, ?_⟩⟩
  · refine (norm_snd_le _).trans ((ContinuousLinearMap.le_of_opNorm_le _
      ((hB p hp).trans (le_abs_self B)) (0, v)).trans_eq ?_)
    simp
  · have h1 := (hi p hp).self_apply_inverse (0, v)
    generalize (chartTubeDeriv x₀ Ψ p).inverse (0, v) = a at h1 ⊢
    have h2 := lineChange_lineChange (mem_extChartAt_source (Ψ p)) (hPρ p hp).2.1
      (tubeDeriv 1 Ψ p a)
    rw [chartTubeDeriv_eq (hd p hp) (hPρ p hp).2.1, ContinuousLinearMap.comp_apply] at h1
    rw [h1] at h2
    exact (congrArg Prod.snd h2).symm

/-- Forms in a chart are near each other if their values are. -/
theorem norm_formInChartB_sub_le {k : ℕ} {η η' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {x : M} {y : Space} (hy : (extChartAt (𝓡 3) x₀).symm y = x) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : Fin k → Space, |η' x (fun i => tangentCoordChange (𝓡 3) x₀ x x (v i)) -
      η x (fun i => tangentCoordChange (𝓡 3) x₀ x x (v i))| ≤ A * ∏ i, ‖v i‖) :
    ‖Manifold.formInChartB (𝓡 3) x₀ η' y - Manifold.formInChartB (𝓡 3) x₀ η y‖ ≤ A := by
  subst hy
  exact ContinuousAlternatingMap.opNorm_le_bound _ hA h

variable {ι : Type*} {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {L r C : ℝ}

/-- **The changes of the forms** in charts are small. -/
theorem exists_forall_norm_formInChartB_sub_le [Finite ι] [T2Space M] (hα : IsContactForm o α)
    (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) (x₀ : M) {S : Set Space}
    (hS : IsCompact S) (hS' : S ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ K δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ α' X', IsThinChange o α J L T Ψ B G r C δ α' X' →
      ∀ y ∈ S, ‖Manifold.formInChartB (𝓡 3) x₀ α' y - Manifold.formInChartB (𝓡 3) x₀ α y‖ ≤ K * δ ∧
        ‖Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α') y -
          Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α) y‖ ≤ K * δ := by
  have ht := isOpen_extChartAt_target (I := 𝓡 3) x₀
  let φ := extChartAt (𝓡 3) x₀
  obtain ⟨S₁, hS₁, hSS₁, hS₁'⟩ := exists_compact_between hS ht hS'
  have hSM : IsClosed (φ.symm '' S₁) :=
    (hS₁.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hS₁')).isClosed
  -- vectors in the chart are vectors in the tubes
  have h1 (i : ι) : ∃ r > 0, ∃ B, 0 ≤ B ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r → ∀ y ∈ S₁, φ.symm y = Ψ i p →
      ∃ q : ℝ × ℂ, q.2 = p.2 ∧ φ.symm y = Ψ i q ∧ ∀ v : Space, ∃ w : ℝ × ℂ, ‖w‖ ≤ B * ‖v‖ ∧
        modelDeriv (Ψ i) q w = tangentCoordChange (𝓡 3) x₀ (Ψ i q) (Ψ i q) v := by
    obtain ⟨r, hr, hi⟩ := exists_forall_isInvertible_tubeDeriv hα (hΨ i) (hT i)
    have hQ := isCompact_Icc (a := 0) (b := T i) |>.prod (isCompact_closedBall (0 : ℂ) r)
    have hQr (p : ℝ × ℂ) (hp : p ∈ Icc 0 (T i) ×ˢ closedBall (0 : ℂ) r) : ‖p.2‖ ≤ r :=
      mem_closedBall_zero_iff.1 hp.2
    obtain ⟨B, hB, h1⟩ := exists_forall_exists_modelDeriv_eq (x₀ := x₀) (hΨ i).contMDiffOn
      (hQ.of_isClosed_subset (((hΨ i).contMDiffOn.continuousOn.mono fun p hp =>
        (hQr p hp).trans_lt hr.2).preimage_isClosed_of_isClosed hQ.isClosed hSM) inter_subset_left)
      fun p hp => by
        obtain ⟨y, hy, hyp⟩ := hp.2
        exact ⟨(hQr p hp.1).trans_lt hr.2, hyp ▸ φ.map_target (hS₁' hy), hi p (hQr p hp.1)⟩
    refine ⟨r, hr.1, B, hB, fun p hp y hy hyp => ?_⟩
    obtain ⟨t, ht, htp⟩ := (hΨ i).exists_mem_Ioc (hT i) (hp.trans hr.2)
    exact ⟨(t, p.2), rfl, hyp.trans htp.symm, h1 (t, p.2) ⟨⟨Ioc_subset_Icc_self ht,
      mem_closedBall_zero_iff.2 hp.le⟩, y, hy, hyp.trans htp.symm⟩⟩
  choose r hr B hB h1 using h1
  obtain ⟨B₀, hB₀0, hB₀⟩ : ∃ B₀, 0 ≤ B₀ ∧ ∀ i, B i ≤ B₀ := by
    obtain ⟨B₀, hB₀⟩ := (finite_range B).bddAbove
    exact ⟨max B₀ 0, le_max_right _ _, fun i => (hB₀ (mem_range_self i)).trans (le_max_left _ _)⟩
  obtain ⟨δ₀, hδ₀r, hδ₀ : 0 < δ₀⟩ := ((eventually_all.2 fun i =>
    (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  refine ⟨|C| * (B₀ + B₀ ^ 2), δ₀, hδ₀, fun δ hδ α' X' h => ?_⟩
  have hδ0 := hδ.1.le
  have hA : 0 ≤ |C| * (B₀ + B₀ ^ 2) * δ := by positivity
  -- the changes in the tubes
  have h2 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) (y : Space) (hy : y ∈ S₁) (hyp : φ.symm y = Ψ i p) :
      ‖Manifold.formInChartB (𝓡 3) x₀ α' y - Manifold.formInChartB (𝓡 3) x₀ α y‖ ≤
          |C| * (B₀ + B₀ ^ 2) * δ ∧
        ‖Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α') y -
          Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α) y‖ ≤
          |C| * (B₀ + B₀ ^ 2) * δ := by
    obtain ⟨q, hq, hyq, hw⟩ := h1 i p (hp.trans_le (hδ.2.trans (hδ₀r i))) y hy hyp
    rw [← hq] at hp
    choose w hwB hw using hw
    replace hwB (v : Space) : ‖w v‖ ≤ B₀ * ‖v‖ := (hwB v).trans (by gcongr; exact hB₀ i)
    refine ⟨norm_formInChartB_sub_le hyq hA fun v => ?_,
      norm_formInChartB_sub_le hyq hA fun v => ?_⟩
    · have h3 : (fun i' : Fin 1 => tangentCoordChange (𝓡 3) x₀ (Ψ i q) (Ψ i q) (v i')) =
          fun _ => modelDeriv (Ψ i) q (w (v 0)) := funext fun i' => by
        rw [hw, Subsingleton.elim i' 0]
      rw [h3, Fin.prod_univ_one]
      refine (h.abs_sub_le i q (w (v 0)) 0 hp).1.trans ?_
      calc C * δ * ‖w (v 0)‖ ≤ |C| * δ * (B₀ * ‖v 0‖) := by
            gcongr
            exacts [le_abs_self C, hwB _]
        _ ≤ |C| * (B₀ + B₀ ^ 2) * δ * ‖v 0‖ := by
            have h4 : 0 ≤ |C| * δ * B₀ ^ 2 * ‖v 0‖ := by positivity
            linarith
    · have h3 : (fun i' : Fin 2 => tangentCoordChange (𝓡 3) x₀ (Ψ i q) (Ψ i q) (v i')) =
          ![modelDeriv (Ψ i) q (w (v 0)), modelDeriv (Ψ i) q (w (v 1))] := funext fun i' => by
        rw [← hw]
        fin_cases i' <;> rfl
      rw [h3, Fin.prod_univ_two]
      refine (h.abs_sub_le i q (w (v 0)) (w (v 1)) hp).2.trans ?_
      calc C * δ * (‖w (v 0)‖ * ‖w (v 1)‖) ≤ |C| * δ * (B₀ * ‖v 0‖ * (B₀ * ‖v 1‖)) := by
            gcongr
            exacts [le_abs_self C, hwB _, hwB _]
        _ ≤ |C| * (B₀ + B₀ ^ 2) * δ * (‖v 0‖ * ‖v 1‖) := by
            have h4 : 0 ≤ |C| * δ * B₀ * (‖v 0‖ * ‖v 1‖) := by positivity
            linarith
  intro y hy
  have hyt := hS' hy
  have hS₁y : S₁ ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (hSS₁ hy)
  refine ⟨?_, not_lt.1 fun hlt => ?_⟩
  · by_cases hx : ∀ i, φ.symm y ∉ Ψ i '' {p | ‖p.2‖ < δ}
    · rw [Manifold.formInChartB, Manifold.formInChartB, h.form_eq _ hx, sub_self, norm_zero]
      exact hA
    · push Not at hx
      obtain ⟨i, p, hp, hpy⟩ := hx
      exact (h2 i p hp y (mem_of_mem_nhds hS₁y) hpy.symm).1
  · have h3 (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (hη : IsContactForm o η) :
        ContinuousAt (Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) η)) y :=
      (Manifold.IsSmoothForm.extDeriv hη.1 x₀).continuousOn.continuousAt (ht.mem_nhds hyt)
    have h4 : ∀ᶠ y' in 𝓝 y, ∀ i, φ.symm y' ∉ Ψ i '' {p | ‖p.2‖ < δ} := by
      filter_upwards [continuousAt_const.eventually_lt ((h3 _ h.isContactForm).sub (h3 _ hα)).norm
        hlt, hS₁y] with y' hy' hyS i
      rintro ⟨p, hp, hpy⟩
      exact hy'.not_ge (h2 i p hp y' hyS hpy.symm).2
    have h5 : ∀ᶠ x in 𝓝 (φ.symm y), α' x = α x := by
      have h5 := continuousAt_extChartAt' (I := 𝓡 3) (φ.map_target hyt)
      rw [ContinuousAt, φ.right_inv hyt] at h5
      filter_upwards [h5.eventually h4, extChartAt_source_mem_nhds' (φ.map_target hyt)]
        with x hx hxs
      rw [φ.left_inv hxs] at hx
      exact h.form_eq x hx
    rw [Manifold.formInChartB, Manifold.formInChartB, Manifold.extDeriv_congr_of_eventuallyEq h5,
      sub_self, norm_zero] at hlt
    exact hlt.not_ge hA

/-- **Thin changes** in thinner and thinner tubes tend to the official structure. -/
theorem tendstoStructure_of_isThinChange [Finite ι] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}
    (h : ∀ n, IsThinChange o α J L T Ψ B G r C (δ n) (α' n) (X' n)) :
    TendstoStructure α (complexStructure α J) α' X' := by
  have hJ' := (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure
  have hδ' {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : ∀ᶠ n in atTop, δ n ∈ Ioc 0 δ₀ := by
    filter_upwards [hδ.eventually (eventually_le_nhds hδ₀)] with n hn using ⟨hδ0 n, hn⟩
  have key {W : Type} [NormedAddCommGroup W] {x₀ : M} {F : ℕ → Space → W} {f : Space → W}
      (h : ∀ S, IsCompact S → S ⊆ (extChartAt (𝓡 3) x₀).target → ∃ K, ∀ᶠ n in atTop, ∀ y ∈ S,
        ‖F n y - f y‖ ≤ K * δ n) :
      TendstoLocallyUniformlyOn F f atTop (extChartAt (𝓡 3) x₀).target := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_extChartAt_target x₀)).2
      fun S hS hSc => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := h S hSc hS
    have h1 : Tendsto (fun n => K * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul K
    filter_upwards [hK, h1.eventually_lt_const hε] with n hn hnε y hy
    rw [dist_comm, dist_eq_norm]
    exact (hn y hy).trans_lt hnε
  refine ⟨fun x₀ => key fun S hS hS' => ?_, fun x₀ => key fun S hS hS' => ?_,
    fun x₀ => key fun S hS hS' => ?_, fun x₀ S hS hS' => ?_⟩
  · obtain ⟨K, δ₀, hδ₀, h1⟩ := exists_forall_norm_formInChartB_sub_le (J := J) (L := L) (B := B)
      (G := G) (r := r) (C := C) hα hT hΨ x₀ hS hS'
    exact ⟨K, (hδ' hδ₀).mono fun n hn y hy => (h1 _ hn _ _ (h n) y hy).1⟩
  · obtain ⟨K, δ₀, hδ₀, h1⟩ := exists_forall_norm_formInChartB_sub_le (J := J) (L := L) (B := B)
      (G := G) (r := r) (C := C) hα hT hΨ x₀ hS hS'
    exact ⟨K, (hδ' hδ₀).mono fun n hn y hy => (h1 _ hn _ _ (h n) y hy).2⟩
  · obtain ⟨K, δ₀, hδ₀, h1⟩ := exists_chartStructure_bound hα hJ hT hΨ C x₀ hS hS'
    exact ⟨K, (hδ' hδ₀).mono fun n hn y hy => (h1 _ _ hJ' (h n).isTamedStructure.1 _ hn _
      ⟨hδ0 n, le_rfl⟩ 0 _ (.inl rfl) (h n).toIsTubeChange y hy).2.2.1⟩
  · obtain ⟨S₁, hS₁, hSS₁, hS₁'⟩ := exists_compact_between hS (isOpen_extChartAt_target x₀) hS'
    obtain ⟨K, δ₀, hδ₀, h1⟩ := exists_chartStructure_bound hα hJ hT hΨ C x₀ hS₁ hS₁'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ' hδ₀)
    choose b hb using fun n => hS₁.exists_bound_of_continuousOn
      (((h n).isTamedStructure.contDiffOn x₀).continuousOn.mono hS₁')
    choose b' hb' using fun n => hS₁.exists_bound_of_continuousOn
      ((((h n).isTamedStructure.contDiffOn x₀).continuousOn_fderiv_of_isOpen
        (isOpen_extChartAt_target x₀) (by simp)).mono hS₁')
    have h2 (n : ℕ) (y : Space) (hy : y ∈ S₁) : DifferentiableAt ℝ (chartStructure (X' n) x₀) y :=
      (((h n).isTamedStructure.contDiffOn x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        (hS₁' hy))).differentiableAt (by simp)
    obtain ⟨C', hC'⟩ := exists_forall_lipschitzOnWith (F := ℝ × Space →L[ℝ] ℝ × Space) hS
      (subset_interior_iff_mem_nhdsSet.1 hSS₁) K
    choose C'' hC'' using fun n => exists_forall_lipschitzOnWith (F := ℝ × Space →L[ℝ] ℝ × Space) hS
      (subset_interior_iff_mem_nhdsSet.1 hSS₁) (max (b n) (b' n))
    refine ⟨max C' ((Finset.range N).sup C''), fun n => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · refine (hC'' n _ fun y hy => ⟨h2 n y hy, (hb n y hy).trans (le_max_left _ _),
        (hb' n y hy).trans (le_max_right _ _)⟩).weaken ?_
      exact (Finset.le_sup (Finset.mem_range.2 hn)).trans (le_max_right _ _)
    · refine (hC' _ fun y hy => ⟨h2 n y hy, ?_⟩).weaken (le_max_left _ _)
      obtain ⟨h3, h4, -⟩ := h1 _ _ hJ' (h n).isTamedStructure.1 _ (hN n hn) _ ⟨hδ0 n, le_rfl⟩ 0 _
        (.inl rfl) (h n).toIsTubeChange y hy
      exact ⟨h3, h4⟩

end EmbeddedContact
