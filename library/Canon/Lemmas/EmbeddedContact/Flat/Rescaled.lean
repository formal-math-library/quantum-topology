/-
Functions on narrow tubes that come from a tube of fixed radius.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds

/-!
# Rescaled functions on narrow tubes

Functions on narrow tubes that come from a tube of fixed radius by rescaling have bounded
derivatives, and second derivatives of the size of the inverse of the radius, uniformly in
parameters.  So have smooth functions of them.

## Main results

* `EmbeddedContact.Flat.exists_hasTubeBounds_comp`: smooth functions of functions with bounds.
* `EmbeddedContact.Flat.exists_hasTubeBounds_rescaled`: rescaled functions.
* `EmbeddedContact.Flat.exists_forall_norm_sub_le`: the dependence of periodic functions on
  parameters.
-/

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C δ : ℝ} {R : Finset ℝ} {f : ℝ × ℂ → V}

/-- The bounds with a larger constant. -/
theorem HasTubeBounds.mono (h : HasTubeBounds C δ R f) (hR : ∀ s ∈ R, 0 < s) {C' : ℝ}
    (hC : C ≤ C') : HasTubeBounds C' δ R f := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := h p hp
  have h4 : 0 ≤ ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
    Finset.sum_nonneg fun s hs => inv_nonneg.2 (hR s (Finset.mem_filter.1 hs).1).le
  exact ⟨h1, h2.trans hC, h3.trans (by gcongr)⟩

/-- Affine functions have bounds. -/
theorem hasTubeBounds_const_add (hR : ∀ s ∈ R, 0 < s) (v : V) (A : ℝ × ℂ →L[ℝ] V) (hA : ‖A‖ ≤ C) :
    HasTubeBounds C δ R fun p => v + A p := fun p hp => by
  have h1 : fderiv ℝ (fun p => v + A p) = fun _ => A := funext fun q =>
    ((A.hasFDerivAt (x := q)).const_add v).fderiv
  have h2 : 0 ≤ ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
    Finset.sum_nonneg fun s hs => inv_nonneg.2 (hR s (Finset.mem_filter.1 hs).1).le
  have h3 : 0 ≤ C := (norm_nonneg A).trans hA
  refine ⟨(contDiff_const.add A.contDiff).contDiffAt, by rwa [h1], ?_⟩
  rw [h1, fderiv_fun_const]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  exact norm_zero.trans_le (by positivity)

/-- **Smooth functions of functions with bounds** have bounds. -/
theorem exists_hasTubeBounds_comp {Φ : V → W} {w : V} (hΦ : ∀ᶠ x in 𝓝 w, ContDiffAt ℝ ∞ Φ x) :
    ∃ r > 0, ∀ C, ∃ C', ∀ (δ : ℝ) (R : Finset ℝ) (f : ℝ × ℂ → V), (∀ s ∈ R, 0 < s) →
      HasTubeBounds C δ R f → (∀ p : ℝ × ℂ, ‖p.2‖ < δ → ‖f p - w‖ < r) →
      HasTubeBounds C' δ R fun p => Φ (f p) := by
  have h0 := hΦ.self_of_nhds
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ Φ) w := h0.fderiv_right (by simp)
  have h2 : ContinuousAt (fun x => ‖fderiv ℝ (fderiv ℝ Φ) x‖) w :=
    continuous_norm.continuousAt.comp (h1.fderiv_right (m := 0) (by simp)).continuousAt
  have h3 := (h1.continuousAt.norm.eventually_lt_const (lt_add_one _)).and
    (h2.eventually_lt_const (lt_add_one _))
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 (hΦ.and h3)
  set A := ‖fderiv ℝ Φ w‖ + 1
  set B := ‖fderiv ℝ (fderiv ℝ Φ) w‖ + 1
  refine ⟨r, hr, fun C => ⟨A * |C| + B * C ^ 2, fun δ R f hR hf hw p hp => ?_⟩⟩
  obtain ⟨h5, h6, h7⟩ := h4 ((dist_eq_norm _ _).trans_lt (hw p hp))
  obtain ⟨h8, h9, h10⟩ := hf p hp
  have hS : 0 ≤ ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
    Finset.sum_nonneg fun s hs => inv_nonneg.2 (hR s (Finset.mem_filter.1 hs).1).le
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have h9' := h9.trans (le_abs_self C)
  refine ⟨h5.comp p h8, ?_, ?_⟩
  · rw [fderiv_fun_comp p (h5.differentiableAt (by simp)) (h8.differentiableAt (by simp))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ A * |C| := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · refine (norm_fderiv_fderiv_comp_le (h5.of_le ENat.LEInfty.out)
      (h8.of_le ENat.LEInfty.out)).trans ?_
    set S := ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹
    calc _ ≤ B * |C| ^ 2 + A * (|C| * (1 + S)) := by
          gcongr
          exact h10.trans (by gcongr; exact le_abs_self C)
      _ ≤ B * |C| ^ 2 * (1 + S) + A * (|C| * (1 + S)) :=
          add_le_add (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hS)) le_rfl
      _ = _ := by
          rw [sq_abs]
          ring

section Rescaled

variable {P : Type*} [NormedAddCommGroup P] {T : ℝ} {f : P × ℝ × ℂ → V} {S : Set P}

omit [NormedSpace ℝ V] in
/-- Continuous periodic functions are bounded near the axis. -/
theorem exists_forall_norm_le (hT : 0 < T) (hf : Continuous f)
    (hp : ∀ x, f (x + (0, T, 0)) = f x) (hS : IsCompact S) (r : ℝ) :
    ∃ M, 0 < M ∧ ∀ s ∈ S, ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ r → ‖f (s, t, z)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hS.prod ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : ℂ) r))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 1, by positivity, fun s hs t z hz => ?_⟩
  obtain ⟨t', ht', h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => f (s, t, z))
    (fun t => by simpa using hp (s, t, z)) hT t
  exact h ▸ (hM (s, t', z) ⟨hs, Ico_subset_Icc_self ht', by simpa using hz⟩).trans (le_max_left _ _)

omit [NormedSpace ℝ V] in
/-- Continuous periodic functions depend uniformly on parameters, near the axis. -/
theorem exists_forall_norm_sub_le (hT : 0 < T) (hf : Continuous f)
    (hp : ∀ x, f (x + (0, T, 0)) = f x) (hS : IsCompact S) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ s ∈ S, ∀ s' ∈ S, ‖s - s'‖ ≤ κ → ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ r →
      ‖f (s, t, z) - f (s', t, z)‖ ≤ ε := by
  obtain ⟨κ, hκ, h1⟩ := Metric.uniformContinuousOn_iff_le.1
    ((hS.prod ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_closedBall (0 : ℂ) r))).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨κ, hκ, fun s hs s' hs' h2 t z hz => ?_⟩
  obtain ⟨t', ht', h3⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun t => (f (s, t, z), f (s', t, z)))
    (fun t => Prod.ext (by simpa using hp (s, t, z)) (by simpa using hp (s', t, z))) hT t
  have hz' : z ∈ Metric.closedBall 0 r := by simpa using hz
  rw [(Prod.mk.inj h3).1, (Prod.mk.inj h3).2, ← dist_eq_norm]
  refine h1 (s, t', z) ⟨hs, Ico_subset_Icc_self ht', hz'⟩ (s', t', z)
    ⟨hs', Ico_subset_Icc_self ht', hz'⟩ ?_
  rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]

variable [NormedSpace ℝ P]

/-- The derivative of a rescaled function. -/
theorem hasFDerivAt_rescaled (hf : Differentiable ℝ f) (hδ : δ ≠ 0) (s : P) (p : ℝ × ℂ) :
    HasFDerivAt (fun p : ℝ × ℂ => δ • f (s, p.1, δ⁻¹ • p.2)) ((fderiv ℝ f (s, p.1, δ⁻¹ • p.2)).comp
      ((0 : ℝ × ℂ →L[ℝ] P).prod ((δ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (.snd ℝ ℝ ℂ)))) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => (s, p.1, δ⁻¹ • p.2)) _ p :=
    (hasFDerivAt_const s p).prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (δ⁻¹ • .snd ℝ ℝ ℂ)).hasFDerivAt
  refine (((hf _).hasFDerivAt.comp p h1).const_smul δ).congr_fderiv
    (ContinuousLinearMap.ext fun q => ?_)
  refine (map_smul (fderiv ℝ f (s, p.1, δ⁻¹ • p.2)) δ _).symm.trans (congrArg _ ?_)
  exact Prod.ext (smul_zero _) (Prod.ext rfl (smul_inv_smul₀ hδ q.2))

/-- **Rescaled functions** have bounds in narrow tubes. -/
theorem exists_hasTubeBounds_rescaled (hT : 0 < T) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x, f (x + (0, T, 0)) = f x) (hS : IsCompact S) :
    ∃ M, 0 < M ∧ ∀ s ∈ S, ∀ δ, 0 < δ → δ ≤ 1 →
      HasTubeBounds M (2 * δ) {δ} (fun p => δ • f (s, p.1, δ⁻¹ • p.2)) ∧
        ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * δ → ‖δ • f (s, p.1, δ⁻¹ • p.2)‖ ≤ M * δ := by
  have hf₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hf₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hf₁.fderiv_right (by simp)
  have hp₁ (x : P × ℝ × ℂ) : fderiv ℝ f (x + (0, T, 0)) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right, funext hp]
  have hp₂ (x : P × ℝ × ℂ) : fderiv ℝ (fderiv ℝ f) (x + (0, T, 0)) = fderiv ℝ (fderiv ℝ f) x := by
    rw [← fderiv_comp_add_right, funext hp₁]
  obtain ⟨M₀, hM₀, h₀⟩ := exists_forall_norm_le hT hf.continuous hp hS 2
  obtain ⟨M₁, hM₁, h₁⟩ := exists_forall_norm_le hT hf₁.continuous hp₁ hS 2
  obtain ⟨M₂, hM₂, h₂⟩ := exists_forall_norm_le hT hf₂.continuous hp₂ hS 2
  refine ⟨M₀ + M₁ + M₂, by positivity, fun s hs δ hδ hδ1 => ?_⟩
  have hz (p : ℝ × ℂ) (hp : ‖p.2‖ < 2 * δ) : ‖δ⁻¹ • p.2‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_comm]
    exact hp.le
  let L : ℝ × ℂ →L[ℝ] P × ℝ × ℂ := (0 : ℝ × ℂ →L[ℝ] P).prod
    ((δ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (.snd ℝ ℝ ℂ))
  have hL (p : ℝ × ℂ) : ‖L p‖ ≤ ‖p‖ := by
    change max ‖(0 : P)‖ (max ‖δ * p.1‖ ‖p.2‖) ≤ max ‖p.1‖ ‖p.2‖
    rw [norm_zero, norm_mul, Real.norm_of_nonneg hδ.le]
    exact max_le (by positivity) (max_le_max (mul_le_of_le_one_left (norm_nonneg _) hδ1) le_rfl)
  have hL' : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => (hL p).trans_eq (one_mul _).symm
  let A (p : ℝ × ℂ) : P × ℝ × ℂ := (s, p.1, δ⁻¹ • p.2)
  have hA (p : ℝ × ℂ) : HasFDerivAt A (δ⁻¹ • L) p := by
    refine ((hasFDerivAt_const s p).prodMk (hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.const_smul δ⁻¹))).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    exact Prod.ext (smul_zero _).symm (Prod.ext (inv_smul_smul₀ hδ.ne' q.1).symm rfl)
  have h3 (p : ℝ × ℂ) : fderiv ℝ (fun p => δ • f (A p)) p = (fderiv ℝ f (A p)).comp L :=
    (hasFDerivAt_rescaled (hf.differentiable (by simp)) hδ.ne' s p).fderiv
  have h4 (p : ℝ × ℂ) : HasFDerivAt (fun p => (fderiv ℝ f (A p)).comp L) _ p :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℂ) (P × ℝ × ℂ) V).flip L).hasFDerivAt.comp p
      ((hf₁.differentiable (by simp) (A p)).hasFDerivAt.comp p (hA p))
  have hd : ContDiff ℝ ∞ fun p => δ • f (A p) :=
    (hf.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.const_smul δ⁻¹)))).const_smul
      δ
  refine ⟨fun p hp => ⟨hd.contDiffAt, ?_, ?_⟩, fun p hp => ?_⟩
  · rw [h3 p]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    refine ((fderiv ℝ f (A p)).le_opNorm (L q)).trans (mul_le_mul
      ((h₁ s hs _ _ (hz p hp)).trans ?_) (hL q) (norm_nonneg _) (by positivity))
    linarith
  · have h5 : ∑ s ∈ {δ} with ‖p.2‖ ≤ 2 * s, s⁻¹ = δ⁻¹ := by
      rw [Finset.filter_singleton, if_pos hp.le, Finset.sum_singleton]
    rw [funext h3, (h4 p).fderiv, h5]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    have h6 : ‖fderiv ℝ (fderiv ℝ f) (A p) (δ⁻¹ • L q)‖ ≤ M₂ * (δ⁻¹ * ‖q‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h₂ s hs _ _ (hz p hp)) ?_
        (norm_nonneg _) hM₂.le)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
      gcongr
      exact hL q
    refine ((fderiv ℝ (fderiv ℝ f) (A p) (δ⁻¹ • L q)).opNorm_comp_le L).trans
      ((mul_le_mul h6 hL' (norm_nonneg _) (by positivity)).trans ?_)
    calc _ = M₂ * δ⁻¹ * ‖q‖ := by ring
      _ ≤ _ := by
        gcongr <;> linarith
  · rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    gcongr
    exact (h₀ s hs _ _ (hz p hp)).trans (by linarith)

end Rescaled

end EmbeddedContact.Flat
