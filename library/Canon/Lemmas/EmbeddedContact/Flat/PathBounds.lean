/-
Bounds for a path between orthonormal frames of contact forms that differ in narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrames
import Canon.Lemmas.EmbeddedContact.Flat.TubePath
import Canon.Lemmas.SeibergWitten.Generic.OwnFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameState

/-!
# Bounds for paths of frames

If two contact forms and their orthonormal frames differ only in narrow tubes, the adjusted frames
on the segment between them have bounded derivatives in the tubes.  Second derivatives are of the
size of the inverse of the radius.

## Main results

* `EmbeddedContact.Flat.IsContactTube.eq_axis`: the Reeb field and the contact form on the axis.
* `EmbeddedContact.Flat.exists_adjustedPath_bounds`: the bounds.
-/

open Complex Filter Set Topology
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

open Ends (modelDeriv)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v v' : M → Fin 3 → ℝ}

section Tube

variable {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- The Reeb field and the contact form on the axis of a tube, in a frame that is standard there. -/
theorem IsContactTube.eq_axis (hΨ : IsContactTube α T ρ Ψ H) (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (h : IsReebFrame o he' α' v') {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ p : ℝ × ℂ, ‖p.2‖ < δ →
      ∀ w : ℝ × ℂ, |α' (Ψ p) (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p w) -
        α (Ψ p) (fun _ => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p w)| ≤ C * ‖p.2‖ ^ 2 * ‖w‖) {t : ℝ}
    (he0 : e' 0 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (1, 0) ∧
      e' 1 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, 1) ∧
      e' 2 (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I)) :
    v' (Ψ (t, 0)) = ![1, 0, 0] ∧ formField e' α' (Ψ (t, 0)) = ![1, 0, 0] := by
  let W : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, I)]
  have hW (k : Fin 3) : e' k (Ψ (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (W k) := by
    fin_cases k
    exacts [he0.1, he0.2.1, he0.2.2]
  constructor
  · have h1 := hΨ.extDeriv_eq_zero (h.isSmoothForm.sub hα) hδ hC t
    have h2 : Manifold.extDeriv (𝓡 3) α' =
        Manifold.extDeriv (𝓡 3) (α' - α) + Manifold.extDeriv (𝓡 3) α :=
      (congrArg _ (sub_add_cancel α' α).symm).trans
        (Manifold.extDeriv_add (h.isSmoothForm.sub hα) hα)
    have h3 (u w : ℝ × ℂ) : Manifold.extDeriv (𝓡 3) α' (Ψ (t, 0))
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) w] =
          ⟪I * u.2, w.2⟫ := by
      rw [h2]
      refine (congrArg₂ (· + ·) (h1 u w) (hΨ.extDeriv_apply (hΨ.norm_axis_lt t)
        (hα.differentiableWithinAt _) u w)).trans ?_
      simp [hΨ.fderiv_zero]
    funext k
    rw [← h.curlField_eq, curlField, hW, hW, h3]
    fin_cases k <;> simp [W]
  · funext k
    have h1 := hC (t, 0) (by simpa using hδ) (W k)
    rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
    rw [formField, hW]
    refine h1.trans ((hΨ.form_apply (t, 0) (W k) (hΨ.norm_axis_lt t)).trans ?_)
    fin_cases k <;> simp [W, hΨ.apply_zero]

end Tube

variable {ι : Type*} {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Bounds for the path of frames** in a tube. -/
theorem exists_adjustedPath_bounds (h : IsReebFrame o he α v) {i : ι} (hT : 0 < T i)
    (hΨ : IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (he0 : ∀ t, e 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      e 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      e 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) (C : ℝ) :
    ∃ r K, 0 < r ∧ r < ρ i ∧ ∀ c > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r ∧
      ∀ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
        IsReebFrame o he' α' v' → IsFrameChange Ψ C δ e e' α α' v v' →
        ∃ R : Finset ℝ, R.card ≤ C ∧ (∀ s ∈ R, 0 < s) ∧ ∀ χ ∈ Icc (0 : ℝ) 1,
          let w (x : M) := frameState he e' α' x - frameState he e α x
          (∀ p : ℝ × ℂ, ‖p.2‖ < δ →
            IsNearFrame (frameState he e α (Ψ i p) + χ • w (Ψ i p)) ∧ ‖w (Ψ i p)‖ ≤ c ∧
              ‖fderiv ℝ adjust (frameState he e α (Ψ i p) + χ • w (Ψ i p)) (w (Ψ i p))‖ ≤ c) ∧
          ∀ f : M → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ),
            ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) ∞ f →
            (∀ x, f x = adjust (frameState he e α x + χ • w x)) → ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ∀ k,
              ‖Manifold.frameDeriv e k f (Ψ i p)‖ ≤ K ∧
              ∀ l, ‖Manifold.frameDeriv e l (Manifold.frameDeriv e k f) (Ψ i p)‖ ≤
                K * (1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹) := by
  obtain ⟨r₀, hr₀, hpos⟩ := exists_pos hT hΨ.contDiff hΨ.periodic hΨ.apply_zero hΨ.fderiv_zero
  have hΨ₁ := hΨ.mono (lt_min hΨ.radius_pos hr₀) (min_le_left _ _)
  set ρ₁ := min (ρ i) r₀ with hρ₁
  have hρ0 : 0 < ρ₁ := hΨ₁.radius_pos
  have hb (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ₁) :
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) p) :=
    hΨ₁.bijective_mfderiv hp (h.isSmoothForm.differentiableWithinAt _)
      (hpos p (hp.trans_le (min_le_right _ _))).1.ne'
  obtain ⟨F, L, hFL⟩ := hΨ₁.exists_fields hb he
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ₁} := isOpen_lt (by fun_prop) continuous_const
  have hc {f : M → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
      ∃ C, HasTubeBounds C (ρ₁ / 2) ∅ fun p => f (Ψ i p) := by
    obtain ⟨C, hC, -⟩ := exists_hasTubeBounds (f := fun p => f (Ψ i p)) hT (fun p hp =>
      ((hf (Ψ i p)).comp p (hΨ₁.contMDiffAt hp)).contDiffAt) (fun p hp => congrArg f
        ((hΨ₁.eq_iff p (p + (T i, 0)) hp (by simpa using hp)).2 ⟨by simp, 1, by simp⟩).symm)
          (half_lt_self hρ0)
    exact ⟨C, hC⟩
  obtain ⟨CL, hCL, -⟩ := exists_hasTubeBounds (f := L) hT (fun p hp => (hFL p hp).1.1)
    (fun p hp => (hFL p hp).1.2.1) (half_lt_self hρ0)
  obtain ⟨Cv, hCv⟩ := hc h.contMDiff
  obtain ⟨Ca, hCa⟩ := hc (contMDiff_formField he h.isSmoothForm)
  have hcoeff (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ₁) (w : ℝ × ℂ) (c : Fin 3 → ℝ)
      (hw : modelDeriv (Ψ i) p w = ∑ k, c k • e k (Ψ i p)) : L p w = c := by
    funext k
    rw [(hFL p hp).1.2.2] at hw
    have h1 := congrArg (he.coeff k (Ψ i p)) hw
    exact (he.coeff_sum_smul (mem_univ (Ψ i p)) (L p w) k).symm.trans
      (h1.trans (he.coeff_sum_smul (mem_univ (Ψ i p)) c k))
  have hL0 (t : ℝ) (w : ℝ × ℂ) : L (t, 0) w = ![w.1, w.2.re, w.2.im] := by
    refine hcoeff (t, 0) (by simpa using hρ0) w _ ?_
    have h1 : w = w.1 • (1, 0) + w.2.re • (0, 1) + w.2.im • (0, I) := by
      ext <;> simp
    rw [Fin.sum_univ_three]
    refine (congrArg (modelDeriv (Ψ i) (t, 0)) h1).trans ?_
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ (he0 t).1.symm)
      (congrArg _ (he0 t).2.1.symm)) (congrArg _ (he0 t).2.2.symm)
  have haxis (t : ℝ) := hΨ.eq_axis h.isSmoothForm h one_pos (C := 0) (by simp) (he0 t)
  obtain ⟨K₁, hK₁⟩ := exists_tubePath (half_pos hρ0)
    (hCL.mono_of_subset (le_max_left CL (max Cv Ca)) le_rfl subset_rfl (by simp))
    (hCv.mono_of_subset ((le_max_left Cv Ca).trans (le_max_right _ _)) le_rfl subset_rfl (by simp))
    (hCa.mono_of_subset ((le_max_right Cv Ca).trans (le_max_right _ _)) le_rfl subset_rfl (by simp))
    hL0 (fun t => (haxis t).1) (fun t => (haxis t).2) C
  obtain ⟨K₂, hK₂⟩ := hΨ₁.exists_norm_frameDeriv_le hT hb he (half_lt_self hρ0)
    ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))
  refine ⟨ρ₁ / 2, |K₂| * (2 * |K₁|), half_pos hρ0, (half_lt_self hρ0).trans_le (min_le_left _ _),
    fun c hc => ?_⟩
  filter_upwards [hK₁ c hc, Ioc_mem_nhdsGT (half_pos hρ0)] with δ hδ hδr
  refine ⟨hδr.2, fun e' he' α' v' h' hc' => ?_⟩
  obtain ⟨E, R, hRC, hR, hE0, hE', hE, hv', ha'⟩ := hc'.exists_eq i
  have haxis' (t : ℝ) := hΨ.eq_axis (he' := he') h.isSmoothForm h' hδr.1 (hc'.abs_sub_le i) (t := t)
    (by
      have h1 (k : Fin 3) := hE' k (t, 0) (by simpa using hδr.1)
      obtain ⟨h2, h3, h4⟩ := hE0 t
      exact ⟨h2 ▸ h1 0, h3 ▸ h1 1, h4 ▸ h1 2⟩)
  refine ⟨R, hRC, hR, fun χ hχ => ?_⟩
  obtain ⟨hB, hN⟩ := hδ R E (fun p => v' (Ψ i p)) (fun p k => α' (Ψ i p) fun _ => e' k (Ψ i p)) hR
    hE hv' ha' hE0 (fun t => (haxis' t).1) (fun t => (haxis' t).2) χ hχ
  have hold (x : M) : (v x, formField e α x, fun i j => if i = j then (1 : ℝ) else 0) =
      frameState he e α x := by
    rw [frameState, h.curlField_eq, frameMatrix_self]
    rfl
  have hnew (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) : frameData (fun k => L p (E k p)) (v' (Ψ i p))
      (formField e' α' (Ψ i p)) = frameState he e' α' (Ψ i p) := by
    have h1 : (fun k => L p (E k p)) = Manifold.frameMatrix he e' (Ψ i p) := funext fun k => by
      refine hcoeff p (hp.trans_le (hδr.2.trans (half_le_self hρ0.le))) (E k p) _ ?_
      exact (hE' k p hp).symm.trans (Manifold.sum_frameMatrix_smul he e' k (Ψ i p)).symm
    rw [h1, ← h'.curlField_eq]
    exact frameData_frameMatrix he ((LargeField.triple_product_matrix _).trans_ne
      (Manifold.isUnit_det_frameMatrix he he' _).ne_zero)
  intro w
  have hw (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) : w (Ψ i p) = frameData (fun k => L p (E k p)) (v' (Ψ i p))
      (formField e' α' (Ψ i p)) -
        (v (Ψ i p), formField e α (Ψ i p), fun i j => if i = j then (1 : ℝ) else 0) := by
    rw [hnew p hp, hold]
  refine ⟨fun p hp => ?_, fun f hf hfw p hp k => ?_⟩
  · rw [hw p hp, ← hold]
    exact hN p hp
  · have h1 : (fun q => f (Ψ i q)) =ᶠ[𝓝 p] fun q => adjust
        ((v (Ψ i q), formField e α (Ψ i q), fun i j => if i = j then (1 : ℝ) else 0) + χ •
          (frameData (fun k => L q (E k q)) (v' (Ψ i q)) (formField e' α' (Ψ i q)) -
            (v (Ψ i q), formField e α (Ψ i q), fun i j => if i = j then (1 : ℝ) else 0))) := by
      filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
        continuous_const).mem_nhds hp] with q hq
      rw [hfw, hw q hq, hold]
    obtain ⟨-, h2, h3⟩ := hB p hp
    have h4 := hK₂ f hf p (hp.trans_le hδr.2) k
    rw [h1.fderiv_eq, h1.fderiv.fderiv_eq] at h4
    have hK₁' := (norm_nonneg _).trans h2
    have hσ : 1 ≤ 1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ := le_add_of_nonneg_right
      (Finset.sum_nonneg fun s hs => (inv_pos.2 (hR s (Finset.mem_filter.1 hs).1)).le)
    set σ := 1 + ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹
    rw [abs_of_nonneg hK₁']
    refine ⟨h4.1.trans (mul_le_mul (le_abs_self K₂) (h2.trans (by linarith)) (norm_nonneg _)
      (abs_nonneg _)), fun l => (h4.2 l).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self K₂) ((add_le_add h2 h3).trans ?_) (by positivity) (abs_nonneg _)
    nlinarith

end EmbeddedContact.Flat
