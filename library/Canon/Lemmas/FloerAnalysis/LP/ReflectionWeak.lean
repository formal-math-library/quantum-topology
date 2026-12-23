import Canon.Lemmas.FloerAnalysis.LP.Reflection
import Canon.Lemmas.FloerAnalysis.LP.LineRemovable

/-!
# Reflection of maps with weak partial derivatives

A map continuous on the closed half plane `0 ≤ s`, with weak partial derivatives and with edge
values fixed by a real structure `σ`, reflects to a continuous map of the plane whose weak partial
derivatives are the reflected ones.  An `L^p` estimate of the weak derivatives by `∂ₛ + J ∂ₜ` on
the plane thus holds on the half plane.
-/

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A weak partial on a domain is one on a domain with the same interior and almost the same
points. -/
lemma hasWeakPartial_congr_set {U U' : Set (ℝ × ℝ)} (hi : interior U = interior U')
    (hae : U =ᵐ[volume] U') {e : ℝ × ℝ} {f g : ℝ × ℝ → V} (h : HasWeakPartial U e f g) :
    HasWeakPartial U' e f g := by
  intro w hw hc hs
  rw [← hi] at hs
  obtain ⟨h1, h2, h3⟩ := h w hw hc hs
  rw [IntegrableOn, IntegrableOn, ← Measure.restrict_congr_set hae]
  exact ⟨h1, h2, h3⟩

/-- Weak partials on the half plane `0 ≤ s` go to weak partials on the other one under
`f ↦ σ (f (-s, t))`. -/
lemma hasWeakPartial_negFst {e : ℝ × ℝ} {c : ℝ} (he : ((-e.1, e.2) : ℝ × ℝ) = c • e)
    (hc : c * c = 1) {u g : ℝ × ℝ → V} (σ : V →L[ℝ] V)
    (h : HasWeakPartial {z | 0 ≤ z.1} e u g) :
    HasWeakPartial {z | z.1 ≤ 0} e (fun z => σ (u (-z.1, z.2)))
      (fun z => c • σ (g (-z.1, z.2))) := by
  intro w hw hwc hws
  let R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hR : ∀ z, R z = (-z.1, z.2) := fun z => rfl
  have hint : ∀ {z : ℝ × ℝ}, R z ∈ interior {z : ℝ × ℝ | z.1 ≤ 0} →
      z ∈ interior {z : ℝ × ℝ | 0 ≤ z.1} := by
    have hpre : (R.toHomeomorph) ⁻¹' {z : ℝ × ℝ | z.1 ≤ 0} = {z : ℝ × ℝ | 0 ≤ z.1} := by
      ext z; simp [hR]
    intro z hz
    rw [← hpre, ← R.toHomeomorph.preimage_interior]
    exact hz
  obtain ⟨h1, h2, h3⟩ := h (w ∘ R) (hw.comp R.contDiff) (hwc.comp_homeomorph R.toHomeomorph)
    (fun z hz => hint (hws (tsupport_comp_subset_preimage w R.continuous hz)))
  have hd : ∀ z : ℝ × ℝ, fderiv ℝ (w ∘ R) z e = c * fderiv ℝ w (R z) e := by
    intro z
    rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    simp [hR, he]
  have hpre : R ⁻¹' {z : ℝ × ℝ | z.1 ≤ 0} = {z : ℝ × ℝ | 0 ≤ z.1} := by
    ext z; simp [hR]
  have hRR : ∀ z : ℝ × ℝ, R (R z) = z := fun z => by simp [hR]
  have hm : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving R volume volume := measurePreserving_negFst
  have key : ∀ f : ℝ × ℝ → V, IntegrableOn (fun z => σ (f z)) {z | 0 ≤ z.1} →
      IntegrableOn (fun z => σ (f (R z))) {z | z.1 ≤ 0} ∧
      ∫ z in {z : ℝ × ℝ | z.1 ≤ 0}, σ (f (R z)) = ∫ z in {z : ℝ × ℝ | 0 ≤ z.1}, σ (f z) := by
    intro f hf
    have hfun : ((fun z => σ (f (R z))) ∘ R) = fun z => σ (f z) := by funext z; simp [hRR]
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrableOn_comp_preimage hm, hpre, hfun]
      exact hf
    · rw [← hmp.setIntegral_preimage_emb hm, hpre]
      simp only [hRR]
  obtain ⟨k1, k1'⟩ := key _ (σ.integrable_comp h1)
  obtain ⟨k2, k2'⟩ := key _ (σ.integrable_comp h2)
  simp only [hd, hRR, Function.comp_apply, map_smul, mul_smul] at k1 k2 k1' k2' h1 h2 h3
  have e2 : ∀ z : ℝ × ℝ, fderiv ℝ w z e • σ (u (R z))
      = c • c • fderiv ℝ w z e • σ (u (R z)) := fun z => by rw [smul_smul c c, hc, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [← hR, smul_comm _ c (σ _)]
    exact k1.smul c
  · simp only [← hR]
    rw [show (fun z => fderiv ℝ w z e • σ (u (R z)))
      = c • fun z => c • fderiv ℝ w z e • σ (u (R z)) from funext e2]
    exact k2.smul c
  · simp only [← hR, smul_comm _ c (σ _), integral_smul]
    conv_rhs => arg 1; arg 2; ext z; rw [e2 z]
    rw [integral_smul, k1', k2', ← smul_neg]
    congr 1
    have hcomm := congrArg σ h3
    rw [← ContinuousLinearMap.integral_comp_comm σ h1, map_neg] at hcomm
    rw [← ContinuousLinearMap.integral_comp_comm σ h2] at hcomm
    simpa only [map_smul] using hcomm

/-- Two half planes: the reflected map has the reflected weak partials on each, with the sign `c`
by which the reflection multiplies the direction. -/
lemma hasWeakPartial_reflectEdge_halves {e : ℝ × ℝ} {c : ℝ}
    (he : ((-e.1, e.2) : ℝ × ℝ) = c • e) (hc : c * c = 1) {u g : ℝ × ℝ → V} (σ : V →L[ℝ] V)
    (h : HasWeakPartial {z | 0 ≤ z.1} e u g) :
    HasWeakPartial {z | 0 ≤ z.1} e (reflectEdge σ u) (reflectEdge (c • σ) g) ∧
      HasWeakPartial {z | z.1 ≤ 0} e (reflectEdge σ u) (reflectEdge (c • σ) g) := by
  constructor
  · refine h.congr ?_ ?_ <;>
    · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_fst)] with z hz
      exact (if_pos hz).symm
  · refine (hasWeakPartial_negFst he hc σ h).congr ?_ ?_ <;>
    · filter_upwards [ae_restrict_mem (measurableSet_le measurable_fst measurable_const),
        ae_restrict_of_ae ae_fst_ne_zero] with z hz hz'
      simp [reflectEdge, (lt_of_le_of_ne hz hz').not_ge]

/-- A map continuous on the half plane `0 ≤ s`, with weak partials in `L^p` there and edge values
fixed by `σ`, reflects to a map with the reflected weak partials on the whole plane. -/
theorem hasWeakPartial_univ_reflectEdge {σ : V →L[ℝ] V} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u u₁ u₂ : ℝ × ℝ → V} (hu : ContinuousOn u (Ici (0 : ℝ) ×ˢ univ))
    (hu₁ : MemLp u₁ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₂ : MemLp u₂ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (h₁ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (1, 0) u u₁)
    (h₂ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (0, 1) u u₂)
    (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    HasWeakPartial univ (1, 0) (reflectEdge σ u) (reflectEdge (-σ) u₁) ∧
      HasWeakPartial univ (0, 1) (reflectEdge σ u) (reflectEdge σ u₂) := by
  have hH : (Ici (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)) = {z | 0 ≤ z.1} := by ext z; simp
  have hN : (Iic (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)) = {z | z.1 ≤ 0} := by ext z; simp
  rw [hH] at hu hu₁ hu₂ h₁ h₂
  have hc : Continuous (reflectEdge σ u) := continuous_reflectEdge hu hb
  have ho : ∀ {e : ℝ × ℝ} {g : ℝ × ℝ → V},
      HasWeakPartial {z | 0 ≤ z.1} e (reflectEdge σ u) g →
      HasWeakPartial {z | z.1 ≤ 0} e (reflectEdge σ u) g →
      LocallyIntegrable g → HasWeakPartial univ e (reflectEdge σ u) g := by
    intro e g ha hb' hg
    rw [← hH] at ha
    rw [← hN] at hb'
    refine hasWeakPartial_univ_of_continuous hc hg (hasWeakPartial_congr_set ?_ ?_ ha)
      (hasWeakPartial_congr_set ?_ ?_ hb')
    · simp [interior_prod_eq]
    · filter_upwards [ae_fst_ne_zero] with z hz
      exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hz), mem_univ _⟩,
        fun h => ⟨le_of_lt (mem_Ioi.1 h.1), mem_univ _⟩⟩
    · simp [interior_prod_eq]
    · filter_upwards [ae_fst_ne_zero] with z hz
      exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 hz, mem_univ _⟩,
        fun h => ⟨le_of_lt (mem_Iio.1 h.1), mem_univ _⟩⟩
  have e₁ := hasWeakPartial_reflectEdge_halves (c := -1) (by simp) (by norm_num) σ h₁
  have e₂ := hasWeakPartial_reflectEdge_halves (c := 1) (by simp) (by norm_num) σ h₂
  simp only [neg_smul, one_smul] at e₁ e₂
  exact ⟨ho e₁.1 e₁.2 ((memLp_reflectEdge (-σ) hu₁).locallyIntegrable hp),
    ho e₂.1 e₂.2 ((memLp_reflectEdge σ hu₂).locallyIntegrable hp)⟩

/-- **The half plane estimate for weak derivatives.** If the `L^p` norm of the two weak partials is
bounded by that of `u₁ + J u₂` on the plane, then, with twice the constant, so it is on the half
plane `0 ≤ s` for maps continuous there whose edge values are fixed by an isometry anticommuting
with `J`. -/
theorem eLpNorm_weakPartial_halfPlane_le (J σ : V →L[ℝ] V) (hσn : ∀ x, ‖σ x‖ = ‖x‖)
    (hσ : ∀ x, σ (J x) = -J (σ x)) {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (hplane : ∀ u u₁ u₂ : ℝ × ℝ → V, MemLp u p volume → MemLp u₁ p volume → MemLp u₂ p volume →
      HasWeakPartial univ (1, 0) u u₁ → HasWeakPartial univ (0, 1) u u₂ →
      eLpNorm (fun x => (u₁ x, u₂ x)) p volume
        ≤ C * eLpNorm (fun x => u₁ x + J (u₂ x)) p volume)
    {u u₁ u₂ : ℝ × ℝ → V} (hu : ContinuousOn u (Ici (0 : ℝ) ×ˢ univ))
    (hu₀ : MemLp u p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₁ : MemLp u₁ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (hu₂ : MemLp u₂ p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)))
    (h₁ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (1, 0) u u₁)
    (h₂ : HasWeakPartial (Ici (0 : ℝ) ×ˢ univ) (0, 1) u u₂)
    (hb : ∀ t, σ (u (0, t)) = u (0, t)) :
    eLpNorm (fun x => (u₁ x, u₂ x)) p (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ≤
      (2 * C : ℝ≥0) * eLpNorm (fun x => u₁ x + J (u₂ x)) p
        (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := by
  obtain ⟨hw₁, hw₂⟩ := hasWeakPartial_univ_reflectEdge hp hu hu₁ hu₂ h₁ h₂ hb
  have hH : (Ici (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)) = {z | 0 ≤ z.1} := by ext z; simp
  rw [hH] at hu₀ hu₁ hu₂ ⊢
  calc eLpNorm (fun x => (u₁ x, u₂ x)) p (volume.restrict {z | 0 ≤ z.1})
      = eLpNorm (fun x => (reflectEdge (-σ) u₁ x, reflectEdge σ u₂ x)) p
          (volume.restrict {z | 0 ≤ z.1}) := eLpNorm_congr_ae <| by
        filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_fst)]
          with z hz
        simp only [reflectEdge]
        rw [if_pos hz, if_pos hz]
    _ ≤ eLpNorm (fun x => (reflectEdge (-σ) u₁ x, reflectEdge σ u₂ x)) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ C * eLpNorm (fun x => reflectEdge (-σ) u₁ x + J (reflectEdge σ u₂ x)) p volume :=
        hplane _ _ _ (memLp_reflectEdge σ hu₀) (memLp_reflectEdge (-σ) hu₁)
          (memLp_reflectEdge σ hu₂) hw₁ hw₂
    _ ≤ C * (2 * eLpNorm (fun x => u₁ x + J (u₂ x)) p (volume.restrict {z | 0 ≤ z.1})) := by
        gcongr
        rw [← funext (reflectEdge_add_comp hσ u₁ u₂)]
        exact eLpNorm_reflectEdge_le hp _ (fun x => by simp [hσn])
          (hu₁.1.add (J.continuous.comp_aestronglyMeasurable hu₂.1))
    _ = _ := by rw [← mul_assoc, ENNReal.coe_mul, mul_comm (C : ℝ≥0∞)]; rfl

end FloerAnalysis.LP
