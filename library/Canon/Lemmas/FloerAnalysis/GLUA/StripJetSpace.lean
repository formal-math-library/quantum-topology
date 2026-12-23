/-
The Sobolev space of the strip as a space of jets.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.JetSpace
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Sobolev space of the strip as a space of jets

On the strip `[0, 1] × ℝ` the translations of the time preserve Lebesgue measure and the spaces
of `W^{1,p}` maps with constant boundary conditions, and so do cut-offs of the time.  For finite
`p > 2` these spaces are therefore jet spaces in the sense of gluing.

## Main results

* `FloerAnalysis.GLUA.isTimeInvariant_strip`: invariance of the measure of the strip.
* `FloerAnalysis.GLUA.exists_isJetSpace_stripBoundarySpace`: the spaces are jet spaces.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point moved in time lies on the strip if and only if the point does. -/
theorem timeShift_mem_strip_iff {x : ℝ × ℝ} {c : ℝ} :
    timeShift c x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ↔
      x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  simp [timeShift]

/-- Lebesgue measure on the strip does not change under translations of the time. -/
theorem isTimeInvariant_strip :
    IsTimeInvariant (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := fun c => by
  have h := (measurePreserving_timeShift (ν := (volume : Measure ℝ)) c).restrict_preimage
    CR.measurableSet_strip
  rwa [show timeShift c ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
      Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) from Set.ext fun x => timeShift_mem_strip_iff] at h

variable [CompleteSpace V]

/-- Weak derivatives on the strip commute with translations of the time. -/
theorem hasWeakPartial_comp_timeShift {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v f g) (c : ℝ) :
    HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v (fun x => f (timeShift c x))
      fun x => g (timeShift c x) := by
  intro w hw hc hs
  let τ := Homeomorph.addRight ((0 : ℝ), -c)
  have hτ : (fun x => w (x + (0, -c))) = w ∘ τ := rfl
  have hshift : ∀ (a : ℝ) (x : ℝ × ℝ), x + (0, a) = timeShift a x := fun a x => by
    ext <;> simp
  have hsub : tsupport (fun x => w (x + (0, -c))) ⊆
      interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    intro x hx
    have hx' : x + (0, -c) ∈ tsupport w := by
      rw [hτ] at hx
      exact tsupport_comp_subset_preimage w τ.continuous hx
    have hopen : IsOpen ((fun y : ℝ × ℝ => y + (0, -c)) ⁻¹'
        interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := isOpen_interior.preimage (by fun_prop)
    refine interior_maximal (fun y hy => ?_) hopen (hs hx')
    have hy' := interior_subset hy
    simp only [hshift] at hy'
    exact timeShift_mem_strip_iff.1 hy'
  obtain ⟨h₁, h₂, he⟩ := h (fun x => w (x + (0, -c)))
    (hw.comp (contDiff_id.add contDiff_const)) (hτ ▸ hc.comp_homeomorph τ) hsub
  have hemb : MeasurableEmbedding fun x : ℝ × ℝ => timeShift c x := by
    have := (Homeomorph.addRight ((0 : ℝ), c)).measurableEmbedding
    simpa only [Homeomorph.coe_addRight, hshift] using this
  have hmp := isTimeInvariant_strip c
  have hd : ∀ x, fderiv ℝ (fun x => w (x + (0, -c))) x = fderiv ℝ w (x + (0, -c)) := fun x => by
    rw [fderiv_comp_add_right]
  have hback : ∀ x : ℝ × ℝ, timeShift c x + (0, -c) = x := fun x => by
    ext <;> simp [timeShift]
  have e₁ : (fun x => w x • g (timeShift c x)) =
      (fun y => w (y + (0, -c)) • g y) ∘ timeShift c := by
    funext x; simp [hback]
  have e₂ : (fun x => fderiv ℝ w x v • f (timeShift c x)) =
      (fun y => fderiv ℝ (fun x => w (x + (0, -c))) y v • f y) ∘ timeShift c := by
    funext x; simp [hd, hback]
  refine ⟨?_, ?_, ?_⟩
  · rw [IntegrableOn, e₁]; exact (hmp.integrable_comp_emb hemb).2 h₁
  · rw [IntegrableOn, e₂]; exact (hmp.integrable_comp_emb hemb).2 h₂
  · rw [e₁, e₂]
    simp only [Function.comp_def]
    rw [hmp.integral_comp hemb (fun y => w (y + (0, -c)) • g y),
      hmp.integral_comp hemb (fun y => fderiv ℝ (fun x => w (x + (0, -c))) y v • f y)]
    exact he

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : Submodule ℝ V}
  {ξ : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}

/-- Translations of the time preserve constant boundary conditions. -/
theorem translation_mem_stripBoundarySpace
    (hξ : ξ ∈ stripBoundarySpace (fun _ => F₀) (fun _ => F₁) p) (c : ℝ) :
    translation isTimeInvariant_strip c ξ ∈ stripBoundarySpace (fun _ => F₀) (fun _ => F₁) p := by
  obtain ⟨hs, u, hu, he, hb⟩ := hξ
  have hη := coeFn_translation (hμ := isTimeInvariant_strip) c ξ
  refine ⟨⟨(hasWeakPartial_comp_timeShift hs.1 c).congr ?_ ?_,
    (hasWeakPartial_comp_timeShift hs.2 c).congr ?_ ?_⟩, fun x => u (timeShift c x),
    hu.comp (by fun_prop) fun x hx => timeShift_mem_strip_iff.2 hx, ?_, fun t => ?_⟩
  iterate 4
    filter_upwards [hη] with x hx
    rw [hx]
  · filter_upwards [hη, (isTimeInvariant_strip c).quasiMeasurePreserving.ae_eq he]
      with x hx hx'
    rw [hx]
    exact hx'
  · simpa [timeShift] using hb (t + c)

/-- Cut-offs of the time preserve constant boundary conditions. -/
theorem cut_mem_stripBoundarySpace {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    (hξ : ξ ∈ stripBoundarySpace (fun _ => F₀) (fun _ => F₁) p) :
    pointwiseOperator _ hχ.isBoundedField ξ ∈
      stripBoundarySpace (fun _ => F₀) (fun _ => F₁) p := by
  obtain ⟨hs, u, hu, he, hb⟩ := hξ
  have hφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => χ x.2 := hχ.contDiff.comp contDiff_snd
  have hd : ∀ x v : ℝ × ℝ, fderiv ℝ (fun x : ℝ × ℝ => χ x.2) x v = deriv χ x.2 * v.2 := by
    intro x v
    have h : HasFDerivAt (fun x : ℝ × ℝ => χ x.2)
        (deriv χ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := χ) x
        ((hχ.contDiff.differentiable (by simp) x.2).hasDerivAt) (hasFDerivAt_snd (𝕜 := ℝ))
    rw [h.fderiv]
    rfl
  have hf : LocallyIntegrable (fun x => (ξ x).1)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' (Lp.memLp ξ)).locallyIntegrable Fact.out
  have hη := coeFn_pointwiseOperator _ hχ.isBoundedField ξ
  have hrule : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → V},
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v (fun x => (ξ x).1) g →
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) v (fun x => χ x.2 • (ξ x).1)
        fun x => χ x.2 • g x + (deriv χ x.2 * v.2) • (ξ x).1 := fun h => by
    have h' := LP.hasWeakPartial_smul (K := univ) CR.measurableSet_strip subset_rfl
      isClosed_univ inter_subset_right hφ (fun x hx => absurd (mem_univ x) hx) hf h
    simpa only [hd] using h'
  refine ⟨⟨(hrule hs.1).congr ?_ ?_, (hrule hs.2).congr ?_ ?_⟩, fun x => χ x.2 • u x,
    hφ.continuous.continuousOn.smul hu, ?_,
    fun t => ⟨F₀.smul_mem _ (hb t).1, F₁.smul_mem _ (hb t).2⟩⟩
  iterate 4
    filter_upwards [hη] with x hx
    simp [hx]
  · filter_upwards [hη, he] with x hx hx'
    simp [hx, hx']

/-- For finite `p > 2` the maps of class `W^{1,p}` on the strip with constant boundary conditions
form a space of jets: their values are bounded by a multiple of the norm, and translations and
cut-offs of the time preserve them. -/
theorem exists_isJetSpace_stripBoundarySpace (hp : 2 < p) (hp' : p ≠ ⊤)
    (F₀ F₁ : Submodule ℝ V) :
    ∃ K : ℝ, IsJetSpace (stripBoundarySpace (fun _ => F₀) (fun _ => F₁) p)
      isTimeInvariant_strip K := by
  obtain ⟨K, hK, hb⟩ := LP.exists_bound_of_mem_sobolevSpace (V := V) hp hp'
  refine ⟨K, hK, fun ξ hξ => ?_, fun c ξ hξ => translation_mem_stripBoundarySpace hξ c,
    fun χ hχ ξ hξ => cut_mem_stripBoundarySpace hχ hξ⟩
  obtain ⟨hs, u, hu, he, -⟩ := hξ
  filter_upwards [he, ae_restrict_mem CR.measurableSet_strip] with x hx hxs
  rw [hx]
  exact (hb ξ hs u hu he).1 x hxs

end FloerAnalysis.GLUA
