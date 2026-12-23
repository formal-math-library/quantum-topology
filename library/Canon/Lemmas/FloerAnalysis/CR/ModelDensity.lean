/-
Lower bounds of Cauchy-Riemann operators on the model space from bounds on smooth maps.
-/
import Canon.Lemmas.FloerAnalysis.CR.LowerBound
import Canon.Lemmas.FloerAnalysis.LP.Density

/-!
# From smooth maps to the model space

The jets of smooth compactly supported maps with real edge values are dense in the sections of the
strip with real edge values, so a lower bound of a Cauchy-Riemann operator on such maps holds on
all sections.

## Main results

* `FloerAnalysis.CR.exists_jets_tendsto`: the density of the jets.
* `FloerAnalysis.CR.norm_le_crOperator_of_smooth`: the passage of the bound.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every section with real values on both edges is the limit in `L^p` of the jets of smooth maps
with compact support that are real on both edges. -/
theorem exists_jets_tendsto (hp' : p ≠ ⊤)
    (ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p) :
    ∃ a : ℕ → ℝ × ℝ → Fin d → ℂ, (∀ n, ContDiff ℝ ∞ (a n) ∧ HasCompactSupport (a n) ∧
        ∀ t k, (a n (0, t) k).im = 0 ∧ (a n (1, t) k).im = 0) ∧
      Tendsto (fun n => eLpNorm ((fun x => (a n x, fderiv ℝ (a n) x (1, 0),
          fderiv ℝ (a n) x (0, 1))) - ⇑(jet ξ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) atTop (𝓝 0) := by
  set σ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun k =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj k)
  have hσσ : ∀ x, σ (σ x) = x := fun x => by ext k; simp [σ]
  have hfix : ∀ {x : Fin d → ℂ}, σ x = x ↔ ∀ k, (x k).im = 0 := fun {x} => by
    rw [funext_iff]
    exact forall_congr' fun k => Complex.conj_eq_iff_im
  set μ := volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  obtain ⟨⟨hs, ht⟩, -⟩ := ξ.2
  have hae : (fun x => (jet ξ x).1) =ᵐ[μ] rep ξ := rep_ae_eq ξ
  have hξm : MemLp (⇑(jet ξ)) p μ := Lp.memLp _
  have hm₁ : MemLp (fun x => (jet ξ x).2.1) p μ :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hξm
  have hm₂ : MemLp (fun x => (jet ξ x).2.2) p μ :=
    ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hξm
  have hm₀ : MemLp (rep ξ) p μ := ((ContinuousLinearMap.fst ℝ (Fin d → ℂ)
    ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' hξm).ae_eq hae
  obtain ⟨a, ha, t₀, t₁, t₂⟩ := LP.exists_contDiff_tendsto_strip Fact.out hp' hσσ
    (N := fun _ _ => ContinuousLinearMap.id ℝ _) (M := fun _ _ => ContinuousLinearMap.id ℝ _)
    (b := 1) (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ _ => rfl)
    (fun _ _ => ⟨ContinuousLinearMap.norm_id_le, by simp, ContinuousLinearMap.norm_id_le⟩)
    (continuousOn_rep ξ) hm₀ hm₁ hm₂ (hs.congr hae .rfl) (ht.congr hae .rfl)
    fun t => ⟨hfix.2 (rep_mem_left ξ t), hfix.2 (rep_mem_right ξ t)⟩
  refine ⟨a, fun n => ⟨(ha n).1, (ha n).2.1, fun t k =>
    ⟨hfix.1 ((ha n).2.2 t).1 k, hfix.1 ((ha n).2.2 t).2 k⟩⟩, ?_⟩
  have hsum := (t₀.add t₁).add t₂
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    fun n => ?_
  have hd : ∀ v : ℝ × ℝ, Continuous fun x => fderiv ℝ (a n) x v := fun v =>
    ((ha n).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have m₀ := (ha n).1.continuous.aestronglyMeasurable.sub (μ := μ) hm₀.1
  have m₁ := (hd (1, 0)).aestronglyMeasurable.sub (μ := μ) hm₁.1
  have m₂ := (hd (0, 1)).aestronglyMeasurable.sub (μ := μ) hm₂.1
  refine (eLpNorm_mono_ae_real (g := (fun x => ‖(a n - rep ξ) x‖) +
      (fun x => ‖((fun x => fderiv ℝ (a n) x (1, 0)) - fun x => (jet ξ x).2.1) x‖) +
      fun x => ‖((fun x => fderiv ℝ (a n) x (0, 1)) - fun x => (jet ξ x).2.2) x‖) ?_).trans
    ((eLpNorm_add_le (m₀.norm.add m₁.norm) m₂.norm Fact.out).trans (add_le_add
      ((eLpNorm_add_le m₀.norm m₁.norm Fact.out).trans_eq
        (by rw [eLpNorm_norm, eLpNorm_norm])) (eLpNorm_norm _).le))
  filter_upwards [hae] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← hx]
  refine max_le ?_ (max_le ?_ ?_) <;>
    linarith [norm_nonneg (a n x - (jet ξ x).1),
      norm_nonneg (fderiv ℝ (a n) x (1, 0) - (jet ξ x).2.1),
      norm_nonneg (fderiv ℝ (a n) x (0, 1) - (jet ξ x).2.2)]

/-- A bound `‖(u, ∂u)‖ ≤ C ‖∂u/∂s + i ∂u/∂t + A u‖` in `L^p` of the strip for smooth maps with
compact support that are real on both edges is a lower bound of the operator on the model
space. -/
theorem norm_le_crOperator_of_smooth (hp' : p ≠ ⊤)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hAb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C) {C : ℝ≥0}
    (hbound : ∀ u : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ t k, (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0) →
      eLpNorm (fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ≤
        C * eLpNorm (fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + A x (u x)) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p) :
    ‖ξ‖ ≤ C * ‖crOperator A ξ‖ := by
  obtain ⟨a, ha, hlim⟩ := exists_jets_tendsto hp' ξ
  refine norm_le_crOperator_of_dense hA hAb
    (𝒮 := {j | ∃ u : ℝ × ℝ → Fin d → ℂ, (ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∀ t k, (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0) ∧
      j = fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))})
    ?_ ?_ ξ ⟨_, fun n => ⟨a n, ha n, rfl⟩, hlim⟩
  · rintro _ ⟨u, ⟨hu, hc, -⟩, rfl⟩
    have hd := hu.continuous_fderiv (by simp)
    exact ((hu.continuous.prodMk ((hd.clm_apply continuous_const).prodMk
      (hd.clm_apply continuous_const))).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hc.isCompact.union (hc.fderiv ℝ).isCompact)
          fun x hx => by
            by_contra h
            simp only [mem_union, not_or] at h
            exact hx (by simp [image_eq_zero_of_notMem_tsupport h.1,
              image_eq_zero_of_notMem_tsupport h.2]))).restrict _
  · rintro _ ⟨u, ⟨hu, hc, hb⟩, rfl⟩
    exact hbound u hu hc hb

end FloerAnalysis.CR
