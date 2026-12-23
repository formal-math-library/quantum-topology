/-
Families of variations of the translates of a disc.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.NICE.VariationFamily

/-!
# Translates of families of variations

Moving a family of variations of a disc along the time of the strip gives one of the translate.

## Main result

* `FloerAnalysis.NICE.IsVariationFamily.exists_of_isTranslate`.
-/

open Set Metric Filter Complex
open HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.NICE

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {u v : C(closedBall (0 : ℂ) 1, X)}
  {W : ℂ → (Fin d → ℂ) → X}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- On the strip a translate is the disc read at a later time. -/
theorem stripForm_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) {q : ℝ × ℝ}
    (hq : q ∈ strip) : stripForm (translate τ u) q = stripForm u (q.1, q.2 + τ) := by
  have := DFunLike.congr_fun (StripPath.stripArc_comp_diskShift u τ q.2) ⟨q.1, hq.1⟩
  rwa [StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm] at this

/-- The exponential bound moved along the time. -/
theorem mul_one_add_exp_le (C t τ : ℝ) : C * (1 + Real.exp (-(π * (t + τ)))) ≤
    |C| * (1 + Real.exp (-(π * τ))) * (1 + Real.exp (-(π * t))) := by
  have h1 := Real.exp_pos (-(π * τ))
  have h2 := Real.exp_pos (-(π * t))
  rw [show -(π * (t + τ)) = -(π * t) + -(π * τ) by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul (le_abs_self C) (by nlinarith) (by positivity) (abs_nonneg C)

/-- **A translate of a disc with a family of variations has one.** -/
theorem IsVariationFamily.translate (hW : IsVariationFamily Tα Tβ x y u W) (τ : ℝ) :
    IsVariationFamily Tα Tβ x y (FloerAnalysis.translate τ u) fun ζ => W (ζ + τ * I) := by
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + τ) with hσ
  have hσc : ContDiff ℝ ∞ σ := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hplane : ∀ q, planePoint (σ q) = planePoint q + τ * I := fun q => by
    simp [planePoint, σ]; ring
  have hre : ∀ ζ : ℂ, (ζ + τ * I).re = ζ.re := fun ζ => by simp
  have him : ∀ ζ : ℂ, (ζ + τ * I).im = ζ.im + τ := fun ζ => by simp
  have hσs : ∀ q, σ q ∈ strip ↔ q ∈ strip := fun q => by simp [strip, σ]
  have hσo : ∀ q, σ q ∈ openStrip ↔ q ∈ openStrip := fun q => by simp [openStrip, σ]
  refine
    { holomorphic := fun ζ h => ?_
      value := fun ζ h => ?_
      injective := fun ζ h => hW.injective _ (by rwa [hre])
      edge := fun q hq hq' => ?_
      end_top := ?_
      end_bottom := ?_ }
  · have hlin : ContMDiffAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, ℂ × (Fin d → ℂ)) ω
        (fun a : ℂ × (Fin d → ℂ) => (a.1 + τ * I, a.2)) (ζ, 0) :=
      contMDiffAt_iff_contDiffAt.2 ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
    exact ContMDiffAt.comp (g := fun a : ℂ × (Fin d → ℂ) => W a.1 a.2) (ζ, 0)
      (hW.holomorphic _ (by rwa [hre])) hlin
  · show W (ζ + τ * I) 0 = _
    rw [hW.value _ (by rwa [hre]), hre, him,
      stripForm_translate τ u (show (ζ.re, ζ.im) ∈ strip from ⟨Ioo_subset_Icc_self h, trivial⟩)]
  · obtain ⟨N, hN, r, hr, Q, hQ, hQ0, hQd, hQv⟩ :=
      hW.edge (σ q) ((hσs q).2 hq) (mt (hσo q).1 hq')
    refine ⟨σ ⁻¹' N ∩ strip, inter_mem (((hσc.continuous.continuousWithinAt).tendsto_nhdsWithin
      fun a ha => (hσs a).2 ha) hN) self_mem_nhdsWithin, r, hr, fun a => Q (σ a), ?_,
      fun q' h => ?_, fun q' h => ?_, fun w hw => ?_⟩
    · exact hQ.comp ((contMDiff_iff_contDiff.2 ((hσc.comp contDiff_fst).prodMk contDiff_snd))
        |>.contMDiffOn) fun a ha => ⟨ha.1.1, ha.2⟩
    · rw [stripForm_translate τ u h.2]
      exact hQ0 _ h.1
    · show GLUB.flatDeriv (Q (σ q')) 0 = _
      rw [hQd _ ⟨h.1.1, (hσo q').2 h.2⟩, hplane]
    · rw [stripForm_translate τ u hq]
      exact hQv w hw
  · obtain ⟨R₁, C, hC⟩ := hW.end_top
    refine ⟨R₁ - τ, |C| * (1 + Real.exp (-(π * τ))), fun q hq hR => ?_⟩
    have h := hC (σ q) ((hσo q).2 hq) (by simp [σ]; linarith)
    rw [hplane] at h
    exact h.trans (mul_one_add_exp_le C q.2 τ)
  · obtain ⟨R₁, C, hC⟩ := hW.end_bottom
    refine ⟨R₁ - τ, |C| * (1 + Real.exp (-(π * τ))), fun q hq hR => ?_⟩
    have h := hC (σ q) ((hσo q).2 hq) (by simp [σ]; linarith)
    rw [hplane] at h
    exact h.trans (mul_one_add_exp_le C q.2 τ)

/-- Every disc in the orbit of one with a family of variations has one. -/
theorem IsVariationFamily.exists_of_isTranslate (hW : IsVariationFamily Tα Tβ x y u W)
    (h : IsTranslate u v) : ∃ W' : ℂ → (Fin d → ℂ) → X, 
      IsVariationFamily Tα Tβ x y v W' := by
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  exact ⟨_, hW.translate τ⟩

end FloerAnalysis.NICE
