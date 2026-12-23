/-
A chart family along a triangle is uniformly continuous in the fibre.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion

/-!
# Uniform estimates for a chart family along a triangle

Beyond the time `R` a chart family along a triangle does not depend on the time, and deep in the
end at the puncture only on the abscissa there, which takes all values on a small arc around the
puncture.  So every value of the family is taken over one compact set of the punctured strip, and
the family and its inverse are uniformly continuous in the fibre.

## Main results

* `FloerAnalysis.IsTriangleChart.exists_representatives`: the compact set.
* `FloerAnalysis.IsTriangleChart.exists_dist_chart_le`,
  `FloerAnalysis.IsTriangleChart.exists_dist_inverse_le`: the estimates.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

/-- Near the puncture the height there is very negative. -/
theorem exists_cornerCoord_lt (R : ℝ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ p ∈ triangleStrip, ‖p‖ ≤ δ → (cornerCoord p).2 < -R := by
  set f : ℝ × ℝ → ℝ := fun p => ‖cornerExp 0 (Complex.equivRealProdCLM.symm p) - 1‖
  have hf : Continuous f := by simp only [f, cornerExp]; fun_prop
  have h0 : f 0 = 0 := by simp [f, cornerExp]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((hf.tendsto 0).eventually (eventually_lt_nhds (show f 0 < Real.exp (-(Real.pi * R)) by
      rw [h0]; exact Real.exp_pos _)))
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun p hp hle => ?_⟩
  obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
  have hpos : 0 < f p := norm_pos_iff.2 fun h => hsz (by simp [cornerSize, h])
  have h := (Real.log_lt_iff_lt_exp hpos).2 (hsmall (y := p) (by
    rw [dist_zero_right]; linarith [min_le_left (δ / 2) 1]))
  rw [show (cornerCoord p).2 = Real.log (f p) / Real.pi from im_cornerMap (c := 0) _,
    div_lt_iff₀ Real.pi_pos]
  linarith

/-- Around the puncture every abscissa of the closed strip is taken, arbitrarily deep. -/
theorem exists_cornerCoord_fst_eq {δ σ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ triangleStrip, δ / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ δ ∧ (cornerCoord p).1 = σ := by
  set γ : ℝ → ℝ × ℝ := fun u => (δ * (1 - |u|), δ * u)
  have hnorm : ∀ u ∈ Icc (-1 : ℝ) 1, δ / 2 ≤ ‖γ u‖ ∧ ‖γ u‖ ≤ δ := fun u hu => by
    have habs : |u| ≤ 1 := abs_le.2 hu
    simp only [γ, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hδ,
      abs_of_nonneg (sub_nonneg.2 habs)]
    refine ⟨?_, max_le (by nlinarith [abs_nonneg u]) (by nlinarith)⟩
    rcases le_total |u| (1 / 2) with h | h
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, γ u ∈ triangleStrip := fun u hu => by
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, fun h => ?_⟩
    · exact mul_nonneg hδ.le (sub_nonneg.2 (abs_le.2 hu))
    · exact (mul_le_of_le_one_right hδ.le (by linarith [abs_nonneg u])).trans hδ₁
    · have h' := (hnorm u hu).1
      rw [mem_singleton_iff.1 h, norm_zero] at h'
      linarith
  have hcont : ContinuousOn (fun u => (cornerCoord (γ u)).1) (Icc (-1) 1) :=
    continuous_fst.comp_continuousOn (contDiffOn_cornerCoord.continuousOn.comp
      (by fun_prop : Continuous γ).continuousOn hmem)
  have hlow : γ (-1) = (0, -δ) := by simp [γ]
  have hup : γ 1 = (0, δ) := by simp [γ]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (by norm_num) hcont (show σ ∈ _ by
    simpa [hlow, hup, cornerCoord_fst_lower (neg_lt_zero.2 hδ), cornerCoord_fst_upper hδ]
      using hσ)
  exact ⟨γ u, hmem u hu, (hnorm u hu).1, (hnorm u hu).2, he⟩

namespace IsTriangleChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}

/-- All values of a chart family and of its inverse are taken over one compact set. -/
theorem exists_representatives (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ triangleStrip ∧ ∀ p ∈ triangleStrip, ∃ p' ∈ K,
      (∀ w, (p', w) ∈ V → Φ (p, w) = Φ (p', w)) ∧
        ∀ z, (p', z) ∈ W → (p, z) ∈ W ∧ Ψ (p, z) = Ψ (p', z) := by
  obtain ⟨δ, hδ, hδ₁, hdeep⟩ := exists_cornerCoord_lt R
  have hR := h.time_nonneg
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) \ ball 0 (δ / 2)
  have hfar : ∀ t : ℝ, ∀ s : ℝ, R + 1 ≤ |t| → ((s, t) : ℝ × ℝ) ∉ ball 0 (δ / 2) := by
    intro t s ht hb
    rw [mem_ball_zero_iff] at hb
    linarith [norm_snd_le ((s, t) : ℝ × ℝ), Real.norm_eq_abs t]
  refine ⟨K, (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball,
    fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
      rw [mem_singleton_iff.1 h0]; exact mem_ball_self (half_pos hδ))⟩, fun p hp => ?_⟩
  obtain ⟨s, t⟩ := p
  rcases lt_or_ge (R + 1) t with h₁ | h₁
  · refine ⟨(s, R + 1), ⟨⟨hp.1.1, by constructor <;> linarith⟩,
      hfar _ _ (le_abs_self _)⟩, fun w hw => ?_,
      fun z hz => h.inverse_static_pos hz (lt_add_one R) (by linarith)⟩
    exact (h.static_pos ((s, R + 1), w) t hw (lt_add_one R) (by linarith)).2.symm
  rcases lt_or_ge t (-(R + 1)) with h₂ | h₂
  · refine ⟨(s, -(R + 1)), ⟨⟨hp.1.1, by constructor <;> linarith⟩,
      hfar _ _ (by rw [abs_neg]; exact le_abs_self _)⟩, fun w hw => ?_,
      fun z hz => h.inverse_static_neg hz (by linarith) (by linarith)⟩
    exact (h.static_neg ((s, -(R + 1)), w) t hw (show -(R + 1) < -R by linarith)
      (by linarith)).2.symm
  by_cases h₃ : ((s, t) : ℝ × ℝ) ∈ ball 0 (δ / 2)
  · have hlt := hdeep _ hp ((mem_ball_zero_iff.1 h₃).le.trans (half_le_self hδ.le))
    have hre : (cornerCoord (s, t)).1 ∈ Icc (0 : ℝ) 1 :=
      re_cornerMap_mem (c := 0) (equivRealProd_symm_mem hp).1
    obtain ⟨p', hp', hlow, hup, he⟩ := exists_cornerCoord_fst_eq hδ hδ₁ hre
    have hlt' := hdeep _ hp' hup
    refine ⟨p', ⟨⟨hp'.1.1, ?_⟩, fun hb => ?_⟩, fun w hw => ?_,
      fun z hz => h.inverse_static_corner hz hp' hp hlt' hlt he⟩
    · have := abs_le.1 ((norm_snd_le p').trans (hup.trans hδ₁))
      constructor <;> linarith
    · rw [mem_ball_zero_iff] at hb
      linarith
    · exact (h.static_corner (p', w) (s, t) hw hp' hp hlt' hlt he).2.symm
  · exact ⟨(s, t), ⟨⟨hp.1.1, h₂, h₁⟩, h₃⟩, fun _ _ => rfl, fun _ hz => ⟨hz, rfl⟩⟩

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)}

/-- On the punctured strip and a closed ball inside the radius, close vectors have close
images. -/
theorem exists_dist_chart_le (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hr : r < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ triangleStrip, ∀ a ∈ closedBall (0 : Fin d → ℂ) r,
      ∀ b ∈ closedBall (0 : Fin d → ℂ) r, dist a b < δ → dist (Φ (p, a)) (Φ (p, b)) ≤ ε := by
  obtain ⟨K, hK, hKs, hrep⟩ := h.exists_representatives
  exact GLUA.exists_dist_le_of_representatives hK
    (fun q hq => h.subset_source ⟨hKs hq.1, closedBall_subset_ball hr hq.2⟩)
    h.contMDiffOn.continuousOn (fun p hp => (hrep p hp).imp fun _ a => ⟨a.1, a.2.1⟩) hε

/-- A point close to the image of a vector of a closed ball inside the radius lies in the target,
and its chart value is close to the vector. -/
theorem exists_dist_inverse_le (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hr : r < ρ)
    {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ p ∈ triangleStrip, ∀ a ∈ closedBall (0 : Fin d → ℂ) r, ∀ z : X,
      dist z (Φ (p, a)) ≤ ε → (p, z) ∈ W ∧ dist (Ψ (p, z)) a ≤ m := by
  obtain ⟨K, hK, hKs, hrep⟩ := h.exists_representatives
  exact GLUA.exists_dist_inverse_le_of_representatives hK
    (fun q hq => h.subset_source ⟨hKs hq.1, closedBall_subset_ball hr hq.2⟩)
    h.contMDiffOn.continuousOn h.isOpen_target h.contMDiffOn_inverse.continuousOn h.left_inv
    hrep hm

end IsTriangleChart

end FloerAnalysis
