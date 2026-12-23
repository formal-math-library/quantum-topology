/-
A chart family along a rectangle is uniformly continuous in the fibre.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform

/-!
# Uniform estimates for a chart family along a rectangle

Beyond the time `R` a chart family along a rectangle does not depend on the time, and deep in the
end at either puncture only on the abscissa there, which takes all values on a small arc around the
puncture.  So every value of the family is taken over one compact set of the strip without the
punctures, and the family and its inverse are uniformly continuous in the fibre.

## Main results

* `FloerAnalysis.IsRectangleChart.exists_representatives`: the compact set.
* `FloerAnalysis.IsRectangleChart.exists_dist_chart_le`,
  `FloerAnalysis.IsRectangleChart.exists_dist_inverse_le`: the estimates.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis

/-- Near either puncture the height there is very negative, and on a small arc around it every
abscissa of the closed strip is taken, in the strip without the punctures. -/
theorem exists_puncture_arc {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∃ δ > 0, δ ≤ h / 2 ∧ δ ≤ 1 ∧ ∀ c ∈ ({0, h} : Finset ℝ),
      (∀ p ∈ rectangleStrip h, dist p (0, c) ≤ δ → (holoMap (cornerMap c) p).2 < -R) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∃ p ∈ rectangleStrip h, δ / 2 ≤ dist p (0, c) ∧ dist p (0, c) ≤ δ ∧
        (holoMap (cornerMap c) p).1 = σ := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hdeep⟩ := exists_cornerCoord_lt R
  refine ⟨min δ₀ (h / 2), lt_min hδ₀ (half_pos hh), min_le_right _ _,
    (min_le_left _ _).trans hδ₀1, fun c hc => ?_⟩
  set δ := min δ₀ (h / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (half_pos hh)
  have hc' : c = 0 ∨ c = h := by simpa using hc
  have hd : ∀ p : ℝ × ℝ, ‖p + (0, -c)‖ = dist p (0, c) := fun p => by
    rw [dist_eq_norm, show p - (0, c) = p + (0, -c) by ext <;> simp [sub_eq_add_neg]]
  constructor
  · intro p hp hle
    rw [holoMap_cornerMap_eq]
    refine hdeep _ ⟨⟨by simpa using hp.1.1, mem_univ _⟩, fun h0 => hp.2 ?_⟩
      ((hd p).trans_le (hle.trans (min_le_left _ _)))
    have e : p = (0, c) := by
      simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
        Prod.snd_zero, add_zero] at h0
      exact Prod.ext h0.1 (by linarith [h0.2])
    rcases hc' with rfl | rfl
    · exact Or.inl e
    · exact Or.inr (mem_singleton_iff.2 e)
  · intro σ hσ
    obtain ⟨q, hq, hlow, hup, he⟩ :=
      exists_cornerCoord_fst_eq hδpos ((min_le_left _ _).trans hδ₀1) hσ
    have hq' : q + (0, c) + (0, -c) = q := by ext <;> simp
    have hdist : dist (q + (0, c)) (0, c) = ‖q‖ := by rw [← hd, hq']
    refine ⟨q + (0, c), ⟨⟨by simpa using hq.1.1, mem_univ _⟩, fun hm => ?_⟩, hdist ▸ hlow,
      hdist ▸ hup, by rw [holoMap_cornerMap_eq, hq']; exact he⟩
    have hne : q + (0, c) ≠ (0, c) := fun e => by
      rw [e, dist_self] at hdist
      linarith
    have hfar : ∀ c' : ℝ, q + (0, c) = (0, c') → |c' - c| ≤ h / 2 := fun c' e => by
      have h1 := norm_snd_le q
      have h2 : q.2 = c' - c := by
        have := congrArg Prod.snd e
        simp only [Prod.snd_add] at this
        linarith
      rw [h2, Real.norm_eq_abs] at h1
      exact h1.trans (hup.trans (min_le_right _ _))
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hc' with rfl | rfl <;> rcases hm with hm | hm
    · exact hne (hm.trans Prod.mk_zero_zero.symm)
    · have := hfar _ hm
      rw [sub_zero, abs_of_pos hh] at this
      linarith
    · have := hfar 0 (hm.trans Prod.mk_zero_zero.symm)
      rw [zero_sub, abs_neg, abs_of_pos hh] at this
      linarith
    · exact hne hm

namespace IsRectangleChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}

/-- All values of a chart family and of its inverse are taken over one compact set. -/
theorem exists_representatives (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ rectangleStrip h ∧ ∀ p ∈ rectangleStrip h, ∃ p' ∈ K,
      (∀ w, (p', w) ∈ V → Φ (p, w) = Φ (p', w)) ∧
        ∀ z, (p', z) ∈ W → (p, z) ∈ W ∧ Ψ (p, z) = Ψ (p', z) := by
  obtain ⟨δ, hδ, hδh, hδ1, harc⟩ := exists_puncture_arc H.height_pos R
  have hR := H.time_nonneg
  have hh := H.height_pos
  set T := R + 1 + 2 * h with hT
  set K := (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) \ (ball 0 (δ / 2) ∪ ball (0, h) (δ / 2))
  have hKs : K ⊆ rectangleStrip h := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 <| by
    simp only [mem_insert_iff, mem_singleton_iff] at h0
    rcases h0 with h0 | h0
    · exact Or.inl (h0 ▸ mem_ball_self (half_pos hδ))
    · exact Or.inr (h0 ▸ mem_ball_self (half_pos hδ))⟩
  refine ⟨K, (isCompact_Icc.prod isCompact_Icc).diff (isOpen_ball.union isOpen_ball), hKs,
    fun p hp => ?_⟩
  have hfar : ∀ s t c : ℝ, |c| ≤ h → h + 1 ≤ |t| → dist ((s, t) : ℝ × ℝ) (0, c) ≥ δ / 2 :=
    fun s t c hc ht => by
      have h1 := norm_snd_le (((s, t) : ℝ × ℝ) - (0, c))
      rw [← dist_eq_norm, Prod.snd_sub, Real.norm_eq_abs] at h1
      linarith [abs_sub_abs_le_abs_sub t c]
  have houter : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → |t| = T → (s, t) ∈ K := fun s t hs ht => by
    refine ⟨⟨hs, abs_le.1 ht.le⟩, ?_⟩
    simp only [mem_union, mem_ball, not_or, not_lt]
    exact ⟨hfar s t 0 (by simpa using hh.le) (by linarith),
      hfar s t h (abs_of_pos hh).le (by linarith)⟩
  obtain ⟨s, t⟩ := p
  rcases lt_or_ge T t with h₁ | h₁
  · refine ⟨(s, T), houter s T hp.1.1 (abs_of_nonneg (by linarith)), fun w hw => ?_, fun z hz =>
      H.inverse_static_pos (q := ((s, T), z)) (t := t) hz (show R < T by linarith) (by linarith)⟩
    exact (H.static_pos ((s, T), w) t hw (show R < T by linarith) (by linarith)).2.symm
  rcases lt_or_ge t (-T) with h₂ | h₂
  · refine ⟨(s, -T), houter s (-T) hp.1.1 (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ T)]),
      fun w hw => ?_, fun z hz => H.inverse_static_neg (q := ((s, -T), z)) (t := t) hz
        (show -T < -R by linarith) (by linarith)⟩
    exact (H.static_neg ((s, -T), w) t hw (show -T < -R by linarith) (by linarith)).2.symm
  have hnear : ∀ c ∈ ({0, h} : Finset ℝ), dist ((s, t) : ℝ × ℝ) (0, c) < δ / 2 → ∃ p' ∈ K,
      (∀ w, (p', w) ∈ V → Φ ((s, t), w) = Φ (p', w)) ∧
        ∀ z, (p', z) ∈ W → ((s, t), z) ∈ W ∧ Ψ ((s, t), z) = Ψ (p', z) := fun c hc hlt => by
    have hc' : c = 0 ∨ c = h := by simpa using hc
    obtain ⟨hdeep, harcs⟩ := harc c hc
    have hlt1 := hdeep _ hp (hlt.le.trans (half_le_self hδ.le))
    obtain ⟨p', hp', hlow, hup, he⟩ := harcs _ (show (holoMap (cornerMap c) (s, t)).1 ∈ Icc (0:ℝ) 1
      from re_cornerMap_mem (c := c) (by simpa [Complex.equivRealProdCLM_symm_apply] using hp.1.1))
    have hlt2 := hdeep _ hp' hup
    have hmem : p' ∈ K := by
      have h1 := norm_snd_le (p' - ((0 : ℝ), c))
      rw [← dist_eq_norm, Prod.snd_sub, Real.norm_eq_abs] at h1
      have h2 : -(h / 2) ≤ p'.2 - c ∧ p'.2 - c ≤ h / 2 := abs_le.1 (h1.trans (hup.trans hδh))
      refine ⟨⟨hp'.1.1, ?_⟩, ?_⟩
      · rcases hc' with e | e <;> rw [e] at h2 <;> constructor <;> linarith [h2.1, h2.2]
      · simp only [mem_union, mem_ball, not_or, not_lt]
        have hsep : ∀ c₁ c₂ : ℝ, |c₁ - c₂| = h → dist p' (0, c₁) ≤ δ → δ / 2 ≤ dist p' (0, c₂) :=
          fun c₁ c₂ hd hle => by
            have := dist_triangle_left ((0 : ℝ), c₁) (0, c₂) p'
            rw [Prod.dist_eq (x := ((0 : ℝ), c₁)), dist_self, max_eq_right dist_nonneg,
              Real.dist_eq, hd] at this
            linarith
        rw [← Prod.mk_zero_zero]
        rcases hc' with e | e <;> rw [e] at hlow hup
        · exact ⟨hlow, hsep 0 h (by rw [zero_sub, abs_neg, abs_of_pos hh]) hup⟩
        · exact ⟨hsep h 0 (by rw [sub_zero, abs_of_pos hh]) hup, hlow⟩
    exact ⟨p', hmem,
      fun w hw => (H.static_puncture c hc (p', w) (s, t) hw hp' hp hlt2 hlt1 he).2.symm,
      fun z hz => H.inverse_static_puncture hc (q := (p', z)) hz hp' hp hlt2 hlt1 he⟩
  by_cases h₃ : ((s, t) : ℝ × ℝ) ∈ ball 0 (δ / 2)
  · exact hnear 0 (by simp) h₃
  by_cases h₄ : ((s, t) : ℝ × ℝ) ∈ ball ((0 : ℝ), h) (δ / 2)
  · exact hnear h (by simp) h₄
  exact ⟨(s, t), ⟨⟨hp.1.1, h₂, h₁⟩, by simp only [mem_union, not_or]; exact ⟨h₃, h₄⟩⟩,
    fun _ _ => rfl, fun _ hz => ⟨hz, rfl⟩⟩

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)}

/-- On the strip without the punctures and a closed ball inside the radius, close vectors have
close images. -/
theorem exists_dist_chart_le (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hr : r < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ rectangleStrip h, ∀ a ∈ closedBall (0 : Fin d → ℂ) r,
      ∀ b ∈ closedBall (0 : Fin d → ℂ) r, dist a b < δ → dist (Φ (p, a)) (Φ (p, b)) ≤ ε := by
  obtain ⟨K, hK, hKs, hrep⟩ := H.exists_representatives
  exact GLUA.exists_dist_le_of_representatives hK
    (fun q hq => H.subset_source ⟨hKs hq.1, closedBall_subset_ball hr hq.2⟩)
    H.contMDiffOn.continuousOn (fun p hp => (hrep p hp).imp fun _ a => ⟨a.1, a.2.1⟩) hε

/-- A point close to the image of a vector of a closed ball inside the radius lies in the target,
and its chart value is close to the vector. -/
theorem exists_dist_inverse_le (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hr : r < ρ) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∀ p ∈ rectangleStrip h, ∀ a ∈ closedBall (0 : Fin d → ℂ) r, ∀ z : X,
      dist z (Φ (p, a)) ≤ ε → (p, z) ∈ W ∧ dist (Ψ (p, z)) a ≤ m := by
  obtain ⟨K, hK, hKs, hrep⟩ := H.exists_representatives
  exact GLUA.exists_dist_inverse_le_of_representatives hK
    (fun q hq => H.subset_source ⟨hKs hq.1, closedBall_subset_ball hr hq.2⟩)
    H.contMDiffOn.continuousOn H.isOpen_target H.contMDiffOn_inverse.continuousOn H.left_inv
    hrep hm

end IsRectangleChart

end FloerAnalysis
