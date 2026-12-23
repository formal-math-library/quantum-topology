/-
Derivative bounds of a section of a chart family and of fields along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.TR.DiscSection
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds

/-!
# A section along a disc with exponential ends

The section of a disc that is smooth up to the edges and converges exponentially has bounded
derivatives of all orders on the strip and decays exponentially at both ends.  A smooth field
that is independent of the time beyond some time, read along such a section, has bounded
derivatives of all orders and converges to its value at the zero section.

## Main results

* `FloerAnalysis.Transverse.exists_bounds_section`: the section.
* `FloerAnalysis.Transverse.hasUniformDerivBounds_comp_section`: fields along it.
* `FloerAnalysis.Transverse.convergesAtEnd_comp_section`: their limits.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Transverse

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Coordinates that vanish at the limit carry exponential convergence to bounded derivatives of
all orders and exponential decay of the value. -/
theorem exists_end_bounds {f : ℝ × ℝ → X} {y : X} (hf : ConvergesExponentially 𝓘(ℝ, E) f y)
    {Ψ : ℝ × X → V} {W : Set (ℝ × X)} (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hWy : ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ W) (hΨy : ∀ s ∈ Icc (0 : ℝ) 1, Ψ (s, y) = 0) :
    ∃ T C δ : ℝ, 0 < δ ∧ HasBoundedDerivs (fun p => Ψ (p.1, f p)) T ∧
      ∀ p ∈ halfStrip T, ‖Ψ (p.1, f p)‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨δ, hδ, R₀, hsrc, hfd, hdec⟩ := hf
  set e := extChartAt 𝓘(ℝ, E) y
  set g : ℝ × ℝ → E := fun q => e (f q)
  set c := e y
  set U : Set (ℝ × E) := {q | q.2 ∈ e.target ∧ (q.1, e.symm q.2) ∈ W}
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, e.symm q.2)) {q | q.2 ∈ e.target} :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm y).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq)
  have hU : IsOpen U := hsymm.continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target y).preimage continuous_snd) hW
  set G : ℝ × E → V := fun q => Ψ (q.1, e.symm q.2)
  have hG : ContDiffOn ℝ ∞ G U :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hsymm.mono fun q hq => hq.1) fun q hq => hq.2)
  have hy : e.symm c = y := e.left_inv (mem_extChartAt_source y)
  have hc : Icc (0 : ℝ) 1 ×ˢ {c} ⊆ U := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨e.map_source (mem_extChartAt_source y), by rw [hy]; exact hWy s hs⟩
  obtain ⟨a, b, -, hbo, hab, hcb, habU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hc
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.1 (hbo.mem_nhds (hcb rfl))
  have hsub : Icc (0 : ℝ) 1 ×ˢ ball c ρ ⊆ U := (prod_mono hab hρb).trans habU
  obtain ⟨hcomp, L, hL⟩ :=
    hasBoundedDerivs_comp_static (half_pos hρ).le (half_lt_self hρ) (hG.mono hsub)
  obtain ⟨C₀, hC₀⟩ := hdec 0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C₀| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul |C₀|).eventually_le_const (half_pos hρ))
  set T := max (max R₀ T₀) 0
  have hT : halfStrip T ⊆ halfStrip R₀ :=
    prod_mono Subset.rfl (Ici_subset_Ici.2 ((le_max_left _ _).trans (le_max_left _ _)))
  have hdist : ∀ p ∈ halfStrip T, ‖g p - c‖ ≤ |C₀| * Real.exp (-δ * p.2) := fun p hp => by
    have h := hC₀ p (hT hp)
    rw [norm_iteratedFDerivWithin_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hsmall : ∀ p ∈ halfStrip T, ‖g p - c‖ ≤ ρ / 2 := fun p hp => (hdist p hp).trans
    (hT₀ p.2 (((le_max_right _ _).trans (le_max_left _ _)).trans hp.2))
  have hgb : HasBoundedDerivs g T := by
    refine hasBoundedDerivs_mono (T := R₀) ((le_max_left _ _).trans (le_max_left _ _))
      ⟨hfd, fun n => ?_⟩
    obtain ⟨C, hC⟩ := hdec n
    refine ⟨|C| * Real.exp (|δ * R₀|) + ‖c‖, fun p hp => ?_⟩
    have hexp : Real.exp (-δ * p.2) ≤ Real.exp |δ * R₀| := Real.exp_le_exp.2 (by
      nlinarith [show R₀ ≤ p.2 from hp.2, neg_abs_le (δ * R₀), le_abs_self (δ * R₀)])
    have hb : ‖iteratedFDerivWithin ℝ n (fun q => g q - c) (halfStrip R₀) p‖ ≤
        |C| * Real.exp |δ * R₀| :=
      (hC p hp).trans (mul_le_mul (le_abs_self C) hexp (Real.exp_pos _).le (abs_nonneg C))
    rcases n with _ | n
    · rw [norm_iteratedFDerivWithin_zero] at hb ⊢
      calc ‖g p‖ = ‖(g p - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb le_rfl)
    · have hz : iteratedFDerivWithin ℝ (n + 1) (fun q => g q - c) (halfStrip R₀) p =
          iteratedFDerivWithin ℝ (n + 1) g (halfStrip R₀) p := by
        rw [show (fun q => g q - c) = g - fun _ => c from rfl,
          iteratedFDerivWithin_sub_apply ((hfd p hp).of_le (by exact_mod_cast le_top))
            contDiffWithinAt_const (uniqueDiffOn_halfStrip R₀) hp,
          iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero n)]
        simp
      rw [hz] at hb
      exact hb.trans (le_add_of_nonneg_right (norm_nonneg c))
  have heq : ∀ p ∈ halfStrip T, Ψ (p.1, f p) = G (p.1, g p) := fun p hp => by
    simp only [G, g, e.left_inv (hsrc (hT hp))]
  refine ⟨T, |L| * |C₀|, δ, hδ, hasBoundedDerivs_congr (hcomp hgb hsmall) heq, fun p hp => ?_⟩
  have h := hL p.1 hp.1 (g p) (hsmall p hp)
  rw [show G (p.1, c) = 0 by simp only [G, hy]; exact hΨy p.1 hp.1, sub_zero, ← heq p hp] at h
  refine h.trans ((mul_le_mul (le_abs_self L) (hdist p hp) (norm_nonneg _) (abs_nonneg L)).trans_eq
    (by ring))

end Coordinates

section Section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The section of a disc with exponential ends** has bounded derivatives of all orders and
decays exponentially at both ends. -/
theorem exists_bounds_section (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : TR.StripSections d p}
    (hξ : TR.IsSectionOf Φ ρ ξ u) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => CR.rep ξ) strip ∧
      ∃ δ > 0, ∃ C : ℝ, ∀ q ∈ strip, ‖CR.rep ξ q‖ ≤ C * Real.exp (-δ * |q.2|) := by
  set f := CR.rep ξ
  obtain ⟨hf, -⟩ := hξ.smooth_decay h hsm hends
  have hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W := fun q hq => (hξ.eq_inverse h hq).1
  have heq : ∀ q ∈ strip, f q = Ψ (q, stripForm u q) := fun q hq => (hξ.eq_inverse h hq).2.symm
  obtain ⟨T₁, C₁, δ₁, hδ₁, hb₁, hd₁⟩ := exists_end_bounds hends.2
    (h.isOpen_target.preimage (by fun_prop)) (GLUB.contMDiffOn_inverse_frozen h (R + 1))
    (fun s hs => (GLUB.inverse_end_pos h hs (lt_add_one R)).1)
    fun s hs => (GLUB.inverse_end_pos h hs (lt_add_one R)).2
  obtain ⟨T₂, C₂, δ₂, hδ₂, hb₂, hd₂⟩ := exists_end_bounds hends.1
    (h.isOpen_target.preimage (by fun_prop)) (GLUB.contMDiffOn_inverse_frozen h (-(R + 1)))
    (fun s hs => (GLUB.inverse_end_neg h hs (by linarith)).1)
    fun s hs => (GLUB.inverse_end_neg h hs (by linarith)).2
  set T := max (max T₁ T₂) (R + 1)
  have hR : 0 ≤ R := h.time_nonneg
  have he₁ : ∀ q ∈ halfStrip T, f q = Ψ ((q.1, R + 1), stripForm u q) := fun q hq => by
    have hqs := halfStrip_subset_strip T hq
    rw [heq q hqs]
    exact (GLUB.inverse_static_pos h (hnear q hqs)
      (show R < q.2 by linarith [(le_max_right _ _).trans (show T ≤ q.2 from hq.2)]) (lt_add_one R)).2.symm
  have he₂ : ∀ q ∈ halfStrip T, f (timeFlip q) =
      Ψ ((q.1, -(R + 1)), stripForm u (q.1, -q.2)) := fun q hq => by
    have hqs := timeFlip_mem_strip (halfStrip_subset_strip T hq)
    rw [heq _ hqs, timeFlip_apply]
    exact (GLUB.inverse_static_neg h (hnear (q.1, -q.2) ⟨hq.1, mem_univ _⟩)
      (show -q.2 < -R by linarith [(le_max_right _ _).trans (show T ≤ q.2 from hq.2)]) (by linarith)).2.symm
  refine ⟨hasUniformDerivBounds_strip_of_ends hf
    (hasBoundedDerivs_congr (hasBoundedDerivs_mono ((le_max_left _ _).trans (le_max_left _ _)) hb₁)
      he₁)
    (hasBoundedDerivs_congr (hasBoundedDerivs_mono ((le_max_right _ _).trans (le_max_left _ _)) hb₂)
      fun q hq => he₂ q hq), ?_⟩
  obtain ⟨r, -, hr⟩ := hξ.1
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, max (max |C₁| |C₂|) (r * Real.exp (δ * T)), fun q hq => ?_⟩
  have hweak : ∀ {c e : ℝ}, δ ≤ e → |c| ≤ max (max |C₁| |C₂|) (r * Real.exp (δ * T)) →
      c * Real.exp (-e * |q.2|) ≤
        max (max |C₁| |C₂|) (r * Real.exp (δ * T)) * Real.exp (-δ * |q.2|) := fun {c e} he hc =>
    mul_le_mul ((le_abs_self c).trans hc) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg q.2]))
      (Real.exp_pos _).le ((abs_nonneg c).trans hc)
  rcases le_or_gt |q.2| T with ht | ht
  · have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr q)
    calc ‖f q‖ ≤ r := hr q
      _ ≤ r * Real.exp (δ * T + -δ * |q.2|) :=
        le_mul_of_one_le_right hr0 (Real.one_le_exp (by nlinarith))
      _ = r * Real.exp (δ * T) * Real.exp (-δ * |q.2|) := by rw [mul_assoc, Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  rcases le_or_gt 0 q.2 with hs | hs
  · rw [abs_of_nonneg hs] at ht hweak ⊢
    rw [he₁ q ⟨hq.1, ht.le⟩]
    exact (hd₁ q ⟨hq.1, ((le_max_left _ _).trans (le_max_left _ _)).trans ht.le⟩).trans
      (hweak (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _)))
  · rw [abs_of_neg hs] at ht hweak ⊢
    have h2 := he₂ (timeFlip q) (by rw [timeFlip_apply]; exact ⟨hq.1, ht.le⟩)
    simp only [timeFlip_apply, neg_neg] at h2
    rw [h2]
    have h3 := hd₂ (q.1, -q.2) ⟨hq.1, ((le_max_right _ _).trans (le_max_left _ _)).trans ht.le⟩
    simp only [neg_neg] at h3
    exact h3.trans (hweak (min_le_right _ _) ((le_max_right _ _).trans (le_max_left _ _)))

end Section

section Fields

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {F : (ℝ × ℝ) × E → W} {f : ℝ × ℝ → E}
  {ρ r R : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A smooth field at a fixed time, as a field on an interval times a ball. -/
theorem contDiffOn_freeze (hF : ContDiffOn ℝ ∞ F (strip ×ˢ ball 0 ρ)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun a : ℝ × E => F ((a.1, t), a.2)) (Icc (0 : ℝ) 1 ×ˢ ball 0 ρ) :=
  hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
    fun _ ha => ⟨⟨ha.1, mem_univ _⟩, ha.2⟩

/-- **Fields along a section.**  A smooth field on the strip times a ball that does not depend on
the time beyond `R`, read along a map into a smaller ball with bounded derivatives of all orders,
has bounded derivatives of all orders. -/
theorem hasUniformDerivBounds_comp_section (hr : 0 ≤ r) (hrρ : r < ρ)
    (hF : ContDiffOn ℝ ∞ F (strip ×ˢ ball 0 ρ))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, ∀ v ∈ ball (0 : E) ρ, F ((s, t), v) = F ((s, R), v))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, ∀ v ∈ ball (0 : E) ρ, F ((s, t), v) = F ((s, -R), v))
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip)
    (hfr : ∀ q ∈ strip, ‖f q‖ ≤ r) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => fun q => F (q, f q)) strip := by
  have hball : ∀ q ∈ strip, f q ∈ ball (0 : E) ρ := fun q hq =>
    mem_ball_zero_iff.2 ((hfr q hq).trans_lt hrρ)
  obtain ⟨hp, -⟩ := hasBoundedDerivs_comp_static hr hrρ (contDiffOn_freeze hF R)
  obtain ⟨hn, -⟩ := hasBoundedDerivs_comp_static hr hrρ (contDiffOn_freeze hF (-R))
  have h₁ : HasBoundedDerivs f R := by simpa [endMap] using hasBoundedDerivs_end hf 1 R
  have h₂ : HasBoundedDerivs (f ∘ timeFlip) R := by
    simpa [endMap] using hasBoundedDerivs_end hf (-1) R
  refine hasUniformDerivBounds_strip_of_ends (T := R)
    (hF.comp (contDiffOn_id.prodMk ((hf.1 ()).of_le le_rfl)) fun q hq => ⟨hq, hball q hq⟩) ?_ ?_
  · refine hasBoundedDerivs_congr
      (hp h₁ fun q hq => by simpa using hfr q (halfStrip_subset_strip R hq)) fun q hq => ?_
    exact hpos q.1 hq.1 q.2 hq.2 _ (hball q (halfStrip_subset_strip R hq))
  · refine hasBoundedDerivs_congr (hn h₂ fun q hq => by
      simpa using hfr _ (timeFlip_mem_strip (halfStrip_subset_strip R hq))) fun q hq => ?_
    have hq' := timeFlip_mem_strip (halfStrip_subset_strip R hq)
    show F (timeFlip q, f (timeFlip q)) = F ((q.1, -R), f (timeFlip q))
    rw [timeFlip_apply] at hq' ⊢
    exact hneg q.1 hq.1 (-q.2) (neg_le_neg hq.2) _ (hball _ hq')

/-- At an end where a section decays exponentially, a map that agrees there with a smooth field of
`s` and the value of the section converges to the value of the field at the zero section. -/
theorem convergesAtEnd_comp_section {G : ℝ × E → W} {φ : ℝ × ℝ → W} (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ ball 0 ρ))
    (hf : HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip) {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ q ∈ strip, ‖f q‖ ≤ C * Real.exp (-δ * |q.2|)) (σ : ℤˣ) {T : ℝ}
    (hφ : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → ‖f q‖ < ρ → φ q = G (q.1, f q)) :
    ConvergesAtEnd φ (fun s => G (s, 0)) σ := by
  obtain ⟨hcomp, L, hL⟩ := hasBoundedDerivs_comp_static (half_pos hρ).le (half_lt_self hρ) hG
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul |C|).eventually_le_const (half_pos hρ))
  set T' := max T T₀
  have habs : ∀ q : ℝ × ℝ, ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := fun q => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have hsmall : ∀ q ∈ strip, T' ≤ ((σ : ℤ) : ℝ) * q.2 → ‖f q‖ ≤ ρ / 2 := fun q hq hqT =>
    ((hdec q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans
      (hT₀ _ ((le_max_right _ _).trans (hqT.trans (habs q))))
  have hend : ∀ q ∈ halfStrip T', T' ≤ ((σ : ℤ) : ℝ) * (endMap σ q).2 := fun q hq => by
    have h2 : T' ≤ q.2 := hq.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [endMap_apply] using h2
  have hval : ∀ q ∈ strip, T' ≤ ((σ : ℤ) : ℝ) * q.2 → φ q = G (q.1, f q) := fun q hq hqT =>
    hφ q hq ((le_max_left _ _).trans hqT) ((hsmall q hq hqT).trans_lt (half_lt_self hρ))
  refine convergesAtEnd_of_decay σ (T := T') (hasBoundedDerivs_congr (hcomp
      (hasBoundedDerivs_end hf σ T') fun q hq => by
        simpa using hsmall _ (endMap_mem_strip σ (halfStrip_subset_strip _ hq)) (hend q hq))
      fun q hq => ?_)
    (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, mem_ball_self hρ⟩)
    hδ (C := |L| * |C|) fun q hq hqT => ?_
  · show φ (endMap σ q) = G (q.1, f (endMap σ q))
    rw [hval _ (endMap_mem_strip σ (halfStrip_subset_strip _ hq)) (hend q hq)]
    simp [endMap_apply]
  · rw [hval q hq hqT]
    refine (hL q.1 hq.1 (f q) (by simpa using hsmall q hq hqT)).trans ?_
    rw [sub_zero, mul_assoc]
    exact mul_le_mul (le_abs_self L) ((hdec q hq).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (norm_nonneg _)
      (abs_nonneg L)

end Fields

end FloerAnalysis.Transverse
