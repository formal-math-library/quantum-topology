import Canon.Lemmas.Analysis.Quasiconformal.Interior

/-!
# Quasiconformal maps of a ball extend to the sphere

A quasiconformal self-map of an open ball and its inverse are uniformly continuous, so the map
extends to a homeomorphism of the closed ball.

## Main results

* `Quasiconformal.IsEmbeddingOn.uniformContinuousOn_inverseOn`
* `Quasiconformal.IsEmbeddingOn.exists_extension_closedBall`
-/

open Set Metric Filter MeasureTheory Module Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E]

/-- A uniformly continuous map on a set extends continuously to its closure. -/
theorem exists_continuousOn_closure [CompleteSpace E] {B : Set E} {f : E → E}
    (hf : UniformContinuousOn f B) :
    ∃ F : E → E, ContinuousOn F (closure B) ∧ EqOn F f B := by
  have hlim : ∀ x ∈ closure B, ∃ y, Tendsto f (𝓝[B] x) (𝓝 y) := fun x hx => by
    have : (𝓝[B] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hf ε hε
    refine ⟨f '' (B ∩ ball x (δ / 2)), image_mem_map
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hδ)))), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hfδ a ha.1 b hb.1
      (by linarith [dist_triangle_right a b x, mem_ball.1 ha.2, mem_ball.1 hb.2])
  refine ⟨extendFrom B f, continuousOn_extendFrom subset_rfl hlim, fun x hx => ?_⟩
  exact extendFrom_eq (subset_closure hx) (hf.continuousOn x hx)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {c : E} {r : ℝ}

include μ in
/-- The inverse of a quasiconformal self-map of a ball is uniformly continuous: a short segment of
the target and a fixed continuum far from it cannot both have preimages that are not small. -/
theorem IsEmbeddingOn.uniformContinuousOn_inverseOn (hn : 2 ≤ finrank ℝ E)
    (hf : IsEmbeddingOn f (ball c r)) (him : f '' ball c r = ball c r) :
    UniformContinuousOn (inverseOn f (ball c r)) (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.uniformContinuousOn_iff]
    exact fun ε hε => ⟨1, one_pos, fun a ha => absurd ha (by simp [ball_eq_empty.2 hr])⟩
  set g := inverseOn f (ball c r)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨H, hH⟩ := hf.exists_distortion
  have hg : ContinuousOn g (ball c r) := by
    have := hf.continuousOn_inverseOn; rwa [him] at this
  have hinv : ∀ w ∈ ball c r, g w ∈ ball c r ∧ f (g w) = w := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := him.symm ▸ hw
    rw [show g (f a) = a from hf.inverseOn_apply ha]
    exact ⟨ha, rfl⟩
  have hmaps : ∀ {A : Set E}, A ⊆ ball c r → g '' A ⊆ ball c r := by
    rintro A hA _ ⟨w, hw, rfl⟩
    exact (hinv w (hA hw)).1
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hG : ∀ σ : ℝ, |σ| = 1 → closedBall (c + (σ * (r / 2)) • e) (r / 8) ⊆ ball c r := fun σ hσ =>
    closedBall_subset_ball' (by
      simp only [dist_self_add_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, hσ, one_mul]
      rw [abs_of_pos (half_pos hr)]
      linarith)
  have hd0 : ∀ σ : ℝ, |σ| = 1 → 0 <
      dist (g (c + (σ * (r / 2)) • e)) (g (c + (σ * (r / 2)) • e + (r / 8) • e)) := fun σ hσ => by
    have h1 := hG σ hσ (mem_closedBall_self (by positivity))
    have h2 : c + (σ * (r / 2)) • e + (r / 8) • e ∈ ball c r := hG σ hσ (by
      simp [dist_eq_norm, norm_smul, he, abs_of_pos hr])
    refine dist_pos.2 fun h => ?_
    have h' := congrArg f h
    rw [(hinv _ h1).2, (hinv _ h2).2, left_eq_add, smul_eq_zero] at h'
    rcases h' with h' | h'
    · linarith
    · rw [h', norm_zero] at he; exact zero_ne_one he
  rw [Metric.uniformContinuousOn_iff]
  intro δ hδ
  set d := min δ (min (dist (g (c + ((1 : ℝ) * (r / 2)) • e))
    (g (c + ((1 : ℝ) * (r / 2)) • e + (r / 8) • e)))
    (dist (g (c + ((-1 : ℝ) * (r / 2)) • e)) (g (c + ((-1 : ℝ) * (r / 2)) • e + (r / 8) • e))))
  have hd : 0 < d := lt_min hδ (lt_min (hd0 1 (by norm_num)) (hd0 (-1) (by norm_num)))
  obtain ⟨M, hM, hsep⟩ :=
    exists_separation_bound μ hn (δ := d / r) H one_pos le_rfl (div_pos hd hr)
  refine ⟨3 * r / 8 / M, by positivity, fun w₁ hw₁ w₂ hw₂ hlt => ?_⟩
  by_contra! hcon
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · simp only [dist_self] at hcon; linarith
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, |σ| = 1 ∧ r / 2 ≤ dist (c + (σ * (r / 2)) • e) w₁ := by
    by_contra! hall
    have h1 := hall 1 (by norm_num)
    have h2 := hall (-1) (by norm_num)
    have h3 := dist_triangle_right (c + ((1 : ℝ) * (r / 2)) • e) (c + ((-1 : ℝ) * (r / 2)) • e) w₁
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, Real.norm_eq_abs,
      show (1 : ℝ) * (r / 2) - -1 * (r / 2) = r by ring, abs_of_pos hr] at h3
    linarith
  have hseg : segment ℝ w₁ w₂ ⊆ ball c r := (convex_ball c r).segment_subset hw₁ hw₂
  have hfar : ∀ b ∈ g '' closedBall (c + (σ * (r / 2)) • e) (r / 8), 3 * r / 8 ≤ dist (f b) w₁ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [(hinv y (hG σ hσ hy)).2]
    linarith [dist_triangle_left (c + (σ * (r / 2)) • e) w₁ y, mem_closedBall.1 hy]
  have key := hsep (T := g '' closedBall (c + (σ * (r / 2)) • e) (r / 8)) (r := dist w₁ w₂) hf
    (Eventually.of_forall hH) isOpen_ball (convex_ball c r) subset_rfl (by rw [one_mul]) subset_rfl
    (hmaps hseg) (hmaps (hG σ hσ))
    ((convex_segment w₁ w₂).isPreconnected.image g (hg.mono hseg))
    ((convex_closedBall _ _).isPreconnected.image g (hg.mono (hG σ hσ)))
    ⟨_, mem_image_of_mem g (left_mem_segment ℝ w₁ w₂), _,
      mem_image_of_mem g (right_mem_segment ℝ w₁ w₂), by
      rw [div_mul_cancel₀ _ hr.ne']; exact (min_le_left _ _).trans hcon⟩
    ⟨_, mem_image_of_mem g (mem_closedBall_self (by positivity)), _, mem_image_of_mem g
      (show c + (σ * (r / 2)) • e + (r / 8) • e ∈ _ by
        simp [dist_eq_norm, norm_smul, he, abs_of_pos hr]), by
      rw [div_mul_cancel₀ _ hr.ne']
      refine (min_le_right _ _).trans ?_
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _⟩
    (dist_pos.2 hne) (p := w₁) ?_ hfar
  · rw [lt_div_iff₀ (zero_lt_one.trans_le hM), mul_comm] at hlt
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    rw [(hinv y (hseg hy)).2]
    exact (convex_closedBall w₁ (dist w₁ w₂)).segment_subset (mem_closedBall_self dist_nonneg)
      (mem_closedBall'.2 le_rfl) hy

include μ in
/-- The extension of a quasiconformal self-map of a ball to the closed ball, with its inverse. -/
theorem IsEmbeddingOn.exists_extension_closedBall (hn : 2 ≤ finrank ℝ E) (hr : 0 < r)
    (hf : IsEmbeddingOn f (ball c r)) (him : f '' ball c r = ball c r) :
    ∃ F G : E → E, ContinuousOn F (closedBall c r) ∧ ContinuousOn G (closedBall c r) ∧
      EqOn F f (ball c r) ∧ MapsTo F (closedBall c r) (closedBall c r) ∧
      MapsTo G (closedBall c r) (closedBall c r) ∧ MapsTo F (sphere c r) (sphere c r) ∧
      (∀ x ∈ closedBall c r, G (F x) = x) ∧ ∀ x ∈ closedBall c r, F (G x) = x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set g := inverseOn f (ball c r)
  have hmaps : MapsTo g (ball c r) (ball c r) := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := him.symm ▸ hw
    rw [show g (f a) = a from hf.inverseOn_apply ha]
    exact ha
  have hgim : g '' ball c r = ball c r := by
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hmaps hw) fun a ha => ?_
    exact ⟨f a, him ▸ mem_image_of_mem f ha, hf.inverseOn_apply ha⟩
  have hfu : UniformContinuousOn f (ball c r) := by
    obtain ⟨H, hH⟩ := hf.exists_distortion
    obtain ⟨_, _, hinv⟩ := exists_inverse_isEmbeddingOn μ hn H
    obtain ⟨hg, -⟩ := hinv hf (Eventually.of_forall hH) isBounded_ball
    rw [him] at hg
    refine (hg.uniformContinuousOn_inverseOn μ hn hgim).congr fun a ha => ?_
    obtain ⟨w, hw, rfl⟩ := hgim.symm ▸ ha
    rw [show inverseOn g (ball c r) (g w) = w from hg.inverseOn_apply hw]
    obtain ⟨b, hb, rfl⟩ := him.symm ▸ hw
    rw [show g (f b) = b from hf.inverseOn_apply hb]
  obtain ⟨F, hF, hFf⟩ := exists_continuousOn_closure hfu
  obtain ⟨G, hG, hGg⟩ := exists_continuousOn_closure (hf.uniformContinuousOn_inverseOn μ hn him)
  rw [closure_ball c hr.ne'] at hF hG
  have hFm : MapsTo F (closedBall c r) (closedBall c r) := by
    have h := MapsTo.closure_of_continuousOn (s := ball c r) (t := ball c r)
      (fun a ha => show F a ∈ _ from (hFf ha).symm ▸ him ▸ mem_image_of_mem f ha)
      (by rwa [closure_ball c hr.ne'])
    rwa [closure_ball c hr.ne'] at h
  have hGm : MapsTo G (closedBall c r) (closedBall c r) := by
    have h := MapsTo.closure_of_continuousOn (s := ball c r) (t := ball c r)
      (fun a ha => show G a ∈ _ from (hGg ha).symm ▸ hmaps ha) (by rwa [closure_ball c hr.ne'])
    rwa [closure_ball c hr.ne'] at h
  have hext : ∀ {P Q : E → E}, ContinuousOn P (closedBall c r) → ContinuousOn Q (closedBall c r) →
      EqOn P Q (ball c r) → EqOn P Q (closedBall c r) := fun hP hQ h =>
    h.of_subset_closure hP hQ ball_subset_closedBall (closure_ball c hr.ne').ge
  have hGF : ∀ x ∈ closedBall c r, G (F x) = x := hext (hG.comp hF hFm) continuousOn_id fun a ha => by
    simp only [hFf ha, hGg (him ▸ mem_image_of_mem f ha)]
    exact hf.inverseOn_apply ha
  have hFG : ∀ x ∈ closedBall c r, F (G x) = x := hext (hF.comp hG hGm) continuousOn_id fun w hw => by
    obtain ⟨a, ha, rfl⟩ := him.symm ▸ hw
    have hga : g (f a) = a := hf.inverseOn_apply ha
    simp only [hGg (him ▸ mem_image_of_mem f ha)]
    rw [show inverseOn f (ball c r) (f a) = a from hga, hFf ha]
  refine ⟨F, G, hF, hG, hFf, hFm, hGm, fun x hx => ?_, hGF, hFG⟩
  have hxc := sphere_subset_closedBall hx
  refine le_antisymm (mem_closedBall.1 (hFm hxc)) (not_lt.1 fun hlt => ?_)
  have h1 : F x ∈ ball c r := hlt
  have h2 : G (F x) ∈ ball c r := (hGg h1).symm ▸ hmaps h1
  rw [hGF x hxc, mem_ball, mem_sphere.1 hx] at h2
  exact lt_irrefl _ h2

end Quasiconformal
