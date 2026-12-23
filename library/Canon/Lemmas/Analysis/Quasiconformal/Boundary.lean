import Canon.Lemmas.Analysis.Quasiconformal.BallExtension

/-!
# The boundary map of a quasiconformal self-map of a ball

The extension to the sphere of a quasiconformal self-map of a ball has eccentricity bounded by a
constant that depends only on the dimension and the bound almost everywhere in the ball.

## Main result

* `Quasiconformal.exists_boundary_distortion`
-/

open Set Metric Filter MeasureTheory Module Function
open scoped Topology ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E]

/-- An initial piece of a curve that starts in a ball, up to its first exit. -/
theorem exists_initial_piece {α : ℝ → E} (hα : ContinuousOn α (Icc 0 1)) {x₀ : E} {R : ℝ}
    (h0 : dist (α 0) x₀ < R) :
    ∃ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, dist (α s) x₀ ≤ R) ∧ (t = 1 ∨ dist (α t) x₀ = R) := by
  have hd : ContinuousOn (fun s => dist (α s) x₀) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (hα.prodMk continuousOn_const)
  set A := {s ∈ Icc (0 : ℝ) 1 | R ≤ dist (α s) x₀}
  rcases A.eq_empty_or_nonempty with hA | hA
  · refine ⟨1, right_mem_Icc.2 zero_le_one, fun s hs => ?_, Or.inl rfl⟩
    by_contra h
    exact (hA ▸ (show s ∈ A from ⟨hs, (not_le.1 h).le⟩) : s ∈ (∅ : Set ℝ))
  · have hAc : IsClosed A := isClosed_Icc.isClosed_le continuousOn_const hd
    set t := sInf A
    have hbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
    have htA : t ∈ A := hAc.csInf_mem hA hbdd
    have ht0 : 0 < t := htA.1.1.lt_of_ne fun h => h0.not_ge (h ▸ htA.2)
    have hlt : ∀ s ∈ Ico 0 t, dist (α s) x₀ < R := fun s hs => by
      by_contra h
      exact hs.2.not_ge (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans htA.1.2⟩, not_lt.1 h⟩)
    have hle : ∀ s ∈ Icc 0 t, dist (α s) x₀ ≤ R := fun s hs => by
      have hc : ContinuousOn (fun s => dist (α s) x₀) (Icc 0 t) :=
        hd.mono (Icc_subset_Icc le_rfl htA.1.2)
      rw [← closure_Ico ht0.ne] at hs hc
      exact le_on_closure (fun a ha => (hlt a ha).le) hc continuousOn_const hs
    exact ⟨t, htA.1, hle, Or.inr (le_antisymm (hle t (right_mem_Icc.2 htA.1.1)) htA.2)⟩

variable [InnerProductSpace ℝ E]

/-- Along the segment from a point of a ball towards the antipode of a boundary point the distance
to that boundary point does not decrease. -/
theorem dist_le_dist_lineMap_antipode {c p w : E} {r : ℝ} (hp : dist p c = r)
    (hw : dist w c ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    dist w p ≤ dist (AffineMap.lineMap w ((2 : ℝ) • c - p) t) p := by
  have hip : ⟪w - p, (2 : ℝ) • c - p - w⟫ = ‖p - c‖ ^ 2 - ‖w - c‖ ^ 2 := by
    rw [show w - p = (w - c) - (p - c) by abel,
      show (2 : ℝ) • c - p - w = -(p - c) - (w - c) by rw [two_smul]; abel]
    generalize w - c = a, p - c = b
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_comm a b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h0 : 0 ≤ ⟪w - p, (2 : ℝ) • c - p - w⟫ := by
    rw [hip, sub_nonneg, ← dist_eq_norm, ← dist_eq_norm, hp]
    exact pow_le_pow_left₀ dist_nonneg hw 2
  rw [dist_eq_norm, dist_eq_norm,
    show AffineMap.lineMap w ((2 : ℝ) • c - p) t - p = (w - p) + t • ((2 : ℝ) • c - p - w) by
      rw [AffineMap.lineMap_apply_module]; module]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq_real, inner_smul_right]
  nlinarith [mul_nonneg ht h0, sq_nonneg ‖t • ((2 : ℝ) • c - p - w)‖]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in
/-- **Boundary distortion.** If a quasiconformal self-map of a ball extends to a homeomorphism of
the closed ball, the eccentricity of the images of small spheres of the boundary sphere is bounded
in terms of the dimension and the bound almost everywhere alone. -/
theorem exists_boundary_distortion (hn : 2 ≤ finrank ℝ E) (K : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {f F G : E → E} {c : E} {r : ℝ}, IsEmbeddingOn f (ball c r) →
      (∀ᵐ x ∂μ, x ∈ ball c r → DistortionAt f K x) → f '' ball c r = ball c r →
      ContinuousOn F (closedBall c r) → ContinuousOn G (closedBall c r) → EqOn F f (ball c r) →
      MapsTo G (closedBall c r) (closedBall c r) → MapsTo F (sphere c r) (sphere c r) →
      (∀ x ∈ closedBall c r, G (F x) = x) → (∀ x ∈ closedBall c r, F (G x) = x) →
      ∀ x₀ ∈ sphere c r, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z, y ∈ sphere c r → z ∈ sphere c r →
        dist y x₀ = s → dist z x₀ = s → dist (F y) (F x₀) ≤ H * dist (F z) (F x₀) := by
  obtain ⟨H, hH, hsep⟩ := exists_separation_bound μ hn (θ := 1 / 4) (δ := 1 / 8) K
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨H, hH, fun {f F G c r} hf hfK him hF hG hFf hGm hFs hGF hFG x₀ hx₀ => ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) y z hy _ hys _
    rw [mem_sphere] at hy hx₀
    have h0 : r = 0 := le_antisymm hr (hx₀ ▸ dist_nonneg)
    rw [dist_eq_zero.1 (hy.trans h0), dist_eq_zero.1 (hx₀.trans h0), dist_self] at hys
    linarith
  set p := F x₀
  have hp : dist p c = r := mem_sphere.1 (hFs hx₀)
  set p' := (2 : ℝ) • c - p
  have hp' : dist p' c = r := by
    rw [← hp, dist_eq_norm, dist_eq_norm, ← norm_neg (p - c)]
    congr 1
    simp only [p', two_smul]
    abel
  have hp'c : p' ∈ closedBall c r := mem_closedBall.2 hp'.le
  set q := G p'
  have hqx : 0 < dist q x₀ := dist_pos.2 fun h => by
    have h1 : F q = p' := hFG _ hp'c
    rw [h] at h1
    have h2 : (2 : ℝ) • (c - p) = 0 := by
      have h3 : p' - p = 0 := sub_eq_zero.2 h1.symm
      rw [← h3]; simp only [p', two_smul]; abel
    rcases smul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · rw [sub_eq_zero.1 h3, dist_self] at hp; linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (half_pos hqx))] with s hs y z hy hz hys hzs
  obtain ⟨hs0, hs'⟩ := hs
  rw [lt_min_iff] at hs'
  set L := dist (F y) p
  set l := dist (F z) p
  have hl : 0 < l := dist_pos.2 fun h => by
    have h' := congrArg G h
    simp only [p, hGF z (sphere_subset_closedBall hz), hGF x₀ (sphere_subset_closedBall hx₀)] at h'
    rw [h', dist_self] at hzs; linarith
  -- points of the ball near the three boundary points
  have happrox : ∀ ε > 0, ∀ b ∈ sphere c r,
      ∃ a ∈ ball c r, dist a b < s / 4 ∧ dist (F a) (F b) < ε := by
    intro ε hε b hb
    obtain ⟨η, hη, hηF⟩ := Metric.continuousWithinAt_iff.1
      (hF b (sphere_subset_closedBall hb)) ε hε
    have hbc : b ∈ closure (ball c r) := by
      rw [closure_ball c hr.ne']; exact sphere_subset_closedBall hb
    obtain ⟨a, ha, had⟩ := Metric.mem_closure_iff.1 hbc (min η (s / 4)) (lt_min hη (by linarith))
    rw [dist_comm, lt_min_iff] at had
    exact ⟨a, ha, had.2, hηF (ball_subset_closedBall ha) had.1⟩
  refine le_of_forall_pos_lt_add fun e he => ?_
  set ε := e / (H + 2)
  have hε : 0 < ε := by positivity
  obtain ⟨a₀, ha₀, ha₀x, ha₀F⟩ := happrox ε hε x₀ hx₀
  obtain ⟨az, haz, hazz, hazF⟩ := happrox ε hε z hz
  obtain ⟨ay, hay, hayy, hayF⟩ := happrox ε hε y hy
  rw [hFf ha₀] at ha₀F
  rw [hFf haz] at hazF
  rw [hFf hay] at hayF
  have hfm : ∀ {a}, a ∈ ball c r → f a ∈ ball c r := fun ha => him ▸ mem_image_of_mem f ha
  have hGf : ∀ {a}, a ∈ ball c r → G (f a) = a := fun ha => by
    rw [← hFf ha]; exact hGF _ (ball_subset_closedBall ha)
  have hGball : ∀ {w}, w ∈ ball c r → G w ∈ ball c r ∧ f (G w) = w := fun {w} hw => by
    obtain ⟨a, ha, rfl⟩ := him.symm ▸ hw
    rw [hGf ha]; exact ⟨ha, rfl⟩
  -- the convex region
  set D := ball c r ∩ ball x₀ (3 * s)
  set c' := x₀ + (s / r) • (c - x₀)
  have hc'x : dist c' x₀ = s := by
    rw [mem_sphere, dist_comm, dist_eq_norm] at hx₀
    simp only [c', dist_self_add_left, norm_smul, Real.norm_eq_abs, hx₀, abs_of_pos (div_pos hs0 hr)]
    field_simp
  have hc'c : dist c' c = r - s := by
    rw [mem_sphere, dist_eq_norm] at hx₀
    rw [dist_eq_norm, show c' - c = (1 - s / r) • (x₀ - c) by simp only [c']; module, norm_smul,
      Real.norm_eq_abs, hx₀, abs_of_nonneg (by rw [sub_nonneg, div_le_one hr]; exact hs'.1.le)]
    field_simp
  have hin : ball c' (1 / 4 * (4 * s)) ⊆ D := fun w hw => by
    rw [mem_ball] at hw
    refine ⟨mem_ball.2 ?_, mem_ball.2 ?_⟩
    · linarith [dist_triangle w c' c]
    · linarith [dist_triangle w c' x₀]
  have hout : D ⊆ ball c' (4 * s) := fun w hw =>
    mem_ball.2 (by linarith [dist_triangle_right w c' x₀, mem_ball.1 hw.2])
  -- the continuum near the centre
  set γ : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) (f a₀) (f az))
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball c r := fun t ht =>
    (convex_ball c r).lineMap_mem (hfm ha₀) (hfm haz) ht
  have hα : ContinuousOn (G ∘ γ) (Icc 0 1) :=
    hG.comp hγ.continuousOn fun t ht => ball_subset_closedBall (hγball t ht)
  obtain ⟨t₁, ht₁, ht₁le, ht₁end⟩ := exists_initial_piece hα (x₀ := x₀) (R := 2 * s) (by
    simp only [γ, comp_apply, AffineMap.lineMap_apply_zero, hGf ha₀]; linarith)
  -- the continuum far from the centre
  set γ' : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) (f ay) p')
  have hγ' : Continuous γ' := AffineMap.lineMap_continuous
  have hγ'c : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ closedBall c r := fun t ht =>
    (convex_closedBall c r).lineMap_mem (ball_subset_closedBall (hfm hay)) hp'c ht
  have hβ : ContinuousOn (G ∘ γ') (Icc 0 1) := hG.comp hγ'.continuousOn hγ'c
  obtain ⟨t₂, ht₂, ht₂le, ht₂end⟩ := exists_initial_piece hβ (x₀ := x₀) (R := 2 * s) (by
    simp only [γ', comp_apply, AffineMap.lineMap_apply_zero, hGf hay]
    linarith [dist_triangle ay y x₀])
  have ht₂1 : t₂ < 1 := ht₂.2.lt_of_ne fun h => by
    have := ht₂le t₂ (right_mem_Icc.2 ht₂.1)
    simp only [h, γ', comp_apply, AffineMap.lineMap_apply_one] at this
    linarith [show dist (G p') x₀ = dist q x₀ from rfl]
  have ht₂d : dist ((G ∘ γ') t₂) x₀ = 2 * s := ht₂end.resolve_left ht₂1.ne
  have hγ'ball : ∀ t ∈ Icc 0 t₂, γ' t ∈ ball c r := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp only [γ', AffineMap.lineMap_apply_zero]; exact hfm hay
    rw [mem_ball, dist_eq_norm,
      show γ' t - c = (1 - t) • (f ay - c) + t • (p' - c) by
        simp only [γ', AffineMap.lineMap_apply_module]; module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show 0 < 1 - t by linarith [ht.2]), abs_of_pos h0, ← dist_eq_norm, ← dist_eq_norm,
      hp']
    nlinarith [mem_ball.1 (hfm hay), ht.2]
  have key := hsep (S := (G ∘ γ) '' Icc 0 t₁) (T := (G ∘ γ') '' Icc 0 t₂)
    (r := l + ε) (t := L - ε) (p := p) hf hfK (isOpen_ball.inter isOpen_ball)
    ((convex_ball c r).inter (convex_ball x₀ (3 * s))) inter_subset_left hin hout
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hGball (hγball t ⟨ht.1, ht.2.trans ht₁.2⟩)).1,
        mem_ball.2 (by linarith [ht₁le t ht])⟩)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hGball (hγ'ball t ht)).1, mem_ball.2 (by linarith [ht₂le t ht])⟩)
    (isPreconnected_Icc.image _ (hα.mono (Icc_subset_Icc le_rfl ht₁.2)))
    (isPreconnected_Icc.image _ (hβ.mono (Icc_subset_Icc le_rfl ht₂.2)))
    ⟨_, mem_image_of_mem _ (left_mem_Icc.2 ht₁.1), _, mem_image_of_mem _ (right_mem_Icc.2 ht₁.1), by
      simp only [comp_apply, γ, AffineMap.lineMap_apply_zero, hGf ha₀]
      rcases ht₁end with h | h
      · simp only [h, AffineMap.lineMap_apply_one, hGf haz]
        linarith [dist_triangle4_right a₀ az x₀ z, dist_triangle z az x₀, dist_triangle az a₀ x₀,
          dist_comm az a₀, dist_comm z az]
      · simp only [comp_apply, γ] at h
        linarith [dist_triangle_left (G (AffineMap.lineMap (f a₀) (f az) t₁)) x₀ a₀]⟩
    ⟨_, mem_image_of_mem _ (left_mem_Icc.2 ht₂.1), _, mem_image_of_mem _ (right_mem_Icc.2 ht₂.1), by
      simp only [comp_apply, γ'] at ht₂d
      simp only [comp_apply, γ', AffineMap.lineMap_apply_zero, hGf hay]
      linarith [dist_triangle_left (G (AffineMap.lineMap (f ay) p' t₂)) x₀ ay,
        dist_triangle ay y x₀]⟩
    (by positivity)
    (by
      rintro _ ⟨t, ht, rfl⟩
      simp only [comp_apply, (hGball (hγball t ⟨ht.1, ht.2.trans ht₁.2⟩)).2]
      refine mem_closedBall.1 ((convex_closedBall p (l + ε)).lineMap_mem
        (mem_closedBall.2 ?_) (mem_closedBall.2 ?_) ⟨ht.1, ht.2.trans ht₁.2⟩)
      · linarith
      · linarith [dist_triangle (f az) (F z) p, show dist (F z) p = l from rfl])
    (by
      rintro _ ⟨t, ht, rfl⟩
      simp only [comp_apply, (hGball (hγ'ball t ht)).2]
      refine le_trans ?_ (dist_le_dist_lineMap_antipode hp (mem_ball.1 (hfm hay)).le ht.1)
      linarith [dist_triangle (F y) (f ay) p, dist_comm (F y) (f ay), show dist (F y) p = L from rfl])
  have : ε * (H + 2) = e := div_mul_cancel₀ _ (by positivity)
  calc L < H * l + ε * (H + 1) := by linarith
    _ ≤ H * l + e := by linarith

end Quasiconformal
