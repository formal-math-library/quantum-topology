/-
The handedness of a corner of a transverse system read from a local sign.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# The handedness of a corner

A map of the plane into an oriented surface, negative near a crossing and taking the two axes to
the two families of circles, the vertical one to alpha, takes the quadrant west of the alpha axis
and above the beta axis to a quadrant of odd number in a positive crossing chart.  A transverse
system is transverse for the opposite orientation as well.

## Main results

* `FloerAnalysis.BDC.parity_eq_true_of_hasLocalSign`: the handedness.
* `FloerAnalysis.BDC.isTransverse_neg`: the opposite orientation.
-/

noncomputable section

open Set Filter Metric Module
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.BDC

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}

/-- A positive chart followed by the reflection of the second axis is positive for the opposite
orientation. -/
theorem isPositiveChart_reverseAxis {c : OpenPartialHomeomorph S E2} (hc : IsPositiveChart o c) :
    IsPositiveChart (-o) (c.transHomeomorph (reverseAxis (1 : Fin 2)).toHomeomorph) := by
  set R : E2 ≃L[ℝ] E2 := reverseAxis 1
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, fun z hz => ?_⟩
  · exact R.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc.1).mono fun z hz => by simpa using hz)
  · refine (contMDiffOn_symm_of_mem_maximalAtlas hc.1).comp R.symm.contDiff.contMDiff.contMDiffOn
      fun z hz => ?_
    simpa using hz
  replace hz : z ∈ c.source := by simpa using hz
  have hd : differential (𝓡 2) (𝓡 2) (c.transHomeomorph R.toHomeomorph) z =
      (R : E2 →L[ℝ] E2).comp (differential (𝓡 2) (𝓡 2) c z) := by
    have h := mfderiv_comp z (f := c) (g := R) R.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hc.1 hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, R.fderiv] at h
    exact h
  have hR : PreservesOrientation (R : E2 →L[ℝ] E2).toLinearMap (euclideanOrientation 2)
      (-euclideanOrientation 2) := by
    refine (preservesOrientation_or_neg R.bijective _ _).resolve_left fun h => ?_
    have h1 : LinearMap.det (R : E2 →L[ℝ] E2).toLinearMap = -1 := det_reverseAxis 1
    have h2 := (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).1 h
    linarith [lt_of_lt_of_eq h2 h1]
  rw [hd, ManifoldOrientation.neg_orient]
  have h := (hc.2 z hz).comp hR
  rw [← preservesOrientation_neg_iff] at h
  rwa [show -(-(euclideanOrientation 2)) = euclideanOrientation 2 from
    neg_neg (euclideanOrientation 2)] at h

/-- A transverse system is transverse for the opposite orientation. -/
theorem isTransverse_neg (h : H.IsTransverse o) : H.IsTransverse (-o) := fun p hp => by
  obtain ⟨c⟩ := h p hp
  refine ⟨⟨c.chart.transHomeomorph (reverseAxis (1 : Fin 2)).toHomeomorph,
    isPositiveChart_reverseAxis c.isPositive, by simpa using c.mem_source,
    by simp [c.apply_eq_zero], by simp [c.target_eq], fun z hz => ?_, fun z hz => ?_⟩⟩
  · simpa [reverseAxis_apply] using c.alpha_iff z (by simpa using hz)
  · simpa [reverseAxis_apply] using c.beta_iff z (by simpa using hz)

/-- A positive chart after a map with sign `-1` does not have local degree one. -/
theorem not_isOrientationPreservingAt_of_hasLocalSign {c : OpenPartialHomeomorph S E2}
    (hc : IsPositiveChart o c) {f : E2 → S} {U : Set E2} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hi : InjOn f U) {y : E2} (hy : y ∈ U) (hyc : f y ∈ c.source)
    (h : (Manifold.Orientation.ofOther o).HasLocalSign f y (-1)) :
    ¬ _root_.IsOrientationPreservingAt (c ∘ f) y := by
  have hpres : (Manifold.Orientation.ofOther o).PreservesAt (Manifold.Orientation.euclidean 2) c
      (f y) := by
    rw [Manifold.Orientation.preservesAt_iff_other,
      ← Manifold.Orientation.toOther_orient (Manifold.Orientation.euclidean 2),
      Manifold.Orientation.toOther_euclidean, Manifold.Orientation.ofOther_toFun]
    exact hc.2 _ hyc
  obtain ⟨A, hA, hop⟩ :=
    h.comp_preservesAt hU hf hi hy (isLocalDiffeomorphAt_of_mem_maximalAtlas hc.1 hyc) hpres
  have hAn : _root_.Orientation.map (Fin (finrank ℝ E2)) A
      ((Manifold.Orientation.euclidean 2).toFun y) =
        -(Manifold.Orientation.euclidean 2).toFun y := hA.elim (fun e => absurd e.1 (by norm_num))
          And.right
  have hdet : LinearMap.det A.toLinearMap < 0 :=
    (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).1 hAn
  obtain ⟨W, hWU, hW, hyW, hWc⟩ : ∃ W, W ⊆ U ∧ IsOpen W ∧ y ∈ W ∧ MapsTo f W c.source :=
    ⟨U ∩ f ⁻¹' c.source, inter_subset_left, hf.isOpen_inter_preimage hU c.open_source, ⟨hy, hyc⟩,
      fun z hz => hz.2⟩
  intro hop'
  refine LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hW
    (c.continuousOn.comp (hf.mono hWU) hWc) ((c.injOn.comp (hi.mono hWU) hWc)) hyW
    A.symm.toContinuousLinearEquiv ?_ hop' ?_
  · change LinearMap.det A.symm.toLinearMap < 0
    rw [LinearEquiv.det_coe_symm]
    exact inv_lt_zero.2 hdet
  · exact hop.congr (Eventually.of_forall fun z => by simp [chartAt_self_eq])

/-- The sign of a continuous nonvanishing function on a preconnected set. -/
private theorem exists_sign_on {g : E2 → ℝ} {A : Set E2} (hA : IsPreconnected A)
    (hg : ContinuousOn g A) (h0 : ∀ u ∈ A, g u ≠ 0) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ u ∈ A, 0 < a * g u := by
  by_cases h : ∃ u ∈ A, 0 < g u
  · obtain ⟨v, hv, hgv⟩ := h
    refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
    rw [one_mul]
    by_contra! hgu
    obtain ⟨w, hw, hw0⟩ := hA.intermediate_value hu hv hg ⟨hgu, hgv.le⟩
    exact h0 w hw hw0
  · push Not at h
    refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
    rw [neg_one_mul, neg_pos]
    exact (h u hu).lt_of_ne (h0 u hu)

private theorem exists_apply_lt (y : E2) (l : Fin 2) {δ : ℝ} (hδ : 0 < δ) (a : ℝ)
    (ha : a = 1 ∨ a = -1) : ∃ u ∈ ball y δ, 0 < a * (u l - y l) := by
  refine ⟨y + EuclideanSpace.single l (a * (δ / 2)), ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_mul]
    rcases ha with rfl | rfl <;> simp [abs_of_pos, hδ]
  · rcases ha with rfl | rfl <;> simp <;> linarith

/-- A coordinate of an open map, zero only on a line through the point, changes its sign there. -/
private theorem exists_sign_coordinate {h : E2 → E2} {y : E2} {δ : ℝ}
    (hc : ContinuousOn h (ball y δ)) (hopen : IsOpen (h '' ball y δ)) (hδ : 0 < δ) (h0 : h y = 0)
    (l l' : Fin 2) (hz : ∀ u ∈ ball y δ, h u l = 0 ↔ u l' = y l') :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ u ∈ ball y δ, u l' ≠ y l' →
      0 < a * h u l * (u l' - y l') := by
  have hg : ∀ B : Set E2, B ⊆ ball y δ → ContinuousOn (fun u => h u l) B := fun B hB =>
    (PiLp.continuous_apply 2 _ l).comp_continuousOn (hc.mono hB)
  have half : ∀ a : ℝ, (a = 1 ∨ a = -1) → ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      ∀ u ∈ ball y δ, 0 < a * (u l' - y l') → 0 < b * h u l := fun a ha => by
    have hconv : Convex ℝ (ball y δ ∩ {u : E2 | 0 < a * (u l' - y l')}) := by
      refine (convex_ball _ _).inter fun p hp q hq s t hs ht hst => ?_
      show 0 < a * ((s • p + t • q) l' - y l')
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [show a * (s * p l' + t * q l' - y l') =
        s * (a * (p l' - y l')) + t * (a * (q l' - y l')) by
          linear_combination (a * y l') * hst]
      rcases hs.lt_or_eq with hs' | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos hs' hp) (mul_nonneg ht hq.le)
      · simp only [zero_add] at hst
        subst hst
        simpa using hq
    obtain ⟨b, hb, hb'⟩ := exists_sign_on hconv.isPreconnected (hg _ inter_subset_left)
      fun u hu e => by
        have hu2 : 0 < a * (u l' - y l') := hu.2
        rw [(hz u hu.1).1 e, sub_self, mul_zero] at hu2
        exact lt_irrefl _ hu2
    exact ⟨b, hb, fun u hu h => hb' u ⟨hu, h⟩⟩
  obtain ⟨b, hb, hplus⟩ := half 1 (Or.inl rfl)
  obtain ⟨b', hb', hminus⟩ := half (-1) (Or.inr rfl)
  have hne : b' = -b := by
    suffices b' ≠ b by rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    rintro rfl
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.1 hopen 0 (h0 ▸ mem_image_of_mem h (mem_ball_self hδ))
    obtain ⟨v, hv, hv'⟩ := exists_apply_lt 0 l hε (-b') (by rcases hb with rfl | rfl <;> simp)
    obtain ⟨u, hu, rfl⟩ := hsub hv
    rw [PiLp.zero_apply, sub_zero, neg_mul, neg_pos] at hv'
    rcases lt_trichotomy (u l') (y l') with e | e | e
    · linarith [hminus u hu (by linarith)]
    · rw [(hz u hu).2 e, mul_zero] at hv'
      exact lt_irrefl _ hv'
    · linarith [hplus u hu (by linarith)]
  refine ⟨b, hb, fun u hu hne' => ?_⟩
  rcases lt_or_gt_of_ne hne' with e | e
  · have := hminus u hu (by linarith)
    rw [hne] at this
    nlinarith
  · have := hplus u hu (by linarith)
    nlinarith

/-- The swap of the axes with signs. -/
private def swapAxes (a b : ℝ) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[b * u 1, a * u 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r u => by ext i; fin_cases i <;> simp <;> ring }

private theorem swapAxes_apply (a b : ℝ) (u : E2) :
    swapAxes a b u 0 = b * u 1 ∧ swapAxes a b u 1 = a * u 0 := by
  simp [swapAxes]

private theorem det_swapAxes (a b : ℝ) : (swapAxes a b).det = -(a * b) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, swapAxes_apply]
  ring

/-- **The handedness of a corner.**  A map with local sign `-1`, taking the vertical axis to the
alpha circles and the horizontal one to the beta circles, takes the quadrant west and above to an
odd quadrant. -/
theorem parity_eq_true_of_hasLocalSign [T2Space S] (F : H.CurveFrame o) {f : E2 → S} {U : Set E2}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) {y : E2} (hy : y ∈ U) {d : H.Dart}
    (hd : (d.1 : S) = f y) (hα : ∀ u ∈ U, f u ∈ H.alphaUnion ↔ u 0 = y 0)
    (hβ : ∀ u ∈ U, f u ∈ H.betaUnion ↔ u 1 = y 1)
    (hreg : ∀ u ∈ U, f u ∈ H.regionSet (dartRegion F.isTransverse d) → u 0 < y 0 ∧ y 1 < u 1)
    (hs : (Manifold.Orientation.ofOther o).HasLocalSign f y (-1)) :
    F.toSquareMap.parity d = true := by
  set c := dartChart F.isTransverse d.1 with hcdef
  have hyc : f y ∈ c.chart.source := hd ▸ c.mem_source
  set h : E2 → E2 := c.chart ∘ f
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hf.isOpen_inter_preimage hU c.chart.open_source) y
    ⟨hy, hyc⟩
  have hc : ContinuousOn h (ball y δ) :=
    c.chart.continuousOn.comp (hf.mono fun u hu => (hball hu).1) fun u hu => (hball hu).2
  have hinj : InjOn h (ball y δ) :=
    c.chart.injOn.comp (hi.mono fun u hu => (hball hu).1) fun u hu => (hball hu).2
  have hopen : IsOpen (h '' ball y δ) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball hc hinj
  have h0 : h y = 0 := by
    show c.chart (f y) = 0
    rw [← hd]
    exact c.apply_eq_zero
  have hz1 : ∀ u ∈ ball y δ, h u 1 = 0 ↔ u 0 = y 0 := fun u hu =>
    (c.alpha_iff _ (hball hu).2).symm.trans (hα u (hball hu).1)
  have hz0 : ∀ u ∈ ball y δ, h u 0 = 0 ↔ u 1 = y 1 := fun u hu =>
    (c.beta_iff _ (hball hu).2).symm.trans (hβ u (hball hu).1)
  obtain ⟨a, ha, hha⟩ := exists_sign_coordinate hc hopen hδ h0 1 0 hz1
  obtain ⟨b, hb, hhb⟩ := exists_sign_coordinate hc hopen hδ h0 0 1 hz0
  -- otherwise the chart after the map has local degree one
  have hab : 0 < a * b := by
    by_contra hab
    have hdet : 0 < (swapAxes a b).det := by
      rw [det_swapAxes]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hab <;> norm_num
    refine not_isOrientationPreservingAt_of_hasLocalSign c.isPositive hU hf hi hy hyc hs
      (((swapAxes a b).isOrientationPreservingAt_of_det_pos hdet y).of_segment_ne_zero ?_ ?_)
    · filter_upwards [ball_mem_nhds y hδ, isOpen_ball.eventually_mem (mem_ball_self hδ)]
        with u hu _
      exact hc.continuousAt (isOpen_ball.mem_nhds hu)
    · filter_upwards [ball_mem_nhds y hδ] with u hu hne t ht e
      rw [← map_sub, show (c.chart ∘ f) y = 0 from h0, sub_zero] at e
      have e0 := congrFun (congrArg WithLp.ofLp e) 0
      have e1 := congrFun (congrArg WithLp.ofLp e) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply,
        (swapAxes_apply a b _).1, (swapAxes_apply a b _).2] at e0 e1
      have key : ∀ (s x w : ℝ), (s = 1 ∨ s = -1) → (w ≠ 0 → 0 < s * x * w) → (w = 0 → x = 0) →
          (1 - t) * (s * w) + t * x = 0 → w = 0 := fun s x w hs' hpos _ he => by
        by_contra hw
        have h1 := hpos hw
        have h2 : ((1 - t) * (s * w) + t * x) * (s * w) = 0 := by rw [he, zero_mul]
        have hw2 : 0 < w * w := mul_self_pos.2 hw
        rcases ht.1.eq_or_lt with rfl | ht'
        · rcases hs' with rfl | rfl <;> nlinarith
        · have h3 := mul_pos ht' h1
          have h4 := mul_nonneg (sub_nonneg.2 ht.2) hw2.le
          rcases hs' with rfl | rfl <;> nlinarith
      refine hne (PiLp.ext fun i => ?_)
      fin_cases i
      · exact sub_eq_zero.1 (key a (h u 1) _ ha
          (fun w => hha u hu fun e' => w (sub_eq_zero.2 e'))
          (fun w => (hz1 u hu).2 (sub_eq_zero.1 w)) e1)
      · exact sub_eq_zero.1 (key b (h u 0) _ hb
          (fun w => hhb u hu fun e' => w (sub_eq_zero.2 e'))
          (fun w => (hz0 u hu).2 (sub_eq_zero.1 w)) e0)
  -- a point of the quadrant
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen 0 (h0 ▸ mem_image_of_mem h (mem_ball_self hδ))
  set v : E2 := (ε / 4) • quadrant d.2
  have hv : v ∈ ball (0 : E2) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hq : ‖quadrant d.2‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
      generalize d.2 = q
      fin_cases q <;> norm_num [quadrant]
    nlinarith
  have hvq : v ∈ openQuadrant d.2 := by
    constructor <;> simp only [v, PiLp.smul_apply, smul_eq_mul] <;> generalize d.2 = q <;>
      fin_cases q <;> simp [quadrant] <;> linarith
  obtain ⟨u, hu, huv⟩ := hsub hv
  have huq : c.chart (f u) ∈ openQuadrant d.2 := by
    show h u ∈ _
    rw [huv]
    exact hvq
  obtain ⟨hu0, hu1⟩ := hreg u (hball hu).1
    (mem_regionSet_dartRegion F.isTransverse d (hball hu).2 huq)
  have h1 := hha u hu hu0.ne
  have h2 := hhb u hu hu1.ne'
  have hneg : h u 0 * h u 1 < 0 := by
    have : a * h u 1 < 0 := by nlinarith
    have : 0 < b * h u 0 := by nlinarith
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> nlinarith
  show decide (d.2.val % 2 = 1) = true
  rw [decide_eq_true_iff]
  rw [huv] at hneg
  simp only [v, PiLp.smul_apply, smul_eq_mul] at hneg
  revert hneg
  generalize d.2 = q
  intro hneg
  fin_cases q <;> simp [quadrant] at hneg ⊢ <;> nlinarith

end FloerAnalysis.BDC

end
