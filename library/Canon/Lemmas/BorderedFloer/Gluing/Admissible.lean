/-
Admissibility of a glued diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram
import Canon.Lemmas.BorderedFloer.Gluing.Restrict

/-!
# The glued diagram is admissible

A non-negative periodic domain of the glued diagram restricts to non-negative periodic domains of
the two diagrams.  If the first diagram is admissible its part vanishes, so the domain vanishes in
the neck, the part of the second vanishes near the puncture, and provincial admissibility of the
second kills the rest.

## Main results

* `BorderedFloer.Gluing.isAdmissible_gluedDiagram`: the admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- In the neck a point off the lower circles moves off both families to the radius `1/2`. -/
theorem exists_neck_path {r θ : ℝ} (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2))
    (hθ : θ ∈ Ioc (-(2 * π)) 0)
    (h : neckAt H₁ H₂ r θ ∉ circleSet (lowerCircle H₁ H₂)) :
    ∃ θ', neckAt H₁ H₂ (1 / 2) θ' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ (neckAt H₁ H₂ r θ) := by
  have hoff : ∀ q, θ ≠ neckAngle H₁ H₂ q r := fun q hq => h (mem_iUnion.2
    ⟨.inr (W.reverse.matching q), (range_gluedArcCircle H₁ H₂ _).symm ▸
      (Or.inr ⟨q, rfl, r, hr, hq ▸ rfl⟩ : neckAt H₁ H₂ r θ ∈ gluedArc H₁ H₂ _)⟩)
  obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle H₁ H₂ q).continuous)
    (neckAngle_mem H₁ H₂) (neckAngle_strictAnti H₁ H₂) hθ hoff
  set Q := (fun s => neckAt H₁ H₂ s (f s)) '' Icc r (1 / 2)
  refine ⟨f (1 / 2), (isPreconnected_Icc.image _ ((continuousOn_neckAt H₁ H₂ hf).mono fun s hs =>
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩)).subset_connectedComponentIn
      ⟨r, left_mem_Icc.2 hr.2, by simp only [hfr]⟩ ?_ ⟨1 / 2, right_mem_Icc.2 hr.2, rfl⟩⟩
  rintro _ ⟨s, hs, rfl⟩ hmem
  have hs' : s ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩
  rcases hmem with hL | hU
  · rcases (hr.1.trans hs.1).eq_or_lt with h8 | h8
    · have hrs : r = s := le_antisymm hs.1 (h8 ▸ hr.1)
      subst hrs
      exact h (hfr ▸ hL)
    · exact neckAt_notMem_lower H₁ H₂ ⟨h8, hs.2⟩ (hfs s).1 (hfs s).2 hL
  · obtain ⟨j, hj⟩ := mem_iUnion.1
      ((left_mem_upper_iff H₁ H₂ (neckAt_mem H₁ H₂ hs')).1 hU)
    exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj (H₁.endChart.map_target
      (mem_endChart_target H₁ ((norm_neckAt (by linarith [hs'.1])).trans_lt hs'.2)))

/-- The direction of the basepoints is off both families all along the neck. -/
theorem neckAt_zero_notMem {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    neckAt H₁ H₂ r 0 ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) := by
  intro h
  have hrb : (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((norm_neckAt (by linarith [hr.1])).trans_lt hr.2)
  have hzero : (0 : ℝ) ∈ Ioc (-(2 * π)) 0 := ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
  rcases h with hL' | hU'
  · by_cases h12 : r ∈ Ioc (1 / 8 : ℝ) (1 / 2)
    · exact neckAt_notMem_lower H₁ H₂ h12 hzero
        (fun q => (neckAngle_mem H₁ H₂ q r).2.ne') hL'
    -- outside that interval the direction is a ray off the arcs of one of the diagrams
    have hray : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
        (s : ℝ), s ∈ Ico (1 / 2 : ℝ) 1 → H.endChart.symm (s : ℂ) ∉ H.alphaSet ∧
          H.endChart.symm (s : ℂ) ∉ H.endChart.symm '' ball 0 (1 / 2) := by
      intro m Z H s hs
      have hsb : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
        exact hs.2
      refine ⟨fun hA => ?_, fun ⟨w, hw, hwe⟩ => ?_⟩
      · have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hs.1])
        obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H hsb hne).1 (.inl hA)
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])] at hq
        refine (H.angle_spec.2 q).2.ne (eq_of_exp_eq' (Ioo_subset_Ioc_self (H.angle_spec.2 q))
          hzero ?_)
        have h1 := mul_left_cancel₀ hne ((mul_one _).trans hq).symm
        simpa using h1
      · rw [mem_ball_zero_iff] at hw
        rw [H.endChart.symm.injOn (mem_endChart_target H (hw.trans (by norm_num)))
          (mem_endChart_target H (mem_ball_zero_iff.1 hsb)) hwe, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.1])] at hw
        linarith [hs.1]
    rcases not_and_or.1 h12 with h8 | h2
    · rw [not_lt] at h8
      rw [neckAt, left_symm_eq_right H₁ H₂ (by simp; rw [abs_of_pos] <;> linarith [hr.1])
        (by simp; rw [abs_of_pos] <;> linarith [hr.1])] at hL'
      have hs : 1 / (16 * r) ∈ Ico (1 / 2 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ (by linarith [hr.1])]; linarith
        · rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
      obtain ⟨ha, hout⟩ := hray H₂ _ hs
      rw [show 1 / (16 * ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) =
        ((1 / (16 * r) : ℝ) : ℂ) by simp] at hL'
      exact ha ((right_mem_lower_iff H₁ H₂ hout).1 hL')
    · rw [not_le] at h2
      obtain ⟨ha, hout⟩ := hray H₁ r ⟨h2.le, hr.2⟩
      rw [neckAt, show (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = (r : ℂ) by simp]
        at hL'
      exact ha ((left_mem_lower_iff H₁ H₂ hout).1 hL')
  · obtain ⟨j, hj⟩ := mem_iUnion.1
      ((left_mem_upper_iff H₁ H₂ (neckAt_mem H₁ H₂ hr)).1 hU')
    exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj
      (H₁.endChart.map_target (mem_endChart_target H₁ (mem_ball_zero_iff.1 hrb)))

/-- The direction of the basepoints lies in the region of the basepoint. -/
theorem neckAt_zero_mem_component {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    neckAt H₁ H₂ r 0 ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ (gluedBasepoint H₁ H₂) :=
  (isPreconnected_Ioo.image _ (continuousOn_neckAt H₁ H₂ continuous_const)).subset_connectedComponentIn
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
    (fun _ ⟨_, hs, hse⟩ => hse ▸ neckAt_zero_notMem H₁ H₂ hs) ⟨r, hr, rfl⟩

/-- The direction of the basepoint of the second diagram, in the coordinate of the first. -/
theorem right_real_eq_neckAt {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    right H₁ H₂ (H₂.endChart.symm (r : ℂ)) = neckAt H₁ H₂ (1 / (16 * r)) 0 := by
  have hs : 1 / (16 * r) ∈ Ioo (1 / 16 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
    · rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
  rw [neckAt, left_symm_eq_right H₁ H₂
    ((norm_neckAt (by linarith [hs.1])).symm ▸ hs.1)
    ((norm_neckAt (by linarith [hs.1])).symm ▸ hs.2)]
  congr 2
  have : r ≠ 0 := by linarith [hr.1]
  simp
  field_simp

/-- **The glued diagram is admissible** when the first diagram is admissible and the second
provincially admissible. -/
theorem isAdmissible_gluedDiagram (hd : 0 < H₁.genus + H₂.genus) (h₁ : H₁.IsAdmissible)
    (h₂ : H₂.IsProvinciallyAdmissible) : (gluedDiagram H₁ H₂ hd).IsAdmissible := by
  set L := circleSet (lowerCircle H₁ H₂) with hLdef
  set U := circleSet (upperCircle H₁ H₂) with hUdef
  suffices ∀ P : GluedSurface H₁ H₂ → ℤ,
      IsPeriodicDomain univ L U (range fun _ : Fin 1 => gluedBasepoint H₁ H₂) P →
      (∀ p ∈ univ \ (L ∪ U), 0 ≤ P p) → ∀ p ∈ univ \ (L ∪ U), P p = 0 by
    have hl : circleSet (gluedDiagram H₁ H₂ hd).lower = L :=
      circleSet_comp _ (lowerIndex H₁ H₂)
    have hu : circleSet (gluedDiagram H₁ H₂ hd).upper = U :=
      circleSet_comp _ (upperIndex H₁ H₂)
    intro φ hφ hpos
    rw [hl, hu] at hφ hpos ⊢
    exact this φ hφ hpos
  intro P hP hpos
  have hconst : ∀ p ∉ L ∪ U, ∀ p' ∈ connectedComponentIn (L ∪ U)ᶜ p, P p' = P p :=
    fun p hp p' hp' => hP.1 p ⟨mem_univ _, hp⟩ p' (compl_eq_univ_sdiff (L ∪ U) ▸ hp')
  have hd₁ : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), x ∈ (left H₁ H₂).source :=
    fun _ hx => mem_piece H₁ H₂ hx
  have hd₂ : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), y ∈ (right H₁ H₂).source :=
    fun _ hy => mem_piece' H₁ H₂ hy
  have hU₁ : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2),
      (left H₁ H₂ x ∈ U ↔ x ∈ H₁.betaSet) := fun x hx => left_mem_upper_iff H₁ H₂ (hd₁ x hx)
  have hU₂ : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2),
      (right H₁ H₂ y ∈ U ↔ y ∈ H₂.betaSet) := fun y hy => right_mem_upper_iff H₁ H₂ (hd₂ y hy)
  -- the direction of the basepoints
  have hseg : ∀ r ∈ Ioo (1 / 16 : ℝ) 1, P (neckAt H₁ H₂ r 0) = 0 := fun r hr => by
    rw [hconst _ (neckAt_zero_notMem H₁ H₂ ⟨by norm_num, by norm_num⟩) _
      (neckAt_zero_mem_component H₁ H₂ hr)]
    exact hP.2.1 _ ⟨0, rfl⟩
  have hb₁ : ∀ r ∈ Ico (1 / 2 : ℝ) 1, P (left H₁ H₂ (H₁.endChart.symm (r : ℂ))) = 0 := fun r hr => by
    have := hseg r ⟨by linarith [hr.1], hr.2⟩
    rwa [neckAt, show (r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = (r : ℂ) by simp] at this
  have hb₂ : ∀ r ∈ Ico (1 / 2 : ℝ) 1, P (right H₁ H₂ (H₂.endChart.symm (r : ℂ))) = 0 :=
    fun r hr => by
    have hs : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [right_real_eq_neckAt H₁ H₂ hs]
    refine hseg _ ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
    · rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
  -- the first part vanishes
  have hper₁ := isPeriodicDomain_restrict H₁ (left H₁ H₂) hP hd₁
    (fun x hx => left_mem_lower_iff H₁ H₂ hx) hU₁ hb₁
  have houtside₁ : ∀ x ∉ H₁.alphaSet ∪ H₁.betaSet, 0 ≤ restrictDomain H₁ (left H₁ H₂) P x :=
    fun x hx => hpos _ ⟨mem_univ _, restrict_notMem H₁ (left H₁ H₂)
      (fun x hx => left_mem_lower_iff H₁ H₂ hx) hU₁ hx⟩
  have hz₁ := h₁ _ hper₁ houtside₁
  have hleft : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x ∉ L ∪ U →
      P (left H₁ H₂ x) = 0 := fun x hx h => by
    have := hz₁ x fun h' => h (h'.imp (left_mem_lower_iff H₁ H₂ hx).2 (hU₁ x hx).2)
    rwa [restrictDomain, radialPush_of_notMem H₁ hx] at this
  -- so does the neck
  have hneck : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∀ θ : ℝ, neckAt H₁ H₂ r θ ∉ L ∪ U →
      P (neckAt H₁ H₂ r θ) = 0 := by
    intro r hr θ hθ
    obtain ⟨θ₀, hmem, hang⟩ := exists_neck_angle H₁ H₂ r θ
    rw [← hang] at hθ ⊢
    obtain ⟨θ', hθ'⟩ := exists_neck_path H₁ H₂ hr hmem fun h => hθ (.inl h)
    rw [← hconst _ hθ _ hθ']
    exact hleft _ (halfPoint_notMem H₁ θ') (connectedComponentIn_subset _ _ hθ')
  -- the second part vanishes near the puncture, so everywhere
  have hper₂ := isPeriodicDomain_restrict H₂ (right H₁ H₂) hP hd₂
    (fun y hy => right_mem_lower_iff H₁ H₂ hy) hU₂ hb₂
  have hoff₂ : ∀ y ∉ H₂.alphaSet ∪ H₂.betaSet, right H₁ H₂ (radialPush H₂ y) ∉ L ∪ U :=
    fun y hy => restrict_notMem H₂ (right H₁ H₂) (fun y hy => right_mem_lower_iff H₁ H₂ hy) hU₂ hy
  have houtside₂ : ∀ y ∉ H₂.alphaSet ∪ H₂.betaSet, 0 ≤ restrictDomain H₂ (right H₁ H₂) P y :=
    fun y hy => hpos _ ⟨mem_univ _, hoff₂ y hy⟩
  have hnear : ∀ y ∈ H₂.endChart.source \ H₂.alphaSet,
      restrictDomain H₂ (right H₁ H₂) P y = 0 := by
    intro y hy
    have hne : y ≠ H₂.puncture := fun h => hy.2 (h ▸ .inl (.inl rfl))
    have hyB : y ∉ H₂.betaSet := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H₂.circle_spec.1 j).2 hj hy.1
    have hy' : y ∉ H₂.alphaSet ∪ H₂.betaSet := fun h => h.elim hy.2 hyB
    set z := H₂.endChart y
    have hz := chart_ne_zero H₂ hy.1 hne
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (H₂.endChart_spec.2.2.1 ▸ H₂.endChart.map_source hy.1)
    -- the point of the same direction at radius `1/4`
    set c : ℝ := 1 / (4 * ‖z‖)
    have hc : 0 < c := by
      have := norm_pos_iff.2 hz
      positivity
    have hcz : ‖(c : ℂ) * z‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      simp only [c]
      field_simp
    set y₀ := H₂.endChart.symm ((c : ℂ) * z) with hy₀
    have hy₀b : (c : ℂ) * z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hcz]; norm_num
    have hy₀s := H₂.endChart.map_target (mem_endChart_target H₂ (mem_ball_zero_iff.1 hy₀b))
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz1
    have hy₀off : y₀ ∉ H₂.alphaSet ∪ H₂.betaSet := by
      rw [mem_union, alphaSet_radial H₂ z hzb hz c hc hy₀b, betaSet_radial H₂ z hzb hz c hc hy₀b,
        H₂.endChart.left_inv hy.1]
      exact hy'
    -- it is in the region of the point
    have hsegy : y₀ ∈ connectedComponentIn (univ \ (H₂.alphaSet ∪ H₂.betaSet)) y := by
      have hmem : ∀ t ∈ uIcc c 1, 0 < t ∧ (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (lt_min hc one_pos) ht.1
        refine ⟨ht0, ?_⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        have h2 : c * ‖z‖ = 1 / 4 := by
          rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hcz
        rcases le_max_iff.1 ht.2 with h | h <;> nlinarith [norm_nonneg z]
      refine ((isPreconnected_uIcc (a := c) (b := (1 : ℝ))).image
        (fun t : ℝ => H₂.endChart.symm ((t : ℂ) * z)) (H₂.endChart.continuousOn_symm.comp
          (by fun_prop) fun t ht => mem_endChart_target H₂
            (mem_ball_zero_iff.1 (hmem t ht).2))).subset_connectedComponentIn
        ⟨1, right_mem_uIcc, by simp [z, H₂.endChart.left_inv hy.1]⟩ ?_ ⟨c, left_mem_uIcc, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      rw [mem_union, alphaSet_radial H₂ z hzb hz t (hmem t ht).1 (hmem t ht).2,
        betaSet_radial H₂ z hzb hz t (hmem t ht).1 (hmem t ht).2, H₂.endChart.left_inv hy.1]
      exact hy'
    rw [← hper₂.1 y ⟨mem_univ _, hy'⟩ y₀ hsegy]
    have hpush : radialPush H₂ y₀ = H₂.endChart.symm ((2 : ℂ) * ((c : ℂ) * z)) := by
      rw [radialPush, if_pos hy₀s,
        H₂.endChart.right_inv (mem_endChart_target H₂ (mem_ball_zero_iff.1 hy₀b)), hcz]
      norm_num
    have hn2 : ‖1 / (16 * ((2 : ℂ) * ((c : ℂ) * z)))‖ = 1 / 8 := by
      rw [norm_div, norm_one, norm_mul, norm_mul, hcz]
      norm_num
    have hat : neckAt H₁ H₂ (1 / 8) (Complex.arg (1 / (16 * ((2 : ℂ) * ((c : ℂ) * z))))) =
        right H₁ H₂ (radialPush H₂ y₀) := by
      rw [neckAt, ← hn2, Complex.norm_mul_exp_arg_mul_I,
        left_symm_eq_right H₁ H₂ (by rw [hn2]; norm_num) (by rw [hn2]; norm_num), hpush]
      congr 2
      field_simp
    rw [restrictDomain, ← hat]
    exact hneck _ ⟨le_rfl, by norm_num⟩ _ (hat ▸ hoff₂ y₀ hy₀off)
  have hz₂ := h₂ _ hper₂ hnear houtside₂
  have hright : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), right H₁ H₂ y ∉ L ∪ U →
      P (right H₁ H₂ y) = 0 := fun y hy h => by
    have := hz₂ y fun h' => h (h'.imp (right_mem_lower_iff H₁ H₂ hy).2 (hU₂ y hy).2)
    rwa [restrictDomain, radialPush_of_notMem H₂ hy] at this
  intro p hp
  rcases exists_outer_or_neck H₁ H₂ p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
  · exact hleft x hx hp.2
  · exact hright y hy hp.2
  · exact hneck r (Ioo_subset_Icc_self hr) θ hp.2

end BorderedFloer.Gluing
