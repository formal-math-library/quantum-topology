/-
Boxes of the flow at the zeros of index two of the dotted model.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelSurgery
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox

/-!
# Boxes in the dotted model

At the zero of index two of each pair the flow of the dotted model is linear, so scaled linear
coordinates there are boxes of the flow.  Their sides lie in the low part and leave every compact
subset of it, no orbit meets them twice, and their cocores make up with the low part the ball of
radius three.

## Main results

* `BordismPresentation.Signature.isFlowBox_modelBox`: the boxes.
* `BordismPresentation.Signature.modelBox_escapes`, `eq_of_flow_modelBox`: their sides.
* `BordismPresentation.Signature.lowBasin_union_cocores`: their cocores.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real Canon Canon.FlowHandle
open Canon.DottedModel (flow place unplace pairRadius lowPair highPair pairBowl cylinder)
open Canon.DottedBirth (Space highPoint highCoord torusRadius)

noncomputable section

namespace BordismPresentation.Signature

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The box of the `m`-th pair at its zero of index two. -/
def modelBox (m : ℕ) (q : ℂ × ℂ) : E4 := place m (highPoint (torusRadius • q.1) q.2)

/-- The scaled first coordinate. -/
theorem norm_torusRadius_smul (u : ℂ) : ‖torusRadius • u‖ = ‖u‖ / 20 := by
  rw [norm_smul, torusRadius, Real.norm_of_nonneg (by norm_num)]
  ring

/-- A box lies in the cylinder of its pair, below height zero. -/
theorem highPoint_mem_cylinder {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 2) (h2 : ‖q.2‖ ≤ pairRadius) :
    highPoint (torusRadius • q.1) q.2 ∈ cylinder ∧ (highPoint (torusRadius • q.1) q.2).1 < 0 := by
  have ha : ‖torusRadius • q.1‖ ≤ 1 / 10 := by rw [norm_torusRadius_smul]; linarith
  have hz := abs_le.1 ((Complex.abs_im_le_norm _).trans ha)
  refine ⟨⟨?_, ?_⟩, DottedBirth.highPoint_fst_neg (ha.trans (by norm_num)) _⟩
  · simp only [highPoint]; nlinarith
  · simp only [highPoint]; nlinarith [norm_nonneg q.2]

/-- The inverse coordinates of a box. -/
theorem highCoord_unplace_modelBox (m : ℕ) {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 2) :
    highCoord (unplace m (modelBox m q)) = (torusRadius • q.1, q.2) := by
  rw [modelBox, DottedModel.unplace_place, DottedBirth.highCoord_highPoint]
  refine ((DottedBirth.re_bounds (r := 1 / 10) ?_).2.trans_lt (by norm_num)).ne
  rw [norm_torusRadius_smul]
  linarith

/-- The centre of a box is the zero of index two. -/
theorem modelBox_zero (m : ℕ) : modelBox m 0 = highPair m := by
  simp [modelBox, highPair, highPoint]

/-- A box lies inside the unit ball. -/
theorem norm_modelBox_lt_one (m : ℕ) {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 2) (h2 : ‖q.2‖ ≤ pairRadius) :
    ‖modelBox m q‖ < 1 := by
  rw [modelBox, DottedModel.norm_place, exp_lt_one_iff]
  linarith [(highPoint_mem_cylinder h1 h2).2]

variable {k : ℕ}

/-- A box flows linearly while it stays within the linearity of its zero. -/
theorem flow_modelBox (j : Fin k) (q : ℂ × ℂ) {a b l : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (h1 : exp (-a) * ‖q.1‖ ≤ 2) (h2 : exp b * ‖q.2‖ ≤ pairRadius) (hl : l ∈ Icc a b) :
    flow k l (modelBox j q) = modelBox j (boxFlow l q) := by
  simp only [modelBox, boxFlow_apply]
  rw [DottedModel.flow_place_highPoint j ha hb
    (by rw [norm_torusRadius_smul]; linarith) h2 hl, smul_comm]

/-- The scaled coordinates are a box of the flow. -/
theorem isFlowBox_modelBox (j : Fin k) : IsFlowBox (flow k) (modelBox j) where
  isLocalDiffeomorphAt q hq := by
    have hre : (torusRadius • q.1).re - 1 ≠ 0 := by
      have := (DottedBirth.re_bounds (r := 1 / 10) (a := torusRadius • q.1)
        (by rw [norm_torusRadius_smul]; linarith [hq.1])).2
      linarith
    have hc : ∀ p ∈ boxDomain (E := ℂ) (F := ℂ), ContDiffAt ℝ ∞ (modelBox j) p := fun p hp => by
      have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => torusRadius • p.1) p :=
        contDiffAt_fst.const_smul _
      have hr := Complex.reCLM.contDiff.contDiffAt.comp p h
      refine (DottedModel.contDiff_place j).contDiffAt.comp p (((hr.add contDiffAt_const).div
        (hr.sub contDiffAt_const) ?_).prodMk ((Complex.imCLM.contDiff.contDiffAt.comp p h).prodMk
          contDiffAt_snd))
      have := (DottedBirth.re_bounds (r := 1 / 10) (a := torusRadius • p.1)
        (by rw [norm_torusRadius_smul]; linarith [hp.1])).2
      simp only [comp_apply, Complex.reCLM_apply]
      linarith
    let ψ : E4 → ℂ × ℂ := fun x =>
      (torusRadius⁻¹ • (highCoord (unplace j x)).1, (highCoord (unplace j x)).2)
    have hψ : DifferentiableAt ℝ ψ (modelBox j q) := by
      have hne : (unplace j (modelBox j q)).1 - 1 ≠ 0 := by
        rw [modelBox, DottedModel.unplace_place]
        linarith [(highPoint_mem_cylinder hq.1.le
          (hq.2.le.trans DottedModel.two_le_pairRadius)).2]
      have hu := ((DottedModel.contDiffAt_unplace j
        (DottedModel.place_mem_chartSet (j : ℕ) (highPoint (torusRadius • q.1) q.2)))
          |>.differentiableAt (by simp))
      have hh : DifferentiableAt ℝ highCoord (unplace j (modelBox j q)) := by
        show DifferentiableAt ℝ (fun p : Space => ((((p.1 + 1) / (p.1 - 1) : ℝ) : ℂ) +
          (p.2.1 : ℂ) * Complex.I, p.2.2)) _
        simp only [div_eq_mul_inv]
        have h1 : DifferentiableAt ℝ (fun p : Space => p.1 - 1) (unplace j (modelBox j q)) :=
          differentiableAt_fst.sub_const 1
        have h2 := (differentiableAt_fst.add_const (1 : ℝ)).mul (h1.inv hne)
        exact ((Complex.ofRealCLM.differentiableAt.comp _ h2).add
          ((Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd.fst).mul_const _)).prodMk
            differentiableAt_snd.snd
      have := hh.comp (modelBox j q) hu
      exact (this.fst.const_smul (torusRadius⁻¹)).prodMk this.snd
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_boxDomain
      (fun p hp => (hc p hp).contMDiffAt.contMDiffWithinAt) hq ?_
    rw [mfderiv_eq_fderiv]
    have hinj : Injective (fderiv ℝ (modelBox j) q) :=
      injective_fderiv_of_leftInverse ((hc q hq).differentiableAt (by simp)) hψ (by
        filter_upwards [isOpen_boxDomain.mem_nhds hq] with p hp
        show ψ (modelBox j p) = p
        simp only [ψ, highCoord_unplace_modelBox j hp.1.le]
        rw [inv_smul_smul₀ (by norm_num [torusRadius])])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ (modelBox j) q : ℂ × ℂ →L[ℝ] E4) : ℂ × ℂ →ₗ[ℝ] E4))
        (by simp [Module.finrank_prod])).1 hinj⟩
  injOn q hq q' hq' e := by
    have e' := congrArg (highCoord ∘ unplace j) e
    simp only [comp_apply] at e'
    rw [highCoord_unplace_modelBox j hq.1.le, highCoord_unplace_modelBox j hq'.1.le,
      Prod.mk.injEq] at e'
    exact Prod.ext (smul_right_injective ℂ (show torusRadius ≠ 0 by norm_num [torusRadius]) e'.1)
      e'.2
  flow_eq q hq t ht := by
    have ht1 := ht.1
    have ht2 := ht.2
    simp only [boxFlow_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le] at ht1 ht2
    refine flow_modelBox j q (a := min t 0) (b := max t 0) (min_le_right _ _) (le_max_right _ _)
      ?_ ?_ ⟨min_le_left _ _, le_max_left _ _⟩
    · rcases min_choice t 0 with e | e <;> rw [e]
      · exact ht1.le
      · simpa using hq.1.le
    · rcases max_choice t 0 with e | e <;> rw [e]
      · exact ht2.le.trans DottedModel.two_le_pairRadius
      · simpa using hq.2.le.trans DottedModel.two_le_pairRadius

/-- Different boxes are disjoint. -/
theorem disjoint_modelBox {i j : ℕ} (hij : i ≠ j) :
    Disjoint (modelBox i '' boxDomain) (modelBox j '' boxDomain) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  have hR := DottedModel.two_le_pairRadius
  exact hij (DottedModel.eq_of_place_mem_column
    (DottedModel.mem_column_of_cylinder (highPoint_mem_cylinder hq.1.le (hq.2.le.trans hR)).1.1
      (highPoint_mem_cylinder hq.1.le (hq.2.le.trans hR)).1.2)
    (DottedModel.mem_column_of_cylinder (highPoint_mem_cylinder hq'.1.le (hq'.2.le.trans hR)).1.1
      (highPoint_mem_cylinder hq'.1.le (hq'.2.le.trans hR)).1.2) e.symm)

/-- Boxes are continuous up to their sides. -/
theorem continuousOn_modelBox (m : ℕ) :
    ContinuousOn (modelBox m) {p : ℂ × ℂ | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 2} := by
  refine (DottedModel.contDiff_place m).continuous.comp_continuousOn ?_
  refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
    (by fun_prop)
  have := (DottedBirth.re_bounds (r := 1 / 10) (a := torusRadius • p.1)
    (by rw [norm_torusRadius_smul]; linarith [hp.1])).2
  linarith

/-- The cocore of a box lies in the bowl. -/
theorem modelBox_mem_pairBowl (m : ℕ) {y : ℂ} (hy : ‖y‖ ≤ pairRadius) :
    modelBox m (0, y) ∈ pairBowl m :=
  ⟨_, DottedBirth.plateau_mem_bowl pairRadius hy, by simp [modelBox, highPoint]⟩

/-- The sides of a box lie in the low part. -/
theorem modelBox_mem_lowBasin (j : Fin k) {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 2) :
    modelBox j (u, w) ∈ lowBasin (flow k) 0 (fun i : Fin k => lowPair i) := by
  have hR := DottedModel.two_le_pairRadius
  have hP := highPoint_mem_cylinder (q := (u, w)) (by rw [hu]; norm_num) (hw.trans hR)
  refine DottedModel.mem_lowBasin_iff.2
    ⟨(norm_modelBox_lt_one j (by rw [hu]; norm_num) (hw.trans hR)).trans (by norm_num), ?_⟩
  rintro i ⟨p, hp, e⟩
  have hc := DottedModel.pairBowl_subset_cylinder DottedModel.pairRadius_pos hp
  obtain rfl : i = j := Fin.ext (DottedModel.eq_of_place_mem_column
    (DottedModel.mem_column_of_cylinder hc.1 hc.2)
    (DottedModel.mem_column_of_cylinder hP.1.1 hP.1.2) e)
  have e' := congrArg (unplace (i : ℕ)) e
  rw [modelBox, DottedModel.unplace_place, DottedModel.unplace_place] at e'
  subst e'
  set a : ℂ := torusRadius • u with ha
  have hna : ‖a‖ = 1 / 20 := by rw [ha, norm_torusRadius_smul, hu]
  have hre := DottedBirth.re_bounds hna.le
  rcases (DottedBirth.mem_bowl_iff_profile pairRadius DottedModel.pairRadius_pos _).1 hp with
    h | ⟨hz, t, ht, hv⟩
  · have h' := congrArg highCoord h
    rw [DottedBirth.highCoord_highPoint (by linarith [hre.2])] at h'
    have h0 : a = 0 := (congrArg Prod.fst h').trans (by simp [highCoord])
    rw [h0, norm_zero] at hna
    norm_num at hna
  rcases le_or_gt t 0 with h0 | h0
  · rw [(DottedBirth.profile_of_nonpos pairRadius DottedModel.pairRadius_pos.le h0).1] at ht
    simp only [highPoint] at ht hz
    rw [div_eq_iff (by linarith [hre.2])] at ht
    have ha0 : a = 0 := Complex.ext (by simp; linarith) (by simpa using hz)
    rw [ha0, norm_zero] at hna
    norm_num at hna
  · have := DottedBirth.monotone_profileRadius pairRadius DottedModel.pairRadius_pos h0.le
    rw [(DottedBirth.profile_of_nonpos pairRadius DottedModel.pairRadius_pos.le le_rfl).2,
      exp_zero, one_mul, ← hv] at this
    simp only [highPoint] at this
    have h64 : 64 ≤ pairRadius := by
      have := DottedModel.shiftWidth_pos
      unfold DottedModel.pairRadius
      linarith
    linarith

/-- From the unit sphere on an orbit gets to every radius below three. -/
theorem exists_lt_norm_flow {x : E4} (h1 : 1 ≤ ‖x‖) {r : ℝ} (hr : r < 3) :
    ∃ t, 0 ≤ t ∧ r < ‖flow k t x‖ := by
  by_contra! h
  have hxr : ‖x‖ ≤ r := by simpa [DottedModel.flow_zero] using h 0 le_rfl
  set c := smoothTransition ((9 - r ^ 2) / 5)
  have hc : 0 < c := smoothTransition.pos_of_pos (by nlinarith [norm_nonneg x])
  have hrad : DottedModel.radialRadius < ‖x‖ := DottedModel.radialRadius_lt_one.trans_le h1
  have hge : ∀ t, 0 ≤ t → 1 ≤ ‖flow k t x‖ := fun t ht =>
    h1.trans (DottedModel.le_norm_flow hrad ht)
  set T := r ^ 2 / (2 * c) with hT
  have hT0 : 0 ≤ T := by positivity
  have hd : ∀ u ∈ Icc 0 T, HasDerivAt (fun u => ‖flow k u x‖ ^ 2 - 2 * c * u)
      (2 * DottedModel.fadeOut (flow k u x) * ‖flow k u x‖ ^ 2 - 2 * c) u := fun u hu =>
    ((DottedModel.hasDerivAt_normSq_flow (DottedModel.field_eq_radial_of_norm
      (DottedModel.radialRadius_lt_one.trans_le (hge u hu.1)))).sub
        ((hasDerivAt_id u).const_mul (2 * c))).congr_deriv (by simp)
  have hm : MonotoneOn (fun u => ‖flow k u x‖ ^ 2 - 2 * c * u) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    have hf : c ≤ DottedModel.fadeOut (flow k u x) := smoothTransition.monotone
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) (h u hu.1) 2])
    have h2 : 1 ≤ ‖flow k u x‖ ^ 2 := one_le_pow₀ (hge u hu.1)
    nlinarith
  have h3 := hm (left_mem_Icc.2 hT0) (right_mem_Icc.2 hT0) hT0
  simp only [DottedModel.flow_zero, mul_zero, sub_zero] at h3
  have h4 : 2 * c * T = r ^ 2 := mul_div_cancel₀ _ (by positivity)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h T hT0) 2]

/-- An orbit which reaches the unit sphere leaves every compact part of the ball. -/
theorem escapes_of_norm_eq_one {x : E4} {t : ℝ} (ht : ‖flow k t x‖ = 1) {K : Set E4}
    (hK : IsCompact K) (hK3 : K ⊆ ball 0 3) : ∃ s, 0 ≤ s ∧ flow k s x ∉ K := by
  obtain ⟨r, hr, hKr⟩ : ∃ r < 3, 1 ≤ r ∧ K ⊆ closedBall 0 r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, by norm_num, le_rfl, empty_subset _⟩
    obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨max ‖z‖ 1, max_lt (mem_ball_zero_iff.1 (hK3 hz)) (by norm_num), le_max_right _ _,
      fun y hy => mem_closedBall_zero_iff.2 ((hmax hy).trans (le_max_left _ _))⟩
  obtain ⟨hr1, hKr⟩ := hKr
  obtain ⟨t', ht', hlt⟩ := exists_lt_norm_flow (k := k) ht.ge hr
  rw [← DottedModel.flow_add] at hlt
  have hout : ∀ s, t' + t ≤ s → flow k s x ∉ K := fun s hs hm => by
    have h := DottedModel.le_norm_flow (k := k) (x := flow k (t' + t) x)
      ((DottedModel.radialRadius_lt_one.trans_le hr1).trans hlt) (sub_nonneg.2 hs)
    rw [← DottedModel.flow_add, sub_add_cancel] at h
    linarith [mem_closedBall_zero_iff.1 (hKr hm)]
  exact ⟨max (t' + t) 0, le_max_right _ _, hout _ (le_max_left _ _)⟩

/-- The zero of index two is not in the low part. -/
theorem highPair_notMem_lowBasin (j : Fin k) :
    highPair j ∉ lowBasin (flow k) 0 (fun i : Fin k => lowPair i) := fun h =>
  (DottedModel.mem_lowBasin_iff.1 h).2 j
    (modelBox_zero j ▸ modelBox_mem_pairBowl j (by simp [DottedModel.pairRadius_pos.le]))

/-- An orbit into the zero of index two leaves every compact part of the low part. -/
theorem escapes_of_tendsto_highPair {x : E4} {j : Fin k}
    (h : Tendsto (fun t => flow k t x) atTop (𝓝 (highPair j))) {K : Set E4} (hK : IsCompact K)
    (hKlow : K ⊆ lowBasin (flow k) 0 (fun i : Fin k => lowPair i)) :
    ∃ s, 0 ≤ s ∧ flow k s x ∉ K := by
  obtain ⟨s, hs, hs0⟩ := ((h.eventually (hK.isClosed.isOpen_compl.eventually_mem
    fun hm => highPair_notMem_lowBasin j (hKlow hm))).and (eventually_ge_atTop 0)).exists
  exact ⟨s, hs0, hs⟩

/-- The middle circle of a side runs into the zero of index two. -/
theorem tendsto_modelBox_core (j : Fin k) {u : ℂ} (hu : ‖u‖ ≤ 2) :
    Tendsto (fun t => flow k t (modelBox j (u, 0))) atTop (𝓝 (highPair j)) := by
  have hc : ContinuousAt (modelBox j) 0 :=
    (continuousOn_modelBox j).continuousAt (mem_of_superset
      (prod_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos) (closedBall_mem_nhds (0 : ℂ) two_pos))
      fun p hp => ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩)
  rw [← modelBox_zero]
  have h0 : Tendsto (fun t => boxFlow t ((u, 0) : ℂ × ℂ)) atTop (𝓝 0) := by
    simpa [← Prod.mk_zero_zero] using (tendsto_exp_neg_atTop_nhds_zero.smul_const u).prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℂ)))
  refine (hc.tendsto.comp h0).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  exact (flow_modelBox j (u, 0) le_rfl ht (by simpa using hu)
    (by simp [DottedModel.pairRadius_pos.le]) ⟨ht, le_rfl⟩).symm

/-- The sides of a box leave every compact part of the low part. -/
theorem modelBox_escapes (j : Fin k) {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 2) {K : Set E4}
    (hK : IsCompact K) (hKlow : K ⊆ lowBasin (flow k) 0 (fun i : Fin k => lowPair i)) :
    ∃ s, 0 ≤ s ∧ flow k s (modelBox j (u, w)) ∉ K := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact escapes_of_tendsto_highPair (tendsto_modelBox_core j (by rw [hu]; norm_num)) hK hKlow
  have hR := DottedModel.two_le_pairRadius
  rcases DottedModel.exists_norm_eq_one_or (k := k) (x := modelBox j (u, w))
    ((norm_modelBox_lt_one j (by rw [hu]; norm_num) (hw.trans hR)).trans (by norm_num))
    (DottedModel.place_ne_zero _ _) with ⟨t, ht⟩ | ⟨i, p, hp, he, -, hv, -⟩
  · exact escapes_of_norm_eq_one ht hK fun y hy =>
      mem_ball_zero_iff.2 (DottedModel.mem_lowBasin_iff.1 (hKlow hy)).1
  exfalso
  have hP := highPoint_mem_cylinder (q := (u, w)) (by rw [hu]; norm_num) (hw.trans hR)
  have hij := DottedModel.eq_of_place_mem_column
    (DottedModel.mem_column_of_cylinder hP.1.1 hP.1.2)
    (DottedModel.mem_column_of_cylinder hp.1 hp.2) he
  rw [modelBox, ← hij] at he
  have e := congrArg (unplace (j : ℕ)) he
  rw [DottedModel.unplace_place, DottedModel.unplace_place] at e
  exact hw0 (by rw [← hv, ← e]; rfl)

/-- A side is met only once by the part of an orbit after it. -/
theorem eq_of_flow_modelBox {i j : Fin k} {p p' : ℂ × ℂ} (hp1 : ‖p.1‖ = 1) (hp2 : ‖p.2‖ ≤ 2)
    (hp1' : ‖p'.1‖ = 1) (hp2' : ‖p'.2‖ ≤ 2) {t : ℝ} (ht : 0 ≤ t)
    (h : flow k t (modelBox i p) = modelBox j p') : i = j ∧ p = p' := by
  have hR := DottedModel.two_le_pairRadius
  set P := highPoint (torusRadius • p.1) p.2
  obtain ⟨hcyl, hneg⟩ := highPoint_mem_cylinder (q := p) (by rw [hp1]; norm_num) (hp2.trans hR)
  obtain ⟨hcyl', -⟩ := highPoint_mem_cylinder (q := p') (by rw [hp1']; norm_num) (hp2'.trans hR)
  -- up to the time `t` the orbit stays below the height where it turns radial
  have hall : ∀ u ∈ Icc 0 t, (DottedBirth.flow pairRadius u P).1 ≤ 18 / 5 := by
    by_contra! hex
    obtain ⟨u, hu, hu'⟩ := hex
    obtain ⟨v, hv, he : (DottedBirth.flow pairRadius v P).1 = 7 / 2⟩ :=
      intermediate_value_Icc hu.1 (fun w _ =>
        (DottedBirth.hasDerivAt_height pairRadius P w).continuousAt.continuousWithinAt)
        (show (7 / 2 : ℝ) ∈ Icc _ _ from
          ⟨by simp only [DottedBirth.flow_zero]; linarith, by linarith⟩)
    have hbelow : ∀ w ∈ Icc 0 v, (DottedBirth.flow pairRadius w P).1 ≤ 18 / 5 := fun w hw => by
      by_contra! h'
      have := DottedBirth.height_add_le pairRadius P hw.2 (by nlinarith) (by linarith)
      linarith [hw.2]
    have h1 : 1 < ‖flow k v (modelBox i p)‖ := by
      rw [modelBox, DottedModel.flow_place i le_rfl hv.1 hcyl.1 hcyl.2 hbelow
        (right_mem_Icc.2 hv.1), DottedModel.norm_place, he]
      exact one_lt_exp_iff.2 (by norm_num)
    have h2 := DottedModel.le_norm_flow (k := k) (DottedModel.radialRadius_lt_one.trans h1)
      (show 0 ≤ t - v by linarith [hv.2, hu.2])
    rw [← DottedModel.flow_add, sub_add_cancel, h] at h2
    linarith [norm_modelBox_lt_one j (q := p') (by rw [hp1']; norm_num) (hp2'.trans hR)]
  have e : flow k t (modelBox i p) = place i (DottedBirth.flow pairRadius t P) :=
    DottedModel.flow_place i le_rfl ht hcyl.1 hcyl.2 hall (right_mem_Icc.2 ht)
  obtain ⟨hz, hv⟩ := DottedBirth.flow_mem_cylinder pairRadius hcyl.1 hcyl.2 t
  have hij : i = j := Fin.ext (DottedModel.eq_of_place_mem_column
    (DottedModel.mem_column_of_cylinder hz hv)
    (DottedModel.mem_column_of_cylinder hcyl'.1 hcyl'.2) (e.symm.trans h))
  subst hij
  -- the plane's length does not decrease, so the orbit stays where the flow is linear
  have hlin : exp t * ‖p.2‖ ≤ pairRadius := by
    by_contra! hgt
    have hp0 : 0 < ‖p.2‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0, mul_zero] at hgt
      linarith [DottedModel.pairRadius_pos]
    set δ := log (pairRadius / ‖p.2‖)
    have hδ : exp δ = pairRadius / ‖p.2‖ := exp_log (div_pos DottedModel.pairRadius_pos hp0)
    have hδ0 : 0 ≤ δ := log_nonneg ((one_le_div hp0).2 (hp2.trans hR))
    have hδt : δ ≤ t := exp_le_exp.1 (by rw [hδ, div_le_iff₀ hp0]; linarith)
    have hm := DottedBirth.monotone_planeSq pairRadius P hδt
    simp only at hm
    have e' := congrArg (unplace (i : ℕ)) (e.symm.trans h)
    rw [modelBox, DottedModel.unplace_place, DottedModel.unplace_place] at e'
    rw [e', show P = highPoint (torusRadius • p.1) p.2 from rfl, DottedBirth.flow_highPoint
      pairRadius le_rfl hδ0 (by rw [norm_torusRadius_smul, hp1]; norm_num)
      (by rw [hδ, div_mul_cancel₀ _ hp0.ne']) ⟨hδ0, le_rfl⟩] at hm
    simp only [highPoint, norm_smul] at hm
    rw [Real.norm_of_nonneg (exp_pos _).le, hδ, div_mul_cancel₀ _ hp0.ne'] at hm
    have h64 : 64 ≤ pairRadius := by
      have := DottedModel.shiftWidth_pos
      unfold DottedModel.pairRadius
      linarith
    nlinarith [norm_nonneg p'.2]
  have e' := h
  rw [flow_modelBox i p le_rfl ht (by rw [hp1]; norm_num) hlin ⟨ht, le_rfl⟩] at e'
  have hd : ‖(boxFlow t p).1‖ ≤ 2 := by
    rw [boxFlow_apply, norm_smul, hp1, Real.norm_of_nonneg (exp_pos _).le]
    linarith [exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have e'' := congrArg (highCoord ∘ unplace (i : ℕ)) e'
  simp only [comp_apply] at e''
  rw [highCoord_unplace_modelBox i hd, highCoord_unplace_modelBox i (by rw [hp1']; norm_num),
    Prod.mk.injEq] at e''
  obtain ⟨e1, e2⟩ := e''
  have e1' := smul_right_injective ℂ (show torusRadius ≠ 0 by norm_num [torusRadius]) e1
  have ht0 : t = 0 := by
    have := congrArg norm e1'
    rw [boxFlow_apply, norm_smul, hp1, hp1', Real.norm_of_nonneg (exp_pos _).le, mul_one,
      exp_eq_one_iff] at this
    linarith
  subst ht0
  simp only [boxFlow_apply, neg_zero, exp_zero, one_smul] at e1' e2
  exact ⟨rfl, Prod.ext e1' e2⟩

/-- The low part and the moved cocores make up the ball of radius three. -/
theorem lowBasin_union_cocores :
    lowBasin (flow k) 0 (fun i : Fin k => lowPair i) ∪
      {x | ∃ j : Fin k, ∃ y : ℂ, boxExtend (flow k) (modelBox j) (0, y) = x} = ball 0 3 := by
  have hflow := DottedModel.isFlowOf_flow k
  have horb : ∀ y : ℂ, ((0 : ℂ), y) ∈ boxOrbits := fun y => by simp [boxOrbits]
  refine Subset.antisymm (union_subset (fun x hx => mem_ball_zero_iff.2
    (DottedModel.mem_lowBasin_iff.1 hx).1) ?_) fun x hx => ?_
  · rintro _ ⟨j, y, rfl⟩
    rw [mem_ball_zero_iff, boxExtend]
    refine DottedModel.norm_flow_lt_three ((norm_modelBox_lt_one j ?_ ?_).trans (by norm_num)) _
    · simp
    · exact (boxFlow_boxShift_mem (horb y)).2.le.trans DottedModel.two_le_pairRadius
  rw [mem_ball_zero_iff] at hx
  by_contra hnot
  rw [mem_union, not_or] at hnot
  obtain ⟨j, hj⟩ : ∃ j : Fin k, x ∈ pairBowl j := by
    by_contra! h
    exact hnot.1 (DottedModel.mem_lowBasin_iff.2 ⟨hx, h⟩)
  have hlim := (DottedModel.tendsto_atBot_highPair_iff hx j).2 hj
  have hu := ((DottedModel.contDiffAt_unplace (j : ℕ)
    (DottedModel.place_mem_chartSet (j : ℕ) (-1, 0, 0))).continuousAt.tendsto.comp hlim)
  rw [DottedModel.unplace_place] at hu
  have hbox : ∀ᶠ t in atBot, flow k t x ∈ modelBox j '' boxDomain := by
    refine hlim.eventually ?_
    have hd : (0 : ℂ × ℂ) ∈ boxDomain := ⟨by simp, by simp⟩
    rw [← modelBox_zero]
    have hL := (isFlowBox_modelBox j).isLocalDiffeomorphAt 0 hd
    obtain ⟨Φ, hΦ, heq⟩ := hL
    refine mem_of_superset ((Φ.open_source.inter isOpen_boxDomain |>
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source · inter_subset_left)).mem_nhds
        ⟨0, ⟨hΦ, hd⟩, (heq hΦ).symm⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, heq hq.1⟩
  have hsmall : ∀ᶠ t in atBot, flow k t x ∈ pairBowl j ∧
      ‖(unplace j (flow k t x)).2.2‖ < 1 := by
    refine Eventually.of_forall (fun t => ?_) |>.and ?_
    · exact (DottedModel.tendsto_atBot_highPair_iff (DottedModel.norm_flow_lt_three hx t) j).1
        ((DottedModel.tendsto_flow_atBot_shift t).2 hlim)
    · exact ((continuous_snd.snd.norm).tendsto' _ 0 (by simp)).comp hu
        |>.eventually (gt_mem_nhds one_pos)
  obtain ⟨t, ⟨⟨a, b⟩, hab, he⟩, ⟨q, hq, heq⟩, hv1⟩ := (hbox.and hsmall).exists
  have hqc := DottedModel.pairBowl_subset_cylinder DottedModel.pairRadius_pos hq
  have e : highPoint (torusRadius • a) b = q := by
    have := congrArg (unplace (j : ℕ)) (he.trans heq.symm)
    rwa [modelBox, DottedModel.unplace_place, DottedModel.unplace_place] at this
  rw [← heq, DottedModel.unplace_place] at hv1
  have hplane : torusRadius • a = 0 := by
    rcases (DottedBirth.mem_bowl_iff_profile pairRadius DottedModel.pairRadius_pos q).1 hq with
      h | ⟨hz, s, hs, hv⟩
    · have h' := congrArg highCoord (e.trans h)
      rw [DottedBirth.highCoord_highPoint] at h'
      · exact (congrArg Prod.fst h').trans (by simp [highCoord])
      · exact ((DottedBirth.re_bounds (r := 1 / 10)
          (by rw [norm_torusRadius_smul]; linarith [hab.1])).2.trans_lt (by norm_num)).ne
    have hs0 : s ≤ 0 := by
      by_contra! hs0
      have := DottedBirth.monotone_profileRadius pairRadius DottedModel.pairRadius_pos hs0.le
      rw [(DottedBirth.profile_of_nonpos pairRadius DottedModel.pairRadius_pos.le le_rfl).2,
        exp_zero, one_mul, ← hv] at this
      linarith [DottedModel.two_le_pairRadius]
    rw [(DottedBirth.profile_of_nonpos pairRadius DottedModel.pairRadius_pos.le hs0).1] at hs
    have hre := DottedBirth.re_bounds (r := 1 / 10) (a := torusRadius • a)
      (by rw [norm_torusRadius_smul]; linarith [hab.1])
    rw [← e] at hz hs
    simp only [highPoint] at hz hs
    rw [div_eq_iff (by linarith [hre.2])] at hs
    exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using hz)
  obtain rfl : a = 0 :=
    (smul_eq_zero.1 hplane).resolve_left (by norm_num [torusRadius])
  refine hnot.2 ⟨j, exp (-t) • b, ?_⟩
  have h := (isFlowBox_modelBox j).flow_boxExtend hflow (horb b) (-t)
  rw [(isFlowBox_modelBox j).boxExtend_of_mem hflow (horb b) hab, boxFlow_apply, neg_neg,
    smul_zero, he, ← DottedModel.flow_add, neg_add_cancel, DottedModel.flow_zero] at h
  exact h.symm

end BordismPresentation.Signature

end
