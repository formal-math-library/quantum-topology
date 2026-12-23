/-
Conformal triangles on the sheet of a surface of genus two.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.BorderedFloer.GenusTwo.Corners
import Canon.Lemmas.RiemannSurface.CayleyDisc

/-!
# Conformal triangles on the sheet

A triangle with one vertex at zero and the opposite side on a chord is the image of the closed disc
under a conformal map.  On the surface it has one chord at the puncture and avoids the region of the
basepoint.

## Main definitions

* `BorderedFloer.GenusTwo.triangleMap`: the conformal maps.

## Main results

* `BorderedFloer.GenusTwo.hasChord_triangle`: the chord.
* `BorderedFloer.GenusTwo.triangle_notMem_baseRegion`: the basepoint.
-/

open Set Filter Complex Metric
open scoped Topology Manifold Real

noncomputable section

namespace BorderedFloer.GenusTwo

open Canon.Models

section Plane

variable {a b : ℂ}

/-- The conformal map of the disc onto a triangle. -/
def triangleMap (h : ((starRingEnd ℂ) a * b).im < 0) : ℂ → ℂ :=
  (ConformalTriangle.exists_conformal_triangle h).choose

variable (h : ((starRingEnd ℂ) a * b).im < 0)

theorem triangleMap_spec : ContinuousOn (triangleMap h) (closedBall 0 1) ∧
    InjOn (triangleMap h) (closedBall 0 1) ∧ DifferentiableOn ℂ (triangleMap h) (ball 0 1) ∧
    triangleMap h '' ball 0 1 =
      {w | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ w = s • a + t • b} ∧
    triangleMap h '' closedBall 0 1 =
      {w | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ w = s • a + t • b} ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (0 ≤ z.re → triangleMap h z ∈ segment ℝ 0 a) ∧
      (z.re ≤ 0 → triangleMap h z ∈ segment ℝ 0 b)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → triangleMap h z ∈ segment ℝ a b) ∧
    triangleMap h 1 = a ∧ triangleMap h I = 0 ∧ triangleMap h (-1) = b :=
  (ConformalTriangle.exists_conformal_triangle h).choose_spec

theorem triangleMap_eq_zero_iff {z : ℂ} (hz : ‖z‖ ≤ 1) : triangleMap h z = 0 ↔ z = I := by
  have hI : triangleMap h I = 0 := (triangleMap_spec h).2.2.2.2.2.2.2.2.1
  exact ⟨fun e => (triangleMap_spec h).2.1 (mem_closedBall_zero_iff.2 hz) (by simp)
    (e.trans hI.symm), fun e => e ▸ hI⟩

variable (ha : a ∈ disc) (hb : b ∈ disc)

include ha hb

theorem triangleMap_mem_disc {z : ℂ} (hz : ‖z‖ ≤ 1) : triangleMap h z ∈ disc := by
  obtain ⟨s, t, hs, ht, hst, e⟩ := (triangleMap_spec h).2.2.2.2.1.le
    (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
  have := convex_disc.sum_mem (t := Finset.univ) (w := ![s, t, 1 - s - t]) (z := ![a, b, 0])
    (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
    fun i _ => by fin_cases i; exacts [ha, hb, zero_mem_disc]
  rw [e]
  simpa [Fin.sum_univ_three] using this

theorem triangleMap_mem_ball {z : ℂ} (hz : ‖z‖ < 1) :
    triangleMap h z ∈ ball (I / 2) (1 / 2 : ℝ) := by
  rw [← interior_closedBall _ (by norm_num)]
  refine interior_maximal ?_ (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
    isOpen_ball (triangleMap_spec h).2.2.1.mdifferentiableOn
    ((triangleMap_spec h).2.1.mono ball_subset_closedBall))
    (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))
  rintro _ ⟨w, hw, rfl⟩
  exact triangleMap_mem_disc h ha hb (mem_ball_zero_iff.1 hw).le

omit ha hb

/-- The arguments in a triangle are between those of its vertices. -/
theorem arg_triangleMap_mem (ha : 0 < a.im) (hb : 0 < b.im) {z : ℂ} (hz : ‖z‖ ≤ 1) (hI : z ≠ I) :
    (triangleMap h z).arg ∈ Icc b.arg a.arg := by
  obtain ⟨s, t, hs, ht, -, e⟩ := (triangleMap_spec h).2.2.2.2.1.le
    (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz))
  have h0 := (triangleMap_eq_zero_iff h hz).not.2 hI
  have hre : (triangleMap h z).re = s * a.re + t * b.re := by rw [e]; simp
  have him : (triangleMap h z).im = s * a.im + t * b.im := by rw [e]; simp
  have hpos : 0 < (triangleMap h z).im := by
    rw [him]
    rcases hs.eq_or_lt with rfl | hs
    · rcases ht.eq_or_lt with rfl | ht
      · exact absurd (by rw [e]; simp) h0
      · rw [zero_mul, zero_add]
        exact mul_pos ht hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hs ha) (mul_nonneg ht hb.le)
  rw [mul_im, conj_re, conj_im] at h
  rw [arg_eq_sub_arctan hpos, arg_eq_sub_arctan ha, arg_eq_sub_arctan hb]
  refine ⟨sub_le_sub_left (Real.arctan_strictMono.monotone ?_) _,
    sub_le_sub_left (Real.arctan_strictMono.monotone ?_) _⟩
  · rw [div_le_div_iff₀ hpos hb, hre, him]
    nlinarith
  · rw [div_le_div_iff₀ ha hpos, hre, him]
    nlinarith

theorem arg_eq_of_mem_segment {w : ℂ} (hw : w ∈ segment ℝ 0 a) (h0 : w ≠ 0) : w.arg = a.arg := by
  obtain ⟨s, t, hs, ht, -, rfl⟩ := hw
  rw [smul_zero, zero_add, real_smul] at h0 ⊢
  exact arg_real_mul a (lt_of_le_of_ne ht fun e => h0 (by rw [← e, ofReal_zero, zero_mul]))

/-- The triangle on the surface. -/
def triangle (q : CayleyDisc.Surface) : Surf := sheet (triangleMap h (CayleyDisc.val q))

theorem triangle_eq_puncture_iff {q : CayleyDisc.Surface} :
    triangle h q = puncture ↔ CayleyDisc.val q = I := by
  rw [← sheet_zero, ← triangleMap_eq_zero_iff h (CayleyDisc.norm_val_le q)]
  exact sheet_injective.eq_iff

include ha hb

theorem continuous_triangle : Continuous (triangle h) :=
  continuousOn_sheet.comp_continuous ((triangleMap_spec h).1.comp_continuous
    CayleyDisc.continuous_val fun q => mem_closedBall_zero_iff.2 (CayleyDisc.norm_val_le q))
    fun q => triangleMap_mem_disc h ha hb (CayleyDisc.norm_val_le q)

theorem mdifferentiableOn_sheet_triangleMap :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => sheet (triangleMap h z)) (ball 0 1) :=
  mdifferentiableOn_sheet.comp (triangleMap_spec h).2.2.1.mdifferentiableOn fun _ hz =>
    triangleMap_mem_ball h ha hb (mem_ball_zero_iff.1 hz)

theorem mdifferentiableAt_triangle (c : Bool) {z : ℂ} (hz : 0 < z.im) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (triangle h ∘ (CayleyDisc.chart c).symm ∘ EuclideanHalfSpace.ofComplex) z := by
  have hlt : ‖CayleyDisc.invCayley c z‖ < 1 := by
    rw [CayleyDisc.norm_invCayley, div_lt_one (norm_pos_iff.2 (CayleyDisc.add_I_ne_zero hz.le)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hc : DifferentiableAt ℂ (CayleyDisc.invCayley c) z :=
    ((differentiableAt_id.sub_const I).const_mul _).div (differentiableAt_id.add_const I)
      (CayleyDisc.add_I_ne_zero hz.le)
  have hf := (mdifferentiableOn_sheet_triangleMap h ha hb).mdifferentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))
  refine (hf.comp z hc.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
  show sheet (triangleMap h (CayleyDisc.val _)) = _
  rw [Function.comp_apply, CayleyDisc.val_chart_symm,
    EuclideanHalfSpace.toComplex_ofComplex (le_of_lt hw)]
  rfl

end Plane

section Surface

variable {j : Fin 2} {i i' : Fin 4} (hi : IsBetween j i) (hi' : IsBetween j i')

include hi

theorem cross_mem_disc : cross j i ∈ disc := by
  obtain ⟨x, hx, e⟩ := exists_cross_eq_mul hi
  rw [e, ← real_smul]
  exact convex_disc.smul_mem_of_zero_mem zero_mem_disc (tip_mem_disc _) (Ioc_subset_Icc_self hx)

theorem cross_im_pos : 0 < (cross j i).im := by
  obtain ⟨x, hx, e⟩ := exists_cross_eq_mul hi
  rw [e, im_ofReal_mul, (tip_re_im _).2]
  exact mul_pos hx.1 (by positivity)

theorem arg_cross : (cross j i).arg = (tip i.castSucc).arg := by
  obtain ⟨x, hx, e⟩ := exists_cross_eq_mul hi
  rw [e, arg_real_mul _ hx.1]

include hi'

theorem im_conj_cross_mul (hlt : i < i') : ((starRingEnd ℂ) (cross j i) * cross j i').im < 0 := by
  have h1 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).trans_le (le_denominator hi)
  have h2 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).trans_le (le_denominator hi')
  have h3 := strictMono_mark (Fin.castSucc_lt_castSucc_iff.2 hlt)
  rw [cross, cross, mul_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im, div_ofReal_re,
    div_ofReal_im]
  simp only [add_re, ofReal_re, I_re, add_im, ofReal_im, I_im, add_zero, zero_add]
  rw [← neg_div, div_mul_div_comm, div_mul_div_comm, ← add_div]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos h1 h2)

/-- **The chord** of a triangle at the puncture. -/
theorem hasChord_triangle (hlt : i < i') {q : CayleyDisc.Surface} (hq : CayleyDisc.val q = I) :
    diagram.HasChord (triangle (im_conj_cross_mul hi hi' hlt)) q
      (Fin.castAdd 4 i, Fin.castAdd 4 i') := by
  set h := im_conj_cross_mul hi hi' hlt
  have hΦ : Continuous fun r => triangleMap h (CayleyDisc.val r) :=
    (triangleMap_spec h).1.comp_continuous CayleyDisc.continuous_val
      fun r => mem_closedBall_zero_iff.2 (CayleyDisc.norm_val_le r)
  have h0 : ∀ r : CayleyDisc.Surface, r ≠ q → CayleyDisc.val r ≠ I := fun r hr e =>
    hr (CayleyDisc.val_injective (e.trans hq.symm))
  have hang : ∀ i : Fin 4, diagram.angle (Fin.castAdd 4 i) = (tip i.castSucc).arg / 2 - π :=
    endAngle_castAdd
  have hU : {r | ‖triangleMap h (CayleyDisc.val r)‖ < 1 / 100} ∈ 𝓝 q := by
    refine (isOpen_lt hΦ.norm continuous_const).mem_nhds ?_
    show ‖triangleMap h (CayleyDisc.val q)‖ < 1 / 100
    rw [(triangleMap_eq_zero_iff h (CayleyDisc.norm_val_le q)).2 hq, norm_zero]
    norm_num
  refine ⟨hlt, {r | ‖triangleMap h (CayleyDisc.val r)‖ < 1 / 100}, hU,
    fun r => (triangleMap h (CayleyDisc.val r)).arg / 2 - π, ?_, fun r hr => ?_,
    fun U' hU' a ha => ?_⟩
  · refine fun r hr => ContinuousAt.continuousWithinAt (ContinuousAt.sub (ContinuousAt.div_const
      (ContinuousAt.comp (continuousAt_arg ?_) hΦ.continuousAt) _) continuousAt_const)
    have hn := CayleyDisc.norm_val_le r
    exact mem_slitPlane_of_mem_disc
      (triangleMap_mem_disc h (cross_mem_disc hi) (cross_mem_disc hi') hn)
      ((triangleMap_eq_zero_iff h hn).not.2 (h0 r hr.2))
  · obtain ⟨h1, h2⟩ := endChart_sheet hr.1
    refine ⟨h1, h2, ?_⟩
    obtain ⟨h3, h4⟩ := arg_triangleMap_mem h (cross_im_pos hi) (cross_im_pos hi')
      (CayleyDisc.norm_val_le r) (h0 r hr.2)
    rw [arg_cross hi] at h4
    rw [arg_cross hi'] at h3
    rw [hang, hang]
    exact ⟨by linarith, by linarith⟩
  · -- points of the circle near the top
    let c : ℝ → CayleyDisc.Surface := fun δ => ⟨exp ((π / 2 + δ : ℝ) * I),
      mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le⟩
    have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
    have hc0 : c 0 = q := CayleyDisc.val_injective (Eq.trans (by
      show exp ((π / 2 + 0 : ℝ) * I) = I
      rw [add_zero, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]) hq.symm)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (hc0.symm ▸ inter_mem hU' hU))
    have hδ : 0 < min (ε / 2) 1 ∧ min (ε / 2) 1 < ε ∧ min (ε / 2) 1 ≤ 1 :=
      ⟨lt_min (half_pos hε) one_pos, (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩
    set δ := min (ε / 2) 1
    have hsin : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ.1 (hδ.2.2.trans_lt (by linarith [Real.pi_gt_three]))
    have mem : ∀ x : ℝ, |x| = δ → Real.sin x ≠ 0 →
        c x ∈ (U' ∩ {r | ‖triangleMap h (CayleyDisc.val r)‖ < 1 / 100} ∩
          (𝓡∂ 2).boundary CayleyDisc.Surface) \ {q} ∧ ‖CayleyDisc.val (c x)‖ = 1 ∧
            0 ≤ (CayleyDisc.val (c x)).im ∧ (CayleyDisc.val (c x)).re = -Real.sin x := by
      intro x hx hs
      have hn : ‖CayleyDisc.val (c x)‖ = 1 := norm_exp_ofReal_mul_I _
      have hre : (CayleyDisc.val (c x)).re = -Real.sin x := by
        show (exp ((π / 2 + x : ℝ) * I)).re = _
        rw [exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi_div_two]
      refine ⟨⟨⟨hball (by simpa [hx] using hδ.2.1), (CayleyDisc.mem_boundary_iff _).2 hn⟩,
        fun e => hs ?_⟩, hn, ?_, hre⟩
      · rw [mem_singleton_iff.1 e, hq, I_re] at hre
        linarith
      · show 0 ≤ (exp ((π / 2 + x : ℝ) * I)).im
        rw [exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi_div_two]
        refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
          linarith [abs_le.1 (hx.le.trans hδ.2.2), Real.pi_gt_three]
    have hne : ∀ x, c x ∉ ({q} : Set CayleyDisc.Surface) →
        triangleMap h (CayleyDisc.val (c x)) ≠ 0 := fun x hx =>
      (triangleMap_eq_zero_iff h (CayleyDisc.norm_val_le _)).not.2 (h0 _ hx)
    have hup := (triangleMap_spec h).2.2.2.2.2.1
    rcases ha with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := mem (-δ) (by rw [abs_neg, abs_of_pos hδ.1])
        (by rw [Real.sin_neg]; exact neg_ne_zero.2 hsin.ne')
      rw [Real.sin_neg, neg_neg] at h4
      refine ⟨_, h1, ?_⟩
      beta_reduce
      rw [hang, ← arg_cross hi, arg_eq_of_mem_segment ((hup _ h2 h3).1 (h4 ▸ hsin.le)) (hne _ h1.2)]
    · obtain ⟨h1, h2, h3, h4⟩ := mem δ (abs_of_pos hδ.1) hsin.ne'
      refine ⟨_, h1, ?_⟩
      beta_reduce
      rw [hang, ← arg_cross hi', arg_eq_of_mem_segment
        ((hup _ h2 h3).2 (h4 ▸ neg_nonpos.2 hsin.le)) (hne _ h1.2)]

/-- The boundary of a triangle lies on two arcs and a circle. -/
theorem triangle_boundary (hlt : i < i') {q : CayleyDisc.Surface} (hq : ‖CayleyDisc.val q‖ = 1) :
    (0 ≤ (CayleyDisc.val q).im →
      (0 ≤ (CayleyDisc.val q).re →
        triangle (im_conj_cross_mul hi hi' hlt) q ∈ range (arc i)) ∧
      ((CayleyDisc.val q).re ≤ 0 →
        triangle (im_conj_cross_mul hi hi' hlt) q ∈ range (arc i'))) ∧
    ((CayleyDisc.val q).im ≤ 0 → triangle (im_conj_cross_mul hi hi' hlt) q ∈ range (beta j)) := by
  have harc : ∀ {i : Fin 4} {w : ℂ}, IsBetween j i → w ∈ segment ℝ 0 (cross j i) →
      sheet w ∈ range (arc i) := fun {i w} hi hw => by
    obtain ⟨x, hx, e⟩ := exists_cross_eq_mul hi
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
    refine (mem_arc_iff (sheetRoot_sq _)).2 ⟨t * x, ⟨mul_nonneg ht hx.1.le, ?_⟩, ?_⟩
    · exact mul_le_one₀ (by linarith) hx.1.le hx.2
    · rw [e, smul_zero, zero_add, real_smul, ofReal_mul, mul_assoc]
  refine ⟨fun hy => ⟨fun hx => harc hi (((triangleMap_spec _).2.2.2.2.2.1 _ hq hy).1 hx),
    fun hx => harc hi' (((triangleMap_spec _).2.2.2.2.2.1 _ hq hy).2 hx)⟩, fun hy => ?_⟩
  obtain ⟨s, t, hs, ht, hst, e⟩ :=
    (triangleMap_spec (im_conj_cross_mul hi hi' hlt)).2.2.2.2.2.2.1 _ hq hy
  obtain ⟨y, hy, ey⟩ := exists_cross_eq_add hi
  obtain ⟨y', hy', ey'⟩ := exists_cross_eq_add hi'
  refine (mem_beta_iff (sheetRoot_sq _)).2 ⟨s * y + t * y', ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg hs hy.1) (mul_nonneg ht hy'.1)
  · nlinarith [hy.2, hy'.2]
  · have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    rw [← e, ey, ey', real_smul, real_smul]
    push_cast
    linear_combination tip (betaEnds j).2 * hst'

/-- **A triangle avoids the region of the basepoint.** -/
theorem triangle_notMem_baseRegion (hlt : i < i') (q : CayleyDisc.Surface) :
    triangle (im_conj_cross_mul hi hi' hlt) q ∉ diagram.baseRegion := fun hmem => by
  set h := im_conj_cross_mul hi hi' hlt
  obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 hmem
  have ha₁ := cross_mem_disc hi
  have hb₁ := cross_mem_disc hi'
  -- off the curves the triangle is open and closed
  have hin : ∀ r, triangle h r ∈ connectedComponentIn (diagram.alphaSet ∪ diagram.betaSet)ᶜ a →
      triangle h r ∈ (fun z => sheet (triangleMap h z)) '' ball 0 1 := fun r hr => by
    refine ⟨_, mem_ball_zero_iff.2 (lt_of_le_of_ne (CayleyDisc.norm_val_le r) fun h1 => ?_), rfl⟩
    obtain ⟨h2, h3⟩ := triangle_boundary hi hi' hlt h1
    refine connectedComponentIn_subset _ _ hr ?_
    rcases le_total 0 (CayleyDisc.val r).im with hy | hy
    · rcases le_total 0 (CayleyDisc.val r).re with hx | hx
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, (h2 hy).1 hx⟩))
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i', (h2 hy).2 hx⟩))
    · exact Or.inr (mem_iUnion.2 ⟨j, h3 hy⟩)
  have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn isOpen_ball
      (mdifferentiableOn_sheet_triangleMap h ha₁ hb₁)
      ((sheet_injective.comp_injOn ((triangleMap_spec h).2.1.mono ball_subset_closedBall))))
    (isCompact_range (continuous_triangle h ha₁ hb₁)).isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 ?_) (fun b hb => ?_) ⟨_, hc, hin q hc⟩
  · obtain ⟨z, hz, e⟩ := hsub
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hc⟩))
    obtain ⟨r, -, rfl⟩ := ha
    obtain ⟨e1, -⟩ := (pt_eq_pt_iff (sheetRoot_sq _) (endMap_sq r)).1
      (e.trans (congrFun endChart_spec.2.2.1 _))
    have hv := mem_ball_iff.1 (triangleMap_mem_ball h ha₁ hb₁ (mem_ball_zero_iff.1 hz))
    rw [e1, show ((r : ℂ) / 10) ^ 2 = ((r / 10) ^ 2 : ℝ) by push_cast; ring, ofReal_im] at hv
    exact (normSq_nonneg _).not_gt hv
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, ball_subset_closedBall hz⟩, rfl⟩
  · by_cases h1 : b ∈ range (triangle h)
    · obtain ⟨r, rfl⟩ := h1
      exact Or.inl (hin r hb)
    · exact Or.inr h1

end Surface

end BorderedFloer.GenusTwo

end
