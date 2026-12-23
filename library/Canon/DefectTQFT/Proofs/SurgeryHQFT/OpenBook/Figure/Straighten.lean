/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.SmoothCells

/-!
# Standing the rays of a tetrahedron of the book along the direction of its fibres

For a direction `(a, b, 1)` with `|a|` and `|b|` below `1 / 2`, such as the slope of any cut
quadrilateral, a bijection of the model tetrahedron as near the identity as wished stands the
inward rays at the middles of the faces along it, and keeps every other point of a piece away
from the faces by a fixed depth.  It is the identity away from the faces and the height of the
straightened legs is strictly monotone.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.fderiv_straighten_ray`: the derivative on the legs.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.exists_straighten`: the bijection and the depth.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex)
open MoveBall (shiftBy slide rise shiftBound solid)

/-- The direction of a shift has bounded length. -/
theorem norm_slide_le {e : ℝ × ℝ} {m : ℝ} (hm : 0 < m) (h₁ : |e.1| ≤ 1 / 2 - m)
    (h₂ : |e.2| ≤ 1 / 2 - m) (j : Fin 4) : ‖slide e j‖ ≤ 1 + 1 / (2 * m) := by
  have hd : ‖((e.1, e.2, 1) : ℝ × ℝ × ℝ)‖ ≤ 1 := by
    simp [Prod.norm_def, Real.norm_eq_abs]
    constructor <;> linarith
  have hl : ‖DualModel.leg j 1‖ ≤ 1 := by
    rw [DualModel.leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, vertex, Prod.norm_def] <;> norm_num
  refine (norm_add_le _ _).trans (add_le_add hl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (MoveBall.abs_rise_le hm h₁ h₂ j) hd (norm_nonneg _) (by positivity)).trans_eq
    (mul_one _)

/-- Where all barycentric coordinates are at least `δ / 4`, both depths are at least `δ`. -/
theorem le_depths {δ : ℝ} {v : ℝ × ℝ × ℝ} (h : ∀ i, δ / 4 ≤ bary v i) :
    δ ≤ MoveBall.lowerDepth v ∧ δ ≤ MoveBall.upperDepth v := by
  rw [MoveBall.lowerDepth_eq, MoveBall.upperDepth_eq]
  exact ⟨by linarith [le_min (h 0) (h 2)], by linarith [le_min (h 1) (h 3)]⟩

/-- The height of a straightened leg has a derivative that vanishes nowhere, when the scale is
small against the distance of the slope to the diagonals. -/
theorem deriv_straighten_leg_ne_zero {c : ℝ} {e : ℝ × ℝ} {m : ℝ} (hc : 0 < c ∧ c ≤ 1)
    (hm : 0 < m) (h₁ : |e.1| ≤ 1 / 2 - m) (h₂ : |e.2| ≤ 1 / 2 - m) (hcm : √c ≤ m) (j : Fin 4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun x => (MoveBall.straighten c e (DualModel.leg j x)).2.2) t ≠ 0 := by
  set o := RibbonGraphB.outward (DualModel.isUpper j)
  have ho : |o| = 1 := DualModel.abs_outward _
  have hz : ∀ x, (DualModel.leg j x).2.2 = o * (1 / 20 + 17 / 60 * x) := fun _ => rfl
  have hleg : HasDerivAt (fun x => (DualModel.leg j x).2.2) (o * (17 / 60)) t := by
    simp only [hz]
    simpa using (((hasDerivAt_id t).const_mul (17 / 60 : ℝ)).const_add (1 / 20 : ℝ)).const_mul o
  have hnear : ∀ i, Continuous fun x => bary (DualModel.leg j x) i := fun i =>
    (DualModel.contDiff_bary_apply i).continuous.comp (DualModel.contDiff_leg j).continuous
  have hsc : √c ≤ 1 := Real.sqrt_le_one.2 hc.2
  have hne : o * (17 / 60) ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, abs_zero] at ho; norm_num at ho) (by norm_num)
  rcases lt_or_ge (√c / 800) (bary (DualModel.leg j t) j) with hj | hj
  · have hev : ∀ᶠ x in nhds t, ∀ i, √c / 800 < bary (DualModel.leg j x) i := by
      refine Filter.eventually_all.2 fun i => (hnear i).continuousAt.eventually (lt_mem_nhds ?_)
      rcases eq_or_ne i j with rfl | hi
      · exact hj
      · linarith [DualModel.tenth_le_bary_leg hi ht]
    rw [(hleg.congr_of_eventuallyEq (hev.mono fun x hx => ?_)).deriv]
    · exact hne
    · simp only [MoveBall.straighten_eq_self fun i => MoveBall.shiftBy_eq_zero hc.1 (hx i).le]
  · have h45 : 4 / 5 < t := by
      rcases ht.2.lt_or_eq with h | h
      · refine (MoveBall.four_fifths_le_of_bary_leg_le (j := j) ⟨ht.1,
          h⟩ (by linarith)).lt_of_ne fun e => ?_
        rw [← e, TetraSystem.leg_eq_inward le_rfl, DualModel.bary_inward,
          Fin.insertNth_apply_same] at hj
        linarith
      · rw [h]; norm_num
    have hev : (fun x => (MoveBall.straighten c e (DualModel.leg j x)).2.2) =ᶠ[nhds t] fun x =>
        (DualModel.leg j x).2.2 + MoveBall.scaledPush c (17 / 20 * (1 - x)) * (slide e j).2.2 := by
      filter_upwards [Ioo_mem_nhds h45 (show t < 2 by linarith [ht.2])] with x hx
      have hl := TetraSystem.leg_eq_inward (j := j) hx.1.le
      have hb : ∀ i ≠ j, 1 / 10 ≤ bary (DualModel.leg j x) i := fun i hi => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [hl, DualModel.bary_inward, Fin.insertNth_apply_succAbove]
        fin_cases k <;> simp <;> linarith [hx.1, hx.2]
      have hb' : 4 * bary (DualModel.leg j x) j = 17 / 20 * (1 - x) := by
        rw [hl, DualModel.bary_inward, Fin.insertNth_apply_same]
        ring
      rw [MoveBall.straighten_eq hc (j := j) fun i hi => by linarith [hb i hi], shiftBy,
        MoveBall.window_eq_one hb, hb', mul_one]
      simp
    have hA := (((MoveBall.hasDerivAt_scaledPush hc.1 (17 / 20 * (1 -
        t))).differentiableAt.hasDerivAt).comp
      t (((hasDerivAt_id t).const_sub 1).const_mul (17 / 20 : ℝ))).mul_const (slide e j).2.2
    rw [((hleg.add hA).congr_of_eventuallyEq hev).deriv]
    have hA₀ : -(√c / 100) ≤ deriv (MoveBall.scaledPush c) (17 / 20 * (1 - t)) :=
      MoveBall.le_deriv_scaledPush hc.1 (by linarith [ht.2])
    generalize deriv (MoveBall.scaledPush c) (17 / 20 * (1 - t)) = A at hA₀ ⊢
    -- the slide rises against the leg, at most at the rate that the scale allows
    obtain ⟨r, hr₀, hr₁, hr⟩ : ∃ r, 0 ≤ r ∧ r ≤ 1 / (2 * m) ∧
        (slide e j).2.2 = o * (-r) := by
      have hr := MoveBall.abs_rise_le hm h₁ h₂ j
      have hd : 0 < -o * MoveBall.baryRate j (e.1, e.2, 1) ∧
          -o * MoveBall.baryRate j (e.1, e.2, 1) ≤ 1 / 2 := by
        obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (abs_le.1 h₁) (abs_le.1 h₂)
        fin_cases j <;> simp [o, MoveBall.baryRate, bary, DualModel.isUpper,
            RibbonGraphB.outward] <;>
          constructor <;> linarith
      have h2 : 1 / 2 ≤ -o * rise e j := by
        rw [rise, show -o * (1 / (4 * MoveBall.baryRate j (e.1, e.2, 1))) =
          1 / (4 * (-o * MoveBall.baryRate j (e.1, e.2, 1))) by
            rcases (abs_eq one_pos.le).1 ho with h | h <;> rw [h] <;> ring,
          le_div_iff₀ (by linarith [hd.1])]
        linarith [hd.2]
      refine ⟨-o * rise e j - 1 / 3, by linarith, ?_, ?_⟩
      · have : -o * rise e j ≤ |rise e j| := by
          rcases (abs_eq one_pos.le).1 ho with h | h <;> rw [h] <;>
            linarith [le_abs_self (rise e j), neg_abs_le (rise e j)]
        linarith
      · simp only [slide, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hz, mul_one]
        rcases (abs_eq one_pos.le).1 ho with h | h <;> rw [h] <;> ring
    have hAr : -(1 / 3) < A * r := by
      rcases le_or_gt 0 A with h | h
      · linarith [mul_nonneg h hr₀]
      · have : A * (1 / (2 * m)) ≤ A * r := mul_le_mul_of_nonpos_left hr₁ h.le
        have : -(1 / 200) ≤ A * (1 / (2 * m)) := by
          rw [mul_one_div, le_div_iff₀ (by linarith)]
          linarith
        linarith
    rw [hr, show o * (17 / 60) + A * (17 / 20 * -1) * (o * -r) = o * (17 / 60) * (1 + 3 * (A * r))
        by
      ring]
    exact mul_ne_zero hne (by linarith)

/-- **The derivative on the straight end of a leg**: along the leg the direction passes from that
of the leg to that of the slope, and the directions of the face stay. -/
theorem fderiv_straighten_ray {c : ℝ} {e : ℝ × ℝ} (hc : 0 < c ∧ c ≤ 1) (j : Fin 4) {σ : ℝ}
    (hσ : σ ∈ Icc (4 / 5 : ℝ) 1) :
    ∃ a ∈ Icc (-(√c / 100)) 1,
      (∀ v, MoveBall.baryRate j v = 0 →
        fderiv ℝ (MoveBall.straighten c e) (σ • DualModel.leg j 1) v = v) ∧
      fderiv ℝ (MoveBall.straighten c e) (σ • DualModel.leg j 1) (DualModel.leg j 1) =
        (1 - a) • DualModel.leg j 1 - (a * rise e j) • (e.1, e.2, 1) := by
  set u := DualModel.leg j 1 with hu
  set w := σ • u
  have hw : w = TetraSystem.inward j 0 0 (1 - σ) := by
    rw [TetraSystem.inward_zero_zero, sub_sub_cancel]
  have hbj : 4 * bary w j = 1 - σ := by
    rw [hw, DualModel.bary_inward, Fin.insertNth_apply_same]
    ring
  have hbi : ∀ i ≠ j, 1 / 10 < bary w i := fun i hi => by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hw, DualModel.bary_inward, Fin.insertNth_apply_succAbove]
    fin_cases k <;> simp <;> linarith [hσ.1]
  have hev : MoveBall.straighten c e =ᶠ[nhds w] fun z =>
      z + MoveBall.scaledPush c (4 * bary z j) • slide e j := by
    have h : ∀ᶠ z in nhds w, ∀ i ≠ j, 1 / 10 < bary z i := by
      refine Filter.eventually_all.2 fun i => ?_
      rcases eq_or_ne i j with rfl | hi
      · exact Filter.Eventually.of_forall fun _ h => absurd rfl h
      · filter_upwards [(DualModel.contDiff_bary_apply i).continuous.continuousAt.eventually
          (lt_mem_nhds (hbi i hi))] with z hz _ using hz
    filter_upwards [h] with z hz
    rw [MoveBall.straighten_eq hc (j := j) fun i hi => by linarith [hz i hi], shiftBy,
      MoveBall.window_eq_one fun i hi => (hz i hi).le, mul_one]
  set a := deriv (MoveBall.scaledPush c) (1 - σ) with ha
  have hv : ∀ v, fderiv ℝ (MoveBall.straighten c e) w v =
      v + (a * (4 * MoveBall.baryRate j v)) • slide e j := fun v => by
    have hp : HasDerivAt (fun t : ℝ => MoveBall.scaledPush c (4 * bary (w + t • v) j))
        (a * (4 * MoveBall.baryRate j v)) 0 := by
      simp only [MoveBall.bary_add_smul]
      exact ((MoveBall.hasDerivAt_scaledPush hc.1 (1 - σ)).differentiableAt.hasDerivAt).comp_of_eq
        (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).const_mul 4 |>.congr_deriv
          (by simp)) (by simp [hbj])
    have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    rw [hev.fderiv_eq]
    refine ((DifferentiableAt.hasFDerivAt ?_).comp_hasDerivAt_of_eq 0 hline (by simp)).unique
      (hline.add (hp.smul_const (slide e j)))
    exact ((MoveBall.contDiff_straighten c e).differentiable (by simp) w).congr_of_eventuallyEq
      hev.symm
  have ha₁ : a ≤ 1 := by
    rw [ha, (MoveBall.hasDerivAt_scaledPush hc.1 _).deriv]
    have h₁ := mul_le_one₀ (Real.smoothSaturation.slope_mem (shiftBound / 2) ((1 - σ) / c)).2
      (MoveBall.fade_mem ((1 - σ) / √c)).1 (MoveBall.fade_mem ((1 - σ) / √c)).2
    have h₂ : 0 ≤ c * Real.smoothSaturation (shiftBound / 2) ((1 - σ) / c) *
        (deriv Real.smoothTransition (400 * ((1 - σ) / √c) - 1) * (400 / √c)) :=
      mul_nonneg (mul_nonneg hc.1.le
        (MoveBall.saturation_mem (div_nonneg (sub_nonneg.2 hσ.2) hc.1.le)).1)
        (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity))
    linarith
  refine ⟨a, ⟨MoveBall.le_deriv_scaledPush hc.1 (sub_nonneg.2 hσ.2), ha₁⟩,
    fun v h => by rw [hv, h, mul_zero, mul_zero, zero_smul, add_zero], ?_⟩
  have hju : MoveBall.baryRate j u = -1 / 4 := by
    rw [MoveBall.baryRate, hu, DualModel.leg_one]
    fin_cases j <;> simp [Fin.sum_univ_four, bary, vertex] <;> norm_num
  rw [hv, hju, slide, ← hu]
  module

/-- **Straightening along any slope**: a smooth bijection of the tetrahedron near the identity
that fixes the boundary, keeps the orientation and stands the rays at the middles of the faces
along `(a, b, 1)`; a point of a piece either has both depths `δ` afterwards or is on such a
ray.  It is the identity where all barycentric coordinates are at least `η`, and the height of
the straightened legs is strictly monotone. -/
theorem exists_straighten {e : ℝ × ℝ} (he : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∃ δ > 0, ContDiff ℝ ∞ S ∧ BijOn S solid solid ∧
      (∀ w i, bary w i = 0 → S w = w) ∧
      (∀ w ∈ solid, 0 < det3 (fderiv ℝ S w (1, 0, 0)) (fderiv ℝ S w (0, 1, 0))
        (fderiv ℝ S w (0, 0, 1))) ∧
      (∀ j u v s, |u| ≤ δ → |v| ≤ δ → 0 ≤ s → s ≤ δ → S (TetraSystem.inward j u v s) =
        TetraSystem.inward j u v 0 + (s * rise e j) • (e.1, e.2, 1)) ∧
      (∀ w ∈ solid, ‖S w - w‖ ≤ η) ∧
      (∀ w, (∀ i, η ≤ bary w i) → S w = w) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => (S (DualModel.leg j x)).2.2) t ≠ 0) ∧
      (∀ j, ∀ σ ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-η) 1,
        (∀ v, MoveBall.baryRate j v = 0 → fderiv ℝ S (σ • DualModel.leg j 1) v = v) ∧
        fderiv ℝ S (σ • DualModel.leg j 1) (DualModel.leg j 1) =
          (1 - a) • DualModel.leg j 1 - (a * rise e j) • (e.1, e.2, 1)) ∧
      ∀ w, MoveBall.IsPiecePoint w →
        (δ ≤ MoveBall.lowerDepth (S w) ∧ δ ≤ MoveBall.upperDepth (S w)) ∨
          ∃ j s, 0 < s ∧ s ≤ δ ∧ w = TetraSystem.inward j 0 0 s := by
  set m := min (1 / 2 - |e.1|) (1 / 2 - |e.2|)
  have hm : 0 < m := lt_min (sub_pos.2 he.1) (sub_pos.2 he.2)
  have hm₁ : |e.1| ≤ 1 / 2 - m := by linarith [min_le_left (1 / 2 - |e.1|) (1 / 2 - |e.2|)]
  have hm₂ : |e.2| ≤ 1 / 2 - m := by linarith [min_le_right (1 / 2 - |e.1|) (1 / 2 - |e.2|)]
  have hm₀ : m ≤ 1 / 2 := by linarith [abs_nonneg e.1]
  set c := (m * min 1 η) ^ 2 with hcdef
  have hq : 0 < m * min 1 η := mul_pos hm (lt_min one_pos hη)
  have hc : 0 < c := pow_pos hq 2
  have hsqrt : √c = m * min 1 η := Real.sqrt_sq hq.le
  have hqm : m * min 1 η ≤ m := mul_le_of_le_one_right hm.le (min_le_left _ _)
  have hcq : c ≤ m * min 1 η := by
    rw [hcdef, sq]
    exact mul_le_of_le_one_left hq.le (by linarith)
  have hcm : c ≤ m := hcq.trans hqm
  have hsc : MoveBall.IsScale c e := ⟨hc, by linarith, by linarith, by linarith⟩
  have hc' : 0 < c ∧ c ≤ 1 := ⟨hc, hsc.le_one⟩
  have hb : shiftBound = 1 / 1000000 := rfl
  refine ⟨MoveBall.straighten c e, c * (shiftBound / 2), mul_pos hc (by norm_num [hb]),
    MoveBall.contDiff_straighten c e,
    ⟨fun w hw => MoveBall.straighten_mem hsc hw, MoveBall.straighten_injOn hsc,
      MoveBall.straighten_surjOn hsc⟩,
    fun w i h => MoveBall.straighten_boundary h,
    fun w hw => MoveBall.det3_straighten_pos hsc hw, fun j u v s hu hv hs₀ hs => ?_,
    fun w hw => ?_,
    fun w h => MoveBall.straighten_eq_self fun j => MoveBall.shiftBy_eq_zero hc
      (le_trans ?_ (h j)),
    fun j t ht => deriv_straighten_leg_ne_zero hc' hm hm₁ hm₂ (hsqrt.trans_le hqm) j ht,
    fun j σ hσ => ?_, fun w hw => ?_⟩
  · exact MoveBall.straighten_inward hc' j (by rwa [abs_of_nonneg hs₀]) (by rw [hb] at hu; linarith)
      (by rw [hb] at hv; linarith)
  · by_cases h : ∀ j, shiftBy c j w = 0
    · rw [MoveBall.straighten_eq_self h, sub_self, norm_zero]
      exact hη.le
    simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨-, hi⟩ := MoveBall.shiftBy_ne_zero hc' hj
    obtain ⟨p₀, p₁⟩ := MoveBall.shiftBy_mem hc (hw j)
    rw [MoveBall.straighten_eq hc' (j := j) fun i hne => by linarith [hi i hne],
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg p₀]
    refine (mul_le_mul p₁ (norm_slide_le hm hm₁ hm₂ j) (norm_nonneg _) (p₀.trans p₁)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcq (by norm_num [hb]))
      (by positivity)).trans ?_
    calc m * min 1 η * shiftBound * (1 + 1 / (2 * m)) = min 1 η * (shiftBound * (m + 1 / 2)) := by
          field_simp
      _ ≤ η * 1 := mul_le_mul (min_le_right _ _) (by rw [hb]; linarith)
          (by rw [hb]; positivity) hη.le
      _ = η := mul_one η
  · rw [hsqrt]
    have := mul_le_mul hm₀ (min_le_right 1 η) (lt_min one_pos hη).le (by norm_num)
    linarith
  · obtain ⟨a, ha, h⟩ := fderiv_straighten_ray hc' j hσ
    refine ⟨a, ⟨le_trans ?_ ha.1, ha.2⟩, h⟩
    rw [hsqrt]
    have := mul_le_mul hm₀ (min_le_right 1 η) (lt_min one_pos hη).le (by norm_num)
    linarith
  · rcases hw with ⟨h₁, -⟩ | ⟨j, h₀, hj, h⟩
    · rw [MoveBall.straighten_eq_self fun j => by_contra fun hne => by
        linarith [(MoveBall.shiftBy_ne_zero hc' hne).1, h₁ j]]
      exact Or.inl (le_depths fun i => by rw [hb]; linarith [h₁ i, hsc.le_one])
    rcases le_or_gt (4 * bary w j) (c * (shiftBound / 2)) with hs | hs
    · refine Or.inr ⟨j, 4 * bary w j, by linarith, hs, DualModel.bary_injective ?_⟩
      rw [DualModel.bary_inward]
      refine funext fun i => ?_
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [Fin.insertNth_apply_same]
        ring
      · rw [Fin.insertNth_apply_succAbove, h _ (Fin.succAbove_ne j k)]
        fin_cases k <;> simp <;> ring
    · have hi : ∀ i ≠ j, 1 / 800 ≤ bary w i := fun i hi => by rw [h i hi]; linarith
      rw [MoveBall.straighten_eq hc' hi]
      refine Or.inl (le_depths fun i => ?_)
      rcases eq_or_ne i j with rfl | hne
      · rw [MoveBall.bary_add_slide hsc]
        linarith
      · have := abs_le.1 (MoveBall.abs_bary_shift_le hsc i j h₀.le)
        rw [hb] at this ⊢
        rw [h i hne] at this
        linarith [hsc.le_one]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
