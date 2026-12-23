/-
A handleslide of the standard diagram of genus two.
-/
import Canon.Lemmas.FloerAnalysis.BP.SlideAlong
import Canon.Lemmas.FloerAnalysis.BP.SlidePants
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# A handleslide of genus two

The connected sum of two tori, each with its two coordinate circles, is the standard diagram of
genus two of the three-sphere.  An arc through the neck from one lower circle to the other slides
the second one over the first.  The slid circle meets both upper circles, since a circle that
crosses one boundary circle of the pair of pants once has to leave through another one.

## Main definitions

* `FloerAnalysis.GenusTwoSlide.diagram`: the standard diagram with one basepoint.

## Main results

* `FloerAnalysis.GenusTwoSlide.ncard_inter`: its lower and upper circles meet in pairs.
* `FloerAnalysis.GenusTwoSlide.exists_inter_nonempty`: a slide changes what a circle meets.
* `FloerAnalysis.GenusTwoSlide.exists_isHandleslide`: the handleslide.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FloerAnalysis.GenusTwoSlide

open Stab TorusCircles BP

/-- A smooth function that is bounded by `C` and grows on `[0, 1]` from `-L` to more than `L`. -/
theorem exists_profile {L C : ℝ} (hL : 0 < L) (hC : L < C) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, |u t| ≤ C) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv u t) ∧
      u 0 = -L ∧ ∃ b ∈ Ioo (0 : ℝ) 1, u b = L := by
  have hC0 : 0 < C := hL.trans hC
  set a := Real.arcsin (L / C)
  have ha : 0 < a := Real.arcsin_pos.2 (div_pos hL hC0)
  have ha' : a < π / 2 := Real.arcsin_lt_pi_div_two.2 ((div_lt_one hC0).2 hC)
  have hsin : Real.sin a = L / C :=
    Real.sin_arcsin (by linarith [div_pos hL hC0]) ((div_lt_one hC0).2 hC).le
  set k := 3 * a / 2 + π / 4
  have hk : 0 < k := by positivity
  have hd : ∀ t, HasDerivAt (fun t => C * Real.sin (-a + k * t)) (C * (Real.cos (-a + k * t) * k)) t :=
    fun t => ((((hasDerivAt_id t).const_mul k).const_add (-a)).sin.const_mul C).congr_deriv (by simp)
  refine ⟨fun t => C * Real.sin (-a + k * t), by fun_prop, fun t => ?_, fun t ht => ?_, ?_,
    2 * a / k, ⟨by positivity, (div_lt_one hk).2 (by simp only [k]; linarith)⟩, ?_⟩
  · rw [abs_mul, abs_of_pos hC0]
    exact mul_le_of_le_one_right hC0.le (Real.abs_sin_le_one _)
  · rw [(hd t).deriv]
    refine mul_pos hC0 (mul_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) hk)
    · nlinarith [ht.1, ha', mul_nonneg hk.le ht.1]
    · have : k * t ≤ k := mul_le_of_le_one_right hk.le ht.2
      simp only [k] at this ⊢
      linarith
  · simp only [mul_zero, add_zero, Real.sin_neg, hsin]
    field_simp
  · simp only [mul_div_cancel₀ _ hk.ne']
    rw [show -a + 2 * a = a by ring, hsin]
    field_simp

/-- The torus with its two coordinate circles and a basepoint off them. -/
abbrev factor : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := GenusOneDiagrams.riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := meridianCurve 1
  upper := longitudeCurve 1
  w := fun _ => AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2))
  lower_isSmoothEmbedding := isSmoothEmbedding_meridianCurve _
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve _
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun i j s t _ => velocity_cross _ _ i j s t
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun m h => by
    rcases h with h | h
    · exact GenusOneDiagrams.secondPoint_ne_one (mem_meridian.1 h)
    · exact GenusOneDiagrams.secondPoint_ne_one
        ((mem_longitude (q := AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2)))).1 h)
  lower_component := fun p hp =>
    ⟨0, mem_compl_meridian (p := AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2)))
      GenusOneDiagrams.secondPoint_ne_one (fun h => hp (mem_meridian.2 h)),
      fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun p hp =>
    ⟨0, mem_compl_longitude (p := AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2)))
      GenusOneDiagrams.secondPoint_ne_one (fun h => hp (mem_longitude.2 h)),
      fun _ _ => Subsingleton.elim _ _⟩

/-- The inverse of the coordinate at the puncture. -/
theorem coord_symm_apply (v : ℂ) : (torusCoordinates.coord 0).symm v =
    AngleTorus.mk (Circle.exp (π + v.re / 4)) (Circle.exp (π + v.im / 4)) := by
  show (chartAt ℂ torusCenter).symm ((4 : ℂ)⁻¹ * v + 0) = _
  rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, add_zero]
  refine (AngleTorus.chart_symm_apply torusCenter _).trans ?_
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.exp_add, Circle.exp_add,
    div_eq_inv_mul, div_eq_inv_mul]
  rfl

/-- The disc at the puncture avoids the circles and the basepoint. -/
theorem disjoint_source : Disjoint (torusCoordinates.coord 0).source
    (Manifold3.circleSet factor.lower ∪ Manifold3.circleSet factor.upper ∪ range factor.w) := by
  refine Set.disjoint_right.2 ?_
  rintro q ((h | h) | ⟨m, rfl⟩)
  · have e : q = AngleTorus.mk q.1 1 := Prod.ext rfl (mem_meridian.1 h)
    rw [e]
    exact (mk_notMem_torusCoord_source _).1
  · have e : q = AngleTorus.mk 1 q.2 := Prod.ext (mem_longitude.1 h) rfl
    rw [e]
    exact (mk_notMem_torusCoord_source _).2
  · intro h
    have hv := (torusCoordinates.coord 0).map_source h
    have he := (torusCoordinates.coord 0).left_inv h
    set v := torusCoordinates.coord 0 (factor.w m)
    rw [torusCoordinates_target, mem_ball_zero_iff] at hv
    have hre := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt hv)
    rw [coord_symm_apply] at he
    refine GenusOneDiagrams.exp_ne_exp (x := π + v.re / 4) (y := π / 2) ?_ ?_ (congrArg Prod.fst he)
    · linarith [Real.pi_gt_three]
    · rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three]

/-- The standard diagram of genus two with one basepoint. -/
def diagram : PointedDiagram :=
  modelDiagram factor torusCoordinates torusCoordinates_target disjoint_source

/-! ### The arc through the neck -/

/-- The point of the torus above or below the puncture, at the signed distance `r`. -/
def vertical (r : ℝ) : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp (π + r))

/-- The inverse of the coordinate on the imaginary axis. -/
theorem coord_symm_mul_I (y : ℝ) :
    (torusCoordinates.coord 0).symm (y * Complex.I) = vertical (y / 4) := by
  rw [coord_symm_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_div, add_zero, vertical]

/-- The points of the coordinate disc are not the points of the vertical that are farther away. -/
theorem coord_symm_ne {v : ℂ} {r : ℝ} (hv : |v.im| ≤ 4) (h : |v.im| / 4 < |r|)
    (h' : |r| ≤ 9 / 2) : (torusCoordinates.coord 0).symm v ≠ vertical r := by
  intro he
  rw [coord_symm_apply] at he
  refine GenusOneDiagrams.exp_ne_exp (x := π + v.im / 4) (y := π + r) (fun e => ?_) ?_
    (congrArg Prod.snd he)
  · obtain rfl : r = v.im / 4 := by linarith
    rw [abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)] at h
    exact h.false
  · have h1 := abs_le.1 hv
    have h2 := abs_le.1 h'
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three]

/-- The vertical is cut off near the puncture. -/
theorem vertical_mem_oldMap_source {r : ℝ} (h : 1 / 16 < |r|) (h' : |r| ≤ 9 / 2) :
    vertical r ∈ (oldMap torusCoordinates).source ∧
      vertical r ∈ (newMap torusCoordinates).source := by
  rw [oldMap_source, newMap_source _ torusCoordinates_target, and_self]
  rintro ⟨v, hv, he⟩
  have him := (Complex.abs_im_le_norm v).trans (mem_closedBall_zero_iff.1 hv)
  exact coord_symm_ne (by linarith) (by linarith) h' he

/-- The vertical leaves the coordinate disc at distance one. -/
theorem vertical_notMem_source {r : ℝ} (h : 1 ≤ |r|) (h' : |r| ≤ 9 / 2) :
    vertical r ∉ (torusCoordinates.coord 0).source := by
  intro hm
  have hv := (torusCoordinates.coord 0).map_source hm
  rw [torusCoordinates_target, mem_ball_zero_iff] at hv
  have him := (Complex.abs_im_le_norm _).trans_lt hv
  exact coord_symm_ne him.le (by linarith) h' ((torusCoordinates.coord 0).left_inv hm)

/-- Below the puncture of the first torus comes, through the neck, the part above the puncture of
the second one. -/
theorem oldMap_vertical {x : ℝ} (h : |x| < Real.log 4) :
    oldMap torusCoordinates (vertical (-(Real.exp (-x) / 4))) =
      newMap torusCoordinates (vertical (Real.exp x / 4)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 : Real.exp (-x) < 4 := (Real.lt_log_iff_exp_lt four_pos).1 (by linarith)
  have h4 : 1 / 4 < Real.exp (-x) := by
    rw [one_div, Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos x) ((Real.lt_log_iff_exp_lt four_pos).1 h2)
  have hr : |(-(Real.exp (-x) / 4))| = Real.exp (-x) / 4 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hv : vertical (-(Real.exp (-x) / 4)) =
      (torusCoordinates.coord 0).symm ((-Real.exp (-x) : ℝ) * Complex.I) := by
    rw [coord_symm_mul_I, neg_div]
  have ht : ((-Real.exp (-x) : ℝ) * Complex.I : ℂ) ∈ (torusCoordinates.coord 0).target := by
    rw [torusCoordinates_target, mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h3
  rw [oldMap_eq_newMap torusCoordinates
      (vertical_mem_oldMap_source (by rw [hr]; linarith) (by rw [hr]; linarith)).1
      (hv ▸ (torusCoordinates.coord 0).map_target ht), hv, (torusCoordinates.coord 0).right_inv ht]
  have hi : (((-Real.exp (-x) : ℝ) : ℂ) * Complex.I)⁻¹ = (Real.exp x : ℝ) * Complex.I := by
    rw [mul_inv, Complex.inv_I, Complex.ofReal_neg, inv_neg, neg_mul_neg, ← Complex.ofReal_inv,
      Real.exp_neg, inv_inv]
  rw [hi, coord_symm_mul_I]

/-- The arc through the neck. -/
def arcPoint (x : ℝ) : ModelSurface torusCoordinates :=
  if x < Real.log 4 then oldMap torusCoordinates (vertical (-(Real.exp (-x) / 4)))
  else newMap torusCoordinates (vertical (Real.exp x / 4))

variable {x : ℝ}

/-- The distances from the punctures on the arc. -/
theorem bounds (hx : |x| ≤ Real.log 18) :
    |(-(Real.exp (-x) / 4))| = Real.exp (-x) / 4 ∧ |Real.exp x / 4| = Real.exp x / 4 ∧
      Real.exp (-x) / 4 ≤ 9 / 2 ∧ Real.exp x / 4 ≤ 9 / 2 ∧
      (x < Real.log 4 → 1 / 16 < Real.exp (-x) / 4) ∧
      (-Real.log 4 < x → 1 / 16 < Real.exp x / 4) ∧ (Real.log 4 ≤ x → 1 ≤ Real.exp x / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have h3 : Real.exp x ≤ 18 := (Real.le_log_iff_exp_le (by norm_num)).1 h2
  have h4 : Real.exp (-x) ≤ 18 := (Real.le_log_iff_exp_le (by norm_num)).1 (by linarith)
  refine ⟨by rw [abs_neg, abs_of_pos (by positivity)], abs_of_pos (by positivity), by linarith,
    by linarith, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := inv_strictAnti₀ (Real.exp_pos x) ((Real.lt_log_iff_exp_lt four_pos).1 h)
    rw [Real.exp_neg]
    linarith
  · have := inv_strictAnti₀ (Real.exp_pos (-x))
      ((Real.lt_log_iff_exp_lt four_pos).1 (by linarith : -x < Real.log 4))
    rw [Real.exp_neg, inv_inv] at this
    linarith
  · have := (Real.log_le_iff_le_exp four_pos).1 h
    linarith

/-- The arc in the second torus. -/
theorem arcPoint_eq (h : -Real.log 4 < x) :
    arcPoint x = newMap torusCoordinates (vertical (Real.exp x / 4)) := by
  rw [arcPoint]
  split_ifs with h'
  · exact oldMap_vertical (abs_lt.2 ⟨h, h'⟩)
  · rfl

/-- The vertical meets the lower circle of the torus at distance `π` from the puncture. -/
theorem abs_eq_pi {r : ℝ} (h : |r| ≤ 9 / 2) (he : (vertical r).2 = 1) : |r| = π := by
  have hpi := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 h
  by_contra hne
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at hne
    refine GenusOneDiagrams.exp_ne_exp (x := π + r) (y := 2 * π) (fun e => hne (by linarith)) ?_
      (he.trans Circle.exp_two_pi.symm)
    rw [abs_lt]
    constructor <;> linarith
  · rw [abs_of_nonpos h0] at hne
    refine GenusOneDiagrams.exp_ne_exp (x := π + r) (y := 0) (fun e => hne (by linarith)) ?_
      (he.trans Circle.exp_zero.symm)
    rw [abs_lt]
    constructor <;> linarith

/-- The circles of the diagram. -/
theorem circles :
    diagram.lower (Fin.castSucc (0 : Fin 1)) = oldMap torusCoordinates ∘ meridianCurve 1 0 ∧
      diagram.lower (Fin.last 1) = newMap torusCoordinates ∘ torusLower ∧
      diagram.upper (Fin.castSucc (0 : Fin 1)) = oldMap torusCoordinates ∘ longitudeCurve 1 0 ∧
      diagram.upper (Fin.last 1) = newMap torusCoordinates ∘ torusUpper := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show modelCircles factor torusCoordinates factor.lower torusLower (Fin.castSucc 0) = _
    rw [modelCircles, Fin.snoc_castSucc]
  · show modelCircles factor torusCoordinates factor.lower torusLower (Fin.last _) = _
    rw [modelCircles, Fin.snoc_last]
  · show modelCircles factor torusCoordinates factor.upper torusUpper (Fin.castSucc 0) = _
    rw [modelCircles, Fin.snoc_castSucc]
  · show modelCircles factor torusCoordinates factor.upper torusUpper (Fin.last _) = _
    rw [modelCircles, Fin.snoc_last]

/-- The diagram has two circles in each family. -/
theorem eq_castSucc_or_eq_last (l : Fin diagram.d) :
    l = Fin.castSucc (0 : Fin 1) ∨ l = Fin.last 1 := by
  revert l
  exact (by decide : ∀ l : Fin 2, l = Fin.castSucc (0 : Fin 1) ∨ l = Fin.last 1)

/-- A point of the arc in the first torus. -/
theorem eq_of_arcPoint_eq_oldMap (hx : |x| ≤ Real.log 18) {q : AngleTorus}
    (hq : q ∉ (torusCoordinates.coord 0).source) (h : arcPoint x = oldMap torusCoordinates q) :
    q = vertical (-(Real.exp (-x) / 4)) := by
  obtain ⟨e1, e2, h1, h2, h3, -, h5⟩ := bounds hx
  have hqs : q ∈ (oldMap torusCoordinates).source := by
    rw [oldMap_source]
    exact notMem_small_disc torusCoordinates hq
  rw [arcPoint] at h
  split_ifs at h with hx4
  · exact (oldMap torusCoordinates).injOn hqs
      (vertical_mem_oldMap_source (by rw [e1]; exact h3 hx4) (by rw [e1]; exact h1)).1 h.symm
  · have hx4' := h5 (not_lt.1 hx4)
    refine absurd ?_ (newMap_notMem_oldMap_target torusCoordinates
      (vertical_mem_oldMap_source (by rw [e2]; linarith) (by rw [e2]; exact h2)).2
      (vertical_notMem_source (by rw [e2]; exact hx4') (by rw [e2]; exact h2)))
    rw [h]
    exact (oldMap torusCoordinates).map_source hqs

/-- A point of the arc in the second torus. -/
theorem eq_of_arcPoint_eq_newMap (hx : |x| ≤ Real.log 18) {q : AngleTorus}
    (hq : q ∉ (torusCoordinates.coord 0).source) (h : arcPoint x = newMap torusCoordinates q) :
    q = vertical (Real.exp x / 4) := by
  obtain ⟨e1, e2, h1, h2, h3, -, h5⟩ := bounds hx
  have hqs : q ∈ (newMap torusCoordinates).source := by
    rw [newMap_source _ torusCoordinates_target]
    exact notMem_small_disc torusCoordinates hq
  rw [arcPoint] at h
  split_ifs at h with hx4
  · refine absurd ?_ (newMap_notMem_oldMap_target torusCoordinates hqs hq)
    rw [← h]
    exact (oldMap torusCoordinates).map_source
      (vertical_mem_oldMap_source (by rw [e1]; exact h3 hx4) (by rw [e1]; exact h1)).1
  · have hx4' := h5 (not_lt.1 hx4)
    exact (newMap torusCoordinates).injOn hqs
      (vertical_mem_oldMap_source (by rw [e2]; linarith) (by rw [e2]; exact h2)).2 h.symm

/-- The arc meets each lower circle once. -/
theorem arcPoint_mem_lower (hx : |x| ≤ Real.log 18) {l : Fin diagram.d}
    (h : arcPoint x ∈ range (diagram.lower l)) :
    l = Fin.castSucc (0 : Fin 1) ∧ x = -Real.log (4 * π) ∨
      l = Fin.last 1 ∧ x = Real.log (4 * π) := by
  obtain ⟨e1, e2, h1, h2, -⟩ := bounds hx
  rcases eq_castSucc_or_eq_last l with rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    rw [circles.1] at h
    obtain ⟨s, hs⟩ := h
    have h' := eq_of_arcPoint_eq_oldMap hx (mk_notMem_torusCoord_source s).1 hs.symm
    have := e1.symm.trans (abs_eq_pi (by rw [e1]; exact h1) (congrArg Prod.snd h').symm)
    rw [← this, mul_div_cancel₀ _ four_ne_zero, Real.log_exp, neg_neg]
  · refine Or.inr ⟨rfl, ?_⟩
    rw [circles.2.1] at h
    obtain ⟨s, hs⟩ := h
    have h' := eq_of_arcPoint_eq_newMap hx (mk_notMem_torusCoord_source s).1 hs.symm
    have := e2.symm.trans (abs_eq_pi (by rw [e2]; exact h2) (congrArg Prod.snd h').symm)
    rw [← this, mul_div_cancel₀ _ four_ne_zero, Real.log_exp]

/-- The arc misses the upper circles. -/
theorem arcPoint_notMem_upper (hx : |x| ≤ Real.log 18) (l : Fin diagram.d) :
    arcPoint x ∉ range (diagram.upper l) := by
  rcases eq_castSucc_or_eq_last l with rfl | rfl
  · rw [circles.2.2.1]
    rintro ⟨s, hs⟩
    exact GenusOneDiagrams.exp_pi_ne_one (congrArg Prod.fst
      (eq_of_arcPoint_eq_oldMap hx (mk_notMem_torusCoord_source s).2 hs.symm)).symm
  · rw [circles.2.2.2]
    rintro ⟨s, hs⟩
    exact GenusOneDiagrams.exp_pi_ne_one (congrArg Prod.fst
      (eq_of_arcPoint_eq_newMap hx (mk_notMem_torusCoord_source s).2 hs.symm)).symm

/-- The arc misses the basepoint. -/
theorem arcPoint_notMem_w (hx : |x| ≤ Real.log 18) : arcPoint x ∉ range diagram.w := by
  rintro ⟨m, hm⟩
  exact GenusOneDiagrams.secondPoint_ne_exp_pi (congrArg Prod.fst
    (eq_of_arcPoint_eq_oldMap hx ((notMem_coord_source factor _ disjoint_source).2.2 m) hm.symm))

/-- The arc has no double points. -/
theorem injOn_arcPoint : InjOn arcPoint {x | |x| ≤ Real.log 18} := by
  have key : ∀ {r r' : ℝ}, |r - r'| < 2 * π → vertical r = vertical r' → r = r' := fun h he =>
    by_contra fun hne => GenusOneDiagrams.exp_ne_exp (fun e => hne (add_left_cancel e))
      (by rwa [add_sub_add_left_eq_sub]) (congrArg Prod.snd he)
  have mixed : ∀ {x y : ℝ}, |x| ≤ Real.log 18 → |y| ≤ Real.log 18 → x < Real.log 4 →
      ¬ y < Real.log 4 → arcPoint x ≠ arcPoint y := fun {x y} hx hy hx4 hy4 h => by
    obtain ⟨e1, -, h1, -, h3, -, -⟩ := bounds hx
    obtain ⟨-, e2, -, h2, -, -, h5⟩ := bounds hy
    have hy4' := h5 (not_lt.1 hy4)
    rw [arcPoint, arcPoint, if_pos hx4, if_neg hy4] at h
    refine newMap_notMem_oldMap_target torusCoordinates
      (vertical_mem_oldMap_source (by rw [e2]; linarith) (by rw [e2]; exact h2)).2
      (vertical_notMem_source (by rw [e2]; exact hy4') (by rw [e2]; exact h2)) ?_
    rw [← h]
    exact (oldMap torusCoordinates).map_source
      (vertical_mem_oldMap_source (by rw [e1]; exact h3 hx4) (by rw [e1]; exact h1)).1
  intro x hx y hy h
  obtain ⟨e1, e2, h1, h2, h3, -, h5⟩ := bounds hx
  obtain ⟨e1', e2', h1', h2', h3', -, h5'⟩ := bounds hy
  have hpi := Real.pi_gt_three
  by_cases hx4 : x < Real.log 4 <;> by_cases hy4 : y < Real.log 4
  · rw [arcPoint, arcPoint, if_pos hx4, if_pos hy4] at h
    have := key ?_ ((oldMap torusCoordinates).injOn
      (vertical_mem_oldMap_source (by rw [e1]; exact h3 hx4) (by rw [e1]; exact h1)).1
      (vertical_mem_oldMap_source (by rw [e1']; exact h3' hy4) (by rw [e1']; exact h1')).1 h)
    · have he : Real.exp (-x) = Real.exp (-y) := by linarith
      exact neg_injective (Real.exp_injective he)
    · rw [abs_lt]
      constructor <;> linarith [Real.exp_pos (-x), Real.exp_pos (-y)]
  · exact absurd h (mixed hx hy hx4 hy4)
  · exact absurd h.symm (mixed hy hx hy4 hx4)
  · have h6 := h5 (not_lt.1 hx4)
    have h6' := h5' (not_lt.1 hy4)
    rw [arcPoint, arcPoint, if_neg hx4, if_neg hy4] at h
    have := key ?_ ((newMap torusCoordinates).injOn
      (vertical_mem_oldMap_source (by rw [e2]; linarith) (by rw [e2]; exact h2)).2
      (vertical_mem_oldMap_source (by rw [e2']; linarith) (by rw [e2']; exact h2')).2 h)
    · have he : Real.exp x = Real.exp y := by linarith
      exact Real.exp_injective he
    · rw [abs_lt]
      constructor <;> linarith [Real.exp_pos x, Real.exp_pos y]

/-- The velocity of a curve, read in the chart at its point. -/
theorem curveVelocity_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ : ℝ → S} {t : ℝ}
    {v : ℂ} (hc : ContinuousAt γ t) (h : HasDerivAt (fun θ => chartAt ℂ (γ t) (γ θ)) v t) :
    curveVelocity γ t = v := by
  have : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    ⟨hc, h.hasFDerivAt.hasFDerivWithinAt⟩
  rw [curveVelocity, this.mfderiv]
  exact one_smul ℝ v

/-- A curve that a piece of the surface carries from a vertical. -/
theorem velocity_of_piece {e : OpenPartialHomeomorph AngleTorus (ModelSurface torusCoordinates)}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) {γ : ℝ → ModelSurface torusCoordinates} {r : ℝ → ℝ}
    {t r' : ℝ} (hr : ContDiff ℝ ∞ r) (hr' : HasDerivAt r r' t) (hs : vertical (r t) ∈ e.source)
    (hγ : γ =ᶠ[𝓝 t] fun θ => e (vertical (r θ))) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ t ∧
      (chartAt ℂ (e (vertical (r t))) = e.symm ≫ₕ chartAt ℂ (vertical (r t)) →
        curveVelocity γ t = r' * Complex.I) := by
  have hproj : ∀ θ, vertical (r θ) = AngleTorus.proj (π + (π + r θ : ℝ) * Complex.I) := fun θ =>
    (AngleTorus.proj_ofReal_add _ _).symm
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ => vertical (r θ) := by
    simp only [hproj]
    refine AngleTorus.contMDiff_proj_comp (contDiff_const.add (ContDiff.mul ?_ contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add hr)
  have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ => e (vertical (r θ))) t :=
    ((contMDiffOn_real he).contMDiffAt (e.open_source.mem_nhds hs)).comp t (hsm t)
  refine ⟨hcm.congr_of_eventuallyEq hγ, fun hch => ?_⟩
  rw [curveVelocity_congr hγ]
  refine curveVelocity_eq hcm.continuousAt ?_
  have hd : HasDerivAt (fun θ => ((π : ℂ) + (π + r θ : ℝ) * Complex.I)) (r' * Complex.I) t :=
    ((hr'.const_add π).ofReal_comp.mul_const Complex.I).const_add _
  refine (AngleTorus.hasDerivAt_chartAt_proj_comp (p := vertical (r t)) hd
    (by rw [← hproj]; exact mem_chart_source ℂ _)).congr_of_eventuallyEq ?_
  filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)]
    with θ hθ
  rw [hch, ← hproj]
  show chartAt ℂ (vertical (r t)) (e.symm (e (vertical (r θ)))) = _
  rw [e.left_inv hθ]

/-- The arc is smooth, and its velocity is vertical. -/
theorem arc_velocity {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hb : ∀ t, |u t| ≤ Real.log 18) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ => arcPoint (u θ)) t ∧
      ∃ m : ℝ, 0 < m ∧
        curveVelocity (fun θ => arcPoint (u θ)) t = (m * deriv u t : ℝ) * Complex.I := by
  obtain ⟨e1, e2, h1, h2, h3, -, h5⟩ := bounds (hb t)
  have hd : HasDerivAt u (deriv u t) t := (hu.differentiable (by simp) t).hasDerivAt
  by_cases h4 : u t < Real.log 4
  · have hs := (vertical_mem_oldMap_source (by rw [e1]; exact h3 h4) (by rw [e1]; exact h1)).1
    obtain ⟨hsm, hv⟩ := velocity_of_piece (contMDiffOn_oldMap torusCoordinates).1
      (r := fun θ => -(Real.exp (-u θ) / 4)) (by fun_prop)
      (((hd.fun_neg.exp).div_const 4).neg) hs (γ := fun θ => arcPoint (u θ)) (by
        filter_upwards [hu.continuous.continuousAt.eventually_lt continuousAt_const h4] with θ hθ
        rw [arcPoint, if_pos hθ])
    refine ⟨hsm, Real.exp (-u t) / 4, by positivity, (hv (chartAt_oldMap _ hs)).trans ?_⟩
    congr 2
    ring
  · have h6 := h5 (not_lt.1 h4)
    have hs := (vertical_mem_oldMap_source (r := Real.exp (u t) / 4) (by rw [e2]; linarith)
      (by rw [e2]; exact h2)).2
    obtain ⟨hsm, hv⟩ := velocity_of_piece (contMDiffOn_newMap torusCoordinates).1
      (r := fun θ => Real.exp (u θ) / 4) (by fun_prop)
      ((hd.exp).div_const 4) hs (γ := fun θ => arcPoint (u θ)) (by
        have : -Real.log 4 < u t := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
        filter_upwards [continuousAt_const.eventually_lt hu.continuous.continuousAt this] with θ hθ
        rw [arcPoint_eq hθ])
    refine ⟨hsm, Real.exp (u t) / 4, by positivity,
      (hv (chartAt_newMap _ torusCoordinates_target
        (vertical_notMem_source (by rw [e2]; exact h6) (by rw [e2]; exact h2)))).trans ?_⟩
    congr 2
    ring

/-- The two ends of the arc that matter. -/
theorem arcPoint_mem :
    arcPoint (-Real.log (4 * π)) ∈ range (diagram.lower (Fin.castSucc (0 : Fin 1))) ∧
      arcPoint (Real.log (4 * π)) ∈ range (diagram.lower (Fin.last 1)) := by
  have h4 : Real.log 4 < Real.log (4 * π) :=
    Real.log_lt_log four_pos (by linarith [Real.pi_gt_three])
  have h0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have he : Real.exp (Real.log (4 * π)) / 4 = π := by
    rw [Real.exp_log (by positivity)]
    ring
  have h1 : (1 : Circle) = Circle.exp (π + -π) := by rw [add_neg_cancel, Circle.exp_zero]
  have h2 : (1 : Circle) = Circle.exp (π + π) := by rw [← two_mul, Circle.exp_two_pi]
  refine ⟨?_, ?_⟩
  · rw [circles.1, arcPoint, if_pos (by linarith), neg_neg, he]
    exact ⟨Circle.exp π, congrArg (oldMap torusCoordinates) (Prod.ext rfl h1)⟩
  · rw [circles.2.1, arcPoint, if_neg (by linarith), he]
    exact ⟨Circle.exp π, congrArg (newMap torusCoordinates) (Prod.ext rfl h2)⟩

/-- The arc through the neck from one lower circle to the other. -/
theorem exists_isClearingArc : ∃ η : ℝ → diagram.Surface,
    IsClearingArc diagram ∅ (Fin.castSucc (0 : Fin 1)) η ∧ (arcCrossings diagram η).Nonempty := by
  obtain ⟨u, hu, hC, hd, h0, b, hb, hub⟩ := exists_profile (L := Real.log (4 * π))
    (C := Real.log 18) (Real.log_pos (by linarith [Real.pi_gt_three]))
    (Real.log_lt_log (by positivity) (by linarith [Real.pi_lt_d2]))
  have hmono : StrictMonoOn u (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hu.continuous.continuousOn fun t ht => hd t (interior_subset ht)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have hne : (Fin.castSucc (0 : Fin 1) : Fin 2) ≠ Fin.last 1 := by decide
  refine ⟨fun t => arcPoint (u t), ⟨fun t => (arc_velocity hu hC t).1, ?_, fun t ht => ?_, ?_,
    fun t ht h => ?_, fun h => ?_, fun t _ h => ?_, fun t _ h => ?_, fun l s t ht h => ?_⟩, ?_⟩
  · exact injOn_arcPoint.comp hmono.injOn fun t _ => hC t
  · obtain ⟨m, hm, hv⟩ := (arc_velocity hu hC t).2
    exact fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hm (hd t ht)).ne')
      Complex.I_ne_zero (hv.symm.trans h)
  · show arcPoint (u 0) ∈ _
    rw [h0]
    exact arcPoint_mem.1
  · rcases arcPoint_mem_lower (hC t) h with h | h
    · exact ht.1.ne (hmono.injOn hz ⟨ht.1.le, ht.2⟩ (h0.trans h.2.symm))
    · exact hne h.1
  · obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rcases arcPoint_mem_lower (hC 1) hl with h | h
    · exact zero_ne_one (hmono.injOn hz ⟨zero_le_one, le_rfl⟩ (h0.trans h.2.symm))
    · exact hb.2.ne (hmono.injOn hbI ⟨zero_le_one, le_rfl⟩ (hub.trans h.2.symm))
  · obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact arcPoint_notMem_upper (hC t) l hl
  · exact arcPoint_notMem_w (hC t) (h.resolve_right (notMem_empty _))
  · obtain ⟨m, hm, hv⟩ := (arc_velocity hu hC t).2
    have hvel : velocity (diagram.lower l) s = 1 := by
      rcases eq_castSucc_or_eq_last l with rfl | rfl
      · rw [circles.1]
        refine (velocity_oldMap_comp torusCoordinates (a := meridianCurve 1 0) (fun t => ?_) s).trans
          (velocity_meridianCurve 1 0 s)
        rw [oldMap_source]
        exact notMem_small_disc _ (mk_notMem_torusCoord_source t).1
      · rw [circles.2.1]
        exact (velocity_newMap_comp torusCoordinates torusCoordinates_target
          (fun t => (mk_notMem_torusCoord_source t).1) s).trans (AngleTorus.deriv_chartAt_fst 1 s)
    have h1 : signedArea 1 ((m * deriv u t : ℝ) * Complex.I) = m * deriv u t := by simp [signedArea]
    exact fun h => (mul_pos hm (hd t ht)).ne'
      (h1.symm.trans ((congrArg₂ signedArea hvel hv).symm.trans h))
  · exact ⟨b, ⟨hb.1, hb.2.le⟩, mem_iUnion.2 ⟨Fin.last 1, by
      show arcPoint (u b) ∈ _
      rw [hub]
      exact arcPoint_mem.2⟩⟩

/-- The two circles with one number are the coordinate circles of one torus. -/
theorem exists_piece (l : Fin diagram.d) :
    ∃ e : OpenPartialHomeomorph AngleTorus (ModelSurface torusCoordinates),
      (∀ t, AngleTorus.mk t 1 ∈ e.source ∧ AngleTorus.mk 1 t ∈ e.source) ∧
      diagram.lower l = (fun t => e (AngleTorus.mk t 1)) ∧
      diagram.upper l = fun t => e (AngleTorus.mk 1 t) := by
  rcases eq_castSucc_or_eq_last l with rfl | rfl
  · refine ⟨oldMap torusCoordinates, fun t => ?_, circles.1, circles.2.2.1⟩
    rw [oldMap_source]
    exact ⟨notMem_small_disc _ (mk_notMem_torusCoord_source t).1,
      notMem_small_disc _ (mk_notMem_torusCoord_source t).2⟩
  · refine ⟨newMap torusCoordinates, fun t => ?_, circles.2.1, circles.2.2.2⟩
    rw [newMap_source _ torusCoordinates_target]
    exact ⟨notMem_small_disc _ (mk_notMem_torusCoord_source t).1,
      notMem_small_disc _ (mk_notMem_torusCoord_source t).2⟩

/-- Circles with different numbers do not meet. -/
theorem disjoint_circles {i j : Fin diagram.d} (h : i ≠ j) :
    Disjoint (range (diagram.lower i)) (range (diagram.upper j)) := by
  have zero : ∀ a b : Circle → AngleTorus, (∀ t, a t ∉ (torusCoordinates.coord 0).source) →
      (∀ t, b t ∉ (torusCoordinates.coord 0).source) →
      Disjoint (range (oldMap torusCoordinates ∘ a)) (range (newMap torusCoordinates ∘ b)) :=
    fun a b ha hb => Set.disjoint_left.2 <| by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      refine oldMap_notMem_newMap_image torusCoordinates (x := a s) ?_
        (Set.disjoint_right.2 (forall_mem_range.2 hb)) torusCoordinates_target ⟨_, ⟨t, rfl⟩, ht⟩
      rw [oldMap_source]
      exact notMem_small_disc _ (ha s)
  rcases eq_castSucc_or_eq_last i with rfl | rfl <;> rcases eq_castSucc_or_eq_last j with rfl | rfl
  · exact absurd rfl h
  · rw [circles.1, circles.2.2.2]
    exact zero _ _ (fun t => (mk_notMem_torusCoord_source t).1)
      fun t => (mk_notMem_torusCoord_source t).2
  · rw [circles.2.1, circles.2.2.1]
    exact (zero _ _ (fun t => (mk_notMem_torusCoord_source t).2)
      fun t => (mk_notMem_torusCoord_source t).1).symm
  · exact absurd rfl h

/-- The lower circle and the upper circle of one torus meet once, those of different ones never. -/
theorem ncard_inter (i j : Fin diagram.d) :
    (range (diagram.lower i) ∩ range (diagram.upper j)).ncard = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨e, he, hl, hu⟩ := exists_piece i
    rw [hl, hu]
    refine ncard_eq_one.2 ⟨e (AngleTorus.mk 1 1), Set.ext fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      exact congrArg e (Prod.ext (congrArg Prod.fst (e.injOn (he t).2 (he s).1 ht)).symm rfl)
    · rintro rfl
      exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  · rw [(disjoint_circles h).inter_eq, ncard_empty]

/-! ### The slid circle meets both upper circles -/

/-- A connected set `B` that comes to a boundary point `p` of a closed set `Q` from both sides
meets the frontier. -/
theorem inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {Q a B N₁ N₂ : Set X} {p : X}
    (h₁ : p ∈ closure (interior Q)) (h₂ : p ∈ closure Qᶜ) (ha : a ⊆ frontier Q)
    (hN : N₁ ∪ N₂ ∪ a ∈ 𝓝 p) (hN₁ : IsPreconnected N₁) (hN₂ : IsPreconnected N₂)
    (hB : IsPreconnected B) (hQ : IsClosed Q) (m₁ : (B ∩ N₁).Nonempty) (m₂ : (B ∩ N₂).Nonempty)
    (d₁ : Disjoint N₁ (frontier Q)) (d₂ : Disjoint N₂ (frontier Q)) :
    (B ∩ frontier Q).Nonempty := by
  by_contra hne
  have key : ∀ {s : Set X}, IsPreconnected s → Disjoint s (frontier Q) →
      s ⊆ Q ∨ s ⊆ Qᶜ := fun {s} hs hd =>
    (isPreconnected_iff_subset_of_disjoint.1 hs (interior Q) Qᶜ isOpen_interior hQ.isOpen_compl
      (fun x hx => by
        by_cases hxQ : x ∈ Q
        · exact Or.inl (by_contra fun h => Set.disjoint_left.1 hd hx ⟨subset_closure hxQ, h⟩)
        · exact Or.inr hxQ)
      (eq_empty_of_forall_notMem fun x hx => hx.2.2 (interior_subset hx.2.1))).imp_left
      fun h => h.trans interior_subset
  have hBd : Disjoint B (frontier Q) := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  obtain ⟨x₁, hx₁, hx₁'⟩ := m₁
  obtain ⟨x₂, hx₂, hx₂'⟩ := m₂
  rcases key hB hBd with h | h
  · have hs : N₁ ∪ N₂ ∪ a ⊆ Q := union_subset (union_subset
      ((key hN₁ d₁).resolve_right fun h' => h' hx₁' (h hx₁))
      ((key hN₂ d₂).resolve_right fun h' => h' hx₂' (h hx₂)))
      (ha.trans hQ.frontier_subset)
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff_nhds.1 h₂ _ hN
    exact hyQ (hs hy)
  · have hs₁ : N₁ ⊆ Qᶜ := (key hN₁ d₁).resolve_left fun h' => h hx₁ (h' hx₁')
    have hs₂ : N₂ ⊆ Qᶜ := (key hN₂ d₂).resolve_left fun h' => h hx₂ (h' hx₂')
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff_nhds.1 h₁ _ hN
    rcases hy with (hy | hy) | hy
    · exact hs₁ hy (interior_subset hyQ)
    · exact hs₂ hy (interior_subset hyQ)
    · exact (ha hy).2 hyQ

/-- The boundary circles of the disc with two holes belong to it. -/
theorem spheres_subset :
    sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4) ⊆ Manifold3.discWithHoles 2 := by
  intro z hz
  have hd : dist (1 : ℂ) 0 = 1 := by simp
  have h1 := dist_triangle z 1 0
  have h2 := dist_triangle_left (1 : ℂ) 0 z
  have e1 : ‖z - 1‖ = dist z 1 := (dist_eq_norm z 1).symm
  have e0 : ‖z‖ = dist z 0 := (dist_zero_right z).symm
  rcases hz with (hz | hz) | hz <;> rw [mem_sphere] at hz <;>
    refine ⟨by rw [e0]; norm_num; linarith, fun k hk => ?_⟩ <;>
    interval_cases k <;> simp only [Nat.cast_zero, Nat.cast_one, sub_zero, e1, e0] <;>
    linarith

/-- The three boundary circles of embedded pants are disjoint. -/
theorem pairwiseDisjoint_boundary {S : Type*} {U : Set ℂ} {P : ℂ → S}
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U) :
    ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} :
      Set (Set S)).PairwiseDisjoint id := by
  have hd : dist (1 : ℂ) 0 = 1 := by simp
  have hin := spheres_subset.trans hsub
  have h01 : Disjoint (P '' sphere 0 3) (P '' sphere 0 (1 / 4)) := Set.disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    obtain rfl := hinj (hin (Or.inl (Or.inr hz'))) (hin (Or.inl (Or.inl hz))) h
    rw [mem_sphere] at hz hz'
    linarith
  have h02 : Disjoint (P '' sphere 0 3) (P '' sphere 1 (1 / 4)) := Set.disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    obtain rfl := hinj (hin (Or.inr hz')) (hin (Or.inl (Or.inl hz))) h
    rw [mem_sphere] at hz hz'
    linarith [dist_triangle z' 1 0]
  have h12 : Disjoint (P '' sphere 0 (1 / 4)) (P '' sphere 1 (1 / 4)) := Set.disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    obtain rfl := hinj (hin (Or.inr hz')) (hin (Or.inl (Or.inr hz))) h
    rw [mem_sphere] at hz hz'
    linarith [dist_triangle_left (1 : ℂ) 0 z']
  rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) hne
  exacts [absurd rfl hne, h01, h02, h01.symm, absurd rfl hne, h12, h02.symm, h12.symm,
    absurd rfl hne]

/-- **A slide changes what a circle meets.**  A connected set that comes to a point of one of the
two circles of a handleslide from both sides, and meets neither of them, meets the new circle. -/
theorem exists_inter_nonempty {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothHandleslide avoid γ γ') :
    ∃ (l : Fin m) (i j : Fin n), i ≠ j ∧ ∀ k, k = i ∨ k = j → ∀ p ∈ range (γ k), ∀ B : Set S,
      IsPreconnected B → Disjoint B (range (γ i)) → Disjoint B (range (γ j)) →
      (∀ O, IsOpen O → p ∈ O → ∃ N₁ ⊆ O, ∃ N₂ ⊆ O, IsPreconnected N₁ ∧ IsPreconnected N₂ ∧
        Disjoint N₁ (range (γ k)) ∧ Disjoint N₂ (range (γ k)) ∧ N₁ ∪ N₂ ∪ range (γ k) ∈ 𝓝 p ∧
        (B ∩ N₁).Nonempty ∧ (B ∩ N₂).Nonempty) →
      (B ∩ range (γ' l)).Nonempty := by
  obtain ⟨σ, i, j, hij, -, U, P, hUo, hsub, hinj, hP, hd, -, -, hset⟩ := h
  obtain ⟨hQ, hfr, hbd⟩ := pants_image_topology hUo hsub hinj hP hd
  have hdis := pairwiseDisjoint_boundary hsub hinj
  set Q := P '' Manifold3.discWithHoles 2
  set T : Set (Set S) := {P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} with hT
  refine ⟨σ j, i, j, hij, fun k hk p hp B hB hBi hBj hloc => ?_⟩
  have hkT : range (γ k) ∈ T := by
    rw [hset]
    rcases hk with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  have hfrT : frontier Q ⊆ ⋃₀ T := fun x hx => by
    rcases hfr hx with (h | h) | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr (Or.inl rfl), h⟩, ⟨_, Or.inr (Or.inr rfl), h⟩]
  have himage : ∀ {K : Set ℂ}, IsCompact K → K ⊆ U → IsClosed (P '' K) := fun hK hKU =>
    (hK.image_of_continuousOn (hP.continuousOn.mono hKU)).isClosed
  have hin := spheres_subset.trans hsub
  have hTc : ∀ C ∈ T, IsClosed C := by
    rintro _ (rfl | rfl | rfl)
    exacts [himage (isCompact_sphere _ _) fun z hz => hin (Or.inl (Or.inl hz)),
      himage (isCompact_sphere _ _) fun z hz => hin (Or.inl (Or.inr hz)),
      himage (isCompact_sphere _ _) fun z hz => hin (Or.inr hz)]
  obtain ⟨N₁, h₁, N₂, h₂, hN₁, hN₂, d₁, d₂, hN, m₁, m₂⟩ := hloc (⋃₀ (T \ {range (γ k)}))ᶜ
    (by
      rw [sUnion_eq_biUnion]
      exact (((Set.toFinite T).subset sdiff_subset).isClosed_biUnion
        fun C hC => hTc C hC.1).isOpen_compl) (by
      rintro ⟨C, ⟨hC, hne⟩, hpC⟩
      exact Set.disjoint_left.1 (hdis hC hkT hne) hpC hp)
  have hoff : ∀ N ⊆ (⋃₀ (T \ {range (γ k)}))ᶜ, Disjoint N (range (γ k)) →
      Disjoint N (frontier Q) := fun N hN hd => Set.disjoint_left.2 fun x hx hxf => by
    obtain ⟨C, hC, hxC⟩ := hfrT hxf
    by_cases hCk : C = range (γ k)
    · exact Set.disjoint_left.1 hd hx (hCk ▸ hxC)
    · exact hN hx ⟨C, ⟨hC, hCk⟩, hxC⟩
  obtain ⟨x, hxB, hxf⟩ := inter_frontier_nonempty ((hbd _ hkT).2.1 hp) ((hbd _ hkT).2.2 hp)
    (fun y hy => ⟨subset_closure ((hbd _ hkT).1 hy), fun hyi => by
      obtain ⟨z, hz, hzQ⟩ := mem_closure_iff.1 ((hbd _ hkT).2.2 hy) _ isOpen_interior hyi
      exact hzQ (interior_subset hz)⟩)
    hN hN₁ hN₂ hB hQ m₁ m₂ (hoff _ h₁ d₁) (hoff _ h₂ d₂)
  obtain ⟨C, hC, hxC⟩ := hfrT hxf
  rw [hset] at hC
  rcases hC with rfl | rfl | rfl
  · exact absurd hxC (Set.disjoint_left.1 hBi hxB)
  · exact absurd hxC (Set.disjoint_left.1 hBj hxB)
  · exact ⟨x, hxB, hxC⟩

/-- In a piece of the surface the second coordinate circle crosses the first one. -/
theorem exists_sides {S : Type*} [TopologicalSpace S] (e : OpenPartialHomeomorph AngleTorus S)
    (he : ∀ t, AngleTorus.mk t 1 ∈ e.source) {O : Set S} (hO : IsOpen O)
    (hp : e (AngleTorus.mk 1 1) ∈ O) :
    ∃ N₁ ⊆ O, ∃ N₂ ⊆ O, IsPreconnected N₁ ∧ IsPreconnected N₂ ∧
      Disjoint N₁ (range fun t => e (AngleTorus.mk t 1)) ∧
      Disjoint N₂ (range fun t => e (AngleTorus.mk t 1)) ∧
      N₁ ∪ N₂ ∪ (range fun t => e (AngleTorus.mk t 1)) ∈ 𝓝 (e (AngleTorus.mk 1 1)) ∧
      ((fun t => e (AngleTorus.mk 1 t)) '' {1}ᶜ ∩ N₁).Nonempty ∧
      ((fun t => e (AngleTorus.mk 1 t)) '' {1}ᶜ ∩ N₂).Nonempty := by
  set f := (chartAt ℂ (AngleTorus.mk 1 1)).symm ≫ₕ e with hf
  have hfz : ∀ z, f z = e (AngleTorus.mk (Circle.exp z.re) (Circle.exp z.im)) := fun z => by
    show e ((AngleTorus.chart (AngleTorus.mk 1 1)).symm z) = _
    rw [AngleTorus.chart_symm_apply]
    exact congrArg e (Prod.ext (one_mul _) (one_mul _))
  have hsym : ∀ z, (chartAt ℂ (AngleTorus.mk 1 1)).symm z =
      AngleTorus.mk (Circle.exp z.re) (Circle.exp z.im) := fun z =>
    (AngleTorus.chart_symm_apply _ z).trans (Prod.ext (one_mul _) (one_mul _))
  have hone : AngleTorus.mk (Circle.exp (0 : ℂ).re) (Circle.exp (0 : ℂ).im) =
      AngleTorus.mk 1 1 := by simp
  have h0 : (0 : ℂ) ∈ f.source ∩ f ⁻¹' O := by
    have ht := (chartAt ℂ (AngleTorus.mk 1 1)).map_source (mem_chart_source ℂ _)
    rw [AngleTorus.chartAt_mk_apply] at ht
    refine ⟨⟨by simpa using ht, ?_⟩, ?_⟩
    · show (chartAt ℂ (AngleTorus.mk 1 1)).symm 0 ∈ e.source
      rw [hsym, hone]
      exact he 1
    · show f 0 ∈ O
      rwa [hfz, hone]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (f.isOpen_inter_preimage hO) 0 h0
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hsub : ball (0 : ℂ) δ ⊆ f.source ∩ f ⁻¹' O := (ball_subset_ball (min_le_left _ _)).trans hball
  have him : ∀ z ∈ ball (0 : ℂ) δ, |z.im| < 1 := fun z hz =>
    (Complex.abs_im_le_norm z).trans_lt ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))
  have hexp : ∀ x : ℝ, x ≠ 0 → |x| < 1 → Circle.exp x ≠ 1 := fun x hx h1 => by
    rw [← Circle.exp_zero]
    exact GenusOneDiagrams.exp_ne_exp hx (by rw [sub_zero]; linarith [Real.pi_gt_three])
  have side : ∀ s : ℝ, |s| = 1 → ∃ N ⊆ O, N = f '' (ball 0 δ ∩ {z | 0 < s * z.im}) ∧
      IsPreconnected N ∧ Disjoint N (range fun t => e (AngleTorus.mk t 1)) ∧
      ((fun t => e (AngleTorus.mk 1 t)) '' {1}ᶜ ∩ N).Nonempty := fun s hs => by
    refine ⟨_, ?_, rfl, ?_, Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      exact (hsub hz).2
    · refine ((convex_ball _ _).inter ?_).isPreconnected.image _
        (f.continuousOn.mono fun z hz => (hsub hz.1).1)
      exact convex_halfSpace_gt ((s • Complex.imLm).isLinear) 0
    · rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩ ⟨t, ht⟩
      have hzs' : z.im ≠ 0 := fun h => by simp [h] at hzs
      have hzf := (hsub hz).1.2
      change (chartAt ℂ (AngleTorus.mk 1 1)).symm z ∈ e.source at hzf
      rw [hsym] at hzf
      change e (AngleTorus.mk t 1) = f z at ht
      rw [hfz] at ht
      exact hexp _ hzs' (him z hz) (congrArg Prod.snd (e.injOn (he t) hzf ht)).symm
    · have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
      have hz : ((s * (δ / 2) : ℝ) * Complex.I : ℂ) ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (by positivity)]
        linarith
      have hzi : ((s * (δ / 2) : ℝ) * Complex.I : ℂ).im = s * (δ / 2) := by simp
      have hzr : ((s * (δ / 2) : ℝ) * Complex.I : ℂ).re = 0 := by simp
      have hs0 : s * (δ / 2) ≠ 0 := mul_ne_zero (by rintro rfl; simp at hs) (by positivity)
      refine ⟨f ((s * (δ / 2) : ℝ) * Complex.I), ⟨Circle.exp (s * (δ / 2)), ?_, ?_⟩,
        ⟨_, ⟨hz, ?_⟩, rfl⟩⟩
      · exact hexp _ hs0 (hzi ▸ him _ hz)
      · rw [hfz, hzi, hzr, Circle.exp_zero]
      · show 0 < s * _
        rw [hzi, ← mul_assoc, hs2, one_mul]
        positivity
  obtain ⟨N₁, h₁, e₁, p₁, d₁, m₁⟩ := side 1 abs_one
  obtain ⟨N₂, h₂, e₂, p₂, d₂, m₂⟩ := side (-1) (by simp)
  refine ⟨N₁, h₁, N₂, h₂, p₁, p₂, d₁, d₂, ?_, m₁, m₂⟩
  have hmem : f '' ball 0 δ ∈ 𝓝 (f 0) := f.image_mem_nhds h0.1 (ball_mem_nhds _ hδ)
  rw [hfz, hone] at hmem
  refine mem_of_superset hmem ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact Or.inl (Or.inr (e₂ ▸ ⟨z, ⟨hz, by show 0 < -1 * z.im; linarith⟩, rfl⟩))
  · exact Or.inr ⟨Circle.exp z.re, by rw [hfz, h, Circle.exp_zero]⟩
  · exact Or.inl (Or.inl (e₁ ▸ ⟨z, ⟨hz, by show 0 < 1 * z.im; linarith⟩, rfl⟩))

/-- **A handleslide of genus two.**  Each lower circle of the standard diagram meets one upper
circle.  The slid circle meets both. -/
theorem exists_isHandleslide : ∃ D : PointedDiagram, diagram.IsHandleslide ∅ D ∅ ∧
    ∃ l, ∀ m, (range (D.lower l) ∩ range (D.upper m)).Nonempty := by
  obtain ⟨η, h, hne⟩ := exists_isClearingArc
  obtain ⟨b, hb⟩ := (finite_arcCrossings h).isCompact.exists_isLeast hne
  obtain ⟨j, c, -, -, hc, -, -, hslide, -⟩ := exists_slide_first isClosed_empty
    (Set.empty_disjoint _) h le_rfl h.injOn (fun t ht => absurd ht.2 ht.1.not_gt) hb
  refine ⟨withLower diagram _ hc, ⟨Diffeomorph.refl 𝓘(ℂ) diagram.Surface ∞, image_id _, image_id _,
    Or.inr ⟨rfl, hslide⟩⟩, ?_⟩
  have := SmoothEmbedding.isManifold_real diagram.Surface
  obtain ⟨l, i, j', hij, hmeet⟩ := exists_inter_nonempty hslide
  refine ⟨l, fun m => ?_⟩
  obtain ⟨e, he, hl, hu⟩ := exists_piece m
  have hm : m = i ∨ m = j' :=
    (by decide : ∀ i j m : Fin 2, i ≠ j → m = i ∨ m = j) i j' m hij
  set B := (fun t => e (AngleTorus.mk 1 t)) '' {1}ᶜ with hB
  have hBu : B ⊆ range (diagram.upper m) := by
    rw [hu]
    exact image_subset_range _ _
  have hdis : ∀ k, Disjoint B (range (diagram.lower k)) := fun k => by
    by_cases hk : k = m
    · subst hk
      rw [hl]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs⟩
      exact ht (congrArg Prod.snd (e.injOn (he s).1 (he t).2 hs)).symm
    · exact ((disjoint_circles hk).mono_right hBu).symm
  obtain ⟨x, hxB, hx⟩ := hmeet m hm (e (AngleTorus.mk 1 1)) (by rw [hl]; exact ⟨1, rfl⟩) B
    (isPreconnected_compl_one.image _ (e.continuousOn.comp
      (AngleTorus.continuous_mk continuous_const continuous_id).continuousOn fun t _ => (he t).2))
    (hdis i) (hdis j') fun O hO hp => by
      rw [hl]
      exact exists_sides e (fun t => (he t).1) hO hp
  exact ⟨x, hx, hBu hxB⟩

end FloerAnalysis.GenusTwoSlide
