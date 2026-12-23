/-
Pushing a point along the arc between the legs of a pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisCurves
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfPieces

/-!
# Pushing along the arc between the legs

A Möbius transformation of the segment from `-1` to `1` fixes the ends and carries any given
inner point to the middle.  Spread over the horizontal lines near the real axis and scaled to the
arc between the legs of a standard pair of pants, these transformations give an isotopy of the
pants which fixes the ends, keeps both halves and carries a given point of the arc to the origin.

## Main definitions

* `BordismPresentation.Generation.segmentShift`: the transformations of the segment.
* `BordismPresentation.Generation.stripShift`: their spread over a strip of the plane.

## Main results

* `BordismPresentation.Generation.exists_pants_push`: the isotopy.
-/

open Set Topology Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BordismPresentation.Generation

open BordismB
open BordismPresentation.Rigidity (endsSet pantsHalf mem_endsSet_pants_iff)

/-- The Möbius transformation of the segment from `-1` to `1` sending `b` to `0`, extended by the
identity. -/
def segmentShift (b u : ℝ) : ℝ :=
  u - b * max 0 (1 - u ^ 2) / (1 - b * max (-1) (min 1 u))

/-- The denominator of the transformation is positive. -/
theorem segmentShift_denom_pos {b : ℝ} (hb : |b| < 1) (u : ℝ) :
    0 < 1 - b * max (-1) (min 1 u) := by
  have h : |max (-1) (min 1 u)| ≤ 1 := abs_le.2 ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩
  have := (abs_mul b _).le.trans (mul_le_of_le_one_right (abs_nonneg b) h)
  linarith [le_abs_self (b * max (-1) (min 1 u))]

/-- Outside the segment nothing moves. -/
theorem segmentShift_of_one_le (b : ℝ) {u : ℝ} (hu : 1 ≤ |u|) : segmentShift b u = u := by
  have h : 1 - u ^ 2 ≤ 0 := by nlinarith [sq_abs u]
  simp [segmentShift, max_eq_left h]

/-- On the segment it is the Möbius transformation. -/
theorem segmentShift_of_le_one {b u : ℝ} (hb : |b| < 1) (hu : |u| ≤ 1) :
    segmentShift b u = (u - b) / (1 - b * u) := by
  have h : 0 ≤ 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hc : max (-1) (min 1 u) = u := by
    rw [min_eq_right (abs_le.1 hu).2, max_eq_right (abs_le.1 hu).1]
  have hd := segmentShift_denom_pos hb u
  rw [hc] at hd
  rw [segmentShift, max_eq_right h, hc]
  rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
  ring

/-- The segment goes into itself. -/
theorem abs_segmentShift_le {b u : ℝ} (hb : |b| < 1) (hu : |u| ≤ 1) :
    |segmentShift b u| ≤ 1 := by
  have hd := segmentShift_denom_pos hb u
  rw [min_eq_right (abs_le.1 hu).2, max_eq_right (abs_le.1 hu).1] at hd
  rw [segmentShift_of_le_one hb hu, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  obtain ⟨h3, h4⟩ := abs_lt.1 hb
  constructor <;> nlinarith

/-- The opposite parameter undoes the transformation. -/
theorem segmentShift_neg {b : ℝ} (hb : |b| < 1) (u : ℝ) :
    segmentShift (-b) (segmentShift b u) = u := by
  rcases le_total |u| 1 with hu | hu
  · have hb' : |(-b)| < 1 := by rwa [abs_neg]
    have hd := segmentShift_denom_pos hb u
    rw [min_eq_right (abs_le.1 hu).2, max_eq_right (abs_le.1 hu).1] at hd
    have hv := div_mul_cancel₀ (u - b) hd.ne'
    have hd2 := segmentShift_denom_pos hb' (segmentShift b u)
    have he := abs_le.1 (abs_segmentShift_le hb hu)
    rw [min_eq_right he.2, max_eq_right he.1, segmentShift_of_le_one hb hu] at hd2
    rw [segmentShift_of_le_one hb' (abs_segmentShift_le hb hu), segmentShift_of_le_one hb hu,
      div_eq_iff hd2.ne']
    linear_combination hv
  · rw [segmentShift_of_one_le b hu, segmentShift_of_one_le _ hu]

/-- The transformations spread over the strip about the real axis, scaled to the arc between the
legs. -/
def stripShift (a : ℝ) (z : ℂ) : ℂ :=
  ⟨segmentShift (a * max 0 (1 - 2 * |z.im|)) (6 * z.re) / 6, z.im⟩

/-- The parameters on the lines stay inside. -/
theorem abs_mul_fade_lt {a : ℝ} (ha : |a| < 1) (y : ℝ) : |a * max 0 (1 - 2 * |y|)| < 1 := by
  have h : max 0 (1 - 2 * |y|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg y])
  rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  exact (mul_le_of_le_one_right (abs_nonneg a) h).trans_lt ha

/-- Off the open box about the arc nothing moves. -/
theorem stripShift_eq_self (a : ℝ) {z : ℂ} (hz : 1 / 6 ≤ |z.re| ∨ 1 / 2 ≤ |z.im|) :
    stripShift a z = z := by
  refine Complex.ext ?_ rfl
  rcases hz with h | h
  · show segmentShift _ (6 * z.re) / 6 = z.re
    have h6 : 1 ≤ |6 * z.re| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    rw [segmentShift_of_one_le _ h6]
    ring
  · show segmentShift _ (6 * z.re) / 6 = z.re
    rw [max_eq_left (by linarith : 1 - 2 * |z.im| ≤ 0), segmentShift]
    ring

/-- The opposite parameter undoes the shift of the strip. -/
theorem stripShift_neg {a : ℝ} (ha : |a| < 1) (z : ℂ) : stripShift (-a) (stripShift a z) = z := by
  refine Complex.ext ?_ rfl
  show segmentShift (-a * max 0 (1 - 2 * |z.im|))
    (6 * (segmentShift (a * max 0 (1 - 2 * |z.im|)) (6 * z.re) / 6)) / 6 = z.re
  rw [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), neg_mul,
    segmentShift_neg (abs_mul_fade_lt ha z.im)]
  ring

/-- The shift of the strip depends continuously on the parameter and the point. -/
theorem continuous_stripShift {T : Type*} [TopologicalSpace T] {a : T → ℝ} (ha : Continuous a)
    (ha' : ∀ t, |a t| < 1) : Continuous fun p : T × ℂ => stripShift (a p.1) p.2 := by
  refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_
    (Complex.continuous_im.comp continuous_snd))
  unfold segmentShift
  fun_prop (disch := exact fun p => (segmentShift_denom_pos (abs_mul_fade_lt (ha' _) _) _).ne')

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The shift keeps the model of the pants. -/
theorem stripShift_mem_range (hW : IsStandardPants W ι) {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ range ι) : stripShift a z ∈ range ι := by
  by_cases h : 1 / 6 ≤ |z.re| ∨ 1 / 2 ≤ |z.im|
  · rwa [stripShift_eq_self a h]
  push Not at h
  have hre : |(stripShift a z).re| ≤ 1 / 6 := by
    show |segmentShift _ (6 * z.re) / 6| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := abs_segmentShift_le (abs_mul_fade_lt ha z.im) (u := 6 * z.re)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith)
    linarith
  have him : |(stripShift a z).im| ≤ 1 / 2 := h.2.le
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  obtain ⟨h3, h4⟩ := abs_le.1 him
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hW.2.1]
  refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_, ?_, ?_⟩
  · rw [hn]; nlinarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.add_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num]
    exact le_trans (by linarith) (le_abs_self _)
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num]
    exact le_trans (by linarith) (neg_le_abs _)

/-- The shift fixes the model of the ends. -/
theorem stripShift_end (hW : IsStandardPants W ι) (a : ℝ) {p : W.carrier} (hp : p ∈ endsSet W) :
    stripShift a (ι p) = ι p := by
  refine stripShift_eq_self a (or_iff_not_imp_left.2 fun h => ?_)
  push Not at h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases (mem_endsSet_pants_iff hW p).1 hp with e | e | e
  · have := hn (ι p)
    rw [e] at this
    nlinarith [sq_abs (ι p).im, abs_nonneg (ι p).im]
  · have := (Complex.abs_re_le_norm (ι p + 1 / 4)).trans e.le
    rw [Complex.add_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num] at this
    linarith [(abs_le.1 this).2]
  · have := (Complex.abs_re_le_norm (ι p - 1 / 4)).trans e.le
    rw [Complex.sub_re, show (1 / 4 : ℂ).re = 1 / 4 by norm_num] at this
    linarith [(abs_le.1 this).1]

/-- An inner point of the arc between the legs is off its end points. -/
theorem abs_re_lt_of_mem_legArc (hW : IsStandardPants W ι) {p : W.carrier} (hp : p ∈ legArc ι)
    (hp' : p ∉ endsSet W) : |(ι p).re| < 1 / 6 := by
  refine hp.2.lt_of_ne fun e => hp' ((mem_endsSet_pants_iff hW p).2 (Or.inr ?_))
  have hz : ι p = ((ι p).re : ℂ) := Complex.ext rfl hp.1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 6)).1 e with e' | e'
  · refine Or.inr ?_
    rw [hz, e']
    norm_num
  · refine Or.inl ?_
    rw [hz, e']
    norm_num

/-- **Pushing along the arc between the legs**: an isotopy of the pants which fixes the ends,
keeps both halves and carries a given inner point of the arc to the origin. -/
theorem exists_pants_push (hW : IsStandardPants W ι) {p : W.carrier} (hp : p ∈ legArc ι)
    (hp' : p ∉ endsSet W) :
    ∃ P : I → W.carrier ≃ₜ W.carrier, Continuous (fun q : I × W.carrier => P q.1 q.2) ∧
      P 0 = Homeomorph.refl _ ∧ (∀ s, ∀ x ∈ endsSet W, P s x = x) ∧
      (∀ s b x, P s x ∈ pantsHalf ι b ↔ x ∈ pantsHalf ι b) ∧ ι (P 1 p) = 0 := by
  have hx := abs_re_lt_of_mem_legArc hW hp hp'
  set r := 6 * (ι p).re with hr
  have ha : ∀ s : I, |(s : ℝ) * r| < 1 := fun s => by
    rw [abs_mul, abs_of_nonneg s.2.1, hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith [s.2.2, abs_nonneg (ι p).re, s.2.1]
  have hι : IsEmbedding ι := (hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding
  have : Nonempty W.carrier := ⟨p⟩
  let F : ℝ → W.carrier → W.carrier := fun a x => Function.invFun ι (stripShift a (ι x))
  have hF : ∀ {a : ℝ}, |a| < 1 → ∀ x, ι (F a x) = stripShift a (ι x) := fun {a} h x =>
    Function.invFun_eq (stripShift_mem_range hW h ⟨x, rfl⟩)
  have hcont : ∀ {a : I → ℝ}, Continuous a → (∀ s, |a s| < 1) →
      Continuous fun q : I × W.carrier => F (a q.1) q.2 := fun {a} h h' => by
    rw [hι.isInducing.continuous_iff]
    exact ((continuous_stripShift h h').comp
      (continuous_fst.prodMk (hι.continuous.comp continuous_snd))).congr
        fun q => (hF (h' _) _).symm
  have hinv : ∀ {a : ℝ}, |a| < 1 → ∀ x, F (-a) (F a x) = x := fun {a} h x => hW.1.1 (by
    rw [hF (by rwa [abs_neg]), hF h, stripShift_neg h])
  have hs : Continuous fun s : I => (s : ℝ) * r := by fun_prop
  let P : I → W.carrier ≃ₜ W.carrier := fun s =>
    { toFun := F ((s : ℝ) * r)
      invFun := F (-((s : ℝ) * r))
      left_inv := hinv (ha s)
      right_inv := fun x => by
        simpa using hinv (a := -((s : ℝ) * r)) (by rw [abs_neg]; exact ha s) x
      continuous_toFun := (hcont hs ha).comp (continuous_const.prodMk continuous_id : _)
      continuous_invFun := (hcont (a := fun s : I => -((s : ℝ) * r)) hs.neg
        fun s => by rw [abs_neg]; exact ha s).comp
        (continuous_const.prodMk continuous_id : _) }
  refine ⟨P, hcont hs ha, ?_, fun s x hx => hW.1.1 ((hF (ha s) x).trans (stripShift_end hW _ hx)),
    fun s b x => ?_, ?_⟩
  · ext x
    refine hW.1.1 ((hF (ha 0) x).trans (Complex.ext ?_ rfl))
    show segmentShift ((0 : I) * r * _) (6 * (ι x).re) / 6 = _
    simp [segmentShift]
  · show ι (F _ x) ∈ Rigidity.halfPlane b ↔ ι x ∈ Rigidity.halfPlane b
    rw [hF (ha s)]
    cases b <;> rfl
  · show ι (F _ p) = 0
    rw [hF (ha 1)]
    refine Complex.ext ?_ hp.1
    show segmentShift ((1 : I) * r * max 0 (1 - 2 * |(ι p).im|)) r / 6 = 0
    rw [hp.1, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one, Set.Icc.coe_one,
      one_mul, segmentShift_of_le_one (by simpa using ha 1) (by simpa using (ha 1).le), sub_self,
      zero_div, zero_div]

end BordismPresentation.Generation
