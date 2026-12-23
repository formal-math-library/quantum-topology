/-
Lemmas only: sheets that leave the three Lagrangians of the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.ModelBrane
import Canon.Lemmas.BareCurves.Tube.RingWalls

/-!
# Sheets over the three Lagrangians of the model

Each of the three Lagrangians bounds two sheets, for the signs `ε = 1` and `ε = -1`.  They are given
by the coordinates `(e, r, h)` of the Lagrangian and a parameter `k ≥ 0`, and depend on the time.

## Main definitions

* `BareCurves.modelRadius`: the radii of the three rings.
* `BareCurves.modelSheet ε j`: the sheets.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount SkeinsOnBranes.Flat TopologicalSpace Topology
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The slopes -/

theorem modelSlope_eq_sub {v : ℝ} (hv : v ∈ Icc (1 / 2) 4) (t : ℝ) :
    modelSlope t v = 1 - 3 / 4 * Real.smoothTransition t := by
  rw [modelSlope, Real.smoothTransition.one_of_one_le (x := 4 * v - 1) (by linarith [hv.1]),
    Real.smoothTransition.one_of_one_le (x := 2 - v / 4) (by linarith [hv.2]), mul_one, mul_one]

theorem modelSlope_mem (t v : ℝ) : modelSlope t v ∈ Icc (1 / 4) 1 := by
  have h (x : ℝ) := Real.smoothTransition.nonneg x
  have h' (x : ℝ) := Real.smoothTransition.le_one x
  have h1 := mul_nonneg (mul_nonneg (h t) (h (4 * v - 1))) (h (2 - v / 4))
  have h2 := mul_le_one₀ (mul_le_one₀ (h' t) (h _) (h' (4 * v - 1))) (h _) (h' (2 - v / 4))
  constructor <;> unfold modelSlope <;> linarith

theorem contDiff_slope : ContDiff ℝ ∞ fun q : ℝ × ℝ => modelSlope q.1 q.2 := by
  have h {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q => Real.smoothTransition (f q) := Real.smoothTransition.contDiff.comp hf
  exact contDiff_const.sub (contDiff_const.mul
    (((h contDiff_fst).mul (h (by fun_prop))).mul (h (by fun_prop))))

/-! ### The sheets -/

/-- The radii of the three rings. -/
def modelRadius : Fin 3 → ℝ :=
  ![1 / 4, 1, 4]

/-- The speed of `modelField` around the three solid tori. -/
def modelTurn (t : ℝ) (j : Fin 3) (r h : ℝ) : ℝ :=
  ![Real.smoothTransition (h ^ 2 + r ^ 2 - 2) / ringRadius (modelRadius 0) r,
    Real.smoothTransition ((h ^ 2 + r ^ 2) / modelSlope t 2 ^ 2 - 2) / ringRadius (modelRadius 1) r,
    0] j

/-- **The sheets** over the three Lagrangians, for the sign `ε`, in the coordinates
`(t, k, e, r, h)`. -/
def modelSheet (ε : ℝ) (j : Fin 3) (q : ℝ × ℝ × ℂ × ℝ × ℝ) : Fin 3 → ℂ :=
  let ρ := modelSlope q.1 2
  let k := q.2.1
  let e := q.2.2.1
  let r := q.2.2.2.1
  let h := q.2.2.2.2
  let u := ε * univUnitBall k
  ![![conj e * Real.exp (modelTurn q.1 0 r h * u - k ^ 2), h + ρ * u * Complex.I, r],
    ![2 * e * Real.exp (k ^ 2 - modelTurn q.1 1 r h * ρ * u), u - Complex.I * h, -Complex.I * r],
    ![Complex.exp (h + u * Complex.I), ⟨(2 + k ^ 2) * e.re, -(r * e.re + e.im)⟩,
      ⟨(2 + k ^ 2) * e.im, e.re - r * e.im⟩]] j

theorem modelRadius_pos (j : Fin 3) : 0 < modelRadius j := by
  fin_cases j <;> norm_num [modelRadius]

theorem contDiff_ringRadius (l : ℝ) : ContDiff ℝ ∞ (ringRadius l) :=
  (contDiff_const.mul (contDiff_const.add contDiff_univUnitBall)).div_const 2

theorem contDiff_modelTurn (j : Fin 3) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => modelTurn q.1 j q.2.1 q.2.2 := by
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => modelSlope q.1 2 ^ 2 :=
    (contDiff_slope.comp (contDiff_fst.prodMk contDiff_const)).pow 2
  have h (j : Fin 3) {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q =>
      Real.smoothTransition (f q - 2) / ringRadius (modelRadius j) q.2.1 :=
    (Real.smoothTransition.contDiff.comp (hf.sub contDiff_const)).div
      ((contDiff_ringRadius _).comp (by fun_prop)) fun q =>
        ((modelRadius_pos j).trans (ringRadius_mem (modelRadius_pos j) _).1).ne'
  fin_cases j
  · exact h 0 (by fun_prop)
  · exact h 1 (ContDiff.div (by fun_prop) hρ fun q => pow_ne_zero 2 (modelSlope_pos _ _).ne')
  · exact contDiff_const

theorem contDiff_modelSheet (ε : ℝ) (j : Fin 3) : ContDiff ℝ ∞ (modelSheet ε j) := by
  have hR {f : ℝ × ℝ × ℂ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => (f q : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => modelSlope q.1 2 :=
    contDiff_slope.comp (contDiff_fst.prodMk contDiff_const)
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => ε * univUnitBall q.2.1 :=
    contDiff_const.mul (contDiff_univUnitBall.comp (by fun_prop))
  have hτ (j : Fin 3) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ =>
      modelTurn q.1 j q.2.2.2.1 q.2.2.2.2 :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ => modelTurn q.1 j q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ × ℂ × ℝ × ℝ => (q.1, q.2.2.2.1, q.2.2.2.2)) (contDiff_modelTurn j)
      (by fun_prop)
  have he : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => conj q.2.2.1 :=
    Complex.conjCLE.contDiff.comp (by fun_prop)
  have her : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => (q.2.2.1).re :=
    Complex.reCLM.contDiff.comp (by fun_prop)
  have hei : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => (q.2.2.1).im :=
    Complex.imCLM.contDiff.comp (by fun_prop)
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => (q.2.2.2.1 : ℂ) := hR (by fun_prop)
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => (q.2.2.2.2 : ℂ) := hR (by fun_prop)
  have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => 2 + q.2.1 ^ 2 := by fun_prop
  have hr' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ × ℝ × ℝ => q.2.2.2.1 := by fun_prop
  have hC {f g : ℝ × ℝ × ℂ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  refine contDiff_pi.2 fun i => ?_
  fin_cases j <;> fin_cases i
  · exact he.mul (hR (((hτ 0).mul hu).sub (by fun_prop)).exp)
  · exact hh.add (((hR hρ).mul (hR hu)).mul contDiff_const)
  · exact hr
  · exact (contDiff_const.mul (by fun_prop)).mul
      (hR ((ContDiff.sub (by fun_prop) (((hτ 1).mul hρ).mul hu)).exp))
  · exact (hR hu).sub (contDiff_const.mul hh)
  · exact contDiff_const.mul hr
  · exact (hh.add ((hR hu).mul contDiff_const)).cexp
  · exact hC (hk.mul her) ((hr'.mul her).add hei).neg
  · exact hC (hk.mul hei) (her.sub (hr'.mul hei))

/-! ### The parts of the threefold -/

theorem thickRing_le (j : Fin 3) : thickRing (modelRadius j) ≤ thickening modelRegion := by
  intro m hm
  show shadow m ∈ interior modelRegion
  rw [isOpen_modelRegion.interior_eq]
  replace hm : ‖shadow m‖ ∈ Ioo (modelRadius j) (2 * modelRadius j) := hm
  fin_cases j
  · exact .inl (.inl ⟨hm.1, hm.2.trans_eq (by norm_num [modelRadius])⟩)
  · exact .inl (.inr ⟨hm.1, hm.2.trans_eq (by norm_num [modelRadius])⟩)
  · exact .inr ⟨hm.1, hm.2.trans_eq (by norm_num [modelRadius])⟩

theorem mem_thickRing_iff {m : R3} (hm : m ∈ thickening modelRegion) (j : Fin 3) :
    m ∈ thickRing (modelRadius j) ↔ modelIndex m = j := by
  replace hm : shadow m ∈ modelRegion := interior_subset hm
  have h (j : Fin 3) : m ∈ thickRing (modelRadius j) ↔
    ‖shadow m‖ ∈ Ioo (modelRadius j) (2 * modelRadius j) := Iff.rfl
  have h' (j k : Fin 3) (hk : ‖shadow m‖ ∈ Ioo (modelRadius k) (2 * modelRadius k)) :
      ‖shadow m‖ ∈ Ioo (modelRadius j) (2 * modelRadius j) ↔ k = j := by
    refine ⟨fun hj => ?_, fun h => h ▸ hk⟩
    fin_cases j <;> fin_cases k <;> first | rfl | (norm_num [modelRadius] at hj hk; linarith)
  rw [h, modelIndex]
  rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · rw [if_pos (by linarith)]
    exact h' j 0 ⟨h1, h2.trans_eq (by norm_num [modelRadius])⟩
  · rw [if_neg (by linarith), if_pos (by linarith)]
    exact h' j 1 ⟨h1, h2.trans_eq (by norm_num [modelRadius])⟩
  · rw [if_neg (by linarith), if_neg (by linarith)]
    exact h' j 2 ⟨h1, h2.trans_eq (by rw [show modelRadius 2 = 4 from rfl]; norm_num)⟩

/-- The three Lagrangians are the edges of the sheets. -/
theorem modelBrane_eq_modelSheet (m : thickening modelRegion) (ε t : ℝ) : (modelBrane m).1 =
    modelSheet ε (modelIndex m) (t, 0, ringCoord (modelRadius (modelIndex m)) m) := by
  have h0 : (univUnitBall (0 : ℝ) : ℝ) = 0 := univUnitBall_apply_zero
  have h (j : Fin 3) (h : ‖shadow m.1‖ ∈ Ioo (modelRadius j) (2 * modelRadius j)) :
      modelIndex m = j := (mem_thickRing_iff m.2 j).1 h
  rcases modelBrane_eq m with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : 2 * ‖shadow m.1‖ / modelRadius 0 - 3 = 8 * ‖shadow m.1‖ - 3 := by
      rw [show modelRadius 0 = 1 / 4 from rfl]
      ring
    rw [h 0 ⟨h1.1, h1.2.trans_eq (by norm_num [modelRadius])⟩, h2, ringCoord, h3]
    ext k
    fin_cases k <;> simp [modelSheet, h0]
  · have h3 : 2 * ‖shadow m.1‖ / modelRadius 1 - 3 = 2 * ‖shadow m.1‖ - 3 := by
      rw [show modelRadius 1 = 1 from rfl]
      ring
    rw [h 1 ⟨h1.1, h1.2.trans_eq (by norm_num [modelRadius])⟩, h2, ringCoord, h3]
    ext k
    fin_cases k <;> simp [modelSheet, h0, mul_div_assoc]
  · have h3 : 2 * ‖shadow m.1‖ / modelRadius 2 - 3 = ‖shadow m.1‖ / 2 - 3 := by
      rw [show modelRadius 2 = 4 from rfl]
      ring
    rw [h 2 ⟨h1.1, h1.2.trans_eq (by rw [show modelRadius 2 = 4 from rfl]; norm_num)⟩, h2,
      ringCoord, h3]
    ext k
    fin_cases k
    · simp [modelSheet, h0]
    · apply Complex.ext <;> simp [modelSheet] <;> ring
    · apply Complex.ext <;> simp [modelSheet] <;> ring

/-! ### The sheets as maps -/

theorem modelSheet_apply_zero_ne_zero (ε : ℝ) (j : Fin 3) {q : ℝ × ℝ × ℂ × ℝ × ℝ}
    (hq : q.2.2.1 ≠ 0) : modelSheet ε j q 0 ≠ 0 := by
  fin_cases j
  · exact mul_ne_zero ((map_ne_zero _).2 hq) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  · exact mul_ne_zero (mul_ne_zero two_ne_zero hq) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  · exact Complex.exp_ne_zero _

theorem ringCoord_fst_ne_zero {l : ℝ} (hl : 0 < l) {m : R3} (hm : m ∈ thickRing l) :
    (ringCoord l m).1 ≠ 0 := by
  have h := norm_shadow_pos hl hm
  exact div_ne_zero (norm_pos_iff.1 h) (Complex.ofReal_ne_zero.2 h.ne')

/-- The sheets as maps to the model. -/
def modelSheetMap (ε : ℝ) (j : Fin 3) (q : ℝ × wall (thickRing (modelRadius j))) : modelSpace :=
  ⟨modelSheet ε j (q.1, q.2.1.1 0, ringCoord (modelRadius j) (edgeInv q.2.1)),
    modelSheet_apply_zero_ne_zero ε j (ringCoord_fst_ne_zero (modelRadius_pos j) q.2.2)⟩

theorem contMDiff_modelSheetMap (ε : ℝ) (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (modelSheetMap ε j) :=
  contMDiff_opens_iff.2 (contMDiff_ringWall (modelRadius_pos j) (contDiff_modelSheet ε j))

theorem norm_ringCoord_fst {l : ℝ} (hl : 0 < l) {m : R3} (hm : m ∈ thickRing l) :
    ‖(ringCoord l m).1‖ = 1 := by
  have h : (ringCoord l m).1 = shadow m / ‖shadow m‖ := rfl
  rw [h, norm_div, Complex.norm_real, norm_norm, div_self (norm_shadow_pos hl hm).ne']

private theorem continuous_apply_model (k : Fin 3) : Continuous fun q : ℝ × modelSpace => q.2.1 k :=
  (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)

private theorem continuous_re_model (k : Fin 3) :
    Continuous fun q : ℝ × modelSpace => (q.2.1 k).re :=
  Complex.continuous_re.comp (continuous_apply_model k)

private theorem continuous_im_model (k : Fin 3) :
    Continuous fun q : ℝ × modelSpace => (q.2.1 k).im :=
  Complex.continuous_im.comp (continuous_apply_model k)

private theorem continuous_slope_model : Continuous fun q : ℝ × modelSpace => modelSlope q.1 2 :=
  contDiff_slope.continuous.comp (continuous_fst.prodMk continuous_const)

/-- The coordinate `k` of the first sheet. -/
private def firstHeight (q : ℝ × modelSpace) : ℝ :=
  √(modelTurn q.1 0 (q.2.1 2).re (q.2.1 1).re * ((q.2.1 1).im / modelSlope q.1 2) -
    Real.log ‖q.2.1 0‖)

/-- The coordinate `k` of the second sheet. -/
private def secondHeight (q : ℝ × modelSpace) : ℝ :=
  √(modelTurn q.1 1 (-(q.2.1 2).im) (-(q.2.1 1).im) * modelSlope q.1 2 * (q.2.1 1).re +
    Real.log (‖q.2.1 0‖ / 2))

private theorem continuous_firstHeight : Continuous firstHeight :=
  ((((contDiff_modelTurn 0).continuous.comp (continuous_fst.prodMk ((continuous_re_model 2).prodMk
    (continuous_re_model 1)))).mul ((continuous_im_model 1).div continuous_slope_model
      fun _ => (modelSlope_pos _ _).ne')).sub
        ((continuous_apply_model 0).norm.log fun q => norm_ne_zero_iff.2 q.2.2)).sqrt

private theorem continuous_secondHeight : Continuous secondHeight :=
  (((((contDiff_modelTurn 1).continuous.comp (continuous_fst.prodMk
    ((continuous_im_model 2).neg.prodMk (continuous_im_model 1).neg))).mul
      continuous_slope_model).mul (continuous_re_model 1)).add
        (((continuous_apply_model 0).norm.div_const 2).log fun q =>
          div_ne_zero (norm_ne_zero_iff.2 q.2.2) two_ne_zero)).sqrt

private theorem isProperMap_firstSheet (ε : ℝ) :
    IsProperMap fun q : ℝ × wall (thickRing (modelRadius 0)) => (q.1, modelSheetMap ε 0 q) := by
  have hn0 (q : ℝ × modelSpace) : (‖q.2.1 0‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2.2)
  have hx : Continuous fun q : ℝ × modelSpace =>
      (conj (q.2.1 0) / ‖q.2.1 0‖, (q.2.1 2).re, (q.2.1 1).re) :=
    ((Complex.continuous_conj.comp (continuous_apply_model 0)).div
      (Complex.continuous_ofReal.comp (continuous_apply_model 0).norm) hn0).prodMk
        ((continuous_re_model 2).prodMk (continuous_re_model 1))
  refine isProperMap_ringWall (modelRadius_pos 0) (contMDiff_modelSheetMap ε 0).continuous
    isClosed_univ (fun _ => mem_univ _) continuous_firstHeight.continuousOn hx.continuousOn
    (fun q _ => div_ne_zero ((map_ne_zero _).2 q.2.2) (hn0 q)) (fun q => ?_) fun q => ?_ <;>
    have h1 := norm_ringCoord_fst (modelRadius_pos 0) q.2.2 <;>
    generalize hc : ringCoord (modelRadius 0) (edgeInv q.2.1) = c at h1 <;>
    have h4 : (modelSheetMap ε 0 q).1 = modelSheet ε 0 (q.1, q.2.1.1 0, c) := by rw [← hc]; rfl
  · simp only [firstHeight, h4]
    simp [modelSheet, h1, (modelSlope_pos q.1 2).ne', -Complex.ofReal_exp]
    exact Real.sqrt_sq q.2.1.2
  · simp only [h4]
    simp [modelSheet, h1, -Complex.ofReal_exp]

private theorem isProperMap_secondSheet (ε : ℝ) :
    IsProperMap fun q : ℝ × wall (thickRing (modelRadius 1)) => (q.1, modelSheetMap ε 1 q) := by
  have hn0 (q : ℝ × modelSpace) : (‖q.2.1 0‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2.2)
  have hx : Continuous fun q : ℝ × modelSpace =>
      (q.2.1 0 / ‖q.2.1 0‖, -(q.2.1 2).im, -(q.2.1 1).im) :=
    ((continuous_apply_model 0).div
      (Complex.continuous_ofReal.comp (continuous_apply_model 0).norm) hn0).prodMk
        ((continuous_im_model 2).neg.prodMk (continuous_im_model 1).neg)
  refine isProperMap_ringWall (modelRadius_pos 1) (contMDiff_modelSheetMap ε 1).continuous
    isClosed_univ (fun _ => mem_univ _) continuous_secondHeight.continuousOn hx.continuousOn
    (fun q _ => div_ne_zero q.2.2 (hn0 q)) (fun q => ?_) fun q => ?_ <;>
    have h1 := norm_ringCoord_fst (modelRadius_pos 1) q.2.2 <;>
    generalize hc : ringCoord (modelRadius 1) (edgeInv q.2.1) = c at h1 <;>
    have h4 : (modelSheetMap ε 1 q).1 = modelSheet ε 1 (q.1, q.2.1.1 0, c) := by rw [← hc]; rfl
  · simp only [secondHeight, h4]
    simp [modelSheet, h1, -Complex.ofReal_exp]
    exact Real.sqrt_sq q.2.1.2
  · simp only [h4]
    simp [modelSheet, h1, -Complex.ofReal_exp]
    refine Prod.ext ?_ rfl
    have h5 (x : ℝ) : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne'
    field_simp [h5]

private theorem isProperMap_thirdSheet (ε : ℝ) :
    IsProperMap fun q : ℝ × wall (thickRing (modelRadius 2)) => (q.1, modelSheetMap ε 2 q) := by
  let w (q : ℝ × modelSpace) : ℂ := ⟨(q.2.1 1).re, (q.2.1 2).re⟩
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_re_model 1).prodMk (continuous_re_model 2))
  have hwC (q) (hq : 2 ≤ ‖w q‖) : w q ≠ 0 := norm_pos_iff.1 (two_pos.trans_le hq)
  let e (q : ℝ × modelSpace) : ℂ := w q / ‖w q‖
  have he : ContinuousOn e {q | 2 ≤ ‖w q‖} :=
    hw.continuousOn.div (Complex.continuous_ofReal.comp hw.norm).continuousOn fun q hq =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hwC q hq))
  have hr : ContinuousOn (fun q => -((q.2.1 1).im * (e q).re + (q.2.1 2).im * (e q).im))
      {q | 2 ≤ ‖w q‖} :=
    (((continuous_im_model 1).continuousOn.mul (Complex.continuous_re.comp_continuousOn he)).add
      ((continuous_im_model 2).continuousOn.mul (Complex.continuous_im.comp_continuousOn he))).neg
  have hq (q : ℝ × wall (thickRing (modelRadius 2))) :
      let c := ringCoord (modelRadius 2) (edgeInv q.2.1)
      let q' := (q.1, modelSheetMap ε 2 q)
      ‖w q'‖ = 2 + q.2.1.1 0 ^ 2 ∧ e q' = c.1 := by
    intro c q'
    have h1 : ‖c.1‖ = 1 := norm_ringCoord_fst (modelRadius_pos 2) q.2.2
    have h2 : (modelSheetMap ε 2 q).1 = modelSheet ε 2 (q.1, q.2.1.1 0, c) := rfl
    have h3 : w q' = (2 + q.2.1.1 0 ^ 2 : ℝ) * c.1 := by
      simp only [w, q', h2]
      apply Complex.ext <;> simp [modelSheet, -Complex.ofReal_add, -Complex.ofReal_pow]
    have h4 : ‖w q'‖ = 2 + q.2.1.1 0 ^ 2 := by
      rw [h3, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨h4, ?_⟩
    show w q' / ‖w q'‖ = c.1
    rw [h4, h3]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity))
  refine isProperMap_ringWall (modelRadius_pos 2) (contMDiff_modelSheetMap ε 2).continuous
    (C := {q | 2 ≤ ‖w q‖}) (k := fun q => √(‖w q‖ - 2))
    (x := fun q => (e q, -((q.2.1 1).im * (e q).re + (q.2.1 2).im * (e q).im),
      Real.log ‖q.2.1 0‖)) (isClosed_le continuous_const hw.norm) (fun q => ?_)
    (hw.norm.sub continuous_const).sqrt.continuousOn (he.prodMk (hr.prodMk
      ((continuous_apply_model 0).norm.log fun q => norm_ne_zero_iff.2 q.2.2).continuousOn))
    (fun q hq => div_ne_zero (hwC q hq) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hwC q hq))))
    (fun q => ?_) fun q => ?_
  · show 2 ≤ ‖w _‖
    rw [(hq q).1]
    linarith [sq_nonneg (q.2.1.1 0)]
  · rw [(hq q).1, add_sub_cancel_left]
    exact Real.sqrt_sq q.2.1.2
  · simp only [(hq q).2]
    have h1 := norm_ringCoord_fst (modelRadius_pos 2) q.2.2
    generalize hc : ringCoord (modelRadius 2) (edgeInv q.2.1) = c at h1
    have h4 : (modelSheetMap ε 2 q).1 = modelSheet ε 2 (q.1, q.2.1.1 0, c) := by rw [← hc]; rfl
    have h5 : c.1.re ^ 2 + c.1.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
    simp only [h4]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [modelSheet]
      linear_combination c.2.1 * h5
    · simp [modelSheet, Complex.norm_exp]

/-- The sheets are proper. -/
theorem isProperMap_modelSheetMap (ε : ℝ) (j : Fin 3) :
    IsProperMap fun q : ℝ × wall (thickRing (modelRadius j)) => (q.1, modelSheetMap ε j q) := by
  fin_cases j
  exacts [isProperMap_firstSheet ε, isProperMap_secondSheet ε, isProperMap_thirdSheet ε]

end BareCurves
