/-
The complex structures of the operator pushed down to one strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushValue
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.NormalForm
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex

/-!
# The structures of the pushed operator

Up to a height a vector is read in a chart through the complex coordinates of the structure of the
chart, so that the pushed structure is `i`; higher up these coordinates are blended to the standard
ones and the pushed structure is the one of the charts of the ends in the frame.  Joined to `i` it
is a tamed family, turned tame at both ends.

## Main definitions and results

* `BorderedFloer.Strips.Index.PushFrame.reading`: vectors in the charts.
* `BorderedFloer.Strips.Index.PushFrame.structureFamily`: the family of structures.
* `BorderedFloer.Strips.Index.PushFrame.lead_reading`: readings intertwine the structures.
* `BorderedFloer.Strips.Index.PushFrame.isTamedFamily`,
  `BorderedFloer.Strips.Index.PushFrame.isTurnedTame_top`,
  `BorderedFloer.Strips.Index.PushFrame.isTurnedTame_bot`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis FloerAnalysis.Gauge FloerAnalysis.TR HeegaardFloer
open StripCover RowProjection
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

/-- The structure on `ℂ` that takes `1` to `w`. -/
def turn (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (Complex.reCLM - (w.re / w.im) • Complex.imCLM).smulRight w -
    (w.im⁻¹ • Complex.imCLM).smulRight (1 : ℂ)

/-- Its value. -/
theorem turn_apply (w c : ℂ) : turn w c =
    ((c.re - w.re / w.im * c.im : ℝ) : ℂ) * w - ((w.im⁻¹ * c.im : ℝ) : ℂ) := by
  simp [turn, Complex.real_smul]

/-- It squares to minus one. -/
theorem turn_sq {w : ℂ} (hw : w.im ≠ 0) (c : ℂ) : turn w (turn w c) = -c := by
  apply Complex.ext <;> simp [turn_apply] <;> field_simp <;> ring

/-- The structure of `i`. -/
theorem turn_I (c : ℂ) : turn Complex.I c = Complex.I * c := by
  apply Complex.ext <;> simp [turn_apply]

/-- It is tamed by the area. -/
theorem area_turn_pos {w : ℂ} (hw : 0 < w.im) {c : ℂ} (hc : c ≠ 0) :
    0 < c.re * (turn w c).im - c.im * (turn w c).re := by
  have h : c.re * (turn w c).im - c.im * (turn w c).re =
      ((c.re - w.re / w.im * c.im) ^ 2 + (c.im / w.im) ^ 2) * w.im := by
    simp [turn_apply]
    field_simp
    ring
  rw [h]
  refine mul_pos ?_ hw
  by_contra hle
  have h1 := sq_nonneg (c.re - w.re / w.im * c.im)
  have h2 := sq_nonneg (c.im / w.im)
  have e2 : c.im / w.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have him : c.im = 0 := (div_eq_zero_iff.1 e2).resolve_right hw.ne'
  have e1 : c.re - w.re / w.im * c.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  exact hc (Complex.ext (by simpa [him] using e1) him)

/-- A structure in the coordinates of another is the turn of the coordinate of its value at
`1`. -/
theorem apply_lineFrame_eq_turn {a b : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hb : 0 < (b (fun _ => 1) 0).im) (hpos : 0 < (lineCoord b (a fun _ => 1)).im)
    (ha : ∀ v, a (a v) = -v) (c : ℂ) :
    a (lineFrame b c) = lineFrame b (turn (lineCoord b (a fun _ => 1)) c) := by
  set w := lineCoord b (a fun _ => 1)
  set e : Fin 1 → ℂ := fun _ => 1
  have hw : lineFrame b w = a e := lineFrame_lineCoord hb _
  have hone : lineFrame b 1 = e := by ext; simp [lineFrame_apply, e]
  have hI : b e = w.im⁻¹ • (a e - w.re • e) := by
    rw [← hw, lineFrame_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hc : lineFrame b (turn w c) =
      (c.re - w.re / w.im * c.im) • a e - (w.im⁻¹ * c.im) • e := by
    rw [turn_apply, map_sub, ← Complex.real_smul, map_smul, hw,
      show ((w.im⁻¹ * c.im : ℝ) : ℂ) = (w.im⁻¹ * c.im) • (1 : ℂ) by simp [Complex.real_smul],
      map_smul, hone]
  rw [hc, lineFrame_apply, map_add, map_smul, map_smul, hI, map_smul, map_sub, map_smul, ha]
  module

/-- The coordinates depend smoothly on the structure and the vector. -/
theorem contDiffOn_lineCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {a : E → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {v : E → Fin 1 → ℂ} (ha : ContDiffOn ℝ ∞ a s)
    (hv : ContDiffOn ℝ ∞ v s) (hpos : ∀ e ∈ s, 0 < (a e (fun _ => 1) 0).im) :
    ContDiffOn ℝ ∞ (fun e => lineCoord (a e) (v e)) s := by
  have ha1 := contDiffOn_pi.1 (ha.clm_apply (contDiffOn_const (c := fun _ : Fin 1 => (1 : ℂ)))) 0
  have hv0 := contDiffOn_pi.1 hv 0
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  have hdiv := (him.comp_contDiffOn hv0).div (him.comp_contDiffOn ha1) fun e he => (hpos e he).ne'
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hre.comp_contDiffOn hv0).sub
    (hdiv.mul (hre.comp_contDiffOn ha1)))).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hdiv).mul contDiffOn_const)

/-- The turns depend smoothly on their parameter and argument. -/
theorem contDiffOn_turn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {w c : E → ℂ} (hw : ContDiffOn ℝ ∞ w s) (hc : ContDiffOn ℝ ∞ c s)
    (hpos : ∀ e ∈ s, (w e).im ≠ 0) : ContDiffOn ℝ ∞ (fun e => turn (w e) (c e)) s := by
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  simp only [turn_apply]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hre.comp_contDiffOn hc).sub
    (((hre.comp_contDiffOn hw).div (him.comp_contDiffOn hw) hpos).mul
      (him.comp_contDiffOn hc)))).mul hw).sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (((him.comp_contDiffOn hw).inv hpos).mul
      (him.comp_contDiffOn hc)))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

/-- A height above the charts, and above zero. -/
def cut : ℝ := max C.height 0 + 1

/-- It is above. -/
theorem lt_cut : max C.height 0 < C.cut := lt_add_one _

/-- The heights from which on the ends are those of the charts are nonnegative. -/
theorem cut_pos : 0 < C.cut := (le_max_right _ _).trans_lt C.lt_cut

/-- The weight of the standard coordinates at a point of the strip. -/
def blend (y : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (y.2 - C.cut) + Real.smoothTransition (-y.2 - C.cut)

/-- It is a weight. -/
theorem blend_mem (y : ℝ × ℝ) : C.blend y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  have hc : 0 < C.cut := lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_right _ _))
  rw [blend]
  rcases le_or_gt y.2 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := y.2 - C.cut) (by linarith), zero_add]
    exact Real.smoothTransition.le_one _
  · rw [Real.smoothTransition.zero_of_nonpos (x := -y.2 - C.cut) (by linarith), add_zero]
    exact Real.smoothTransition.le_one _

/-- It vanishes up to the height. -/
theorem blend_eq_zero {y : ℝ × ℝ} (h : |y.2| ≤ C.cut) : C.blend y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

/-- It is one from a height on. -/
theorem blend_eq_one {y : ℝ × ℝ} (h : C.cut + 1 ≤ |y.2|) : C.blend y = 1 := by
  have hc : 0 < C.cut := lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_right _ _))
  rw [blend]
  rcases le_abs.1 h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := -y.2 - C.cut) (by linarith), add_zero]
  · rw [Real.smoothTransition.one_of_one_le (x := -y.2 - C.cut) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := y.2 - C.cut) (by linarith), zero_add]

/-- It is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ C.blend :=
  (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const))

/-- Beyond the height only one chart at a point is seen by the cut-off functions and plateaus. -/
theorem eq_endTop {q : X} (hq : q ∉ C.bot ∪ C.top) (hH : C.height ≤ (C.proj q).im) :
    ∃ j, q ∈ (C.chart (C.endTop j)).source ∧ C.psi (C.endTop j) q = 1 ∧
      ∀ i, q ∈ tsupport (C.psi i) ∪ tsupport (C.chi i) → i = C.endTop j := by
  obtain ⟨j, hj⟩ := (C.end_covers q hq).1 hH
  have hp := C.proj_eq _ (C.end_unbranched j).1 hj
  obtain ⟨-, h1, h2⟩ := C.end_top j (C.proj q) (C.isStripMap.strip q hq) hH
  rw [← hp, (C.chart (C.endTop j)).left_inv' hj] at h1 h2
  exact ⟨j, hj, h1, fun i hi => by_contra fun hne => h2 i hne hi⟩

/-- So below the opposite height. -/
theorem eq_endBot {q : X} (hq : q ∉ C.bot ∪ C.top) (hH : (C.proj q).im ≤ -C.height) :
    ∃ j, q ∈ (C.chart (C.endBot j)).source ∧ C.psi (C.endBot j) q = 1 ∧
      ∀ i, q ∈ tsupport (C.psi i) ∪ tsupport (C.chi i) → i = C.endBot j := by
  obtain ⟨j, hj⟩ := (C.end_covers q hq).2 hH
  have hp := C.proj_eq _ (C.end_unbranched j).2 hj
  obtain ⟨-, h1, h2⟩ := C.end_bot j (C.proj q) (C.isStripMap.strip q hq) hH
  rw [← hp, (C.chart (C.endBot j)).left_inv' hj] at h1 h2
  exact ⟨j, hj, h1, fun i hi => by_contra fun hne => h2 i hne hi⟩

/-- Where the weight is not zero two charts that see a point are the same. -/
theorem eq_of_blend_ne_zero {k i : ι} {x : ℝ × ℝ} (hx : x ∈ C.dom k)
    (hb : C.blend (holoMap (C.read k) x) ≠ 0)
    (hk : C.point k x ∈ tsupport (C.psi k) ∪ tsupport (C.chi k))
    (hi : C.point k x ∈ tsupport (C.psi i) ∪ tsupport (C.chi i)) : i = k := by
  have hlt : C.cut < |(holoMap (C.read k) x).2| := not_le.1 fun h => hb (C.blend_eq_zero h)
  have hp : (C.proj (C.point k x)).im = (holoMap (C.read k) x).2 := by
    rw [C.proj_point hx]
    simp [holoMap]
  have hc : C.height < C.cut := by rw [cut]; linarith [le_max_left C.height 0]
  rcases lt_abs.1 hlt with h | h
  · obtain ⟨j, -, -, hj⟩ := C.eq_endTop (C.point_notMem hx) (by linarith)
    rw [hj i hi, hj k hk]
  · obtain ⟨j, -, -, hj⟩ := C.eq_endBot (C.point_notMem hx) (by linarith)
    rw [hj i hi, hj k hk]

end BranchedCharts

variable {S S' : Linear.GluingSystem ι 1} {D : BranchedSystem X g S S'}

/-- The structure whose coordinates are used in a chart. -/
def BranchedSystem.shape (D : BranchedSystem X g S S') (k : ι) (x : ℝ × ℝ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (1 - D.toBranchedCharts.blend (holoMap (D.toBranchedCharts.read k) x)) • D.lead k x +
    D.toBranchedCharts.blend (holoMap (D.toBranchedCharts.read k) x) •
      (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ))

/-- Its coordinates are right-handed. -/
theorem BranchedSystem.shape_pos {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k) :
    0 < (D.shape k x (fun _ => 1) 0).im := by
  obtain ⟨h0, h1⟩ := D.toBranchedCharts.blend_mem (holoMap (D.toBranchedCharts.read k) x)
  set θ := D.toBranchedCharts.blend (holoMap (D.toBranchedCharts.read k) x)
  have hp := D.positive k x hx
  have h : (D.shape k x (fun _ => 1) 0).im =
      (1 - θ) * (D.lead k x (fun _ => 1) 0).im + θ := by
    simp [shape, θ]
  rw [h]
  rcases h1.lt_or_eq with h1 | h1
  · nlinarith [mul_pos (sub_pos.2 h1) hp]
  · simp [h1]

/-- Where the weight is zero it is the structure of the chart. -/
theorem BranchedSystem.shape_eq_lead {k : ι} {x : ℝ × ℝ}
    (hb : D.toBranchedCharts.blend (holoMap (D.toBranchedCharts.read k) x) = 0) :
    D.shape k x = D.lead k x := by
  simp [shape, hb, zero_smul ℝ (Complex.I • ContinuousLinearMap.id ℝ (Fin 1 → ℂ))]

/-- It is smooth. -/
theorem BranchedSystem.smooth_shape (k : ι) :
    ContDiffOn ℝ ∞ (D.shape k) (D.toBranchedCharts.dom k) :=
  have hθ := (D.toBranchedCharts.contDiff_blend.comp
    (D.toBranchedCharts.contDiff_holoMap_read k)).contDiffOn
      (s := D.toBranchedCharts.dom k)
  ((contDiffOn_const.sub hθ).smul (D.smooth_coeff k).1).add (hθ.smul contDiffOn_const)

variable [DecidableEq ι]

namespace PushFrame

variable (F : PushFrame D)

/-- **A vector read in a chart.** -/
def reading (k : ι) (x : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (lineFrame (D.shape k x)).comp ((F.value k x).restrictScalars ℝ)

/-- Its value. -/
theorem reading_apply (k : ι) (x : ℝ × ℝ) (c : Fin g → ℂ) :
    F.reading k x c = lineFrame (D.shape k x) (F.value k x c) := rfl

/-- The rows of the frame at the sections of the charts `E`. -/
def endFrame (E : Fin g → ι) (y : ℝ × ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j l => F.frame y ⟨E j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ l

/-- Beyond the height they are independent. -/
theorem det_endFrame_ne_zero {y : ℝ × ℝ} (hy : y ∈ strip) {E : Fin g → ι}
    (hun : ∀ j, E j ∉ D.branched)
    (hproj : F.proj y = Matrix.diagonal fun n : D.Column => if ∃ j, n.1 = E j then 1 else 0) :
    (F.endFrame E y).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hv (F.injective y hy v (funext fun n => ?_))
  rw [← F.proj_frame y hy, ← Matrix.mulVec_mulVec, hproj, Matrix.mulVec_diagonal, Pi.zero_apply]
  split_ifs with hn
  · obtain ⟨j, hj⟩ := hn
    obtain ⟨k, l⟩ := n
    obtain rfl : k = E j := hj
    rw [one_mul, show l = ⟨0, D.toBranchedCharts.mult_pos _⟩ from Fin.ext
      (D.toBranchedCharts.column_val_eq_zero (n := ⟨E j, l⟩) (hun j))]
    exact congrFun h j
  · rw [zero_mul]

/-- The parameters of the structures of the ends. -/
def endTurn (E : Fin g → ι) (j : Fin g) (q : ℝ × ℝ × ℝ) : ℂ :=
  (1 - q.1) • Complex.I + q.1 • lineCoord (D.shape (E j) q.2) (D.lead (E j) q.2 fun _ => 1)

/-- The structure of the charts `E` of an end in the frame. -/
def endStructure (E : Fin g → ι) (q : ℝ × ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) :=
  ((Matrix.toLin' (F.endFrame E q.2)⁻¹).toContinuousLinearMap.restrictScalars ℝ).comp
    ((ContinuousLinearMap.pi fun j =>
      (turn (endTurn (D := D) E j q)).comp (ContinuousLinearMap.proj j)).comp
        ((Matrix.toLin' (F.endFrame E q.2)).toContinuousLinearMap.restrictScalars ℝ))

/-- Its value. -/
theorem endStructure_apply (E : Fin g → ι) (q : ℝ × ℝ × ℝ) (v : Fin g → ℂ) :
    F.endStructure E q v = (F.endFrame E q.2)⁻¹ *ᵥ
      fun j => turn (endTurn (D := D) E j q) ((F.endFrame E q.2 *ᵥ v) j) := rfl

/-- **The family of structures**, at the parameter and the point. -/
def structureFamily (q : ℝ × ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) :=
  if D.toBranchedCharts.cut ≤ q.2.2 then F.endStructure D.endTop q
  else if q.2.2 ≤ -D.toBranchedCharts.cut then F.endStructure D.endBot q
  else Complex.I • ContinuousLinearMap.id ℝ _

omit [DecidableEq ι] F in
/-- The parameters lie in the upper half plane. -/
theorem endTurn_im_pos {E : Fin g → ι} {j : Fin g} {q : ℝ × ℝ × ℝ} (hτ : q.1 ∈ Icc (0 : ℝ) 1)
    (hx : q.2 ∈ D.toBranchedCharts.dom (E j)) : 0 < (endTurn (D := D) E j q).im := by
  have h : 0 < (lineCoord (D.shape (E j) q.2) (D.lead (E j) q.2 fun _ => 1)).im := by
    simp only [lineCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, Complex.ofReal_re]
    simpa using div_pos (D.positive _ _ hx) (D.shape_pos hx)
  simp only [endTurn, Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
  rcases hτ.2.lt_or_eq with h1 | h1
  · nlinarith [mul_nonneg hτ.1 h.le]
  · simp [h1, h]

omit [DecidableEq ι] F in
/-- Up to the height the parameters are `i`. -/
theorem endTurn_eq_I {E : Fin g → ι} {j : Fin g} {q : ℝ × ℝ × ℝ} (hE : E j ∉ D.branched)
    (hx : q.2 ∈ D.toBranchedCharts.dom (E j)) (ht : |q.2.2| ≤ D.toBranchedCharts.cut) :
    endTurn (D := D) E j q = Complex.I := by
  have hs : D.shape (E j) q.2 = D.lead (E j) q.2 := by
    refine D.shape_eq_lead (D.toBranchedCharts.blend_eq_zero ?_)
    rwa [holoMap, BranchedCharts.read, if_neg hE, id, ContinuousLinearEquiv.apply_symm_apply]
  have hI : lineFrame (D.lead (E j) q.2) Complex.I = D.lead (E j) q.2 fun _ => 1 := by
    simp [lineFrame_apply]
  rw [endTurn, hs, ← hI, lineCoord_lineFrame (D.positive _ _ hx), ← add_smul, sub_add_cancel,
    one_smul]

/-- The structures of an end square to minus one. -/
theorem endStructure_sq {E : Fin g → ι} {q : ℝ × ℝ × ℝ} (hdet : (F.endFrame E q.2).det ≠ 0)
    (hpos : ∀ j, 0 < (endTurn (D := D) E j q).im) (v : Fin g → ℂ) :
    F.endStructure E q (F.endStructure E q v) = -v := by
  simp only [endStructure_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit,
    Matrix.one_mulVec, turn_sq (hpos _).ne']
  rw [show (fun j => -(F.endFrame E q.2 *ᵥ v) j) = -(F.endFrame E q.2 *ᵥ v) from rfl,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit,
    Matrix.one_mulVec]

/-- Where all parameters are `i` the structure is `i`. -/
theorem endStructure_eq_I {E : Fin g → ι} {q : ℝ × ℝ × ℝ} (hdet : (F.endFrame E q.2).det ≠ 0)
    (h : ∀ j, endTurn (D := D) E j q = Complex.I) :
    F.endStructure E q = Complex.I • ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [endStructure_apply]
  simp only [h, turn_I]
  rw [show (fun j => Complex.I * (F.endFrame E q.2 *ᵥ v) j) =
      Complex.I • (F.endFrame E q.2 *ᵥ v) from rfl, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]
  rfl

/-- The structures of an end are tamed by the standard form read in the frame. -/
theorem standardForm_endStructure_pos {E : Fin g → ι} {q : ℝ × ℝ × ℝ}
    (hdet : (F.endFrame E q.2).det ≠ 0) (hpos : ∀ j, 0 < (endTurn (D := D) E j q).im)
    {v : Fin g → ℂ} (hv : v ≠ 0) :
    0 < Continuation.standardForm g (F.endFrame E q.2 *ᵥ v)
      (F.endFrame E q.2 *ᵥ F.endStructure E q v) := by
  rw [endStructure_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit,
    Matrix.one_mulVec, Continuation.standardForm_apply]
  have hu : F.endFrame E q.2 *ᵥ v ≠ 0 := fun h => hv <| by
    have := congrArg ((F.endFrame E q.2)⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit] using this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, area_turn_pos (hpos j) hj⟩
  by_cases hi : (F.endFrame E q.2 *ᵥ v) i = 0
  · simp [hi]
  · exact (area_turn_pos (hpos i) hi).le

section Compact

variable [CompactSpace X]

/-- Above the height the charts of the upper ends read the frame. -/
theorem end_frame_top {y : ℝ × ℝ} (hy : y ∈ strip) (hH : D.height ≤ y.2) :
    (∀ j, D.endTop j ∉ D.branched ∧ y ∈ D.toBranchedCharts.dom (D.endTop j)) ∧
      (F.endFrame D.endTop y).det ≠ 0 := by
  obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
  refine ⟨fun j => ⟨(D.end_unbranched j).1,
    (D.row_endTop hy hH ⟨D.endTop j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).1⟩,
    F.det_endFrame_ne_zero hy (fun j => (D.end_unbranched j).1) ?_⟩
  rw [F.proj_eq M y ⟨hyW, hy⟩, D.rowProj_endTop hy hH M hyW, BranchedSystem.endTopProj]

/-- Below the opposite height those of the lower ends. -/
theorem end_frame_bot {y : ℝ × ℝ} (hy : y ∈ strip) (hH : y.2 ≤ -D.height) :
    (∀ j, D.endBot j ∉ D.branched ∧ y ∈ D.toBranchedCharts.dom (D.endBot j)) ∧
      (F.endFrame D.endBot y).det ≠ 0 := by
  obtain ⟨W, hyW, M, -⟩ := D.toBranchedCharts.exists_sheetsAt hy
  refine ⟨fun j => ⟨(D.end_unbranched j).2,
    (D.row_endBot hy hH ⟨D.endBot j, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).1⟩,
    F.det_endFrame_ne_zero hy (fun j => (D.end_unbranched j).2) ?_⟩
  rw [F.proj_eq M y ⟨hyW, hy⟩, D.rowProj_endBot hy hH M hyW, BranchedSystem.endBotProj]

/-- From the height on the family is that of the upper ends. -/
theorem structureFamily_top {q : ℝ × ℝ × ℝ} (hy : q.2 ∈ strip)
    (hH : max D.height 0 ≤ q.2.2) : F.structureFamily q = F.endStructure D.endTop q := by
  have h0 : 0 ≤ q.2.2 := (le_max_right _ _).trans hH
  have hc := D.toBranchedCharts.cut_pos
  rw [structureFamily]
  split_ifs with h1 h2
  · rfl
  · linarith
  · obtain ⟨he, hd⟩ := F.end_frame_top hy ((le_max_left _ _).trans hH)
    exact (F.endStructure_eq_I hd fun j => endTurn_eq_I (he j).1 (he j).2
      (by rw [abs_of_nonneg h0]; exact (not_le.1 h1).le)).symm

/-- Up to the opposite height it is that of the lower ends. -/
theorem structureFamily_bot {q : ℝ × ℝ × ℝ} (hy : q.2 ∈ strip)
    (hH : q.2.2 ≤ -max D.height 0) : F.structureFamily q = F.endStructure D.endBot q := by
  have h0 : q.2.2 ≤ 0 := hH.trans (neg_nonpos.2 (le_max_right _ _))
  have hc := D.toBranchedCharts.cut_pos
  rw [structureFamily]
  split_ifs with h1 h2
  · linarith
  · rfl
  · obtain ⟨he, hd⟩ := F.end_frame_bot hy (hH.trans (neg_le_neg (le_max_left _ _)))
    exact (F.endStructure_eq_I hd fun j => endTurn_eq_I (he j).1 (he j).2
      (by rw [abs_of_nonpos h0]; linarith [not_le.1 h2])).symm

/-- Up to the cut it is `i`. -/
theorem structureFamily_eq_I {q : ℝ × ℝ × ℝ} (hy : q.2 ∈ strip)
    (hq : |q.2.2| ≤ D.toBranchedCharts.cut) :
    F.structureFamily q = Complex.I • ContinuousLinearMap.id ℝ _ := by
  have hh := D.toBranchedCharts.lt_cut
  rw [structureFamily]
  split_ifs with h1 h2
  · obtain ⟨he, hd⟩ := F.end_frame_top hy ((le_max_left _ _).trans (hh.le.trans h1))
    exact F.endStructure_eq_I hd fun j => endTurn_eq_I (he j).1 (he j).2 hq
  · obtain ⟨he, hd⟩ := F.end_frame_bot hy (h2.trans (by linarith [le_max_left D.height 0]))
    exact F.endStructure_eq_I hd fun j => endTurn_eq_I (he j).1 (he j).2 hq
  · rfl

omit [CompactSpace X] in
/-- The structures of an end are smooth. -/
theorem smooth_endStructure {E : Fin g → ι} {O : Set (ℝ × ℝ × ℝ)}
    (hO : ∀ q ∈ O, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ strip ∧
      (∀ j, q.2 ∈ D.toBranchedCharts.dom (E j)) ∧ (F.endFrame E q.2).det ≠ 0) :
    ContDiffOn ℝ ∞ (F.endStructure E) O := by
  have hM : ∀ i l, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F.endFrame E q.2 i l) O := fun i l =>
    (F.smooth ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ l).comp contDiffOn_snd
      fun q hq => (hO q hq).2.1
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
  simp only [endStructure_apply, Matrix.mulVec, dotProduct]
  refine ContDiffOn.sum fun j _ =>
    (contDiffOn_inv hM (fun q hq => (hO q hq).2.2.2) i j).mul (contDiffOn_turn ?_
      (ContDiffOn.sum fun l _ => (hM j l).mul contDiffOn_const) fun q hq =>
        (endTurn_im_pos (hO q hq).1 ((hO q hq).2.2.1 j)).ne')
  have hw : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      lineCoord (D.shape (E j) q.2) (D.lead (E j) q.2 fun _ => 1)) O :=
    (contDiffOn_lineCoord (D.smooth_shape (E j))
      ((D.smooth_coeff (E j)).1.clm_apply contDiffOn_const)
      fun x hx => D.shape_pos hx).comp contDiffOn_snd fun q hq => (hO q hq).2.2.1 j
  exact ((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_const).add
    (contDiffOn_fst.smul hw)

/-- **The family is smooth.** -/
theorem smooth_structureFamily :
    ContDiffOn ℝ ∞ F.structureFamily (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
  set S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set b := max D.height 0
  have ht : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  refine contDiffOn_of_locally_contDiffOn fun q _ => ?_
  rcases lt_or_ge b q.2.2 with h | h
  · refine ⟨_, isOpen_lt continuous_const ht, h, ?_⟩
    refine (F.smooth_endStructure (E := D.endTop) fun z hz => ?_).congr
      fun z hz => F.structureFamily_top hz.1.2 hz.2.le
    obtain ⟨he, hd⟩ := F.end_frame_top hz.1.2 ((le_max_left _ _).trans hz.2.le)
    exact ⟨hz.1.1, hz.1.2, fun j => (he j).2, hd⟩
  rcases lt_or_ge q.2.2 (-b) with h' | h'
  · refine ⟨_, isOpen_lt ht continuous_const, h', ?_⟩
    refine (F.smooth_endStructure (E := D.endBot) fun z hz => ?_).congr
      fun z hz => F.structureFamily_bot hz.1.2 hz.2.le
    obtain ⟨he, hd⟩ := F.end_frame_bot hz.1.2 (hz.2.le.trans (neg_le_neg (le_max_left _ _)))
    exact ⟨hz.1.1, hz.1.2, fun j => (he j).2, hd⟩
  exact ⟨_, isOpen_lt ht.abs continuous_const,
    (abs_le.2 ⟨h', h⟩).trans_lt D.toBranchedCharts.lt_cut,
    contDiffOn_const.congr fun z hz => F.structureFamily_eq_I hz.1.2 (le_of_lt hz.2)⟩

omit [CompactSpace X] in
/-- Readings are smooth. -/
theorem smooth_reading (k : ι) : ContDiffOn ℝ ∞ (F.reading k) (D.toBranchedCharts.dom k) := by
  refine contDiffOn_clm_apply.2 fun c => ?_
  simp only [reading_apply, lineFrame_apply]
  have hv : ContDiffOn ℝ ∞ (fun x => F.value k x c) (D.toBranchedCharts.dom k) :=
    ((ContinuousLinearMap.apply ℂ ℂ c).restrictScalars ℝ).contDiff.comp_contDiffOn
      (F.smooth_value k)
  exact ((Complex.reCLM.contDiff.comp_contDiffOn hv).smul contDiffOn_const).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hv).smul
      ((D.smooth_shape k).clm_apply contDiffOn_const))

/-- **Readings intertwine the structures** in the charts that see the point. -/
theorem lead_reading {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hseen : D.toBranchedCharts.point k x ∈ tsupport (D.psi k) ∪ tsupport (D.chi k))
    (c : Fin g → ℂ) : D.lead k x (F.reading k x c) = F.reading k x
      (F.structureFamily (1, holoMap (D.toBranchedCharts.read k) x) c) := by
  set C := D.toBranchedCharts
  set y := holoMap (C.read k) x
  have hy : y ∈ strip := C.holoMap_read_mem hx
  set w := lineCoord (D.shape k x) (D.lead k x fun _ => 1)
  have hw : 0 < w.im := by
    simpa [w, lineCoord] using div_pos (D.positive k x hx) (D.shape_pos hx)
  rw [reading_apply, reading_apply,
    apply_lineFrame_eq_turn (D.shape_pos hx) hw (D.lead_sq k x hx)]
  refine congrArg _ ?_
  by_cases hc : |y.2| ≤ C.cut
  · rw [F.structureFamily_eq_I (q := (1, y)) hy hc]
    have hwI : w = Complex.I := by
      rw [show w = lineCoord (D.lead k x) (D.lead k x fun _ => 1) by
          simp only [w, D.shape_eq_lead (C.blend_eq_zero hc)],
        show (D.lead k x fun _ => 1) = lineFrame (D.lead k x) Complex.I by simp [lineFrame_apply],
        lineCoord_lineFrame (D.positive k x hx)]
    rw [show lineCoord (D.shape k x) (D.lead k x fun _ => 1) = Complex.I from hwI, turn_I]
    simp
  have hp : (C.proj (C.point k x)).im = y.2 := by
    rw [C.proj_point hx]
    simp [y, holoMap]
  have hb := C.lt_cut
  rcases lt_abs.1 (not_le.1 hc) with h | h
  · obtain ⟨j, -, -, hj⟩ := C.eq_endTop (C.point_notMem hx)
      (by linarith [le_max_left C.height 0])
    obtain rfl : k = D.endTop j := hj k hseen
    have hxy : y = x := by
      show holoMap (C.read _) x = x
      rw [holoMap, BranchedCharts.read, if_neg (D.end_unbranched j).1, id,
        ContinuousLinearEquiv.apply_symm_apply]
    have hH : D.height ≤ x.2 := by
      rw [← hxy]
      linarith [le_max_left C.height 0]
    rw [F.structureFamily_top (q := (1, y)) hy (by linarith), hxy]
    rw [hxy] at hy
    obtain ⟨-, hd⟩ := F.end_frame_top hy hH
    rw [F.value_endTop hy hH, F.value_endTop hy hH, endStructure_apply]
    have h := congrFun (Matrix.mulVec_mulVec (M := F.endFrame D.endTop x)
      (N := (F.endFrame D.endTop x)⁻¹) (v := fun i =>
        turn (endTurn (D := D) D.endTop i (1, x)) ((F.endFrame D.endTop x *ᵥ c) i))) j
    rw [Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.one_mulVec] at h
    refine Eq.trans ?_ h.symm
    simp only [endTurn, sub_self, zero_smul, zero_add, one_smul]
    rfl
  · obtain ⟨j, -, -, hj⟩ := C.eq_endBot (C.point_notMem hx)
      (by linarith [le_max_left C.height 0])
    obtain rfl : k = D.endBot j := hj k hseen
    have hxy : y = x := by
      show holoMap (C.read _) x = x
      rw [holoMap, BranchedCharts.read, if_neg (D.end_unbranched j).2, id,
        ContinuousLinearEquiv.apply_symm_apply]
    have hH : x.2 ≤ -D.height := by
      rw [← hxy]
      linarith [le_max_left C.height 0]
    rw [F.structureFamily_bot (q := (1, y)) hy (by linarith), hxy]
    rw [hxy] at hy
    obtain ⟨-, hd⟩ := F.end_frame_bot hy hH
    rw [F.value_endBot hy hH, F.value_endBot hy hH, endStructure_apply]
    have h := congrFun (Matrix.mulVec_mulVec (M := F.endFrame D.endBot x)
      (N := (F.endFrame D.endBot x)⁻¹) (v := fun i =>
        turn (endTurn (D := D) D.endBot i (1, x)) ((F.endFrame D.endBot x *ᵥ c) i))) j
    rw [Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.one_mulVec] at h
    refine Eq.trans ?_ h.symm
    simp only [endTurn, sub_self, zero_smul, zero_add, one_smul]
    rfl

omit [CompactSpace X] in
/-- Over the edges the rows of the frame are real. -/
theorem endFrame_im {E : Fin g → ι} {y : ℝ × ℝ} (hy : y ∈ strip) (he : y.1 = 0 ∨ y.1 = 1)
    {v : Fin g → ℂ} (hv : ∀ k, (v k).im = 0) (j : Fin g) :
    ((F.endFrame E y *ᵥ v) j).im = 0 := by
  simp [endFrame, Matrix.mulVec, dotProduct, F.real y hy he, hv]

/-- **The family is tamed.** -/
theorem isTamedFamily : IsTamedFamily F.structureFamily := by
  have key : ∀ {E : Fin g → ι} {q : ℝ × ℝ × ℝ}, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ strip →
      (∀ j, q.2 ∈ D.toBranchedCharts.dom (E j)) → (F.endFrame E q.2).det ≠ 0 →
      F.structureFamily q = F.endStructure E q →
      (∀ v, F.structureFamily q (F.structureFamily q v) = -v) ∧
      (q.1 = 0 → ∀ v, F.structureFamily q v = Complex.I • v) ∧
      ∃ b : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) →L[ℝ] ℝ,
        (∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (F.structureFamily q v)) ∧
        (q.2.1 = 0 ∨ q.2.1 = 1 → ∀ x y : Fin g → ℂ, (∀ k, (x k).im = 0) →
          (∀ k, (y k).im = 0) → b x y = 0) := by
    intro E q hτ hy hd hdet hJ
    have hpos := fun j => endTurn_im_pos (D := D) (E := E) (j := j) hτ (hd j)
    refine ⟨fun v => by rw [hJ, F.endStructure_sq hdet hpos], fun h0 v => ?_, ?_⟩
    · rw [hJ, F.endStructure_eq_I hdet fun j => by simp [endTurn, h0]]
      rfl
    set L := (Matrix.toLin' (F.endFrame E q.2)).toContinuousLinearMap.restrictScalars ℝ
    refine ⟨(Continuation.standardForm g).bilinearComp L L, fun v hv => ⟨?_, ?_⟩,
      fun he x y hx hy' => Continuation.standardForm_eq_zero (.inl
        ⟨TorusChart.coordIm_eq_zero_iff.2 (F.endFrame_im hy he hx),
          TorusChart.coordIm_eq_zero_iff.2 (F.endFrame_im hy he hy')⟩)⟩
    · show 0 < Continuation.standardForm g (F.endFrame E q.2 *ᵥ v)
        (F.endFrame E q.2 *ᵥ (Complex.I • v))
      rw [Matrix.mulVec_smul]
      refine Continuation.standardForm_pos fun h => hdet ?_
      exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h⟩
    · rw [hJ]
      exact F.standardForm_endStructure_pos hdet hpos hv
  have main : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ strip →
      (∀ v, F.structureFamily q (F.structureFamily q v) = -v) ∧
      (q.1 = 0 → ∀ v, F.structureFamily q v = Complex.I • v) ∧
      ∃ b : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) →L[ℝ] ℝ,
        (∀ v, v ≠ 0 → 0 < b v (Complex.I • v) ∧ 0 < b v (F.structureFamily q v)) ∧
        (q.2.1 = 0 ∨ q.2.1 = 1 → ∀ x y : Fin g → ℂ, (∀ k, (x k).im = 0) →
          (∀ k, (y k).im = 0) → b x y = 0) := by
    intro q hτ hy
    by_cases hc : |q.2.2| ≤ D.toBranchedCharts.cut
    · rw [F.structureFamily_eq_I hy hc]
      refine ⟨fun v => ?_, fun _ v => rfl, Continuation.standardForm g,
        fun v hv => ⟨Continuation.standardForm_pos hv, Continuation.standardForm_pos hv⟩,
        fun _ x y hx hy' => Continuation.standardForm_eq_zero (.inl
          ⟨TorusChart.coordIm_eq_zero_iff.2 hx, TorusChart.coordIm_eq_zero_iff.2 hy'⟩)⟩
      show Complex.I • Complex.I • v = -v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rcases lt_abs.1 (not_le.1 hc) with h | h
    · have hH : max D.height 0 ≤ q.2.2 := (D.toBranchedCharts.lt_cut.trans h).le
      obtain ⟨he, hd⟩ := F.end_frame_top hy ((le_max_left _ _).trans hH)
      exact key hτ hy (fun j => (he j).2) hd (F.structureFamily_top hy hH)
    · have hH : q.2.2 ≤ -max D.height 0 := by linarith [D.toBranchedCharts.lt_cut]
      obtain ⟨he, hd⟩ := F.end_frame_bot hy (hH.trans (neg_le_neg (le_max_left _ _)))
      exact key hτ hy (fun j => (he j).2) hd (F.structureFamily_bot hy hH)
  exact ⟨fun τ hτ s hs t => (main (τ, s, t) hτ ⟨hs, trivial⟩).1,
    fun s hs t => (main (0, s, t) (left_mem_Icc.2 zero_le_one) ⟨hs, trivial⟩).2.1 rfl,
    fun τ hτ s hs t => (main (τ, s, t) hτ ⟨hs, trivial⟩).2.2⟩

/-- A height beyond which the family does not depend on the height. -/
def far : ℝ := max F.time (D.toBranchedCharts.cut + 1)

omit [CompactSpace X] in
/-- It is beyond the height. -/
theorem le_far : D.height ≤ F.far ∧ F.time ≤ F.far ∧ D.toBranchedCharts.cut + 1 ≤ F.far :=
  ⟨F.height_lt.le.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩

omit [CompactSpace X] in
/-- Two points of a strip with the same abscissa at which an end has the same structure. -/
theorem endStructure_congr {E : Fin g → ι} {τ : ℝ} {x y : ℝ × ℝ}
    (hun : ∀ j, E j ∉ D.branched) (h1 : D.toBranchedCharts.cut + 1 ≤ |x.2|)
    (h2 : D.toBranchedCharts.cut + 1 ≤ |y.2|) (hlead : ∀ j, D.lead (E j) x = D.lead (E j) y)
    (hframe : F.endFrame E x = F.endFrame E y) :
    F.endStructure E (τ, x) = F.endStructure E (τ, y) := by
  have hsh : ∀ j, D.shape (E j) x = D.shape (E j) y := fun j => by
    simp only [BranchedSystem.shape, hlead j, holoMap, BranchedCharts.read, if_neg (hun j), id,
      ContinuousLinearEquiv.apply_symm_apply, D.toBranchedCharts.blend_eq_one h1,
      D.toBranchedCharts.blend_eq_one h2]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [endStructure_apply, endTurn, hsh, hlead, hframe]

/-- **Far up the family is constant.** -/
theorem structureFamily_far_top {τ s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : F.far ≤ t) :
    F.structureFamily (τ, s, t) = F.structureFamily (τ, s, F.far) := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  have hb := D.toBranchedCharts.lt_cut
  rw [F.structureFamily_top (q := (τ, s, t)) ⟨hs, trivial⟩ (by simp only; linarith),
    F.structureFamily_top (q := (τ, s, F.far)) ⟨hs, trivial⟩ (by simp only; linarith)]
  refine F.endStructure_congr (fun j => (D.end_unbranched j).1)
    (hc.trans (ht.trans (le_abs_self _))) (hc.trans (le_abs_self _)) (fun j => ?_) ?_
  · rw [(D.coeff_top j (s, t) ⟨hs, trivial⟩ (hH.trans ht)).1,
      (D.coeff_top j (s, F.far) ⟨hs, trivial⟩ hH).1]
  · ext i l
    simp [endFrame, F.frame_top (s, t) ⟨hs, trivial⟩ (hT.trans ht),
      F.frame_top (s, F.far) ⟨hs, trivial⟩ hT]

/-- **So far down.** -/
theorem structureFamily_far_bot {τ s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ -F.far) :
    F.structureFamily (τ, s, t) = F.structureFamily (τ, s, -F.far) := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  have hb := D.toBranchedCharts.lt_cut
  rw [F.structureFamily_bot (q := (τ, s, t)) ⟨hs, trivial⟩ (by simp only; linarith),
    F.structureFamily_bot (q := (τ, s, -F.far)) ⟨hs, trivial⟩ (by simp only; linarith)]
  refine F.endStructure_congr (fun j => (D.end_unbranched j).2) ?_ ?_ (fun j => ?_) ?_
  · exact hc.trans ((le_neg.1 ht).trans (neg_le_abs _))
  · exact hc.trans ((le_abs_self _).trans_eq (abs_neg _).symm)
  · rw [(D.coeff_bot j (s, t) ⟨hs, trivial⟩ (ht.trans (neg_le_neg hH))).1,
      (D.coeff_bot j (s, -F.far) ⟨hs, trivial⟩ (neg_le_neg hH)).1]
  · ext i l
    simp [endFrame, F.frame_bot (s, t) ⟨hs, trivial⟩ (ht.trans (neg_le_neg hT)),
      F.frame_bot (s, -F.far) ⟨hs, trivial⟩ (neg_le_neg hT)]

omit [CompactSpace X] in
/-- An end whose frame is a fixed one turned against the speeds is turned tame. -/
theorem turned_tame_end {E : Fin g → ι} {φ : Fin g → ℝ} {t : ℝ} {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hd : ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, (s, t) ∈
      D.toBranchedCharts.dom (E j)) ∧ (F.endFrame E (s, t)).det ≠ 0)
    (hframe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i l, F.endFrame E (s, t) i l =
      Complex.exp (((s * (φ l - D.angle) : ℝ) : ℂ) * Complex.I) * F.endFrame E (0, t) i l) :
    IsTurnedTame φ (fun a => F.endStructure E (a.1, a.2, t)) τ := by
  set B := F.endFrame E (0, t)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set L := (Matrix.toLin' B).toContinuousLinearMap.restrictScalars ℝ
  -- the frame after the rotations back is the fixed frame times a phase
  have hrot : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin g → ℂ, F.endFrame E (s, t) *ᵥ endRotation φ (-s) v =
      Complex.exp (((-(s * D.angle) : ℝ) : ℂ) * Complex.I) • (B *ᵥ v) := fun s hs v => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hframe s hs, endRotation_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) from fun a b c d => by ring,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨(Continuation.standardForm g).bilinearComp L L,
    fun v w => Continuation.standardForm_skew _ _, fun v w hv hw => ?_, fun s hs v hv => ?_⟩
  · have hreal := fun {v : Fin g → ℂ} (hv : ∀ k, (v k).im = 0) =>
      TorusChart.coordIm_eq_zero_iff.2
        (F.endFrame_im (E := E) (y := (0, t)) ⟨h0, trivial⟩ (.inl rfl) hv)
    refine ⟨Continuation.standardForm_eq_zero (.inl ⟨hreal hv, hreal hw⟩), ?_⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hB : ∀ v : Fin g → ℂ, B *ᵥ endRotation φ 1 v =
        Complex.exp (((1 * D.angle : ℝ) : ℂ) * Complex.I) • (F.endFrame E (1, t) *ᵥ v) :=
      fun v => by
      have h := hrot 1 h1 (endRotation φ 1 v)
      rw [endRotation_neg_apply] at h
      rw [h, smul_smul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    show Continuation.standardForm g (B *ᵥ _) (B *ᵥ _) = 0
    rw [hB, hB, Continuation.standardForm_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [F.endFrame_im (E := E) (y := (1, t)) ⟨h1, trivial⟩ (.inr rfl) hv k,
      F.endFrame_im (E := E) (y := (1, t)) ⟨h1, trivial⟩ (.inr rfl) hw k]
    ring
  · show 0 < Continuation.standardForm g (B *ᵥ v) (B *ᵥ endRotation φ s
      (F.endStructure E (τ, s, t) (endRotation φ (-s) v)))
    obtain ⟨hdom, hdet⟩ := hd s hs
    set c := Complex.exp (((-(s * D.angle) : ℝ) : ℂ) * Complex.I)
    set M := F.endFrame E (s, t)
    have hu : endRotation φ (-s) v ≠ 0 := fun h => hv <| by
      have := endRotation_neg_apply φ (-s) v
      rwa [neg_neg, h, map_zero, eq_comm] at this
    have hpos := F.standardForm_endStructure_pos (q := (τ, s, t)) hdet
      (fun j => endTurn_im_pos hτ (hdom j)) hu
    have hJ := hrot s hs (endRotation φ s (F.endStructure E (τ, s, t) (endRotation φ (-s) v)))
    rw [endRotation_neg_apply] at hJ
    rw [show F.endFrame E (τ, s, t).2 = M from rfl, hrot s hs v, hJ] at hpos
    refine lt_of_lt_of_eq hpos ?_
    have hc : c.re * c.re + c.im * c.im = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (-(s * D.angle))
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, this, one_pow]
    simp only [Continuation.standardForm_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination ((B *ᵥ v) k).re * ((B *ᵥ endRotation φ s
      (F.endStructure E (τ, s, t) (endRotation φ (-s) v))) k).im * hc -
      ((B *ᵥ v) k).im * ((B *ᵥ endRotation φ s
        (F.endStructure E (τ, s, t) (endRotation φ (-s) v))) k).re * hc

/-- **The upper end is turned tame.** -/
theorem isTurnedTame_top {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsTurnedTame F.speedTop (fun a => F.structureFamily (a.1, a.2, F.far)) τ := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, (s, F.far) ∈ D.toBranchedCharts.dom (D.endTop j)) ∧
      (F.endFrame D.endTop (s, F.far)).det ≠ 0 := fun s hs =>
    (F.end_frame_top (y := (s, F.far)) ⟨hs, trivial⟩ hH).imp_left fun h j => (h j).2
  obtain ⟨β, hskew, hiso, h⟩ := F.turned_tame_end (φ := F.speedTop) hτ hd fun s hs i l => by
    simp [endFrame, F.frame_top (s, F.far) ⟨hs, trivial⟩ hT,
      F.frame_top (0, F.far) ⟨left_mem_Icc.2 zero_le_one, trivial⟩ hT]
  refine ⟨β, hskew, hiso, fun s hs v hv => ?_⟩
  beta_reduce
  rw [F.structureFamily_top (q := (τ, s, F.far)) ⟨hs, trivial⟩
    (by simp only; linarith [D.toBranchedCharts.lt_cut])]
  exact h s hs v hv

/-- **So is the lower end.** -/
theorem isTurnedTame_bot {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsTurnedTame F.speedBot (fun a => F.structureFamily (a.1, a.2, -F.far)) τ := by
  obtain ⟨hH, hT, hc⟩ := F.le_far
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, (∀ j, (s, -F.far) ∈ D.toBranchedCharts.dom (D.endBot j)) ∧
      (F.endFrame D.endBot (s, -F.far)).det ≠ 0 := fun s hs =>
    (F.end_frame_bot (y := (s, -F.far)) ⟨hs, trivial⟩ (neg_le_neg hH)).imp_left
      fun h j => (h j).2
  obtain ⟨β, hskew, hiso, h⟩ := F.turned_tame_end (φ := F.speedBot) hτ hd fun s hs i l => by
    simp [endFrame, F.frame_bot (s, -F.far) ⟨hs, trivial⟩ (neg_le_neg hT),
      F.frame_bot (0, -F.far) ⟨left_mem_Icc.2 zero_le_one, trivial⟩ (neg_le_neg hT)]
  refine ⟨β, hskew, hiso, fun s hs v hv => ?_⟩
  beta_reduce
  rw [F.structureFamily_bot (q := (τ, s, -F.far)) ⟨hs, trivial⟩
    (by simp only; linarith [D.toBranchedCharts.lt_cut])]
  exact h s hs v hv

end Compact

end PushFrame

end BorderedFloer.Strips.Index
