/-
The two local pictures of a crossing compared in space.
-/
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Kauffman.StandardCrossing

/-!
# The crossing models in space

The chart `Skein.OtherBridge.crossChart ε` sends the standard strips to strips over the two arcs
of the crossing model in the open cube.  A displacement with compact support in the cube, vertical
on the vertical vectors, carries each smoothing model to the crossing model outside the image of
the standard ball together with the image of the standard smoothing inside.

## Main results

* `Skein.OtherBridge.crossChart_overStrip`, `Skein.OtherBridge.crossChart_underStrip`
* `Skein.OtherBridge.image_displacement`
-/

noncomputable section

open Set Filter
open Canon.Skein (modelBox vertical bend smoothingWidth crossingModel)
open scoped ContDiff Topology

namespace Skein.OtherBridge

/-- A cut-off equal to one up to `3/4` and to zero from `7/8`. -/
def plateau (x : ℝ) : ℝ := Real.smoothTransition ((49 / 64 - x ^ 2) * (64 / 13))

/-- The cut-off of the cube. -/
def boxCut (q : EuclideanSpace ℝ (Fin 3)) : ℝ := plateau (q 0) * plateau (q 1) * plateau (q 2)

/-- Zero up to `1/4`, one from `1/2`. -/
def offCore (X : ℝ) : ℝ := Real.smoothTransition ((X ^ 2 - 1 / 16) * (16 / 3))

/-- The two hills, completed to a positive function of the plane which is their sum over the
crossing bands. -/
def crossDen (X Y : ℝ) : ℝ := hill X + hill Y + offCore X * offCore Y

/-- The height of the upper model strand near the origin, made positive everywhere. -/
def safeBend (x : ℝ) : ℝ := bend (x ^ 2) + Real.smoothTransition (8 * x ^ 2 - 1)

/-- The vertical scale of the chart. -/
def crossScale (ε X Y : ℝ) : ℝ := safeBend (ε * X) / crossDen X Y

/-- The chart of space which sends the standard crossing to the crossing model, at horizontal
scale `ε`. -/
def crossChart (ε : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * P 0, ε * P 1, crossScale ε (P 0) (P 1) * (P 2 + hill (P 1))]

/-- The height over the plane of a smoothing in the chart. -/
def crossHeight (ε x y : ℝ) : ℝ := bend (x ^ 2) * hill (y / ε) / crossDen (x / ε) (y / ε)

/-- The coordinate along a smoothing, `κ = 1` for the first and `κ = -1` for the second. -/
def alongCoord (κ x y : ℝ) : ℝ := y + κ * x

/-- The coordinate across a smoothing. -/
def acrossCoord (κ x y : ℝ) : ℝ := y - κ * x

/-- The ratio of the profiles of the two pictures of a smoothing. -/
def profileRatio (ε p : ℝ) : ℝ := ε * smoothAbs (p / ε) / smoothingWidth p

/-- The change of the coordinate across a smoothing. -/
def acrossShift (ε κ : ℝ) (w : ℝ × ℝ) : ℝ :=
  acrossCoord κ w.1 w.2 * (profileRatio ε (alongCoord κ w.1 w.2) - 1)

/-- The displacement of a point of the plane of a smoothing. -/
def planeShift (ε κ : ℝ) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(κ * acrossShift ε κ w) / 2, acrossShift ε κ w / 2,
    crossHeight ε (w.1 - κ * acrossShift ε κ w / 2) (w.2 + acrossShift ε κ w / 2)]

/-- The horizontal projection. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- The displacement of the cube. -/
def displacement (ε κ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boxCut q • planeShift ε κ (horizontal q)

/-- A model of a smoothing in the cube. -/
def smoothingModel (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | acrossCoord κ (q 0) (q 1) ^ 2 = smoothingWidth (alongCoord κ (q 0) (q 1)) ^ 2 ∧ q 2 = 0}

/-- The cores of a standard smoothing. -/
def smoothingCores (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 = 0 ∧ |acrossCoord κ (q 0) (q 1)| = smoothAbs (alongCoord κ (q 0) (q 1))}

/-- The horizontal projection in coordinates. -/
@[simp]
theorem horizontal_apply (q : EuclideanSpace ℝ (Fin 3)) : horizontal q = (q 0, q 1) := rfl

/-- The first smoothing model. -/
theorem smoothingModelA_eq : Canon.Skein.smoothingModelA = smoothingModel 1 := by
  ext q
  simp only [Canon.Skein.smoothingModelA, smoothingModel, mem_ofPred_eq, alongCoord, acrossCoord,
    one_mul, Canon.Skein.sq_smoothingWidth, add_comm (q 1) (q 0)]
  constructor <;> rintro ⟨h, h'⟩
  · exact ⟨by linear_combination (-4 : ℝ) * h, h'⟩
  · exact ⟨by linear_combination (-1 / 4 : ℝ) * h, h'⟩

/-- The second smoothing model. -/
theorem smoothingModelB_eq : Canon.Skein.smoothingModelB = smoothingModel (-1) := by
  ext q
  simp only [Canon.Skein.smoothingModelB, smoothingModel, mem_ofPred_eq, alongCoord, acrossCoord,
    Canon.Skein.sq_smoothingWidth, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
    show (q 1 - q 0) ^ 2 = (q 0 - q 1) ^ 2 by ring]
  constructor <;> rintro ⟨h, h'⟩
  · exact ⟨by linear_combination (4 : ℝ) * h, h'⟩
  · exact ⟨by linear_combination (1 / 4 : ℝ) * h, h'⟩

/-- The cores of the standard `0`-smoothing. -/
theorem zeroArcs_eq : KauffmanSphere.zeroArcs = smoothingCores 1 := by
  ext q
  simp [KauffmanSphere.zeroArcs, smoothingCores, alongCoord, acrossCoord, add_comm]

/-- The cores of the standard `∞`-smoothing. -/
theorem inftyArcs_eq : KauffmanSphere.inftyArcs = smoothingCores (-1) := by
  ext q
  simp [KauffmanSphere.inftyArcs, smoothingCores, alongCoord, acrossCoord, sub_eq_add_neg,
    add_comm]

/-! ### The chart -/

/-- The smooth transition is at least one half from one half on. -/
theorem half_le_smoothTransition {x : ℝ} (h : 1 / 2 ≤ x) : 1 / 2 ≤ Real.smoothTransition x := by
  refine le_trans (le_of_eq ?_) (Real.smoothTransition.monotone h)
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  norm_num

/-- The completed sum of the hills is at least one half. -/
theorem half_le_crossDen (X Y : ℝ) : 1 / 2 ≤ crossDen X Y := by
  have hX := hill_nonneg X
  have hY := hill_nonneg Y
  have hn : ∀ Z, 0 ≤ offCore Z := fun Z => Real.smoothTransition.nonneg _
  have hnn := mul_nonneg (hn X) (hn Y)
  unfold crossDen
  rcases lt_or_ge (X * X) (1 / 2) with h | h
  · have := half_le_smoothTransition (show 1 / 2 ≤ 1 - X * X by linarith)
    rw [← hill] at this
    linarith
  rcases lt_or_ge (Y * Y) (1 / 2) with h' | h'
  · have := half_le_smoothTransition (show 1 / 2 ≤ 1 - Y * Y by linarith)
    rw [← hill] at this
    linarith
  have h1 : ∀ Z : ℝ, 1 / 2 ≤ Z * Z → offCore Z = 1 := fun Z hZ =>
    Real.smoothTransition.one_of_one_le (by nlinarith)
  rw [h1 X h, h1 Y h']
  linarith

/-- The completed sum of the hills is positive. -/
theorem crossDen_pos (X Y : ℝ) : 0 < crossDen X Y :=
  lt_of_lt_of_le (by norm_num) (half_le_crossDen X Y)

/-- Near the origin the positive height is the height of the model. -/
theorem safeBend_eq {x : ℝ} (h : x ^ 2 ≤ 1 / 8) : safeBend x = bend (x ^ 2) := by
  rw [safeBend, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

/-- The positive height is positive. -/
theorem safeBend_pos (x : ℝ) : 0 < safeBend x := by
  have h0 := Canon.Skein.bend_nonneg (x ^ 2)
  have h1 := Real.smoothTransition.nonneg (8 * x ^ 2 - 1)
  rcases lt_or_ge (x ^ 2) (1 / 4) with h | h
  · exact add_pos_of_pos_of_nonneg (Canon.Skein.bend_pos h) h1
  · exact add_pos_of_nonneg_of_pos h0
      (Real.smoothTransition.pos_of_pos (by linarith))

/-- The vertical scale is positive. -/
theorem crossScale_pos (ε X Y : ℝ) : 0 < crossScale ε X Y :=
  div_pos (safeBend_pos _) (crossDen_pos _ _)

/-- The cores part of the completion vanishes near the axes. -/
theorem offCore_of_le {X : ℝ} (h : |X| ≤ 1 / 4) : offCore X = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self X, abs_nonneg X])

/-- The coordinates of the chart. -/
theorem crossChart_apply (ε : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    crossChart ε P 0 = ε * P 0 ∧ crossChart ε P 1 = ε * P 1 ∧
      crossChart ε P 2 = crossScale ε (P 0) (P 1) * (P 2 + hill (P 1)) := by
  simp [crossChart]

/-- Two points of space with the same coordinates. -/
theorem space_ext {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- **The upper strip** goes to the strip over the upper arc. -/
theorem crossChart_overStrip {ε X s : ℝ} (hX : (ε * X) ^ 2 ≤ 1 / 8) (hs : |s| ≤ 1) :
    crossChart ε (overStrip (X, s)) = !₂[ε * X, ε / 4 * s, bend ((ε * X) ^ 2)] := by
  have h4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hd := (crossDen_pos X (s / 4)).ne'
  refine space_ext ?_ ?_ ?_
  · simp [crossChart, overStrip]
  · simp [crossChart, overStrip]
    ring
  · simp only [crossChart, overStrip, crossScale, safeBend_eq hX, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossDen, offCore_of_le h4, mul_zero, add_zero] at hd ⊢
    field_simp

/-- **The lower strip** goes to the strip over the lower arc. -/
theorem crossChart_underStrip (ε Y s : ℝ) :
    crossChart ε (underStrip (Y, s)) = !₂[ε / 4 * s, ε * Y, 0] := by
  refine space_ext ?_ ?_ ?_
  · simp [crossChart, underStrip]
    ring
  · simp [crossChart, underStrip]
  · simp [crossChart, underStrip]

/-- The chart is injective. -/
theorem injective_crossChart {ε : ℝ} (hε : ε ≠ 0) : Function.Injective (crossChart ε) := by
  intro P Q h
  obtain ⟨a0, a1, a2⟩ := crossChart_apply ε P
  obtain ⟨b0, b1, b2⟩ := crossChart_apply ε Q
  rw [h] at a0 a1 a2
  have h0 : P 0 = Q 0 := mul_left_cancel₀ hε (a0.symm.trans b0)
  have h1 : P 1 = Q 1 := mul_left_cancel₀ hε (a1.symm.trans b1)
  refine space_ext h0 h1 ?_
  have h2 := a2.symm.trans b2
  rw [h0, h1] at h2
  linarith [mul_left_cancel₀ (crossScale_pos ε (Q 0) (Q 1)).ne' h2]

/-- The chart is smooth. -/
theorem contDiff_crossChart (ε : ℝ) : ContDiff ℝ ∞ (crossChart ε) := by
  have hh := contDiff_hill
  have hb := Canon.Skein.contDiff_bend
  have ht := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hs : ContDiff ℝ ∞ safeBend := by
    unfold safeBend
    fun_prop
  have ho : ContDiff ℝ ∞ offCore := by
    unfold offCore
    fun_prop
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun P : EuclideanSpace ℝ (Fin 3) => P i := fun i => by
    fun_prop
  have hsc : ContDiff ℝ ∞ fun P : EuclideanSpace ℝ (Fin 3) => crossScale ε (P 0) (P 1) :=
    (hs.comp (contDiff_const.mul (hp 0))).div
      (((hh.comp (hp 0)).add (hh.comp (hp 1))).add ((ho.comp (hp 0)).mul (ho.comp (hp 1))))
      fun P => (crossDen_pos _ _).ne'
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (hp 0)
  · exact contDiff_const.mul (hp 1)
  · exact hsc.mul ((hp 2).add (hh.comp (hp 1)))

/-- The chart sends the standard ball into the cube, close to the vertical segment. -/
theorem crossChart_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ standardBall) :
    |crossChart ε P 0| ≤ 3 * ε ∧ |crossChart ε P 1| ≤ 3 * ε ∧ |crossChart ε P 2| ≤ 1 / 2 := by
  obtain ⟨a0, a1, a2⟩ := crossChart_apply ε P
  have hm : ∀ i, |ε * P i| ≤ 3 * ε := fun i => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [hP i, abs_nonneg (P i)]
  rw [a0, a1, a2]
  refine ⟨hm 0, hm 1, ?_⟩
  have hx : (ε * P 0) ^ 2 ≤ 1 / 8 := by
    rw [← sq_abs]
    nlinarith [hm 0, abs_nonneg (ε * P 0)]
  have hd := half_le_crossDen (P 0) (P 1)
  have hs0 := crossScale_pos ε (P 0) (P 1)
  have hs : crossScale ε (P 0) (P 1) ≤ 1 / 8 := by
    rw [crossScale, safeBend_eq hx, div_le_iff₀ (crossDen_pos _ _)]
    linarith [Canon.Skein.bend_le ((ε * P 0) ^ 2)]
  have h2 : |P 2 + hill (P 1)| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (hill_nonneg _)]
    linarith [hP 2, hill_le_one (P 1)]
  rw [abs_mul, abs_of_pos hs0]
  nlinarith [abs_nonneg (P 2 + hill (P 1))]

/-- The chart sends the standard ball into the cube. -/
theorem crossChart_mem_modelBox {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ standardBall) : crossChart ε P ∈ modelBox := by
  obtain ⟨h0, h1, h2⟩ := crossChart_bound hε hε' hP
  intro i
  fin_cases i
  exacts [lt_of_le_of_lt h0 (by linarith), lt_of_le_of_lt h1 (by linarith),
    lt_of_le_of_lt h2 (by norm_num)]

/-- The determinant of the chart is positive. -/
theorem det_fderiv_crossChart_pos {ε : ℝ} (hε : ε ≠ 0) (P : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (crossChart ε) P).toLinearMap := by
  set A := fderiv ℝ (crossChart ε) P with hA
  have hd : HasFDerivAt (crossChart ε) A P :=
    ((contDiff_crossChart ε).differentiable (by simp) P).hasFDerivAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun Q => crossChart ε Q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A) P := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp P hd
  have h0 : ∀ v, A v 0 = ε * v 0 := fun v => by
    have h : HasFDerivAt (fun Q : EuclideanSpace ℝ (Fin 3) => crossChart ε Q 0)
        (ε • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) P := by
      simp only [crossChart_apply]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul ε
    exact DFunLike.congr_fun ((hc 0).unique h) v
  have h1 : ∀ v, A v 1 = ε * v 1 := fun v => by
    have h : HasFDerivAt (fun Q : EuclideanSpace ℝ (Fin 3) => crossChart ε Q 1)
        (ε • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) P := by
      simp only [crossChart_apply]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul ε
    exact DFunLike.congr_fun ((hc 1).unique h) v
  have h2 : A vertical 2 = crossScale ε (P 0) (P 1) := by
    have hl : HasDerivAt (fun r : ℝ => crossChart ε (P + r • vertical) 2)
        (A vertical 2) 0 := by
      have hline : HasDerivAt (fun r : ℝ => P + r • vertical) vertical 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add P
      exact (hc 2).comp_hasDerivAt_of_eq 0 hline (by simp)
    refine hl.unique ?_
    have e : (fun r : ℝ => crossChart ε (P + r • vertical) 2) =
        fun r => crossScale ε (P 0) (P 1) * (P 2 + r + hill (P 1)) := by
      funext r
      simp [crossChart, vertical]
    rw [e]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (P 2)).add_const (hill (P 1))).const_mul
      (crossScale ε (P 0) (P 1))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have hv : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = vertical := rfl
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, h0, h1, hv, h2]
  simp [vertical]
  exact mul_pos (mul_self_pos.2 hε) (crossScale_pos ε (P 0) (P 1))

/-! ### The displacement -/

/-- The cut-off is one up to `3/4`. -/
theorem plateau_of_le {x : ℝ} (h : |x| ≤ 3 / 4) : plateau x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

/-- The cut-off is zero from `7/8`. -/
theorem plateau_of_ge {x : ℝ} (h : 7 / 8 ≤ |x|) : plateau x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

/-- The support of the displacement. -/
def displacementBox : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| ≤ 7 / 8}

/-- The support is compact. -/
theorem isCompact_displacementBox : IsCompact displacementBox := by
  have h : displacementBox =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-(7 / 8)) (7 / 8)) := by
    ext q
    simp only [displacementBox, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The support lies in the cube. -/
theorem displacementBox_subset : displacementBox ⊆ modelBox := fun q hq i =>
  lt_of_le_of_lt (hq i) (by norm_num)

/-- The displacement vanishes outside its support. -/
theorem displacement_of_notMem {ε κ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ displacementBox) : displacement ε κ q = 0 := by
  simp only [displacementBox, mem_ofPred_eq, not_forall, not_le] at hq
  obtain ⟨i, hi⟩ := hq
  have hp : plateau (q i) = 0 := plateau_of_ge hi.le
  have : boxCut q = 0 := by
    fin_cases i <;> simp_all [boxCut]
  rw [displacement, this, zero_smul]

/-- The displacement of the plane is smooth. -/
theorem contDiff_planeShift (ε κ : ℝ) : ContDiff ℝ ∞ (planeShift ε κ) := by
  have hh := contDiff_hill
  have hb := Canon.Skein.contDiff_bend
  have ht := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have ho : ContDiff ℝ ∞ offCore := by
    unfold offCore
    fun_prop
  have hr : ContDiff ℝ ∞ (profileRatio ε) :=
    (contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const ε))).div
      Canon.Skein.contDiff_smoothingWidth fun p => (Canon.Skein.smoothingWidth_pos p).ne'
  have ha : ContDiff ℝ ∞ (acrossShift ε κ) := by
    unfold acrossShift acrossCoord alongCoord
    exact (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).mul
      ((hr.comp (contDiff_snd.add (contDiff_const.mul contDiff_fst))).sub contDiff_const)
  have hH : ContDiff ℝ ∞ fun w : ℝ × ℝ => crossHeight ε w.1 w.2 := by
    unfold crossHeight crossDen
    exact ((hb.comp (contDiff_fst.pow 2)).mul (hh.comp (contDiff_snd.div_const ε))).div
      (((hh.comp (contDiff_fst.div_const ε)).add (hh.comp (contDiff_snd.div_const ε))).add
        ((ho.comp (contDiff_fst.div_const ε)).mul (ho.comp (contDiff_snd.div_const ε))))
      fun w => (crossDen_pos _ _).ne'
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul ha).neg).div_const 2
  · exact ha.div_const 2
  · exact hH.comp (f := fun w : ℝ × ℝ =>
      ((w.1 - κ * acrossShift ε κ w / 2, w.2 + acrossShift ε κ w / 2) : ℝ × ℝ))
      ((contDiff_fst.sub ((contDiff_const.mul ha).div_const 2)).prodMk
        (contDiff_snd.add (ha.div_const 2)))

/-- The displacement is smooth. -/
theorem contDiff_displacement (ε κ : ℝ) :
    ContDiff ℝ ∞ (displacement ε κ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => plateau (q i) := by
    intro i
    unfold plateau
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2)).mul contDiff_const)
  exact (((hp 0).mul (hp 1)).mul (hp 2)).smul
    ((contDiff_planeShift ε κ).comp horizontal.contDiff)

/-- Where the profiles are both the absolute value their ratio is one. -/
theorem profileRatio_eq_one {ε p : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hp : 1 / 2 ≤ |p|) :
    profileRatio ε p = 1 := by
  have h2 : 3 / 2 ≤ |p / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    linarith
  have h0 : (0 : ℝ) < |p| := by linarith
  rw [profileRatio, smoothAbs_eq_abs_of_le h2, Canon.Skein.smoothingWidth_of_half_le_abs hp,
    abs_div, abs_of_pos hε]
  field_simp

/-- The scaled profile is positive. -/
theorem profileRatio_pos {ε : ℝ} (hε : 0 < ε) (p : ℝ) : 0 < profileRatio ε p :=
  div_pos (mul_pos hε (smoothAbs_pos _)) (Canon.Skein.smoothingWidth_pos p)

/-- The squares of the two coordinates differ by the product of the Cartesian ones. -/
theorem across_sq_sub_along_sq (κ x y : ℝ) :
    acrossCoord κ x y ^ 2 - alongCoord κ x y ^ 2 = -4 * κ * x * y := by
  simp only [acrossCoord, alongCoord]
  ring

/-- The Cartesian coordinates are bounded by those of a smoothing. -/
theorem abs_le_of_coord {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (x y : ℝ) :
    |x| ≤ (|alongCoord κ x y| + |acrossCoord κ x y|) / 2 ∧
      |y| ≤ (|alongCoord κ x y| + |acrossCoord κ x y|) / 2 := by
  have h1 := abs_sub (alongCoord κ x y) (acrossCoord κ x y)
  have h2 := abs_add_le (alongCoord κ x y) (acrossCoord κ x y)
  have e1 : alongCoord κ x y - acrossCoord κ x y = 2 * κ * x := by
    simp only [alongCoord, acrossCoord]
    ring
  have e2 : alongCoord κ x y + acrossCoord κ x y = 2 * y := by
    simp only [alongCoord, acrossCoord]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hκ' : |κ| = 1 := by rcases hκ with h | h <;> simp [h]
  rw [abs_mul, abs_mul, hκ', abs_two] at h1
  rw [abs_mul, abs_two] at h2
  exact ⟨by linarith, by linarith⟩

/-- Where the profile is the absolute value, one Cartesian coordinate vanishes. -/
theorem eq_zero_or_eq_zero_of_across {κ x y : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (h : acrossCoord κ x y ^ 2 = alongCoord κ x y ^ 2) : x = 0 ∨ y = 0 := by
  have h' := across_sq_sub_along_sq κ x y
  rw [h, sub_self] at h'
  have hκ0 : -4 * κ ≠ 0 := by rcases hκ with h | h <;> norm_num [h]
  exact mul_eq_zero.1 ((mul_eq_zero.1 (show -4 * κ * (x * y) = 0 by linarith)).resolve_left hκ0)

/-- The height of a smoothing is small. -/
theorem abs_crossHeight_le (ε x y : ℝ) : |crossHeight ε x y| ≤ 1 / 8 := by
  have h0 := Canon.Skein.bend_nonneg (x ^ 2)
  have h1 := hill_nonneg (y / ε)
  rw [crossHeight, abs_div, abs_of_pos (crossDen_pos _ _), div_le_iff₀ (crossDen_pos _ _),
    abs_of_nonneg (mul_nonneg h0 h1)]
  nlinarith [Canon.Skein.bend_le (x ^ 2), hill_le_one (y / ε), half_le_crossDen (x / ε) (y / ε)]

/-- On a straight part of a smoothing far from the origin the height and the shift vanish
nearby. -/
theorem planeShift_eventually_zero {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (hκ : κ = 1 ∨ κ = -1) {x y : ℝ} (hp : 1 / 2 < |alongCoord κ x y|)
    (hz : acrossCoord κ x y ^ 2 = alongCoord κ x y ^ 2) :
    ∀ᶠ w in 𝓝 (x, y), planeShift ε κ w = 0 := by
  have hc : Continuous fun w : ℝ × ℝ => |alongCoord κ w.1 w.2| := by
    unfold alongCoord
    fun_prop
  have hκ' : |κ| = 1 := by rcases hκ with h | h <;> simp [h]
  rcases eq_zero_or_eq_zero_of_across hκ hz with h0 | h0
  · subst h0
    have hy : 1 / 2 < |y| := by simpa [alongCoord] using hp
    filter_upwards [hc.continuousAt.eventually_const_lt hp,
      (continuous_abs.comp continuous_snd).continuousAt.eventually_const_lt
        (show 1 / 2 < |((0 : ℝ), y).2| from hy)] with w hw hwy
    have ha : acrossShift ε κ w = 0 := by
      rw [acrossShift, profileRatio_eq_one hε hε' hw.le, sub_self, mul_zero]
    have hh : hill (w.2 / ε) = 0 := hill_of_one_le (by
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
      simp only [Function.comp_apply] at hwy
      linarith)
    exact space_ext (by simp [planeShift, ha]) (by simp [planeShift, ha])
      (by simp [planeShift, ha, crossHeight, hh])
  · subst h0
    have hx : 1 / 2 < |x| := by simpa [alongCoord, abs_mul, hκ'] using hp
    filter_upwards [hc.continuousAt.eventually_const_lt hp,
      (continuous_abs.comp continuous_fst).continuousAt.eventually_const_lt
        (show 1 / 2 < |(x, (0 : ℝ)).1| from hx)] with w hw hwx
    have ha : acrossShift ε κ w = 0 := by
      rw [acrossShift, profileRatio_eq_one hε hε' hw.le, sub_self, mul_zero]
    have hb : bend (w.1 ^ 2) = 0 := Canon.Skein.bend_eq_zero (by
      simp only [Function.comp_apply] at hwx
      nlinarith [sq_abs w.1])
    exact space_ext (by simp [planeShift, ha]) (by simp [planeShift, ha])
      (by simp [planeShift, ha, crossHeight, hb])

/-- On a smoothing model the profile is bounded. -/
theorem sq_across_le {κ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) :
    acrossCoord κ (q 0) (q 1) ^ 2 ≤ alongCoord κ (q 0) (q 1) ^ 2 + 1 / 4 := by
  rw [hq.1, Canon.Skein.sq_smoothingWidth]
  linarith [Canon.Skein.bend_le (alongCoord κ (q 0) (q 1) ^ 2)]

/-- Near a point of a smoothing model in the cube the cut-off plays no part. -/
theorem displacement_eventuallyEq {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) :
    displacement ε κ =ᶠ[𝓝 q] fun p => planeShift ε κ (horizontal p) := by
  have hsq := sq_across_le hq
  by_cases hp : |alongCoord κ (q 0) (q 1)| ≤ 13 / 25
  · have hQ : |acrossCoord κ (q 0) (q 1)| ≤ 3 / 4 := by
      refine abs_le_of_sq_le_sq (le_trans hsq ?_) (by norm_num)
      nlinarith [sq_abs (alongCoord κ (q 0) (q 1)), abs_nonneg (alongCoord κ (q 0) (q 1))]
    obtain ⟨hx, hy⟩ := abs_le_of_coord hκ (q 0) (q 1)
    have hcont : ∀ i : Fin 3, ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) => |p i|) q :=
      fun i => (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).continuousAt
    filter_upwards [(hcont 0).eventually_lt_const (show |q 0| < 3 / 4 by linarith),
      (hcont 1).eventually_lt_const (show |q 1| < 3 / 4 by linarith),
      (hcont 2).eventually_lt_const (show |q 2| < 3 / 4 by rw [hq.2]; norm_num)] with p h0 h1 h2
    rw [displacement, boxCut, plateau_of_le h0.le, plateau_of_le h1.le, plateau_of_le h2.le]
    simp
  · have h12 : 1 / 2 < |alongCoord κ (q 0) (q 1)| := by
      push Not at hp
      linarith
    have hz : acrossCoord κ (q 0) (q 1) ^ 2 = alongCoord κ (q 0) (q 1) ^ 2 := by
      rw [hq.1, Canon.Skein.smoothingWidth_of_half_le_abs h12.le, sq_abs]
    filter_upwards [horizontal.continuous.continuousAt.eventually
      (planeShift_eventually_zero hε hε' hκ h12 hz)] with p hp
    rw [displacement, hp, smul_zero]

/-- The coordinates of a point moved part of the way. -/
theorem moved_coord {ε κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (q : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    let p := q + u • planeShift ε κ (horizontal q)
    alongCoord κ (p 0) (p 1) = alongCoord κ (q 0) (q 1) ∧
      acrossCoord κ (p 0) (p 1) = acrossCoord κ (q 0) (q 1) *
        (1 + u * (profileRatio ε (alongCoord κ (q 0) (q 1)) - 1)) := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  simp only [planeShift, horizontal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · simp only [alongCoord]
    linear_combination (-u * acrossShift ε κ (q 0, q 1) / 2) * hκ2
  · simp only [acrossShift, acrossCoord]
    linear_combination
      (u * ((q 1 - κ * q 0) * (profileRatio ε (alongCoord κ (q 0) (q 1)) - 1)) / 2) * hκ2

/-- The displacement at a point of a smoothing model. -/
theorem displacement_eq {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) :
    displacement ε κ q = planeShift ε κ (horizontal q) :=
  (displacement_eventuallyEq hε hε' hκ hq).self_of_nhds

/-- A point of the plane over which the profile is at most the model's is in the square. -/
theorem abs_lt_one_of_profile {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {x y : ℝ}
    (hp : |alongCoord κ x y| < 1 / 2) (hq : acrossCoord κ x y ^ 2 ≤ 1 / 2) :
    |x| < 3 / 4 ∧ |y| < 3 / 4 := by
  have hQ : |acrossCoord κ x y| ≤ 3 / 4 :=
    abs_le_of_sq_le_sq (le_trans hq (by norm_num)) (by norm_num)
  obtain ⟨hx, hy⟩ := abs_le_of_coord hκ x y
  exact ⟨by linarith, by linarith⟩

/-- Moving part of the way stays in the cube. -/
theorem moved_mem_modelBox {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ ∩ modelBox) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : q + u • displacement ε κ q ∈ modelBox := by
  obtain ⟨hq, hbox⟩ := hq
  rw [displacement_eq hε hε' hκ hq]
  obtain ⟨hP, hQ⟩ := moved_coord (ε := ε) hκ q u
  set p := q + u • planeShift ε κ (horizontal q) with hp
  have hz : |p 2| < 1 := by
    simp only [hp, planeShift, horizontal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val, hq.2, zero_add]
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_crossHeight_le ε
      (q 0 - κ * acrossShift ε κ (q 0, q 1) / 2) (q 1 + acrossShift ε κ (q 0, q 1) / 2),
      hu.2, hu.1]
  suffices |p 0| < 1 ∧ |p 1| < 1 by
    intro i
    fin_cases i
    exacts [this.1, this.2, hz]
  rcases le_or_gt (1 / 2) |alongCoord κ (q 0) (q 1)| with hl | hl
  · rw [profileRatio_eq_one hε hε' hl, sub_self, mul_zero, add_zero, mul_one] at hQ
    have h1 : p 0 = q 0 ∧ p 1 = q 1 := by
      have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
      simp only [alongCoord, acrossCoord] at hP hQ
      have : p 1 = q 1 := by linarith
      refine ⟨mul_left_cancel₀ (show κ ≠ 0 by rcases hκ with h | h <;> norm_num [h]) ?_, this⟩
      linarith
    rw [h1.1, h1.2]
    exact ⟨hbox 0, hbox 1⟩
  · suffices acrossCoord κ (p 0) (p 1) ^ 2 ≤ 1 / 2 by
      obtain ⟨h0, h1⟩ := abs_lt_one_of_profile hκ (hP ▸ hl) this
      exact ⟨by linarith, by linarith⟩
    set P := alongCoord κ (q 0) (q 1)
    have hw := Canon.Skein.smoothingWidth_pos P
    have hw2 : smoothingWidth P ^ 2 ≤ 1 / 2 := by
      rw [Canon.Skein.sq_smoothingWidth]
      nlinarith [Canon.Skein.bend_le (P ^ 2), sq_abs P, abs_nonneg P]
    have hf : (ε * smoothAbs (P / ε)) ^ 2 ≤ 1 / 2 := by
      have h1 := smoothAbs_le (P / ε)
      have h2 : ε * smoothAbs (P / ε) ≤ |P| + ε := by
        rw [abs_div, abs_of_pos hε] at h1
        calc ε * smoothAbs (P / ε) ≤ ε * (|P| / ε + 1) := mul_le_mul_of_nonneg_left h1 hε.le
          _ = |P| + ε := by field_simp
      nlinarith [mul_pos hε (smoothAbs_pos (P / ε)), abs_nonneg P]
    rw [hQ, mul_pow, hq.1, ← mul_pow]
    have e : smoothingWidth P * (1 + u * (profileRatio ε P - 1)) =
        (1 - u) * smoothingWidth P + u * (ε * smoothAbs (P / ε)) := by
      rw [profileRatio]
      field_simp
      ring
    rw [e]
    have h0 : 0 ≤ ε * smoothAbs (P / ε) := (mul_pos hε (smoothAbs_pos _)).le
    nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hu.2),
      sq_nonneg (smoothingWidth P - ε * smoothAbs (P / ε)), hu.1, hu.2]

/-- Moving part of the way is injective on a smoothing model. -/
theorem injOn_moved {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (fun q => q + u • displacement ε κ q) (smoothingModel κ ∩ modelBox) := by
  rintro q ⟨hq, -⟩ q' ⟨hq', -⟩ h
  simp only [displacement_eq hε hε' hκ hq, displacement_eq hε hε' hκ hq'] at h
  obtain ⟨hP, hQ⟩ := moved_coord (ε := ε) hκ q u
  obtain ⟨hP', hQ'⟩ := moved_coord (ε := ε) hκ q' u
  rw [h] at hP hQ
  have eP := hP.symm.trans hP'
  have eQ := hQ.symm.trans hQ'
  rw [eP] at eQ
  have hpos : 0 < 1 + u * (profileRatio ε (alongCoord κ (q' 0) (q' 1)) - 1) := by
    have := profileRatio_pos hε (alongCoord κ (q' 0) (q' 1))
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1]
      linarith
    · nlinarith [mul_nonneg hu.1 this.le]
  have eQ' := mul_right_cancel₀ hpos.ne' eQ
  simp only [alongCoord, acrossCoord] at eP eQ'
  have e1 : q 1 = q' 1 := by linarith
  refine space_ext (mul_left_cancel₀
    (show κ ≠ 0 by rcases hκ with h | h <;> norm_num [h]) ?_) e1 (by rw [hq.2, hq'.2])
  linarith

/-- Vertical vectors are horizontal zero. -/
theorem horizontal_vertical : horizontal vertical = 0 := by
  simp [vertical]

/-- The derivative of the displacement at a point of a smoothing model. -/
theorem fderiv_displacement {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) :
    fderiv ℝ (displacement ε κ) q =
      (fderiv ℝ (planeShift ε κ) (horizontal q)).comp horizontal := by
  rw [(displacement_eventuallyEq hε hε' hκ hq).fderiv_eq]
  exact ((((contDiff_planeShift ε κ).differentiable (by simp)) _).hasFDerivAt.comp q
    horizontal.hasFDerivAt).fderiv

/-- Vertical vectors are kept. -/
theorem fderiv_displacement_vertical {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) :
    fderiv ℝ (displacement ε κ) q vertical = 0 := by
  rw [fderiv_displacement hε hε' hκ hq, ContinuousLinearMap.comp_apply, horizontal_vertical,
    map_zero]

/-- The derivative along the way is injective on a smoothing model. -/
theorem injective_moved_deriv {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingModel κ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun v => v + u • fderiv ℝ (displacement ε κ) q v := by
  set J := fderiv ℝ (planeShift ε κ) (horizontal q)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.id ℝ _ + u • J.comp horizontal
  have hT : (fun v => v + u • fderiv ℝ (displacement ε κ) q v) = T := by
    funext v
    rw [fderiv_displacement hε hε' hκ hq]
    rfl
  rw [hT, injective_iff_map_eq_zero]
  intro v hv
  have hv' : v + u • J (horizontal v) = 0 := hv
  -- the derivative of the shift across
  set P := alongCoord κ (q 0) (q 1) with hPdef
  set c := deriv (profileRatio ε) P
  have hr : HasDerivAt (profileRatio ε) c P := by
    have : ContDiff ℝ ∞ (profileRatio ε) :=
      (contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const ε))).div
        Canon.Skein.contDiff_smoothingWidth fun p => (Canon.Skein.smoothingWidth_pos p).ne'
    exact ((this.differentiable (by simp)) P).hasDerivAt
  let Lp : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + κ • ContinuousLinearMap.fst ℝ ℝ ℝ
  let Lq : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - κ • ContinuousLinearMap.fst ℝ ℝ ℝ
  set Q := acrossCoord κ (q 0) (q 1) with hQdef
  let dA : ℝ × ℝ →L[ℝ] ℝ := Q • (c • Lp) + (profileRatio ε P - 1) • Lq
  have hA : HasFDerivAt (acrossShift ε κ) dA (horizontal q) := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => acrossCoord κ w.1 w.2) Lq (horizontal q) :=
      Lq.hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => alongCoord κ w.1 w.2) Lp (horizontal q) :=
      Lp.hasFDerivAt
    exact h1.mul ((hr.comp_hasFDerivAt (f := fun w : ℝ × ℝ => alongCoord κ w.1 w.2)
      (horizontal q) h2).sub_const 1)
  have hJ : HasFDerivAt (planeShift ε κ) J (horizontal q) :=
    ((contDiff_planeShift ε κ).differentiable (by simp) _).hasFDerivAt
  have hJi : ∀ i : Fin 3, HasFDerivAt (fun w => planeShift ε κ w i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp J) (horizontal q) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (horizontal q) hJ
  have e0 : J (horizontal v) 0 = (-(κ / 2)) * dA (horizontal v) := by
    have h : HasFDerivAt (fun w => planeShift ε κ w 0) ((-(κ / 2)) • dA) (horizontal q) := by
      refine (hA.const_mul (-(κ / 2))).congr_of_eventuallyEq ?_
      refine .of_eq (funext fun w => ?_)
      simp [planeShift]
      ring
    exact DFunLike.congr_fun ((hJi 0).unique h) (horizontal v)
  have e1 : J (horizontal v) 1 = 1 / 2 * dA (horizontal v) := by
    have h : HasFDerivAt (fun w => planeShift ε κ w 1) ((1 / 2 : ℝ) • dA) (horizontal q) := by
      refine (hA.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      refine .of_eq (funext fun w => ?_)
      simp [planeShift]
      ring
    exact DFunLike.congr_fun ((hJi 1).unique h) (horizontal v)
  have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hv'
  have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hv'
  have hc2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, e0, e1] at hc0 hc1 hc2
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  have hLp : v 1 + κ * v 0 = 0 := by
    linear_combination hc1 + κ * hc0 + (u * dA (horizontal v) / 2) * hκ2
  have hdA : dA (horizontal v) = (profileRatio ε P - 1) * (v 1 - κ * v 0) := by
    show Q * (c * (v 1 + κ * v 0)) + (profileRatio ε P - 1) * (v 1 - κ * v 0) = _
    rw [hLp]
    ring
  have hLq : (v 1 - κ * v 0) * (1 + u * (profileRatio ε P - 1)) = 0 := by
    linear_combination hc1 - κ * hc0 - u * hdA - (u * dA (horizontal v) / 2) * hκ2
  have hpos : 0 < 1 + u * (profileRatio ε P - 1) := by
    have := profileRatio_pos hε P
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1]
      linarith
    · nlinarith [mul_nonneg hu.1 this.le]
  have hLq0 := (mul_eq_zero.1 hLq).resolve_right hpos.ne'
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.1 (show κ * v 0 = 0 by linarith)).resolve_left
      (by rcases hκ with h | h <;> norm_num [h])
  have hh : horizontal v = 0 := by simp [hv0, hv1]
  rw [hh, map_zero, smul_zero, add_zero] at hv'
  exact hv'

/-- The smoothing in the chart, over the whole cube. -/
def movedModel (ε κ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| < 1 ∧ |q 1| < 1 ∧
    |acrossCoord κ (q 0) (q 1)| = ε * smoothAbs (alongCoord κ (q 0) (q 1) / ε) ∧
    q 2 = crossHeight ε (q 0) (q 1)}

/-- The moved model. -/
theorem image_displacement_eq_movedModel {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    (hκ : κ = 1 ∨ κ = -1) :
    (fun q => q + displacement ε κ q) '' (smoothingModel κ ∩ modelBox) = movedModel ε κ := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hb := moved_mem_modelBox hε hε' hκ hq (right_mem_Icc.2 zero_le_one)
    obtain ⟨hP, hQ⟩ := moved_coord (ε := ε) hκ q 1
    rw [one_smul] at hb hP hQ
    show q + displacement ε κ q ∈ movedModel ε κ
    rw [displacement_eq hε hε' hκ hq.1] at hb ⊢
    refine ⟨hb 0, hb 1, ?_, ?_⟩
    · have hw : |acrossCoord κ (q 0) (q 1)| = smoothingWidth (alongCoord κ (q 0) (q 1)) := by
        rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 hq.1.1,
          abs_of_pos (Canon.Skein.smoothingWidth_pos _)]
      rw [hQ, hP, abs_mul, one_mul, add_sub_cancel, abs_of_pos (profileRatio_pos hε _), hw,
        profileRatio]
      field_simp [(Canon.Skein.smoothingWidth_pos (alongCoord κ (q 0) (q 1))).ne']
    · simp [planeShift, hq.1.2]
      ring_nf
  · rintro ⟨h0, h1, hQ, hz⟩
    set P := alongCoord κ (p 0) (p 1) with hPdef
    set r := profileRatio ε P with hrdef
    have hr := profileRatio_pos hε P
    set A := acrossCoord κ (p 0) (p 1) / r with hAdef
    let q : EuclideanSpace ℝ (Fin 3) := !₂[κ * (P - A) / 2, (P + A) / 2, 0]
    have hqP : alongCoord κ (q 0) (q 1) = P := by
      simp [q, alongCoord]
      linear_combination ((P - A) / 2) * hκ2
    have hqA : acrossCoord κ (q 0) (q 1) = A := by
      simp [q, acrossCoord]
      linear_combination (-(P - A) / 2) * hκ2
    have hA : |A| = smoothingWidth P := by
      rw [hAdef, abs_div, abs_of_pos hr, hQ, profileRatio]
      have := Canon.Skein.smoothingWidth_pos P
      have := smoothAbs_pos (P / ε)
      field_simp
    have hmem : q ∈ smoothingModel κ := by
      refine ⟨?_, by simp [q]⟩
      rw [hqP, hqA, ← sq_abs, hA]
    have hbox : q ∈ modelBox := by
      suffices |q 0| < 1 ∧ |q 1| < 1 by
        intro i
        fin_cases i
        exacts [this.1, this.2, by simp [q]]
      rcases le_or_gt (1 / 2) |P| with hl | hl
      · have hA' : A = acrossCoord κ (p 0) (p 1) := by
          rw [hAdef, hrdef, profileRatio_eq_one hε hε' hl, div_one]
        have e0 : q 0 = p 0 := by
          simp [q, hA', hPdef, alongCoord, acrossCoord]
          linear_combination (p 0) * hκ2
        have e1 : q 1 = p 1 := by
          simp [q, hA', hPdef, alongCoord, acrossCoord]
        rw [e0, e1]
        exact ⟨h0, h1⟩
      · have h2 : acrossCoord κ (q 0) (q 1) ^ 2 ≤ 1 / 2 := by
          have := sq_across_le hmem
          rw [hqP] at this
          nlinarith [sq_abs P, abs_nonneg P]
        obtain ⟨a, b⟩ := abs_lt_one_of_profile hκ (by rw [hqP]; exact hl) h2
        exact ⟨by linarith, by linarith⟩
    obtain ⟨hP', hQ'⟩ := moved_coord (ε := ε) hκ q 1
    refine ⟨q, ⟨hmem, hbox⟩, ?_⟩
    show q + displacement ε κ q = p
    rw [displacement_eq hε hε' hκ hmem]
    rw [one_smul, hqP] at hP'
    rw [one_smul, hqP, hqA, one_mul, add_sub_cancel, hAdef,
      div_mul_cancel₀ _ hr.ne'] at hQ'
    set p' := q + planeShift ε κ (horizontal q) with hp'
    simp only [hPdef, alongCoord, acrossCoord] at hP' hQ'
    have e1 : p' 1 = p 1 := by linarith
    have e0 : p' 0 = p 0 := mul_left_cancel₀
      (show κ ≠ 0 by rcases hκ with h | h <;> norm_num [h]) (by linarith)
    refine space_ext e0 e1 ?_
    rw [hz, ← e0, ← e1]
    simp [hp', planeShift, q]
    ring_nf

/-- A point of the crossing model in the chart image of the standard ball is near the axis. -/
theorem abs_div_le_of_mem_image {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossChart ε '' standardBall) :
    |p 0 / ε| ≤ 3 ∧ |p 1 / ε| ≤ 3 := by
  obtain ⟨P, hP, rfl⟩ := hp
  obtain ⟨h0, h1, -⟩ := crossChart_bound hε hε' hP
  constructor <;> rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] <;> assumption

/-- Points of the crossing model near the origin are in the chart image of the ball. -/
theorem mem_image_of_crossingModel {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingModel) (h0 : |p 0 / ε| ≤ 3)
    (h1 : |p 1 / ε| ≤ 3) : p ∈ crossChart ε '' standardBall := by
  rcases hp with ⟨hy, hz⟩ | ⟨hx, hz⟩
  · refine ⟨overStrip (p 0 / ε, 0), fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [overStrip] using h0
      · simp [overStrip]
      · simp [overStrip, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 0 / ε)]
    · have hx : ε * (p 0 / ε) = p 0 := by field_simp
      rw [crossChart_overStrip (by
        rw [hx]
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at h0
        nlinarith [sq_abs (p 0), abs_nonneg (p 0)]) (by simp), hx]
      exact space_ext (by simp) (by simp [hy]) (by simp [hz])
  · refine ⟨underStrip (p 1 / ε, 0), fun i => ?_, ?_⟩
    · fin_cases i
      · simp [underStrip]
      · simpa [underStrip] using h1
      · simp [underStrip, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one (p 1 / ε)]
    · have hy : ε * (p 1 / ε) = p 1 := by field_simp
      rw [crossChart_underStrip, hy]
      exact space_ext (by simp [hx]) (by simp) (by simp [hz])

/-- The chart on the plane at the height of a smoothing. -/
theorem crossChart_smoothingPoint {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ standardBall) (hz : P 2 = 0) :
    crossChart ε P 2 = crossHeight ε (crossChart ε P 0) (crossChart ε P 1) := by
  obtain ⟨h0, -, -⟩ := crossChart_bound hε hε' hP
  obtain ⟨a0, a1, a2⟩ := crossChart_apply ε P
  rw [a0] at h0
  rw [a0, a1, a2, crossScale, crossHeight, hz, zero_add, safeBend_eq, mul_div_cancel_left₀ _ hε.ne',
    mul_div_cancel_left₀ _ hε.ne', div_mul_eq_mul_div]
  nlinarith [sq_abs (ε * P 0), abs_nonneg (ε * P 0)]

/-- **The moved smoothing model** is the crossing model outside the ball and the standard
smoothing inside. -/
theorem image_displacement {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hκ : κ = 1 ∨ κ = -1) :
    (fun q => q + displacement ε κ q) '' (smoothingModel κ ∩ modelBox) =
      (crossingModel ∩ modelBox) \ crossChart ε '' standardBall ∪
        crossChart ε '' (smoothingCores κ ∩ standardBall) := by
  rw [image_displacement_eq_movedModel hε hε' hκ]
  have hκ' : |κ| = 1 := by rcases hκ with h | h <;> simp [h]
  have hscale : ∀ x y, alongCoord κ x y / ε = alongCoord κ (x / ε) (y / ε) ∧
      acrossCoord κ x y = ε * acrossCoord κ (x / ε) (y / ε) := fun x y => by
    simp only [alongCoord, acrossCoord]
    constructor <;> field_simp
  ext p
  constructor
  · rintro ⟨h0, h1, hQ, hz⟩
    obtain ⟨eP, eQ⟩ := hscale (p 0) (p 1)
    set X := p 0 / ε with hX
    set Y := p 1 / ε with hY
    rw [eP, eQ, abs_mul, abs_of_pos hε] at hQ
    have hQ' := mul_left_cancel₀ hε.ne' hQ
    have ex : ε * X = p 0 := by rw [hX]; field_simp
    have ey : ε * Y = p 1 := by rw [hY]; field_simp
    by_cases hb : |X| ≤ 3 ∧ |Y| ≤ 3
    · have hball : (!₂[X, Y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
        intro i
        fin_cases i <;> simp [hb.1, hb.2]
      refine .inr ⟨!₂[X, Y, 0], ⟨⟨by simp, by simpa using hQ'⟩, hball⟩, ?_⟩
      obtain ⟨a0, a1, -⟩ := crossChart_apply ε (!₂[X, Y, 0] : EuclideanSpace ℝ (Fin 3))
      have e0 : crossChart ε !₂[X, Y, 0] 0 = p 0 := by rw [a0]; simpa using ex
      have e1 : crossChart ε !₂[X, Y, 0] 1 = p 1 := by rw [a1]; simpa using ey
      refine space_ext e0 e1 ?_
      rw [crossChart_smoothingPoint hε hε' hball (by simp), e0, e1, hz]
    · have h2 : 2 ≤ alongCoord κ X Y * alongCoord κ X Y := by
        by_contra hlt
        push Not at hlt
        have hl : |alongCoord κ X Y| ≤ 2 := by
          nlinarith [abs_mul_abs_self (alongCoord κ X Y), abs_nonneg (alongCoord κ X Y)]
        have hs := smoothAbs_le (alongCoord κ X Y)
        obtain ⟨hx, hy⟩ := abs_le_of_coord hκ X Y
        exact hb ⟨by linarith, by linarith⟩
      rw [smoothAbs_eq_abs h2] at hQ'
      have hsq : acrossCoord κ X Y ^ 2 = alongCoord κ X Y ^ 2 := by
        rw [← sq_abs, hQ', sq_abs]
      refine .inl ⟨?_, fun h => hb (abs_div_le_of_mem_image hε hε' h)⟩
      rcases eq_zero_or_eq_zero_of_across hκ hsq with hx | hy
      · have hp0 : p 0 = 0 := by rw [← ex, hx, mul_zero]
        have hY3 : 3 < |Y| := by
          by_contra hY3
          exact hb ⟨by simp [hx], not_lt.1 hY3⟩
        have hz' : p 2 = 0 := by
          rw [hz, crossHeight, ← hY, hill_of_one_le (by linarith), mul_zero, zero_div]
        exact ⟨.inr ⟨hp0, hz'⟩, fun i => by
          fin_cases i
          exacts [h0, h1, by simp [hz']]⟩
      · have hp1 : p 1 = 0 := by rw [← ey, hy, mul_zero]
        have hX3 : 3 < |X| := by
          by_contra hX3
          exact hb ⟨not_lt.1 hX3, by simp [hy]⟩
        have hz' : p 2 = bend (p 0 ^ 2) := by
          rw [hz, crossHeight, ← hX, ← hY, hy, crossDen, hill_zero,
            hill_of_one_le (by linarith : (1 : ℝ) ≤ |X|), offCore_of_le (X := (0 : ℝ)) (by simp)]
          simp
        exact ⟨.inl ⟨hp1, hz'⟩, fun i => by
          fin_cases i
          exacts [h0, h1, by
            show |p 2| < 1
            rw [hz', abs_of_nonneg (Canon.Skein.bend_nonneg _)]
            linarith [Canon.Skein.bend_le (p 0 ^ 2)]]⟩
  · rintro (⟨⟨hp, hbox⟩, hout⟩ | ⟨P, ⟨⟨hz, hC⟩, hP⟩, rfl⟩)
    · refine ⟨hbox 0, hbox 1, ?_, ?_⟩
      all_goals rcases hp with ⟨hy, hz⟩ | ⟨hx, hz⟩
      · have h3 : 3 < |p 0 / ε| := by
          by_contra h
          exact hout (mem_image_of_crossingModel hε hε' (.inl ⟨hy, hz⟩) (not_lt.1 h)
            (by simp [hy]))
        have hd : |κ * p 0 / ε| = |p 0 / ε| := by rw [abs_div, abs_mul, hκ', one_mul, abs_div]
        rw [alongCoord, acrossCoord, hy, zero_add, zero_sub, abs_neg,
          smoothAbs_eq_abs_of_le (by rw [hd]; linarith), abs_div, abs_of_pos hε]
        field_simp
      · have h3 : 3 < |p 1 / ε| := by
          by_contra h
          exact hout (mem_image_of_crossingModel hε hε' (.inr ⟨hx, hz⟩) (by simp [hx])
            (not_lt.1 h))
        rw [alongCoord, acrossCoord, hx, mul_zero, add_zero, sub_zero,
          smoothAbs_eq_abs_of_le (by linarith), abs_div, abs_of_pos hε]
        field_simp
      · have h3 : 3 < |p 0 / ε| := by
          by_contra h
          exact hout (mem_image_of_crossingModel hε hε' (.inl ⟨hy, hz⟩) (not_lt.1 h)
            (by simp [hy]))
        rw [hz, crossHeight, hy, zero_div, hill_zero, crossDen, hill_zero,
          hill_of_one_le (by linarith : (1 : ℝ) ≤ |p 0 / ε|),
          offCore_of_le (X := (0 : ℝ)) (by simp)]
        simp
      · have h3 : 3 < |p 1 / ε| := by
          by_contra h
          exact hout (mem_image_of_crossingModel hε hε' (.inr ⟨hx, hz⟩) (by simp [hx])
            (not_lt.1 h))
        rw [hz, crossHeight, hill_of_one_le (by linarith : (1 : ℝ) ≤ |p 1 / ε|), mul_zero,
          zero_div]
    · have hb := crossChart_mem_modelBox hε hε' hP
      refine ⟨hb 0, hb 1, ?_, crossChart_smoothingPoint hε hε' hP hz⟩
      obtain ⟨a0, a1, -⟩ := crossChart_apply ε P
      obtain ⟨eP, eQ⟩ := hscale (ε * P 0) (ε * P 1)
      rw [a0, a1, eP, eQ, abs_mul, abs_of_pos hε, mul_div_cancel_left₀ _ hε.ne',
        mul_div_cancel_left₀ _ hε.ne', hC]

end Skein.OtherBridge
