/-
The cube bent into space up to the top sheet of the standard handlebody.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Model
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyCurve
import Canon.DGGPR.StateSpace.Proofs.Model.TopSheet

/-!
# The cube bent up to the top sheet

The cube is put into the handlebody flat, as for fillings without marked points, except that near
its top face it is bent upwards along a thin curve and stretched, so that its top face is a strip
of the top sheet about a line and the vertical lines of its last part are lines of the collar.
Before that the abscissas of the segment for marks are moved by a shrinking of the segment, which
moves a row of evenly spread points to other places.

## Main definitions

* `FieldTheoryResults.DGGPR.Shrink`: increasing affine maps of the segment into itself, with extensions to
  the line that are the identity away from it.
* `FieldTheoryResults.DGGPR.rowMap`: the bent cube in space.
* `FieldTheoryResults.DGGPR.rowStrip`, `FieldTheoryResults.DGGPR.rowTime`: the top face in the surface, and the height
  in the cube of a depth of the collar.

## Main results

* `FieldTheoryResults.DGGPR.rowMap_rowTime`: the top part of the cube is the collar over the strip.
* `FieldTheoryResults.DGGPR.rowMap_mem_openSolid`: the disc with holes lands inside, below the collar.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function
open Canon.HandlebodyProfile (edge rounded profile factor)
open DGGPR.StateSpace

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The abscissa in space of the cube abscissa of `q` is `q`. -/
theorem xinv_left_inverse {g : ℕ} (q : ℝ) :
    (3 * (g : ℝ) + 6) * Handlebody.xinv g q - 3 / 2 = q := by
  rw [Handlebody.xinv]
  field_simp
  ring

/-! ### Shrinkings of the segment -/

/-- The cut-off about the segment for marks: one on `[-9/10, 9/10]`, zero off `(-11/10, 11/10)`. -/
def segmentWindow (q : ℝ) : ℝ :=
  Real.smoothTransition (5 * (q + 11 / 10)) * Real.smoothTransition (5 * (11 / 10 - q))

theorem contDiff_segmentWindow : ContDiff ℝ ∞ segmentWindow :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem segmentWindow_of_abs_le {q : ℝ} (hq : |q| ≤ 9 / 10) : segmentWindow q = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  rw [segmentWindow, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem segmentWindow_of_le_abs {q : ℝ} (hq : 11 / 10 ≤ |q|) : segmentWindow q = 0 := by
  rcases le_abs'.1 hq with h | h
  · rw [segmentWindow, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [segmentWindow, Real.smoothTransition.zero_of_nonpos (x := 5 * (11 / 10 - q)) (by linarith),
      mul_zero]

theorem segmentWindow_mem_Icc (q : ℝ) : segmentWindow q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- An increasing affine map of the segment for marks into itself. -/
structure Shrink where
  /-- The factor. -/
  scale : ℝ
  /-- The shift. -/
  shift : ℝ
  scale_pos : 0 < scale
  abs_shift_le : |shift| ≤ 9 / 10 * (1 - scale)

namespace Shrink

/-- The identity of the segment. -/
@[simps] def id : Shrink where
  scale := 1
  shift := 0
  scale_pos := one_pos
  abs_shift_le := by simp

variable (s : Shrink)

theorem scale_le_one : s.scale ≤ 1 := by
  linarith [abs_nonneg s.shift, s.abs_shift_le]

/-- The extension to the line. -/
def extend (q : ℝ) : ℝ :=
  q + segmentWindow q * ((s.scale - 1) * q + s.shift)

theorem contDiff_extend : ContDiff ℝ ∞ s.extend :=
  contDiff_id.add (contDiff_segmentWindow.mul (by fun_prop))

theorem extend_of_abs_le {q : ℝ} (hq : |q| ≤ 9 / 10) : s.extend q = s.scale * q + s.shift := by
  rw [extend, segmentWindow_of_abs_le hq]
  ring

theorem extend_of_le_abs {q : ℝ} (hq : 11 / 10 ≤ |q|) : s.extend q = q := by
  rw [extend, segmentWindow_of_le_abs hq]
  ring

theorem deriv_extend_pos (q : ℝ) : 0 < deriv s.extend q := by
  obtain ⟨hb1, hb2⟩ := abs_le.1 s.abs_shift_le
  have ha := s.scale_le_one
  have hL : ContDiff ℝ ∞ fun q : ℝ => Real.smoothTransition (5 * (q + 11 / 10)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hR : ContDiff ℝ ∞ fun q : ℝ => Real.smoothTransition (5 * (11 / 10 - q)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  set L := deriv (fun q : ℝ => Real.smoothTransition (5 * (q + 11 / 10))) q
  set R := deriv (fun q : ℝ => Real.smoothTransition (5 * (11 / 10 - q))) q
  have hd : HasDerivAt s.extend _ q := (hasDerivAt_id q).add
    (((hL.differentiable (by simp) q).hasDerivAt.mul
      (hR.differentiable (by simp) q).hasDerivAt).mul
      (((hasDerivAt_id q).const_mul (s.scale - 1)).add_const s.shift))
  rw [hd.deriv]
  have hL0 : 0 ≤ L := Monotone.deriv_nonneg fun a b h =>
    Real.smoothTransition.monotone (by linarith)
  have hR0 : R ≤ 0 := Antitone.deriv_nonpos fun a b h =>
    Real.smoothTransition.monotone (by linarith)
  obtain ⟨hw0, hw1⟩ := segmentWindow_mem_Icc q
  simp only [segmentWindow] at hw0 hw1
  have h1 : 0 ≤ L * Real.smoothTransition (5 * (11 / 10 - q)) * ((s.scale - 1) * q + s.shift) := by
    rcases le_or_gt q (-(9 / 10)) with h | h
    · exact mul_nonneg (mul_nonneg hL0 (Real.smoothTransition.nonneg _)) (by nlinarith)
    · have : L = 0 := by
        refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [eventually_gt_nhds h] with v hv using
          Real.smoothTransition.one_of_one_le (by linarith)
      simp [this]
  have h2 : 0 ≤ Real.smoothTransition (5 * (q + 11 / 10)) * R * ((s.scale - 1) * q + s.shift) := by
    rcases le_or_gt (9 / 10) q with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) hR0) (by nlinarith)
    · have : R = 0 := by
        refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [eventually_lt_nhds h] with v hv using
          Real.smoothTransition.one_of_one_le (by linarith)
      simp [this]
  simp only [Pi.mul_apply] at *
  nlinarith [s.scale_pos]

theorem strictMono_extend : StrictMono s.extend :=
  strictMono_of_deriv_pos s.deriv_extend_pos

/-- The segment about the window is kept. -/
theorem extend_mem_Icc {q : ℝ} (hq : |q| ≤ 11 / 10) : |s.extend q| ≤ 11 / 10 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  have hm := s.strictMono_extend.monotone
  rw [abs_le]
  constructor
  · simpa [s.extend_of_le_abs (q := -(11 / 10)) (by norm_num)] using hm h1
  · simpa [s.extend_of_le_abs (q := 11 / 10) (by norm_num)] using hm h2

end Shrink

variable (g : ℕ)

/-! ### The bend and the stretch -/

/-- The height of the bend. -/
def bendHeight : ℝ :=
  min (1 / 100) (collarHeightAt g 6)

theorem bendHeight_pos : 0 < bendHeight g :=
  lt_min (by norm_num) (collarHeightAt_pos g 6)

theorem bendHeight_le : bendHeight g ≤ 1 / 100 :=
  min_le_left _ _

theorem bendHeight_lt (u : ℝ) (hu : u ≤ 6) : bendHeight g / 20 < collarHeightAt g u :=
  (by linarith [bendHeight_pos g] : bendHeight g / 20 < bendHeight g).trans_le
    ((min_le_right _ _).trans ((strictAnti_collarHeightAt g).antitone hu))

/-- The factor of the stretch. -/
def raiseFactor : ℝ :=
  (collarHeightAt g 0 - bendHeight g / 10) / (bendHeight g / 20)

theorem raiseFactor_nonneg : 0 ≤ raiseFactor g := by
  refine div_nonneg ?_ (by linarith [bendHeight_pos g])
  have := (min_le_right _ _).trans ((strictAnti_collarHeightAt g).antitone
    (show (0 : ℝ) ≤ 6 by norm_num)) (a := bendHeight g)
  linarith [bendHeight_pos g]

/-- The stretch of heights: the identity up to `h / 20`, taking `h / 10` to the boundary. -/
def raiseBy (z : ℝ) : ℝ :=
  z + raiseFactor g * ((z - bendHeight g / 20) *
    Real.smoothTransition ((z - bendHeight g / 20) / (bendHeight g / 20)))

theorem contDiff_raiseBy : ContDiff ℝ ∞ (raiseBy g) :=
  contDiff_id.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))

theorem raiseBy_of_le {z : ℝ} (hz : z ≤ bendHeight g / 20) : raiseBy g z = z := by
  rw [raiseBy, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [bendHeight_pos g]))]
  ring

theorem raiseBy_bendHeight : raiseBy g (bendHeight g / 10) = collarHeightAt g 0 := by
  have := bendHeight_pos g
  rw [raiseBy, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith)]; linarith), raiseFactor]
  field_simp
  ring

theorem deriv_raiseBy_pos (z : ℝ) : 0 < deriv (raiseBy g) z := by
  set a := bendHeight g / 20 with ha
  have ha0 : 0 < a := by linarith [bendHeight_pos g]
  set T := fun z : ℝ => Real.smoothTransition ((z - a) / a)
  have hT : ContDiff ℝ ∞ T :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hd : HasDerivAt (raiseBy g) _ z := (hasDerivAt_id z).add
    ((((hasDerivAt_id z).sub_const a).mul (hT.differentiable (by simp) z).hasDerivAt).const_mul
      (raiseFactor g))
  rw [hd.deriv]
  have hm : 0 ≤ deriv T z := Monotone.deriv_nonneg fun _ _ h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ha0.le)
  have h2 : 0 ≤ (z - a) * deriv T z := by
    rcases le_or_gt a z with h | h
    · exact mul_nonneg (by linarith) hm
    · rw [(show T =ᶠ[𝓝 z] fun _ => (0 : ℝ) from by
        filter_upwards [eventually_lt_nhds h] with v hv using
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le)).deriv_eq, deriv_const, mul_zero]
  have h3 : 0 ≤ T z := Real.smoothTransition.nonneg _
  simp only [id_eq] at *
  nlinarith [raiseFactor_nonneg g, mul_nonneg (raiseFactor_nonneg g) h2,
    mul_nonneg (raiseFactor_nonneg g) h3]

theorem strictMono_raiseBy : StrictMono (raiseBy g) :=
  strictMono_of_deriv_pos (deriv_raiseBy_pos g)

theorem surjective_raiseBy : Surjective (raiseBy g) := by
  refine (contDiff_raiseBy g).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (bendHeight g / 20)] with z hz
    exact le_add_of_nonneg_right (mul_nonneg (raiseFactor_nonneg g)
      (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)))
  · refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot (bendHeight g / 20)] with z hz
    exact (raiseBy_of_le g hz).le

/-- The stretch as an increasing bijection. -/
def raiseIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (raiseBy g) (strictMono_raiseBy g) (surjective_raiseBy g)

theorem raiseBy_symm (z : ℝ) : raiseBy g ((raiseIso g).symm z) = z :=
  (raiseIso g).apply_symm_apply z

/-- The height in the cube of the points at depth `u` of the collar. -/
def rowTime (u : ℝ) : ℝ :=
  9 / 10 + (raiseIso g).symm (collarHeightAt g u) / bendHeight g

theorem continuous_rowTime : Continuous (rowTime g) :=
  continuous_const.add (((raiseIso g).symm.continuous.comp
    (continuous_collarHeightAt g)).div_const _)

theorem strictAnti_rowTime : StrictAnti (rowTime g) := fun _ _ h =>
  add_lt_add_right (div_lt_div_of_pos_right
    ((raiseIso g).symm.strictMono (strictAnti_collarHeightAt g h)) (bendHeight_pos g)) _

theorem rowTime_zero : rowTime g 0 = 1 := by
  have e : (raiseIso g).symm (collarHeightAt g 0) = bendHeight g / 10 := by
    rw [← raiseBy_bendHeight]
    exact (raiseIso g).symm_apply_apply _
  rw [rowTime, e]
  have := (bendHeight_pos g).ne'
  field_simp
  norm_num

theorem rowTime_mem_Ioo {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 6) :
    rowTime g u ∈ Ioo (19 / 20 : ℝ) 1 := by
  refine ⟨?_, (strictAnti_rowTime g hu.1).trans_eq (rowTime_zero g)⟩
  have h : bendHeight g / 20 < (raiseIso g).symm (collarHeightAt g u) := by
    rw [(raiseIso g).lt_symm_apply]
    exact (raiseBy_of_le g le_rfl).trans_lt (bendHeight_lt g u hu.2)
  have := bendHeight_pos g
  rw [rowTime]
  have : 1 / 20 < (raiseIso g).symm (collarHeightAt g u) / bendHeight g := by
    rw [lt_div_iff₀ (bendHeight_pos g)]
    linarith
  linarith

/-! ### The bent cube -/

/-- The offset from the curve of the bend of a point of the cube. -/
def rowOffset (p : ℝ × ℝ × ℝ) : ℝ :=
  -(DefectTQFT.HandlebodyModel.layer / 6) * (p.2.1 - 1 / 2)

variable (s : Shrink)

/-- The bent cube, before the stretch. -/
def bentMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.extend ((3 * g + 6) * p.1 - 3 / 2),
    Handlebody.bendMap (bendHeight g) p.2.2 (rowOffset p))

/-- **The bent cube in space.** -/
def rowMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((bentMap g s p).1, (bentMap g s p).2.1, raiseBy g (bentMap g s p).2.2)

theorem contDiff_bentMap : ContDiff ℝ ∞ (bentMap g s) := by
  have hu : ContDiff ℝ ∞ rowOffset := by unfold rowOffset; fun_prop
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => f p.2.2 :=
    fun hf => hf.comp (by fun_prop)
  exact (s.contDiff_extend.comp (by fun_prop)).prodMk
    (((h1 Handlebody.contDiff_bendAlong).sub
        (hu.mul (h1 (contDiff_infty_iff_deriv.1 (Handlebody.contDiff_bendUp _)).2))).prodMk
      ((h1 (Handlebody.contDiff_bendUp _)).add
        (hu.mul (h1 (contDiff_infty_iff_deriv.1 Handlebody.contDiff_bendAlong).2))))

theorem contDiff_rowMap : ContDiff ℝ ∞ (rowMap g s) :=
  (contDiff_bentMap g s).fst.prodMk ((contDiff_bentMap g s).snd.fst.prodMk
    ((contDiff_raiseBy g).comp (contDiff_bentMap g s).snd.snd))

/-- The width of the strip about the curve of the bend. -/
def rowWidth : ℝ :=
  (Handlebody.exists_bendWidth (bendHeight g) (bendHeight_pos g)).choose

theorem rowWidth_pos : 0 < rowWidth g :=
  (Handlebody.exists_bendWidth (bendHeight g) (bendHeight_pos g)).choose_spec.1

theorem bendRegular_of_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ rowWidth g) :
    Handlebody.bendRegular (bendHeight g) t u :=
  (Handlebody.exists_bendWidth (bendHeight g) (bendHeight_pos g)).choose_spec.2 t ht u hu

/-- The part of the cube in the strip. -/
def rowStripSet : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ {p | |rowOffset p| < rowWidth g}

theorem isOpen_rowStripSet : IsOpen (rowStripSet g) :=
  TailExists.isOpen_openCube'.inter
    (isOpen_lt (by unfold rowOffset; fun_prop) continuous_const)

theorem injOn_rowMap : InjOn (rowMap g s) (rowStripSet g) := fun p hp q hq h => by
  simp only [rowMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := Handlebody.eq_of_bendMap_eq (bendHeight g)
    (fun t ht u hu => bendRegular_of_le g ht hu) (Ioo_subset_Icc_self hp.1.2)
    (Ioo_subset_Icc_self hq.1.2) (le_of_lt hp.2) (le_of_lt hq.2)
    (Prod.ext h2 ((strictMono_raiseBy g).injective h3))
  have hx := s.strictMono_extend.injective h1
  refine Prod.ext (mul_left_cancel₀ (show (3 * (g : ℝ) + 6) ≠ 0 by positivity)
    (sub_left_injective hx)) (Prod.ext ?_ e.1)
  have e2 := e.2
  simp only [rowOffset, mul_eq_mul_left_iff, sub_left_inj, neg_eq_zero, div_eq_zero_iff,
    DefectTQFT.HandlebodyModel.layer_pos.ne', OfNat.ofNat_ne_zero, or_self, or_false] at e2
  exact e2

theorem preservesAt_rowMap {p : ℝ × ℝ × ℝ} (hp : p ∈ rowStripSet g) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (rowMap g s) p := by
  refine preservesAt_space_of_det3_pos ?_
  set h := bendHeight g
  set t := p.2.2
  set u := rowOffset p
  let d1 : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let d2 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let d3 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have ht : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) d3 p :=
    (hasFDerivAt_snd (p := p.2)).comp p hasFDerivAt_snd
  have hu : HasFDerivAt rowOffset ((-(DefectTQFT.HandlebodyModel.layer / 6)) • d2) p :=
    ((((hasFDerivAt_fst (p := p.2)).comp p hasFDerivAt_snd).sub_const (1 / 2 : ℝ))).const_mul _
  have hx := (s.contDiff_extend.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (3 * (g : ℝ) + 6)).sub_const (3 / 2))
  have hA := (((Handlebody.contDiff_bendAlong.differentiable (by simp) t).hasDerivAt
    ).comp_hasFDerivAt p ht).sub
      (hu.mul ((Handlebody.hasDerivAt_deriv (Handlebody.contDiff_bendUp h) t).comp_hasFDerivAt p
        ht))
  have hB := (contDiff_raiseBy g).differentiable (by simp) _ |>.hasDerivAt.comp_hasFDerivAt p
    ((((Handlebody.contDiff_bendUp h).differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt p
      ht).add (hu.mul ((Handlebody.hasDerivAt_deriv Handlebody.contDiff_bendAlong
        t).comp_hasFDerivAt p ht)))
  have H : HasFDerivAt (rowMap g s) _ p := hx.prodMk (hA.prodMk hB)
  rw [H.fderiv]
  have hJ := Handlebody.bendJacobian_pos (bendHeight g)
    (bendRegular_of_le g (Ioo_subset_Icc_self hp.1.2) (le_of_lt hp.2))
  have hl := DefectTQFT.HandlebodyModel.layer_pos
  have hk := mul_pos (mul_pos (s.deriv_extend_pos ((3 * g + 6) * p.1 - 3 / 2))
    (deriv_raiseBy_pos g (bentMap g s p).2.2))
    (mul_pos (mul_pos (show (0 : ℝ) < 3 * g + 6 by positivity) hl) hJ)
  simp [det3, Handlebody.bendJacobian, d2, d3, bentMap, Handlebody.bendMap] at hk ⊢
  linarith

/-- The part of the cube for the drawings with rows. -/
def rowNhd : Set (ℝ × ℝ × ℝ) :=
  rowStripSet g ∩ rowMap g s ⁻¹' Handlebody.openSolid g

theorem isOpen_rowNhd : IsOpen (rowNhd g s) :=
  (isOpen_rowStripSet g).inter
    ((Handlebody.isOpen_openSolid g).preimage (contDiff_rowMap g s).continuous)

/-! ### The top face -/

/-- The scale of the top face across the line of the marks. -/
def rowScale : ℝ :=
  bendHeight g * DefectTQFT.HandlebodyModel.layer / 6

theorem rowScale_pos : 0 < rowScale g := by
  have := mul_pos (bendHeight_pos g) DefectTQFT.HandlebodyModel.layer_pos
  unfold rowScale
  positivity

/-- The point of the plane under a point of the top face. -/
def rowFoot (q : ℝ × ℝ) : ℝ × ℝ :=
  (s.extend ((3 * g + 6) * q.1 - 3 / 2), 27 / 10 + rowScale g * (q.2 - 1 / 2))

/-- The top face in the surface. -/
def rowStrip (q : ℝ × ℝ) : (Handlebody.surface g).carrier :=
  topPoint g (rowFoot g s q)

theorem contDiff_rowFoot : ContDiff ℝ ∞ (rowFoot g s) :=
  (s.contDiff_extend.comp (by fun_prop)).prodMk (by fun_prop)

/-- **The top part of the cube is the collar over the strip.** -/
theorem rowMap_rowTime {q : ℝ × ℝ} {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 6)
    (hq : rowFoot g s q ∈ topRegion) :
    rowMap g s (q.1, q.2, rowTime g u) =
      Handlebody.toSpace g ((Handlebody.bordism g).outCollar
        (Manifold.halfLineMk u, rowStrip g s q)) := by
  obtain ⟨h1, -⟩ := rowTime_mem_Ioo g hu
  rw [rowStrip, toSpace_outCollar_topPoint g hq]
  have hA : deriv Handlebody.bendAlong (rowTime g u) = 0 := by
    rw [Handlebody.deriv_bendAlong, Handlebody.deriv_bendShare_eq_zero (Or.inr h1),
      Handlebody.bendShare_of_ge h1.le]
    ring
  have hB : deriv (Handlebody.bendUp (bendHeight g)) (rowTime g u) = bendHeight g := by
    rw [Handlebody.deriv_bendUp, Handlebody.deriv_bendShare_eq_zero (Or.inr h1),
      Handlebody.bendShare_of_ge h1.le]
    ring
  have hh : bendHeight g * (rowTime g u - 9 / 10) =
      (raiseIso g).symm (collarHeightAt g u) := by
    rw [rowTime, add_sub_cancel_left, mul_div_cancel₀ _ (bendHeight_pos g).ne']
  simp [rowMap, bentMap, rowFoot, Handlebody.bendMap, hA, hB,
    Handlebody.bendAlong_of_ge h1.le, Handlebody.bendUp_of_ge (bendHeight g) h1.le, hh,
    raiseBy_symm, rowOffset, rowScale, Manifold.halfLineMk, max_eq_left hu.1.le]
  ring

/-! ### The disc with holes -/

/-- Below the bend the map is flat on the middle plane. -/
theorem rowMap_of_le {p : ℝ × ℝ × ℝ} (hy : p.2.1 = 1 / 2) (ht : p.2.2 ≤ 9 / 10) :
    rowMap g s p = (s.extend ((3 * g + 6) * p.1 - 3 / 2), 6 * p.2.2 - 3, 0) := by
  simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, hy, Handlebody.bendAlong_of_le ht,
    Handlebody.bendUp_of_le _ ht, raiseBy_of_le g (z := 0) (by linarith [bendHeight_pos g])]

/-- A point of space over flat profile below the height of a depth lies deeper. -/
theorem collarLevel_lt_rounded {q : ℝ × ℝ × ℝ}
    (hflat : ∀ k, 1 / 2 ≤ factor (g + 1) k (Skein.ofCoords3 q)) {u : ℝ}
    (hz : |q.2.2| < collarHeightAt g u) :
    Canon.DoubleModel.collarLevel (g + 1) u < rounded (g + 1) (Skein.ofCoords3 q) := by
  have h2 : q.2.2 ^ 2 < edge - Canon.DoubleModel.collarLevel (g + 1) u := by
    rw [← sq_abs]
    exact (pow_lt_pow_left₀ hz (abs_nonneg _) two_ne_zero).trans_eq
      (Real.sq_sqrt (sub_pos.2 (collarLevel_lt_edge g u)).le)
  rw [rounded, Canon.HandlebodyProfile.profile_eq_edge hflat]
  simp [Skein.ofCoords3_apply]
  linarith

theorem mem_openSolid_of_flat {q : ℝ × ℝ × ℝ}
    (hflat : ∀ k, 1 / 2 ≤ factor (g + 1) k (Skein.ofCoords3 q))
    (hz : |q.2.2| < collarHeightAt g 0) : q ∈ Handlebody.openSolid g :=
  (Canon.DoubleModel.collarLevel_zero (g + 1)).ge.trans_lt (collarLevel_lt_rounded g hflat hz)

/-- The disc with holes stays over the flat part of the profile. -/
theorem half_le_factor_rowMap {p : ℝ × ℝ × ℝ} (hp : Handlebody.InDiscWithHoles g p)
    (hlow : 0 ≤ p.2.2) (k : Option (Fin (g + 1))) :
    1 / 2 ≤ factor (g + 1) k (Skein.ofCoords3 (rowMap g s p)) := by
  obtain ⟨hy, ht, q, hq, hout, hholes⟩ := hp
  rw [rowMap_of_le g s hy ht]
  have hx : (3 * (g : ℝ) + 6) * p.1 - 3 / 2 = q := by
    rw [hq, xinv_left_inverse]
  rw [hx]
  rcases le_or_gt (11 / 10) |q| with h | h
  · rw [s.extend_of_le_abs h]
    cases k with
    | none =>
      simp [factor, Skein.ofCoords3_apply]
      linarith
    | some i =>
      simp [factor, Skein.ofCoords3_apply]
      linarith [hholes i]
  · obtain ⟨h1, h2⟩ := abs_le.1 (s.extend_mem_Icc h.le)
    cases k with
    | none =>
      simp [factor, Skein.ofCoords3_apply]
      nlinarith [sq_nonneg q, Nat.cast_nonneg (α := ℝ) g]
    | some i =>
      simp [factor, Skein.ofCoords3_apply]
      nlinarith [sq_nonneg (6 * p.2.2 - 3), Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- **The disc with holes lands inside the handlebody.** -/
theorem rowMap_mem_openSolid {p : ℝ × ℝ × ℝ} (hp : Handlebody.InDiscWithHoles g p)
    (hlow : 0 ≤ p.2.2) :
    rowMap g s p ∈ Handlebody.openSolid g := by
  refine mem_openSolid_of_flat g (half_le_factor_rowMap g s hp hlow) ?_
  rw [rowMap_of_le g s hp.1 hp.2.1]
  simpa using collarHeightAt_pos g 0

end FieldTheoryResults.DGGPR

end
