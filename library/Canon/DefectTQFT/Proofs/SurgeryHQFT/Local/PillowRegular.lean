/-
The two systems of the pillow ball near their pieces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PieceFigure

/-!
# The pillow ball is regular inside

Near the piece of the dual graph the flattened tetrahedra are given by smooth formulas: linear
away from the barycentres of the faces through the last vertex, and sheared there so that the two
cells of the pillow read as one affine chart across those barycentres.  So both systems are smooth
along their pieces and across their common faces, and their free faces have the same germs.

## Main results

* `DefectTQFT.Pillow.isInnerRegular_plain`, `DefectTQFT.Pillow.isInnerRegular_split`.
* `DefectTQFT.Pillow.germ_free`: the germs at the free faces agree.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT

namespace DualModel

/-- Away from its face a leg keeps off the boundary of the tetrahedron. -/
theorem tenth_le_bary_leg {i j : Fin 4} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 10 ≤ bary (leg j t) i := by
  have hz := abs_height (j := j) ht.1
  have hz3 : |height j t| ≤ 1 / 3 := by rw [hz]; linarith [ht.2]
  obtain ⟨hz0, hz1⟩ := abs_le.1 hz3
  rcases le_or_gt |height j t| (1 / 5) with h | h
  · obtain ⟨h0, h1⟩ := abs_le.1 h
    have hc := abs_le.1 (Real.abs_cos_le_one (angle (height j t)))
    have hs := abs_le.1 (Real.abs_sin_le_one (angle (height j t)))
    rcases (abs_eq one_pos.le).1 (abs_side j) with e | e <;> fin_cases i <;>
      simp [bary, leg, turn, radius_eq_tenth h, e] <;> linarith
  · have hr : radius (height j t) ≤ 1 / 3 :=
      (tenth_le_radius _).2.trans (max_le (by norm_num) hz3)
    have hr0 := radius_pos (height j t)
    rcases lt_abs.1 h with h' | h'
    · have hu : isUpper j = true := by
        by_contra hu
        rw [height, eq_false_of_ne_true hu] at h'
        simp [outward] at h'
        linarith [ht.1]
      have ha : angle (height j t) = -(Real.pi / 2) := angle_eq_quarter h'.le
      fin_cases j <;> simp [isUpper] at hu <;> fin_cases i <;>
        first
          | exact absurd rfl hij
          | (dsimp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta] at ha hz0 hz1 hr hr0 ⊢
             simp [bary, leg, turn, ha, side]
             linarith)
    · have hu : isUpper j = false := by
        by_contra hu
        rw [height, eq_true_of_ne_false hu] at h'
        simp [outward] at h'
        linarith [ht.1]
      have ha : angle (height j t) = 0 := angle_eq_zero (by linarith)
      fin_cases j <;> simp [isUpper] at hu <;> fin_cases i <;>
        first
          | exact absurd rfl hij
          | (dsimp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta] at ha hz0 hz1 hr hr0 ⊢
             simp [bary, leg, turn, ha, side]
             linarith)

/-- The coupon keeps off the boundary of the tetrahedron. -/
theorem tenth_le_bary_square (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    1 / 10 ≤ bary (square q) i := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := hq
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs₀ := Real.sqrt_nonneg 2
  fin_cases i <;> simp [square, bary] <;> nlinarith

/-- The linear part of the barycentric coordinates. -/
def baryLinear : (ℝ × ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    (4 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
      (2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    (2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (4 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    (4 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    -((4 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      (2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)]

theorem bary_eq_baryLinear (p : ℝ × ℝ × ℝ) :
    bary p = baryLinear p + fun _ => 1 / 4 := by
  funext i
  fin_cases i <;> simp [bary, baryLinear] <;> ring

theorem hasFDerivAt_bary (p : ℝ × ℝ × ℝ) : HasFDerivAt bary baryLinear p := by
  have h := baryLinear.hasFDerivAt (x := p) |>.add_const (fun _ : Fin 4 => (1 / 4 : ℝ))
  rwa [show bary = fun q => baryLinear q + fun _ => 1 / 4 from funext bary_eq_baryLinear]

theorem contDiff_bary : ContDiff ℝ ∞ bary := by
  rw [show bary = fun q => baryLinear q + fun _ => 1 / 4 from funext bary_eq_baryLinear]
  exact baryLinear.contDiff.add contDiff_const

/-- The barycentric coordinates of a point near the barycentre of a face, pushed inwards. -/
theorem bary_inward (j : Fin 4) (u v s : ℝ) :
    bary (TetraSystem.inward j u v s) =
      j.insertNth (s / 4) fun i => ![1 / 3 + u, 1 / 3 + v, 1 / 3 - u - v] i - s / 12 := by
  rw [TetraSystem.inward, leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ j),
    Fin.sum_univ_four]
  funext i
  induction i using Fin.succAboveCases j with
  | x =>
    rw [Fin.insertNth_apply_same]
    fin_cases j <;> simp [bary, vertex, Fin.succAbove, Fin.lt_def] <;> ring
  | p k =>
    rw [Fin.insertNth_apply_succAbove]
    fin_cases j <;> fin_cases k <;> simp [bary, vertex, Fin.succAbove, Fin.lt_def] <;> ring

end DualModel

namespace Pillow

open Flatten TetraSystem
open DualModel hiding height

/-! ### Formulas near the pieces -/

/-- The flattened height near a point where `j` gives the least of the first three coordinates. -/
def nearHeight (j : Fin 3) (b : Fin 4 → ℝ) : ℝ :=
  b j.castSucc + footWeight (b j.castSucc) * ((b 0 + b 2) / 2 - b j.castSucc)

/-- The flattened place near such a point. -/
def nearGround (j : Fin 3) (b : Fin 4 → ℝ) : ℝ × ℝ :=
  planePoint (face b - Pi.single j (footShift (b j.castSucc)))

/-- The point is away from the faces through the last vertex, or `j` gives the least coordinate
with a margin. -/
def IsNear (j : Fin 3) (b : Fin 4 → ℝ) : Prop :=
  1 / 100 < least (face b) ∨ ∀ i, i ≠ j → face b j + 1 / 25 < face b i

theorem isOpen_isNear (j : Fin 3) : IsOpen {b | IsNear j b} := by
  have hf : ∀ i, Continuous fun b : Fin 4 → ℝ => face b i := fun i => continuous_apply _
  simp only [IsNear, ofPred_or, ofPred_forall]
  refine (isOpen_lt continuous_const (continuous_face_comp continuous_id)).union
    (isOpen_iInter_of_finite fun i => ?_)
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simpa [hi] using isOpen_lt ((hf j).add continuous_const) (hf i)

theorem footShift_le (m : ℝ) : footShift m ≤ 1 / 75 := by
  rcases le_or_gt (1 / 100) m with h | h
  · rw [footShift_eq_zero h]
    norm_num
  · obtain ⟨h0, h1⟩ := footWeight_mem m
    simp only [footShift]
    rcases le_or_gt 0 m with hm | hm
    · have := mul_le_mul_of_nonneg_left (show 1 - footWeight m ≤ 1 by linarith)
        (show 0 ≤ 4 / 3 * m by positivity)
      linarith
    · nlinarith

theorem height_ground_of_isNear {j : Fin 3} {b : Fin 4 → ℝ} (h : IsNear j b)
    (hb : 0 ≤ b j.castSucc) : height b = nearHeight j b ∧ ground b = nearGround j b := by
  rcases h with h | h
  · have hw := footWeight_eq_one h.le
    have hj : 1 / 100 ≤ b j.castSucc := h.le.trans (least_le _ j)
    refine ⟨?_, ?_⟩
    · simp only [height, Flatten.level, excess, nearHeight, hw, footWeight_eq_one hj]
      change _ + 1 * ((b 0 - least (face b) + (b 2 - least (face b))) / 2) = _
      ring
    · simp only [ground, nearGround, footShift_eq_zero h.le, footShift_eq_zero hj,
        spread_zero (least_excess _), Pi.single_zero, sub_zero]
      simp only [planePoint, excess]
      refine Prod.ext ?_ ?_ <;> simp
      ring
  · have hl : least (face b) = b j.castSucc := by
      obtain ⟨i, hi⟩ := exists_eq_least (face b)
      by_cases e : i = j
      · subst e
        exact hi.symm
      · exact absurd (least_le (face b) j) (by rw [← hi]; linarith [h i e])
    have hl' : least (b ∘ Fin.castSucc) = b j.castSucc := hl
    have hc : ∀ i, i ≠ j → footShift (b j.castSucc) ≤ excess (face b) i := fun i e => by
      have := h i e
      simp only [excess, hl', face, Function.comp_apply] at this ⊢
      linarith [footShift_le (b j.castSucc)]
    have hm : footShift (b j.castSucc) ≤ mid (excess (face b)) := by
      have : ∀ k : Fin 3, j = k → footShift (b j.castSucc) ≤ mid (excess (face b)) := by
        intro k hk
        subst hk
        fin_cases j
        · exact le_max_of_le_right (le_max_of_le_left
            (le_min (hc 1 (by decide)) (hc 2 (by decide))))
        · exact le_max_of_le_right (le_max_of_le_right
            (le_min (hc 0 (by decide)) (hc 2 (by decide))))
        · exact le_max_of_le_left (le_min (hc 0 (by decide)) (hc 1 (by decide)))
      exact this j rfl
    refine ⟨?_, ?_⟩
    · simp only [height, Flatten.level, excess, nearHeight, hl]
      change _ + _ * ((b 0 - b j.castSucc + (b 2 - b j.castSucc)) / 2) = _
      ring
    · rw [ground, nearGround, hl]
      set x := footShift (b j.castSucc)
      have hs : ∀ i, spread x (excess (face b)) i =
          (face b - Pi.single j x : Fin 3 → ℝ) i + (x - b j.castSucc) := by
        intro i
        have hx : 0 ≤ x := footShift_nonneg hb
        by_cases e : i = j
        · subst e
          have : excess (face b) i = 0 := by simp [excess, hl', face]
          simp [spread, this, le_min hx (hx.trans hm)]
          simp [face]
        · rw [spread_apply hx hm i (hc i e)]
          simp [excess, hl', e, face]
          ring
      simp only [planePoint, hs]
      refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The formula of a cell of the pillow near a piece, in the coordinates of the model. -/
def nearCell (up : Bool) (j : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((nearGround j (bary p)).1, (nearGround j (bary p)).2,
    outward up * thin * nearHeight j (bary p))

theorem contDiff_nearCell (up : Bool) (j : Fin 3) : ContDiff ℝ ∞ (nearCell up j) := by
  have hb : ∀ i, ContDiff ℝ ∞ fun p => bary p i := fun i => contDiff_pi.1 contDiff_bary i
  have hw := contDiff_footWeight.comp (hb j.castSucc)
  have hs := contDiff_footShift.comp (hb j.castSucc)
  have hf : ∀ i, ContDiff ℝ ∞ fun p =>
      (face (bary p) - Pi.single j (footShift (bary p j.castSucc)) : Fin 3 → ℝ) i := fun i => by
    simp only [Pi.sub_apply, Pi.single_apply, face, Function.comp_apply]
    split_ifs
    exacts [(hb _).sub hs, (hb _).sub contDiff_const]
  show ContDiff ℝ ∞ fun p => nearCell up j p
  simp only [nearCell, nearGround, nearHeight, planePoint]
  exact ((hf 0).sub (hf 2)).prodMk ((((contDiff_const.mul (hf 1)).sub (hf 0)).sub (hf 2)).prodMk
    (contDiff_const.mul ((hb _).add (hw.mul ((((hb 0).add (hb 2)).div_const 2).sub (hb _))))))

/-- The cell keeps the orientation of the model above the plane and reverses it below. -/
theorem det_nearCell (up : Bool) {j : Fin 3} {p : ℝ × ℝ × ℝ} (hm : 0 ≤ bary p j.castSucc)
    (he : bary p j.castSucc ≤ (bary p 0 + bary p 2) / 2 ∨ 1 / 100 < bary p j.castSucc) :
    0 < outward up * det3 (fderiv ℝ (nearCell up j) p (1, 0, 0))
      (fderiv ℝ (nearCell up j) p (0, 1, 0)) (fderiv ℝ (nearCell up j) p (0, 0, 1)) := by
  have hb : ∀ i, HasFDerivAt (fun p => bary p i)
      ((ContinuousLinearMap.proj i).comp baryLinear) p := fun i =>
    hasFDerivAt_pi'.1 (hasFDerivAt_bary p) i
  obtain ⟨w', hw⟩ : ∃ w', HasDerivAt footWeight w' (bary p j.castSucc) :=
    ⟨_, (contDiff_footWeight.differentiable (by simp) _).hasDerivAt⟩
  have hw' : 0 ≤ w' := hw.deriv ▸ monotone_footWeight.deriv_nonneg
  have hsh : HasDerivAt footShift (4 / 3 * (1 - footWeight (bary p j.castSucc)) -
      4 / 3 * bary p j.castSucc * w') (bary p j.castSucc) := by
    have := ((hasDerivAt_id (bary p j.castSucc)).const_mul (4 / 3 : ℝ)).mul
      ((hasDerivAt_const (bary p j.castSucc) (1 : ℝ)).sub hw)
    exact this.congr_deriv (by simp; ring)
  have hW := hw.comp_hasFDerivAt p (hb j.castSucc)
  have hX := hsh.comp_hasFDerivAt p (hb j.castSucc)
  have hH := (hb j.castSucc).add (hW.mul ((((hb 0).add (hb 2)).mul_const (2⁻¹ : ℝ)).sub
    (hb j.castSucc)))
  have hG : ∀ i : Fin 3, HasFDerivAt
      (fun p => (face (bary p) - Pi.single j (footShift (bary p j.castSucc)) : Fin 3 → ℝ) i)
      ((ContinuousLinearMap.proj i.castSucc).comp baryLinear - (if i = j then (1 : ℝ) else 0) •
        ((4 / 3 * (1 - footWeight (bary p j.castSucc)) - 4 / 3 * bary p j.castSucc * w') •
          (ContinuousLinearMap.proj j.castSucc).comp baryLinear)) p := by
    intro i
    by_cases e : i = j
    · subst e
      simp only [Pi.sub_apply, Pi.single_eq_same, face, Function.comp_apply, if_true, one_smul]
      exact (hb i.castSucc).sub hX
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne e, face, Function.comp_apply, if_neg e, zero_smul,
        sub_zero]
      exact hb i.castSucc
  have hF : HasFDerivAt (nearCell up j) _ p :=
    ((hG 0).sub (hG 2)).prodMk ((((hG 1).const_mul (2 : ℝ)).sub (hG 0)).sub (hG 2) |>.prodMk
      (hH.const_mul (outward up * thin)))
  rw [hF.fderiv]
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, ← div_eq_mul_inv]
  obtain ⟨h0, h1⟩ := footWeight_mem (bary p j.castSucc)
  set W := footWeight (bary p j.castSucc)
  set m := bary p j.castSucc
  set e := (bary p 0 + bary p 2) / 2 - m
  have hW1 : 0 ≤ w' * e := by
    rcases he with he | he
    · exact mul_nonneg hw' (by simp only [e]; linarith)
    · have : footWeight =ᶠ[𝓝 m] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds he] with u hu using footWeight_eq_one hu.le
      rw [← hw.deriv, this.deriv_eq]
      simp
  have h2 := mul_nonneg (mul_nonneg h0 hm) hw'
  have h3 : W * (1 - W) ≤ 1 / 4 := by nlinarith [sq_nonneg (W - 1 / 2)]
  clear_value W e
  clear hF hG hH hW hX hsh hb hw he
  clear_value m
  cases up <;> fin_cases j <;> simp [det3, baryLinear, outward, thin] <;>
    nlinarith [hW1, h2, h3]

/-- The formula of the cell of the base near its piece. -/
def nearBase (up : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (bary p 0 - bary p 3, 2 * bary p 2 - bary p 0 - bary p 3,
    lift up ((bary p 0 + bary p 3) / 2 + bary p 1 / 3) (-bary p 1 / 3))

theorem baseCell_eq_nearBase (up : Bool) {p : ℝ × ℝ × ℝ}
    (h : 1 / 100 < least (face (faceBelow (bary p)))) :
    baseCell up (bary p) = nearBase up p := by
  have hb : 0 ≤ faceBelow (bary p) (Fin.castSucc 0) :=
    (by linarith [least_le (face (faceBelow (bary p))) 0, show face (faceBelow (bary p)) 0 =
      faceBelow (bary p) (Fin.castSucc 0) from rfl])
  have hw : ∀ m, 1 / 100 < m → footWeight m = 1 := fun m hm => footWeight_eq_one hm.le
  obtain ⟨e1, e2⟩ := height_ground_of_isNear (j := 0) (Or.inl h) hb
  have h0 : 1 / 100 < faceBelow (bary p) (Fin.castSucc 0) := h.trans_le (least_le _ 0)
  rw [baseCell, e1, e2]
  simp only [nearHeight, nearGround, hw _ h0, footShift_eq_zero h0.le, Pi.single_zero, sub_zero]
  simp only [nearBase, planePoint, face, faceBelow, Function.comp_apply]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine Prod.ext (by ring) (Prod.ext (by ring) (congrArg₂ (lift up) (by ring) rfl))

theorem contDiffAt_nearBase (up : Bool) {p : ℝ × ℝ × ℝ}
    (h : 0 < (bary p 0 + bary p 3) / 2 + bary p 1 / 3) : ContDiffAt ℝ ∞ (nearBase up) p := by
  have hb : ∀ i, ContDiff ℝ ∞ fun p => bary p i := fun i => contDiff_pi.1 contDiff_bary i
  have hg := (((hb 0).add (hb 3)).div_const 2).add ((hb 1).div_const 3)
  have hw := ((hb 1).neg).div_const 3
  have hu : ContDiffAt ℝ ∞ (fun p => restore (-256 * (-bary p 1 / 3) /
      ((bary p 0 + bary p 3) / 2 + bary p 1 / 3))) p :=
    Real.smoothTransition.contDiffAt.comp p
      ((contDiffAt_const.mul ((contDiff_const.mul hw).contDiffAt.div hg.contDiffAt h.ne')).sub
        contDiffAt_const)
  unfold nearBase lift
  exact ((hb 0).sub (hb 3)).contDiffAt.prodMk
    ((((contDiff_const.mul (hb 2)).sub (hb 0)).sub (hb 3)).contDiffAt.prodMk
    (((contDiffAt_const.sub hu).mul
      ((contDiff_const.mul hg).add (contDiff_const.mul hw)).contDiffAt).add
        (hu.mul hw.contDiffAt)))

theorem deriv_lift_pos (up : Bool) {g w : ℝ} (hg : 0 < g) : 0 < deriv (lift up g) w := by
  have hc : HasDerivAt (fun w => restore (-256 * w / g))
      (deriv (fun w => restore (-256 * w / g)) w) w := by
    refine ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (show ContDiff ℝ ∞ fun w : ℝ => 2 * (-256 * w / g) - 1 by fun_prop)
        |>.differentiable (by simp) w).hasDerivAt
  set c' := deriv (fun w => restore (-256 * w / g)) w
  have h := (((hasDerivAt_const w (1 : ℝ)).sub hc).mul
    (((hasDerivAt_id w).const_mul thin).const_add (outward up * thin * g))).add
      (hc.mul (hasDerivAt_id w))
  have h' : HasDerivAt (lift up g) _ w := h
  rw [h'.deriv]
  have hc' : c' ≤ 0 := Antitone.deriv_nonpos fun a b hab =>
    Real.smoothTransition.monotone (by
      have := div_le_div_of_nonneg_right (show -256 * b ≤ -256 * a by linarith) hg.le
      linarith)
  have h0 := Real.smoothTransition.nonneg (2 * (-256 * w / g) - 1)
  have h1 := Real.smoothTransition.le_one (2 * (-256 * w / g) - 1)
  have hkey : 0 ≤ c' * (w - (outward up * thin * g + thin * w)) := by
    rcases le_or_gt (-256 * w / g) (1 / 2) with hu | hu
    · have : c' = 0 := by
        refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => ?_)
        show restore (-256 * w / g) ≤ restore (-256 * v / g)
        simp only [restore]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact Real.smoothTransition.nonneg _
      simp [this]
    · rw [lt_div_iff₀ hg] at hu
      refine mul_nonneg_of_nonpos_of_nonpos hc' ?_
      cases up <;> simp only [outward, thin, Bool.false_eq_true, if_true, if_false] <;> linarith
  simp only [restore, thin, id, Pi.sub_apply] at *
  nlinarith

theorem det_nearBase (up : Bool) {p : ℝ × ℝ × ℝ}
    (h : 0 < (bary p 0 + bary p 3) / 2 + bary p 1 / 3) :
    0 < det3 (fderiv ℝ (nearBase up) p (1, 0, 0)) (fderiv ℝ (nearBase up) p (0, 1, 0))
      (fderiv ℝ (nearBase up) p (0, 0, 1)) := by
  have hb : ∀ i, HasFDerivAt (fun p => bary p i)
      ((ContinuousLinearMap.proj i).comp baryLinear) p := fun i =>
    hasFDerivAt_pi'.1 (hasFDerivAt_bary p) i
  set g := (bary p 0 + bary p 3) / 2 + bary p 1 / 3
  set w := -bary p 1 / 3
  have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => restore (-256 * x.2 / x.1)) (g, w) :=
    Real.smoothTransition.contDiffAt.comp (g, w)
      ((contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_snd).div contDiffAt_fst h.ne')).sub
        contDiffAt_const)
  have hL : DifferentiableAt ℝ (fun x : ℝ × ℝ => lift up x.1 x.2) (g, w) :=
    (((contDiffAt_const.sub hc).mul ((contDiffAt_const.mul contDiffAt_fst).add
      (contDiffAt_const.mul contDiffAt_snd))).add (hc.mul contDiffAt_snd)).differentiableAt
      (by simp)
  obtain ⟨L, hL'⟩ : ∃ L, HasFDerivAt (fun x : ℝ × ℝ => lift up x.1 x.2) L (g, w) :=
    ⟨_, hL.hasFDerivAt⟩
  have hd : deriv (lift up g) w = L (0, 1) :=
    (hL'.comp_hasDerivAt w ((hasDerivAt_const w g).prodMk (hasDerivAt_id w))).deriv
  have hg := (((hb 0).fun_add (hb 3)).mul_const (2⁻¹ : ℝ)).fun_add
    ((hb 1).mul_const (3⁻¹ : ℝ))
  have hw := ((hb 1).fun_neg).mul_const (3⁻¹ : ℝ)
  simp only [← div_eq_mul_inv] at hg hw
  have hcomp : HasFDerivAt (fun q => lift up ((bary q 0 + bary q 3) / 2 + bary q 1 / 3)
      (-bary q 1 / 3)) _ p :=
    HasFDerivAt.comp (f := fun q => ((bary q 0 + bary q 3) / 2 + bary q 1 / 3, -bary q 1 / 3))
      (g := fun x : ℝ × ℝ => lift up x.1 x.2) p hL' (hg.prodMk hw)
  have hF : HasFDerivAt (nearBase up) _ p :=
    ((hb 0).sub (hb 3)).prodMk ((((hb 2).const_mul (2 : ℝ)).sub (hb 0)).sub (hb 3) |>.prodMk hcomp)
  rw [hF.fderiv]
  have hpos := deriv_lift_pos up (w := w) h
  rw [hd] at hpos
  obtain ⟨a, c, rfl⟩ : ∃ a c : ℝ,
      L = a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ⟨L (1, 0), L (0, 1), ContinuousLinearMap.ext fun x => by
      conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by simp]
      rw [map_add, map_smul, map_smul]
      simp [mul_comm]⟩
  simp [det3, baryLinear] at hpos ⊢
  nlinarith

/-! ### The charts -/

theorem spaceChart_split (t : Fin 3) {p : ℝ × ℝ × ℝ} (hp : bary p ∈ stdSimplex ℝ (Fin 4)) :
    split.spaceChart t p = splitCell t (bary p) := by
  simp only [spaceChart, chart, dif_pos hp]
  rfl

theorem spaceChart_plain (t : Fin 1) {p : ℝ × ℝ × ℝ} (hp : bary p ∈ stdSimplex ℝ (Fin 4)) :
    plain.spaceChart t p = baseCell true (bary p) := by
  simp only [spaceChart, chart, dif_pos hp]
  rfl

theorem eventually_bary_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ openTetrahedron) :
    ∀ᶠ q in 𝓝 p, (∀ i, 0 < bary q i) ∧ bary q ∈ stdSimplex ℝ (Fin 4) :=
  Eventually.mono (isOpen_openTetrahedron.mem_nhds hp) fun q hq =>
    ⟨hq, fun i => (hq i).le, sum_bary q⟩

/-- The piece of the model, without its ends. -/
def piece : Set (ℝ × ℝ × ℝ) :=
  DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1

theorem piece_subset {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    p ∈ openTetrahedron ∧ ∃ j : Fin 4, ∀ i, i ≠ j → 1 / 10 ≤ bary p i := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · exact ⟨square_mem_openTetrahedron hq, 0, fun i _ => tenth_le_bary_square i hq⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨leg_mem_openTetrahedron j ht, j, fun i hi =>
      tenth_le_bary_leg hi (Ico_subset_Icc_self ht)⟩

theorem least_faceBelow_gt {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    1 / 100 < least (face (faceBelow (bary p))) := by
  obtain ⟨hpos, j, hj⟩ := piece_subset hp
  have key : ∀ i : Fin 4, i ≠ 1 → 1 / 100 < bary p i + bary p 1 / 3 := fun i hi => by
    by_cases e : j = 1
    · linarith [hj i (e ▸ hi), hpos 1]
    · linarith [hj 1 (Ne.symm e), hpos i]
  simp only [least, face, Function.comp_apply, faceBelow]
  exact lt_min (key 0 (by decide)) (lt_min (key 2 (by decide)) (key 3 (by decide)))

theorem exists_isNear {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    ∃ j : Fin 3, IsNear j (bary p) ∧ (bary p j.castSucc ≤ (bary p 0 + bary p 2) / 2 ∨
      1 / 100 < bary p j.castSucc) := by
  obtain ⟨hpos, j, hj⟩ := piece_subset hp
  rcases lt_or_ge (1 / 100) (least (face (bary p))) with h | h
  · exact ⟨0, Or.inl h, Or.inr (h.trans_le (least_le _ 0))⟩
  · obtain ⟨i, hi⟩ := exists_eq_least (face (bary p))
    have hji : j = i.castSucc := by
      by_contra e
      have := hj i.castSucc (Ne.symm e)
      rw [show bary p i.castSucc = face (bary p) i from rfl, hi] at this
      linarith
    subst hji
    have hle : bary p i.castSucc ≤ 1 / 100 := hi.trans_le h
    have key : ∀ k : Fin 3, k ≠ i → bary p i.castSucc + 1 / 25 < bary p k.castSucc :=
      fun k hk => by linarith [hj k.castSucc (fun e => hk (Fin.castSucc_inj.1 e))]
    refine ⟨i, Or.inr key, Or.inl ?_⟩
    fin_cases i
    · change bary p 0 ≤ (bary p 0 + bary p 2) / 2
      have h2 : bary p 0 + 1 / 25 < bary p 2 := key 2 (by decide)
      linarith
    · change bary p 1 ≤ (bary p 0 + bary p 2) / 2
      have h0 : bary p 1 + 1 / 25 < bary p 0 := key 0 (by decide)
      have h2 : bary p 1 + 1 / 25 < bary p 2 := key 2 (by decide)
      linarith
    · change bary p 2 ≤ (bary p 0 + bary p 2) / 2
      have h0 : bary p 2 + 1 / 25 < bary p 0 := key 0 (by decide)
      linarith

theorem pillow_eventuallyEq (up : Bool) {p : ℝ × ℝ × ℝ} {j : Fin 3} (hp : p ∈ openTetrahedron)
    (h : IsNear j (bary p)) :
    (fun q => pillowCell up (bary q)) =ᶠ[𝓝 p] nearCell up j := by
  filter_upwards [eventually_bary_mem hp,
    (contDiff_bary.continuous.continuousAt (x := p)).eventually ((isOpen_isNear j).mem_nhds h)]
    with q hq hn
  obtain ⟨e1, e2⟩ := height_ground_of_isNear hn (hq.1 _).le
  simp [pillowCell, nearCell, e1, e2]

theorem base_eventuallyEq (up : Bool) {p : ℝ × ℝ × ℝ}
    (h : 1 / 100 < least (face (faceBelow (bary p)))) :
    (fun q => baseCell up (bary q)) =ᶠ[𝓝 p] nearBase up := by
  filter_upwards [((continuous_face_comp (continuous_faceBelow.comp
    contDiff_bary.continuous)).continuousAt (x := p)).eventually (eventually_gt_nhds h)] with q hq
  exact baseCell_eq_nearBase up hq

theorem split_eventuallyEq (t : Fin 3) {p : ℝ × ℝ × ℝ} (hp : p ∈ openTetrahedron) :
    split.spaceChart t =ᶠ[𝓝 p] fun q => splitCell t (bary q) :=
  (eventually_bary_mem hp).mono fun _ hq => spaceChart_split t hq.2

theorem nearBase_gap {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    0 < (bary p 0 + bary p 3) / 2 + bary p 1 / 3 := by
  have h := (piece_subset hp).1
  linarith [h 0, h 1, h 3]

theorem eventually_nearBase_gap {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    ∀ᶠ q in 𝓝 p, 0 < (bary q 0 + bary q 3) / 2 + bary q 1 / 3 :=
  (eventually_bary_mem (piece_subset hp).1).mono fun q hq => by
    linarith [hq.1 0, hq.1 1, hq.1 3]

/-- **The first system is regular inside.** -/
theorem isInnerRegular_plain : plain.IsInnerRegular where
  smooth_chart t p hp := by
    have h := (eventually_bary_mem (piece_subset hp).1).mono fun q hq => spaceChart_plain t hq.2
    filter_upwards [(EventuallyEq.trans h
      (base_eventuallyEq true (least_faceBelow_gt hp))).eventuallyEq_nhds,
      eventually_nearBase_gap hp] with q hq hg
    exact (contDiffAt_nearBase true hg).congr_of_eventuallyEq hq
  det_chart t p hp := by
    have h := (eventually_bary_mem (piece_subset hp).1).mono fun q hq => spaceChart_plain t hq.2
    rw [(EventuallyEq.trans h (base_eventuallyEq true (least_faceBelow_gt hp))).fderiv_eq]
    simpa [plain] using det_nearBase true (nearBase_gap hp)
  smooth_sew a b h := nomatch h
  det_sew a b h := nomatch h

theorem insertNth_eq (j : Fin 4) (x : ℝ) (f : Fin 3 → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) j x f = ![![x, f 0, f 1, f 2], ![f 0, x, f 1, f 2],
      ![f 0, f 1, x, f 2], ![f 0, f 1, f 2, x]] j := by
  fin_cases j <;> funext i <;> fin_cases i <;> rfl

theorem inward_eventually_mem (j : Fin 4) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0,
      (0 ≤ w.2.2 → bary (inward j w.1 w.2.1 w.2.2) ∈ stdSimplex ℝ (Fin 4)) ∧
      |w.1| < 1 / 100 ∧ |w.2.1| < 1 / 100 ∧ |w.2.2| < 1 / 1000 := by
  filter_upwards [(continuous_fst.abs.tendsto' (0 : ℝ × ℝ × ℝ) 0 (by simp)).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
    ((continuous_fst.comp continuous_snd).abs.tendsto' (0 : ℝ × ℝ × ℝ) 0 (by simp)).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 100 by norm_num)),
    ((continuous_snd.comp continuous_snd).abs.tendsto' (0 : ℝ × ℝ × ℝ) 0 (by simp)).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))] with w hu hv hs
  simp only [Function.comp_apply] at hv hs
  refine ⟨fun h0 => ⟨fun i => ?_, sum_bary _⟩, hu, hv, hs⟩
  rw [abs_lt] at hu hv hs
  rw [bary_inward]
  induction i using Fin.succAboveCases j with
  | x => simpa using by linarith
  | p i =>
    rw [Fin.insertNth_apply_succAbove]
    fin_cases i <;> simp <;> linarith

/-- The cell of the pillow above or below the plane, as a cell of the second system. -/
def layer (up : Bool) : Fin 3 :=
  if up then 2 else 1

theorem splitCell_layer (up : Bool) : splitCell (layer up) = pillowCell up := by
  cases up <;> rfl

/-- The two faces at the seam of the base and the pillow. -/
def seamFace (lo : Bool) : Fin 3 × Fin 4 :=
  if lo then (0, 1) else (1, 3)

/-- The value of the chart of a pillow cell near the barycentre of a face through the last
vertex. -/
theorem pillowCell_inward_foot (up : Bool) {j : Fin 3} {w : ℝ × ℝ × ℝ} (hs : 0 ≤ w.2.2)
    (hu : |w.1| < 1 / 100) (hv : |w.2.1| < 1 / 100) (hw : |w.2.2| < 1 / 1000) :
    pillowCell up (bary (inward j.castSucc w.1 w.2.1 w.2.2)) =
      ((planePoint (face (j.castSucc.insertNth 0
          ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]))).1,
        (planePoint (face (j.castSucc.insertNth 0
          ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]))).2,
        outward up * thin * (w.2.2 / 4)) := by
  rw [abs_lt] at hu hv hw
  rw [bary_inward]
  set b : Fin 4 → ℝ := Fin.insertNth (α := fun _ => ℝ) j.castSucc (w.2.2 / 4)
    fun i => ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1] i - w.2.2 / 12
  have hbj : b j.castSucc = w.2.2 / 4 := Fin.insertNth_apply_same ..
  have hn : IsNear j b := Or.inr fun i hi => by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := i.castSucc) (y := j.castSucc)
      fun e => hi (Fin.castSucc_inj.1 e)
    show b j.castSucc + _ < b i.castSucc
    rw [hbj, ← hk]
    simp only [b, Fin.insertNth_apply_succAbove]
    fin_cases k <;> simp <;> linarith
  obtain ⟨e1, e2⟩ := height_ground_of_isNear hn (by rw [hbj]; linarith)
  have hm : w.2.2 / 4 ≤ 1 / 200 := by linarith
  simp only [pillowCell, e1, e2, nearHeight, nearGround, hbj, footWeight_eq_zero hm,
    footShift_eq hm, zero_mul, add_zero]
  fin_cases j <;> refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    simp [planePoint, face, b, insertNth_eq] <;> ring

/-- The affine chart across the barycentre of a face through the last vertex. -/
def footSew (up : Bool) (j : Fin 3) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((planePoint (face (j.castSucc.insertNth 0
      ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]))).1,
    (planePoint (face (j.castSucc.insertNth 0
      ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]))).2,
    outward up * thin * (w.2.2 / 4))

theorem spaceSew_foot (up : Bool) (j : Fin 3) :
    split.spaceSew (layer (!up), j.castSucc) (layer up, j.castSucc) =ᶠ[𝓝 0] footSew up j := by
  filter_upwards [inward_eventually_mem j.castSucc,
    ((show Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) by fun_prop).tendsto' 0 0
      (by simp)).eventually (inward_eventually_mem j.castSucc)] with w h h'
  show ((if w.2.2 ≤ 0 then _ else _ : space) : ℝ × ℝ × ℝ) = _
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', -, -, -⟩ := h'
  rcases le_or_gt w.2.2 0 with hw | hw
  · rw [if_pos hw]
    refine (spaceChart_split _ (h1' (by simpa using hw))).trans ?_
    rw [splitCell_layer]
    refine (pillowCell_inward_foot (!up) (w := (w.1, w.2.1, -w.2.2)) (by simpa using hw) h2 h3
      (by simpa using h4)).trans ?_
    cases up <;> simp [footSew, outward] <;> ring
  · rw [if_neg (not_le.2 hw)]
    refine (spaceChart_split _ (h1 hw.le)).trans ?_
    rw [splitCell_layer]
    exact pillowCell_inward_foot up hw.le h2 h3 h4

/-- The affine chart at the barycentre of the face of the base in question. -/
def seamPoint (up : Bool) (w : ℝ × ℝ × ℝ) (z : ℝ) : ℝ × ℝ × ℝ :=
  ((planePoint ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]).1,
    (planePoint ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1]).2,
    outward up * thin * ((2 / 3 - w.2.1) / 2) + thin * z)

theorem pillowCell_inward_top (up : Bool) {w : ℝ × ℝ × ℝ} (hu : |w.1| < 1 / 100)
    (hv : |w.2.1| < 1 / 100) (hw : |w.2.2| < 1 / 1000) :
    pillowCell up (bary (inward 3 w.1 w.2.1 w.2.2)) =
      seamPoint up w (-(outward up * w.2.2 / 12)) := by
  rw [abs_lt] at hu hv hw
  rw [bary_inward]
  set b : Fin 4 → ℝ := Fin.insertNth (α := fun _ => ℝ) (3 : Fin 4) (w.2.2 / 4)
    fun i => ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1] i - w.2.2 / 12
  have hb0 : b 0 = 1 / 3 + w.1 - w.2.2 / 12 := by simp [b, insertNth_eq]
  have hb1 : b 1 = 1 / 3 + w.2.1 - w.2.2 / 12 := by simp [b, insertNth_eq]
  have hb2 : b 2 = 1 / 3 - w.1 - w.2.1 - w.2.2 / 12 := by
    simp [b, insertNth_eq]
  have hn : IsNear 0 b := Or.inl (by
    simp only [least, face, Function.comp_apply]
    refine lt_min ?_ (lt_min ?_ ?_) <;> simp [hb0, hb1, hb2] <;> linarith)
  obtain ⟨e1, e2⟩ := height_ground_of_isNear hn (by simp [hb0]; linarith)
  have h0 : 1 / 100 ≤ b (Fin.castSucc (0 : Fin 3)) := by simp [hb0]; linarith
  simp only [pillowCell, e1, e2, nearHeight, nearGround, footWeight_eq_one h0,
    footShift_eq_zero h0, Pi.single_zero, sub_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [seamPoint, planePoint, face, hb0, hb1, hb2] <;> (try cases up) <;>
      (try simp [outward]) <;> ring

theorem baseCell_inward_top (up : Bool) {w : ℝ × ℝ × ℝ} (hu : |w.1| < 1 / 100)
    (hv : |w.2.1| < 1 / 100) (hw : |w.2.2| < 1 / 1000) :
    baseCell up (bary (inward 1 w.1 w.2.1 w.2.2)) = seamPoint up w (-(w.2.2 / 12)) := by
  rw [abs_lt] at hu hv hw
  rw [bary_inward]
  set b : Fin 4 → ℝ := Fin.insertNth (α := fun _ => ℝ) (1 : Fin 4) (w.2.2 / 4)
    fun i => ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1] i - w.2.2 / 12
  have hf : faceBelow b = ![1 / 3 + w.1, 1 / 3 + w.2.1, 1 / 3 - w.1 - w.2.1, 0] := by
    funext i
    fin_cases i <;>
      simp [faceBelow, b, insertNth_eq] <;> ring
  have hn : IsNear 0 (faceBelow b) := Or.inl (by
    simp only [least, face, Function.comp_apply, hf]
    refine lt_min ?_ (lt_min ?_ ?_) <;> simp <;> linarith)
  obtain ⟨e1, e2⟩ := height_ground_of_isNear hn (by rw [hf]; simp; linarith)
  have h0 : 1 / 100 ≤ faceBelow b (Fin.castSucc (0 : Fin 3)) := by rw [hf]; simp; linarith
  have h1 : b 1 = w.2.2 / 4 := by simp [b]
  simp only [baseCell, e1, e2, nearHeight, nearGround, footWeight_eq_one h0,
    footShift_eq_zero h0, Pi.single_zero, sub_zero]
  have hg : faceBelow b (Fin.castSucc 0) +
      1 * ((faceBelow b 0 + faceBelow b 2) / 2 - faceBelow b (Fin.castSucc 0)) =
        (2 / 3 - w.2.1) / 2 := by
    rw [hf]
    simp
    ring
  rw [hg, h1, lift_of_ge up (by linarith) (by linarith)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [seamPoint, planePoint, face, hf] <;> ring

theorem spaceSew_seam (lo : Bool) :
    split.spaceSew (seamFace lo) (seamFace (!lo)) =ᶠ[𝓝 0]
      fun w => seamPoint false w ((if lo then 1 else -1) * w.2.2 / 12) := by
  filter_upwards [inward_eventually_mem 1, inward_eventually_mem 3,
    ((show Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) by fun_prop).tendsto' 0 0
      (by simp)).eventually ((inward_eventually_mem 1).and (inward_eventually_mem 3))]
    with w h h' h''
  show ((if w.2.2 ≤ 0 then _ else _ : space) : ℝ × ℝ × ℝ) = _
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n4 : |-w.2.2| < 1 / 1000 := by simpa using h4
  rcases le_or_gt w.2.2 0 with hw | hw
  · rw [if_pos hw]
    cases lo
    · refine (spaceChart_split _ (h''.2.1 (by simpa using hw))).trans
        ((pillowCell_inward_top false (w := (w.1, w.2.1, -w.2.2)) h2 h3 n4).trans ?_)
      simp [seamPoint, outward]
      ring
    · refine (spaceChart_split _ (h''.1.1 (by simpa using hw))).trans
        ((baseCell_inward_top false (w := (w.1, w.2.1, -w.2.2)) h2 h3 n4).trans ?_)
      simp [seamPoint]
      ring
  · rw [if_neg (not_le.2 hw)]
    cases lo
    · refine (spaceChart_split _ (h1 hw.le)).trans ((baseCell_inward_top false h2 h3 h4).trans ?_)
      simp [seamPoint]
      ring
    · refine (spaceChart_split _ (h'.1 hw.le)).trans
        ((pillowCell_inward_top false h2 h3 h4).trans ?_)
      simp [seamPoint, outward]
      ring

theorem contDiff_footSew (up : Bool) (j : Fin 3) : ContDiff ℝ ∞ (footSew up j) := by
  show ContDiff ℝ ∞ fun w => footSew up j w
  fin_cases j <;>
    simp [footSew, planePoint, face, insertNth_eq] <;> fun_prop

theorem det_footSew (up : Bool) (j : Fin 3) :
    det3 (fderiv ℝ (footSew up j) 0 (1, 0, 0)) (fderiv ℝ (footSew up j) 0 (0, 1, 0))
      (fderiv ℝ (footSew up j) 0 (0, 0, 1)) ≠ 0 := by
  have hd : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (footSew up j) 0 v =
      footSew up j v - footSew up j 0 := fun v => by
    have h := ((contDiff_footSew up j).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    rw [one_smul] at h
    refine h.unique ?_
    have e : (footSew up j ∘ fun t : ℝ => id t • v) = fun t : ℝ =>
        t • (footSew up j v - footSew up j 0) + footSew up j 0 := by
      funext t
      fin_cases j <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [footSew, planePoint, face, insertNth_eq] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (footSew up j v - footSew up j 0)).add_const
      (footSew up j 0)
  rw [hd, hd, hd]
  cases up <;> fin_cases j <;>
    simp [det3, footSew, planePoint, face, outward, thin, insertNth_eq] <;> norm_num

theorem det_seam (k : ℝ) (hk : k ≠ 0) :
    det3 (fderiv ℝ (fun w => seamPoint false w (k * w.2.2 / 12)) 0 (1, 0, 0))
      (fderiv ℝ (fun w => seamPoint false w (k * w.2.2 / 12)) 0 (0, 1, 0))
      (fderiv ℝ (fun w => seamPoint false w (k * w.2.2 / 12)) 0 (0, 0, 1)) ≠ 0 := by
  set f := fun w : ℝ × ℝ × ℝ => seamPoint false w (k * w.2.2 / 12) with hf
  have hc : ContDiff ℝ ∞ f := by
    simp only [hf, seamPoint, planePoint]
    simp
    fun_prop
  have hd : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ f 0 v = f v - f 0 := fun v => by
    have h := (hc.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    rw [one_smul] at h
    refine h.unique ?_
    have e : (f ∘ fun t : ℝ => id t • v) = fun t : ℝ => t • (f v - f 0) + f 0 := by
      funext t
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hf, seamPoint, planePoint] <;> ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f v - f 0)).add_const (f 0)
  rw [hd, hd, hd]
  simp [det3, hf, seamPoint, planePoint, outward, thin]
  intro h
  exact hk (by linarith)

theorem splitMate_cases {a b : Fin 3 × Fin 4} (h : splitMate a = some b) :
    (∃ lo, a = seamFace lo ∧ b = seamFace (!lo)) ∨
    ∃ (up : Bool) (j : Fin 3), a = (layer (!up), j.castSucc) ∧ b = (layer up, j.castSucc) := by
  revert h a b
  decide

/-- **The second system is regular inside.** -/
theorem isInnerRegular_split : split.IsInnerRegular where
  smooth_chart t p hp := by
    obtain ⟨hpo, -⟩ := piece_subset hp
    obtain ⟨j, hj, -⟩ := exists_isNear hp
    fin_cases t
    · filter_upwards [((split_eventuallyEq 0 hpo).trans
        (base_eventuallyEq false (least_faceBelow_gt hp))).eventuallyEq_nhds,
        eventually_nearBase_gap hp] with q hq hg
      exact (contDiffAt_nearBase false hg).congr_of_eventuallyEq hq
    · exact ((split_eventuallyEq 1 hpo).trans (pillow_eventuallyEq false hpo hj))
        |>.eventuallyEq_nhds.mono fun q hq =>
          (contDiff_nearCell false j).contDiffAt.congr_of_eventuallyEq hq
    · exact ((split_eventuallyEq 2 hpo).trans (pillow_eventuallyEq true hpo hj))
        |>.eventuallyEq_nhds.mono fun q hq =>
          (contDiff_nearCell true j).contDiffAt.congr_of_eventuallyEq hq
  det_chart t p hp := by
    obtain ⟨hpo, -⟩ := piece_subset hp
    obtain ⟨j, hj, hj'⟩ := exists_isNear hp
    rw [(split_eventuallyEq t hpo).fderiv_eq]
    obtain rfl | rfl | rfl : t = (0 : Fin 3) ∨ t = (1 : Fin 3) ∨ t = (2 : Fin 3) :=
      (by decide : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2) t
    · have e : (fun q => splitCell 0 (bary q)) =ᶠ[𝓝 p] nearBase false :=
        base_eventuallyEq false (least_faceBelow_gt hp)
      rw [e.fderiv_eq]
      simpa [split] using det_nearBase false (nearBase_gap hp)
    · have e : (fun q => splitCell 1 (bary q)) =ᶠ[𝓝 p] nearCell false j :=
        pillow_eventuallyEq false hpo hj
      rw [e.fderiv_eq]
      simpa [split, outward] using det_nearCell false (hpo _).le hj'
    · have e : (fun q => splitCell 2 (bary q)) =ᶠ[𝓝 p] nearCell true j :=
        pillow_eventuallyEq true hpo hj
      rw [e.fderiv_eq]
      simpa [split, outward] using det_nearCell true (hpo _).le hj'
  smooth_sew a b h := by
    rcases splitMate_cases h with ⟨lo, rfl, rfl⟩ | ⟨up, j, rfl, rfl⟩
    · have hc : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ =>
          seamPoint false w ((if lo then (1 : ℝ) else -1) * w.2.2 / 12) := by
        cases lo <;> simp [seamPoint, planePoint] <;> fun_prop
      exact (spaceSew_seam lo).eventuallyEq_nhds.mono fun q hq =>
        hc.contDiffAt.congr_of_eventuallyEq hq
    · exact (spaceSew_foot up j).eventuallyEq_nhds.mono fun q hq =>
        (contDiff_footSew up j).contDiffAt.congr_of_eventuallyEq hq
  det_sew a b h := by
    rcases splitMate_cases h with ⟨lo, rfl, rfl⟩ | ⟨up, j, rfl, rfl⟩
    · rw [(spaceSew_seam lo).fderiv_eq]
      exact det_seam _ (by cases lo <;> norm_num)
    · erw [(spaceSew_foot up j).fderiv_eq]
      exact det_footSew up j

/-- The free face of the second system that corresponds to a face of the first. -/
def freeFace (k : Fin 4) : Fin 3 × Fin 4 :=
  if k = 1 then (2, 3) else (0, k)

/-- **The free faces of the two systems have the same germs.** -/
theorem germ_free (k : Fin 4) : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    plain.spaceChart (0 : Fin 1) (inward k w.1 w.2.1 w.2.2) =
      split.spaceChart (freeFace k).1 (inward (freeFace k).2 w.1 w.2.1 w.2.2) := by
  filter_upwards [inward_eventually_mem k, inward_eventually_mem (freeFace k).2] with w h h' hw
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [spaceChart_plain _ (h1 hw), spaceChart_split _ (h'.1 hw)]
  by_cases hk : k = 1
  · subst hk
    show baseCell true _ = pillowCell true (bary (inward 3 w.1 w.2.1 w.2.2))
    rw [baseCell_inward_top true h2 h3 h4, pillowCell_inward_top true h2 h3 h4]
    simp [outward]
  · rw [show freeFace k = ((0 : Fin 3), k) from if_neg hk]
    show baseCell true _ = baseCell false _
    have hm := h1 hw
    rw [abs_lt] at h2 h3 h4
    have e1 : 3 / 10 ≤ bary (inward k w.1 w.2.1 w.2.2) 1 := by
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
      rw [bary_inward, ← hi, Fin.insertNth_apply_succAbove]
      fin_cases i <;> simp <;> linarith
    have ht := faceBelow_mem hm
    have hg : 0 < height (faceBelow (bary (inward k w.1 w.2.1 w.2.2))) :=
      height_pos ht (by linarith [third_le_least hm])
    have hle : height (faceBelow (bary (inward k w.1 w.2.1 w.2.2))) ≤ 1 / 2 + 1 / 2 := by
      obtain ⟨i, hi⟩ := exists_eq_least (face (faceBelow (bary (inward k w.1 w.2.1 w.2.2))))
      have hs := ht.2
      simp only [Fin.sum_univ_four] at hs
      have hw' := footWeight_mem (least (face (faceBelow (bary (inward k w.1 w.2.1 w.2.2)))))
      simp only [height, Flatten.level, excess, face, Function.comp_apply]
      set m := least (faceBelow (bary (inward k w.1 w.2.1 w.2.2)) ∘ Fin.castSucc)
      have m0 := least_face_nonneg ht
      have c0 := least_le (faceBelow (bary (inward k w.1 w.2.1 w.2.2)) ∘ Fin.castSucc) 0
      have c1 := least_le (faceBelow (bary (inward k w.1 w.2.1 w.2.2)) ∘ Fin.castSucc) 1
      have c2 := least_le (faceBelow (bary (inward k w.1 w.2.1 w.2.2)) ∘ Fin.castSucc) 2
      simp only [face, Function.comp_apply, Fin.castSucc_zero, Fin.castSucc_one,
        Fin.reduceCastSucc] at *
      nlinarith [ht.1 0, ht.1 1, ht.1 2, ht.1 3, hw'.1, hw'.2]
    simp only [baseCell]
    rw [lift_of_le true hg (by linarith), lift_of_le false hg (by linarith)]

end Pillow

end DefectTQFT

end
