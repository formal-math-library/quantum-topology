/-
The closing of a pairing surface: a coupon beyond the disc, legs from the marks and a hook
through each hole.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.ClosingChart
import Canon.Homfly.GraphBasis.Proofs.Pairing.Fans
import Canon.Homfly.GraphBasis.Proofs.Pairing.Rows
import Canon.Homfly.GraphBasis.Proofs.Pairing.Surface
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The closing of the pairing

The curves of the closing lie in a box of space above a surface that is the upper sheet near the
marks and falls deep below the holes and beyond the disc.  The sheared cube over this box carries
a drawing onto them, so they are a closing of weight zero.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.closingRead`: space read in the sheared cube.
* `SkeinStructure.GraphBasis.Pairing.upperDiagram`: the drawing.
* `SkeinStructure.GraphBasis.Pairing.upperClosing`: the closing.

## Main results

* `SkeinStructure.GraphBasis.Pairing.closingShear_upperDiagram`: the drawing read in space.
-/

open scoped ContDiff Topology
open RibbonGraphB Set Filter CategoryTheory MonoidalCategory
open DGGPR.Spanning (legPlace legPlace_mem_Ioo rowObj endColour)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable (G n : ℕ)

/-! ### The sheared cube -/

/-- The corner of the box of the closing. -/
def closingOrigin : ℝ × ℝ := (-1, -1)

/-- The sides of the box of the closing. -/
def closingScale : ℝ × ℝ := (3 * G + 4, 4 * G + 6)

/-- The height of the box of the closing. -/
def closingSpeed : ℝ := 2 * upperLevel G + 20

/-- How far the bottom of the box is above the sheet over a point of the plane. -/
def closingDrop (p : ℝ × ℝ) : ℝ :=
  -(4 * smoothStep 1 2 p.1 +
    (p.2 + 4) * smoothStep (upperLevel G / 4) (upperLevel G / 2) p.2)

/-- The same over a point of the square. -/
def closingLift (q : ℝ × ℝ) : ℝ :=
  closingDrop G (Model.fillingPlace closingOrigin (closingScale G) q)

/-- A point of space read in the sheared cube. -/
def closingRead (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1 + 1) / (3 * G + 4), (p.2.1 + 1) / (4 * G + 6),
    (p.2.2 - sheetHeight G - closingDrop G (p.1, p.2.1)) / closingSpeed G)

/-- The height of the box of the closing is positive. -/
theorem closingSpeed_pos : 0 < closingSpeed G := by
  unfold closingSpeed
  linarith [upperLevel_pos G]

/-- The bottom of the box is smooth. -/
theorem contDiff_closingDrop : ContDiff ℝ ∞ (closingDrop G) := by
  have h1 := contDiff_smoothStep 1 2
  have h2 := contDiff_smoothStep (upperLevel G / 4) (upperLevel G / 2)
  unfold closingDrop
  fun_prop

/-- The bottom of the box over the square is smooth. -/
theorem contDiff_closingLift : ContDiff ℝ ∞ (closingLift G) := by
  refine (contDiff_closingDrop G).comp ?_
  unfold Model.fillingPlace
  fun_prop

/-- Reading in the sheared cube is smooth. -/
theorem contDiff_closingRead : ContDiff ℝ ∞ (closingRead G) := by
  have h := contDiff_closingDrop G
  unfold closingRead
  fun_prop

/-- Placing a point read in the sheared cube gives it back. -/
theorem closingShear_closingRead (p : ℝ × ℝ × ℝ) :
    closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G)
      (closingRead G p) = p := by
  have hc := (closingSpeed_pos G).ne'
  have hx : (3 * (G : ℝ) + 4) ≠ 0 := by positivity
  have hy : (4 * (G : ℝ) + 6) ≠ 0 := by positivity
  simp [closingShear, closingLift, Model.fillingPlace, closingRead, closingOrigin, closingScale,
    mul_div_cancel₀, hc, hx, hy]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- Reading in the sheared cube is injective. -/
theorem injective_closingRead : Function.Injective (closingRead G) :=
  Function.LeftInverse.injective (closingShear_closingRead G)

/-- The derivative of the placing undoes that of the reading. -/
theorem fderiv_closingShear_fderiv_closingRead (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G))
      (closingRead G p) (fderiv ℝ (closingRead G) p v) = v := by
  have h := fderiv_comp p
    ((contDiff_closingShear (contDiff_closingLift G)).differentiable (by simp)
      (closingRead G p) : DifferentiableAt ℝ
        (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G)) _)
    ((contDiff_closingRead G).differentiable (by simp) p)
  rw [funext (closingShear_closingRead G) (f := closingShear G closingOrigin (closingScale G)
    (closingSpeed G) (closingLift G) ∘ closingRead G) (g := fun q => q), fderiv_fun_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The derivative of reading in the sheared cube. -/
theorem fderiv_closingRead_apply (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (closingRead G) p v =
      (v.1 / (3 * G + 4), v.2.1 / (4 * G + 6),
        (v.2.2 - fderiv ℝ (closingDrop G) (p.1, p.2.1) (v.1, v.2.1)) / closingSpeed G) := by
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => closingDrop G (q.1, q.2.1))
      ((fderiv ℝ (closingDrop G) (P p)).comp P) p :=
    (((contDiff_closingDrop G).differentiable (by simp) _).hasFDerivAt).comp p P.hasFDerivAt
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const 1 |>.mul_const
      (3 * (G : ℝ) + 4)⁻¹).prodMk
    ((((hasFDerivAt_fst (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).add_const 1
      |>.mul_const (4 * (G : ℝ) + 6)⁻¹).prodMk
    (((((hasFDerivAt_snd (𝕜 := ℝ)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const
      (sheetHeight G)).sub hd).mul_const (closingSpeed G)⁻¹))
  have e : closingRead G = _ := funext fun q => rfl
  rw [(h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_) : HasFDerivAt (closingRead G) _ p
    ).fderiv]
  · simp [P, div_eq_inv_mul]
  · simp [closingRead, div_eq_mul_inv]

/-- Reading in the sheared cube keeps the orientation. -/
theorem det3_fderiv_closingRead_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (closingRead G) p (1, 0, 0)) (fderiv ℝ (closingRead G) p (0, 1, 0))
      (fderiv ℝ (closingRead G) p (0, 0, 1)) := by
  simp only [fderiv_closingRead_apply]
  have hc := closingSpeed_pos G
  simp [det3, Prod.mk_zero_zero]
  positivity

/-- Its derivative is injective. -/
theorem injective_fderiv_closingRead (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (closingRead G) p) :=
  Function.LeftInverse.injective (fderiv_closingShear_fderiv_closingRead G p)

/-- Above the line of the marks the bottom of the box is not above the sheet. -/
theorem closingDrop_nonpos {p : ℝ × ℝ} (hp : 0 ≤ p.2) : closingDrop G p ≤ 0 := by
  have h1 := smoothStep_nonneg 1 2 p.1
  have h2 := smoothStep_nonneg (upperLevel G / 4) (upperLevel G / 2) p.2
  unfold closingDrop
  nlinarith

/-- Over the holes and beyond the disc the bottom of the box is deep below. -/
theorem closingDrop_le_neg_four {p : ℝ × ℝ} (hp : 0 ≤ p.2)
    (h : 2 ≤ p.1 ∨ upperLevel G / 2 ≤ p.2) : closingDrop G p ≤ -4 := by
  have hY := upperLevel_pos G
  have h1 := smoothStep_nonneg 1 2 p.1
  have h2 := smoothStep_nonneg (upperLevel G / 4) (upperLevel G / 2) p.2
  rcases h with h | h
  · simp only [closingDrop, smoothStep_of_ge one_lt_two h]
    nlinarith
  · simp only [closingDrop,
      smoothStep_of_ge (show upperLevel G / 4 < upperLevel G / 2 by linarith) h]
    linarith

/-- The bottom of the box is bounded below. -/
theorem le_closingDrop {p : ℝ × ℝ} (hp : 0 ≤ p.2) (hp' : p.2 ≤ upperLevel G + 1 / 10) :
    -(upperLevel G + 9) ≤ closingDrop G p := by
  have h1 := smoothStep_le_one 1 2 p.1
  have h2 := smoothStep_le_one (upperLevel G / 4) (upperLevel G / 2) p.2
  have h3 := smoothStep_nonneg (upperLevel G / 4) (upperLevel G / 2) p.2
  unfold closingDrop
  nlinarith

/-- A point of the box is read in the open cube. -/
theorem closingRead_mem_openCube {p : ℝ × ℝ × ℝ} (hx : p.1 ∈ Ioo (-1 : ℝ) (3 * G + 3))
    (hy : p.2.1 ∈ Icc 0 (upperLevel G + 1 / 10)) (hz : p.2.2 ≤ 2)
    (hS : closingDrop G (p.1, p.2.1) < p.2.2 - sheetHeight G) :
    closingRead G p ∈ openCube := by
  have hY := le_closingDrop G (p := (p.1, p.2.1)) hy.1 hy.2
  have hc := closingSpeed_pos G
  have hH := sheetHeight_pos G
  have hy' := hy.2
  simp only [upperLevel] at hy'
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [closingRead]
  · exact div_pos (by linarith [hx.1]) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith [hx.2]
  · exact div_pos (by linarith [hy.1]) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith
  · exact div_pos (by linarith) hc
  · rw [div_lt_one hc]
    simp only [closingSpeed]
    linarith [upperLevel_pos G, hy.2]

/-! ### The curves in the box -/

/-- The sides of the legs are in the box of the closing. -/
theorem legSide_mem_box {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    legSide G n F i ∈ Ioo (-1 : ℝ) (3 * G + 3) := by
  obtain ⟨m0, m1⟩ := markPlace_mem n i
  obtain ⟨p0, p1⟩ := portPlace_mem G _ (rowPort G n i)
  have hR := (couponRight_mem G).2
  have hG := Nat.cast_nonneg (α := ℝ) G
  constructor <;> simp only [legSide] <;> nlinarith [hF.1, hF.2]

/-- The sides of the hooks are in the box of the closing. -/
theorem hookSide_mem_box {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) (j : Fin G) (e : Bool) :
    hookSide G n F j e ∈ Ioo (-1 : ℝ) (3 * G + 3) := by
  obtain ⟨p0, p1⟩ := portPlace_mem G _ (footPort G n j e)
  have hR := (couponRight_mem G).2
  have hj : (j : ℝ) + 1 ≤ G := by exact_mod_cast j.2
  have hj0 := Nat.cast_nonneg (α := ℝ) (j : ℕ)
  have hm : centre j + (if e then 1 / 3 else -(1 / 4)) ∈ Ioo (0 : ℝ) (3 * G + 1) := by
    constructor <;> cases e <;> simp only [centre, Bool.false_eq_true, if_false, if_true] <;>
      linarith
  constructor <;> simp only [hookSide] <;> nlinarith [hF.1, hF.2, hm.1, hm.2]

/-- The abscissa along a hook is in the box. -/
theorem hook_fst_mem_box (j : Fin G) (s : ℝ) :
    (hook G n j s).1 ∈ Ioo (-1 : ℝ) (3 * G + 3) := by
  obtain ⟨h0, h1⟩ := hook_fst_mem G n j s
  exact ⟨(hookSide_mem_box G n (upperFan_mem G _) j false).1.trans_le h0,
    h1.trans_lt (hookSide_mem_box G n (upperFan_mem G _) j true).2⟩

/-- After its start a leg is read in the open cube. -/
theorem upperLeg_mem_cube (i : Fin n) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    closingRead G (upperLeg G n i s) ∈ openCube := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hy := upperLegOrdinate_mem G hs'
  refine closingRead_mem_openCube G ?_ ⟨hy.1, hy.2.trans (by linarith)⟩
    (upperLegDepth_mem G hs').2 ?_
  · rw [upperLeg_fst]; exact legSide_mem_box G n (upperFan_mem G _) i
  · show closingDrop G (_, upperLegOrdinate G s) < upperLegDepth G s - sheetHeight G
    rcases le_or_gt s (3 / 4) with h | h
    · rw [upperLegDepth_of_le G h]
      refine (closingDrop_nonpos G hy.1).trans_lt ?_
      nlinarith [sheetHeight_pos G, hs.1]
    · refine (closingDrop_le_neg_four G hy.1 (Or.inr ?_)).trans_lt ?_
      · show upperLevel G / 2 ≤ upperLegOrdinate G s
        rw [upperLegOrdinate_of_ge G (by linarith)]
        nlinarith [upperLevel_pos G]
      · linarith [(upperLegDepth_mem G hs').1, sheetHeight_le_one G]

/-- A hook is read in the open cube. -/
theorem hook_mem_cube (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    closingRead G (hook G n j s) ∈ openCube := by
  have hy := hookOrdinate_mem G j hs
  obtain ⟨hz0, hz1⟩ := abs_le.1 (abs_hookDepth_le G j s)
  refine closingRead_mem_openCube G (hook_fst_mem_box G n j s) ⟨hy.1, hy.2.trans (by linarith)⟩
    hz1 ?_
  show closingDrop G ((hook G n j s).1, hookOrdinate G j s) < hookDepth G j s - sheetHeight G
  refine (closingDrop_le_neg_four G hy.1 ?_).trans_lt (by linarith [sheetHeight_le_one G])
  rcases le_or_gt (upperLevel G / 2) (hookOrdinate G j s) with h | h
  · exact Or.inr h
  · refine Or.inl (le_trans ?_ (hook_fst_mem G n j s).1)
    rw [upperFan_of_le G (by linarith [upperLevel_pos G])]
    simp only [hookSide, Bool.false_eq_true, if_false, sub_zero, one_mul, zero_mul, add_zero]
    linarith [three_le_centre j]

/-- The upper coupon is read in the open cube. -/
theorem upperSquare_mem_cube {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    closingRead G (upperSquare G q) ∈ openCube := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  have hR := couponRight_mem G
  have hY := upperLevel_pos G
  refine closingRead_mem_openCube G ⟨?_, ?_⟩ ⟨?_, ?_⟩ zero_le_two ?_ <;>
    simp only [upperSquare]
  · nlinarith
  · nlinarith
  · linarith
  · linarith
  · refine (closingDrop_le_neg_four G (by positivity)
      (Or.inr (by linarith))).trans_lt ?_
    linarith [sheetHeight_le_one G]

/-! ### Vectors at the bases -/

/-- The upper coupon is an affine square. -/
theorem hasFDerivAt_upperSquare (q : ℝ × ℝ) :
    HasFDerivAt (upperSquare G)
      (((couponRight G + 3 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))) q := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul_const (couponRight G + 3 / 4) |>.const_add
    (-(3 / 4) : ℝ)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const (1 / 10 : ℝ)).const_add
    (upperLevel G)
  refine (h1.prodMk (h2.prodMk (hasFDerivAt_const (0 : ℝ) q))).congr_of_eventuallyEq
    (Eventually.of_forall fun p => ?_)
  simp [upperSquare, div_eq_mul_inv]

/-- The derivative of the upper coupon. -/
theorem fderiv_upperSquare (q v : ℝ × ℝ) :
    fderiv ℝ (upperSquare G) q v = ((couponRight G + 3 / 4) * v.1, v.2 / 10, 0) := by
  rw [(hasFDerivAt_upperSquare G q).fderiv]
  simp [div_eq_inv_mul]

/-- The chain rule for the upper coupon read in the cube. -/
theorem fderiv_read_upperSquare (q v : ℝ × ℝ) :
    fderiv ℝ (fun p => closingRead G (upperSquare G p)) q v =
      fderiv ℝ (closingRead G) (upperSquare G q) (fderiv ℝ (upperSquare G) q v) :=
  DFunLike.congr_fun (fderiv_comp q ((contDiff_closingRead G).differentiable (by simp) _)
    (hasFDerivAt_upperSquare G q).differentiableAt) v

/-- Near the upper coupon the bottom of the box falls with slope one. -/
theorem fderiv_closingDrop_upper {p : ℝ × ℝ} (hp : upperLevel G / 2 < p.2) (r : ℝ) :
    fderiv ℝ (closingDrop G) p (0, r) = -r := by
  have hY := upperLevel_pos G
  have hl : HasFDerivAt (fun q : ℝ × ℝ => -(4 * smoothStep 1 2 q.1 + (q.2 + 4)))
      (-((4 : ℝ) • (fderiv ℝ (smoothStep 1 2) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((((((contDiff_smoothStep 1 2).differentiable (by simp) p.1).hasFDerivAt).comp p
      hasFDerivAt_fst).const_mul 4).add (hasFDerivAt_snd.add_const 4)).neg
  have e : closingDrop G =ᶠ[𝓝 p] fun q : ℝ × ℝ => -(4 * smoothStep 1 2 q.1 + (q.2 + 4)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually (Ioi_mem_nhds hp)] with q hq
    simp [closingDrop, smoothStep_of_ge (show upperLevel G / 4 < upperLevel G / 2 by linarith)
      (le_of_lt hq)]
  rw [e.fderiv_eq, hl.fderiv]
  simp

/-- The strands end on the coupon straight from below. -/
theorem deriv_upperLeg_one (i : Fin n) :
    ∃ a b : ℝ, 0 < b ∧ deriv (upperLeg G n i) 1 = (a, b, 0) := by
  refine ⟨_, upperLevel G, upperLevel_pos G, Prod.ext rfl ?_⟩
  rw [deriv_upperLeg_snd, deriv_upperLegOrdinate_of_gt G (by norm_num)]
  have e : upperLegDepth G =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num)] with t ht
    simp [upperLegDepth, smoothStep_of_ge (show (3 / 4 : ℝ) < 7 / 8 by norm_num) (le_of_lt ht)]
  rw [e.deriv_eq, deriv_const]

/-- A hook comes to the upper coupon straight from below, in its plane. -/
theorem deriv_hook_level (j : Fin G) (e : Bool) :
    ∃ a b : ℝ, 0 < b ∧ -outward e • deriv (hook G n j) (level e) = (a, -b, 0) := by
  have hY : (0 : ℝ) < upperLevel G - stagger G j := by
    linarith [four_le_upperLevel G, (stagger_mem G j).2]
  have hd := ((contDiff_hook G n j).differentiable (by simp) (level e)).hasDerivAt
  have h2 : (deriv (hook G n j) (level e)).2.1 =
      (upperLevel G - stagger G j) * (4 * (2 * level e - 1)) :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt (level e) hd :).unique (hasDerivAt_hookOrdinate G j _) :)
  have h3 : (deriv (hook G n j) (level e)).2.2 = 0 := by
    have hz : HasDerivAt (hookDepth G j) (deriv (hook G n j) (level e)).2.2 (level e) :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        ).hasFDerivAt.comp_hasDerivAt (level e) hd :)
    have hc : Continuous (hookOrdinate G j) := by unfold hookOrdinate; fun_prop
    have hl : 7 / 8 * upperLevel G < hookOrdinate G j (level e) := by
      have : hookOrdinate G j (level e) = upperLevel G := by
        cases e <;> norm_num [hookOrdinate, level]
      linarith [upperLevel_pos G]
    have ev : hookDepth G j =ᶠ[𝓝 (level e)] fun _ => 0 := by
      filter_upwards [(hc.tendsto _).eventually (Ioi_mem_nhds hl)] with t ht
      rw [hookDepth, smoothStep_of_ge (by linarith [upperLevel_pos G]) (le_of_lt ht)]
      simp
    rw [← hz.deriv, ev.deriv_eq, deriv_const]
  refine ⟨(-outward e • deriv (hook G n j) (level e)).1, 4 * (upperLevel G - stagger G j),
    by positivity, Prod.ext rfl (Prod.ext ?_ ?_)⟩
  · show -outward e * (deriv (hook G n j) (level e)).2.1 = _
    rw [h2]
    cases e <;> simp [outward, level] <;> ring
  · show -outward e * (deriv (hook G n j) (level e)).2.2 = _
    rw [h3, mul_zero]

/-- A curve that comes straight from below into the upper base is attached there. -/
theorem isLegAt_upperSquare {γ ν : ℝ → ℝ × ℝ × ℝ} {e : Bool} {x a b : ℝ} (hb : 0 < b)
    (hγ : Differentiable ℝ γ) (hx : γ (level e) = upperSquare G (x, 0))
    (hd : -outward e • deriv γ (level e) = (a, -b, 0)) (hν : 0 < (ν (level e)).2.2) :
    IsLegAt (fun s => closingRead G (γ s))
      (fun s => fderiv ℝ (closingRead G) (γ s) (ν s))
      (fun p => closingRead G (upperSquare G p)) e false x := by
  have hR : 0 < couponRight G + 3 / 4 := by linarith [(couponRight_mem G).1]
  have hx' : γ (level e) = upperSquare G (x, level false) := by rw [hx]; simp [level]
  refine ⟨congrArg (closingRead G) hx', ⟨a / (couponRight G + 3 / 4), 10 * b, by linarith, ?_⟩, ?_⟩
  · have hdc : deriv (fun s => closingRead G (γ s)) (level e) =
        fderiv ℝ (closingRead G) (γ (level e)) (deriv γ (level e)) :=
      (((contDiff_closingRead G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (level e) (hγ _).hasDerivAt).deriv
    rw [hdc, fderiv_read_upperSquare, fderiv_read_upperSquare, fderiv_upperSquare,
      fderiv_upperSquare, hx']
    simp only [← map_smul, ← map_add]
    rw [hd]
    refine congrArg _ ?_
    simp [outward, hR.ne']
    field_simp
  · dsimp only
    rw [fderiv_read_upperSquare, fderiv_read_upperSquare, hx', det3_map, fderiv_upperSquare,
      fderiv_upperSquare]
    refine mul_pos (det3_fderiv_closingRead_pos G _) ?_
    simp [det3]
    positivity

/-! ### The boundary -/

/-- The place in the square under a mark. -/
def markCubePlace (i : Fin n) : ℝ × ℝ :=
  ((markPlace n i + 1) / (3 * G + 4), 1 / (4 * G + 6))

/-- A leg starts on the bottom of the cube under its mark. -/
theorem closingRead_upperLeg_zero (i : Fin n) :
    closingRead G (upperLeg G n i 0) = ((markCubePlace G n i).1, (markCubePlace G n i).2, 0) := by
  rw [upperLeg_zero]
  have hx := (markPlace_mem n i).2
  have hY := upperLevel_pos G
  simp [closingRead, markCubePlace, closingDrop,
    smoothStep_of_le one_lt_two (show markPlace n i ≤ 1 by linarith),
    smoothStep_of_le (show upperLevel G / 4 < upperLevel G / 2 by linarith)
      (show (0 : ℝ) ≤ upperLevel G / 4 by linarith)]

variable {C : Type u}

/-- The bottom of the cube of the closing. -/
def upperBoundary (row : List (C × Bool)) : Boundary C where
  pts := range fun i : Fin row.length =>
    (markCubePlace G row.length i, ((0, -(1 / (4 * G + 6))) : ℝ × ℝ), row.get i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨h0, h1⟩ := markPlace_mem row.length i
    have hG := Nat.cast_nonneg (α := ℝ) G
    refine ⟨⟨div_pos (by linarith) (by positivity), ?_⟩, ?_, ?_⟩ <;> simp only [markCubePlace]
    · rw [div_lt_one (by positivity)]; linarith
    · positivity
    · rw [div_lt_one (by positivity)]; linarith
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h
    have := congrArg Prod.snd h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) G]
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have h1 : (markPlace row.length i + 1) / (3 * (G : ℝ) + 4) =
        (markPlace row.length j + 1) / (3 * G + 4) := congrArg Prod.fst h
    rw [div_left_inj' (by positivity), add_left_inj] at h1
    rw [(strictMono_markPlace _).injective h1]

/-! ### The drawing -/

/-- The ribbons of the closing and their coupon. -/
@[reducible] def upperGraph (row : List (C × Bool)) : RibbonGraphB where
  ribbons := row.length + G
  coupons := 1
  dir := Fin.addCases (fun i => (row.get i).2) fun _ => false
  annular _ := false
  legs _ top := if top then [] else legList (Fin.castAdd G) (Fin.natAdd row.length) true
  legs_nodup _ top := by
    cases top
    · exact nodup_legList (Fin.castAdd_injective _ _) (Fin.natAdd_injective _ _)
        fun i j h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
    · simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg _ _ _ _ h := by simp at h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (row : List (C × Bool)) (m : Fin G → C) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C)

/-- The colours of the bases of the coupon of the closing. -/
theorem baseColour_upperGraph (c : Fin (upperGraph G row).coupons) (top : Bool) :
    (upperGraph G row).baseColour (Fin.addCases (fun i => (row.get i).1) m) c top =
      if top then 𝟙_ C else rowObj (row ++ footEnds true m) := by
  cases top
  · refine congrArg RibbonGraphB.tensorList ?_
    exact map_legColour_legList _ _ _ _ true m (fun i => by simp) fun j => by simp
  · rfl

/-- The colours of the closing. -/
def upperColouring : (upperGraph G row).Colouring C where
  ribbon := Fin.addCases (fun i => (row.get i).1) m
  coupon c := eqToHom (baseColour_upperGraph G row m c false) ≫ ψ ≫
    eqToHom (baseColour_upperGraph G row m c true).symm

/-- The coupon of the closing is coloured by the given morphism. -/
theorem arrow_upperColouring (c : Fin (upperGraph G row).coupons) :
    Arrow.mk ((upperColouring G row m ψ).coupon c) = Arrow.mk ψ :=
  Arrow.ext (baseColour_upperGraph G row m c false) (baseColour_upperGraph G row m c true) (by
    simp [upperColouring])

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The free bases of the closing are the starts of the legs. -/
theorem isFree_upperGraph_iff (b : Fin (upperGraph G row).ribbons × Bool) :
    (upperGraph G row).IsFree b ↔ ∃ i, b = (Fin.castAdd G i, false) := by
  constructor
  · intro h
    have hb : b ∉ legList (Fin.castAdd G) (Fin.natAdd row.length) true := h.2 (0 : Fin 1) false
    obtain ⟨r, e⟩ := b
    induction r using Fin.addCases with
    | left i =>
      cases e
      · exact ⟨i, rfl⟩
      · exact absurd (mem_legList.2 (Or.inl ⟨i, rfl⟩)) hb
    | right j => exact absurd (mem_legList.2 (Or.inr ⟨j, rfl⟩)) hb
  · rintro ⟨i, rfl⟩
    refine ⟨rfl, fun c top hb => ?_⟩
    cases top
    · rcases mem_legList.1 (show _ ∈ legList (Fin.castAdd G) (Fin.natAdd row.length) true from hb)
        with ⟨k, hk⟩ | ⟨j, hj⟩
      · simp at hk
      · have := congrArg Fin.val hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    · simp at hb

/-- The curves of the closing in space. -/
def upperCurve : Fin (n + G) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases (upperLeg G n) (hook G n)

/-- Their normals, of unit size at the marks. -/
def upperNormal : Fin (n + G) → ℝ → ℝ × ℝ × ℝ :=
  Fin.addCases (fun _ s => (sheetHeight G)⁻¹ • upperLegNormal G s) fun _ _ => (0, 0, 1)

/-- The curves of the closing are smooth. -/
theorem contDiff_upperCurve (r : Fin (n + G)) : ContDiff ℝ ∞ (upperCurve G n r) := by
  induction r using Fin.addCases with
  | left i => simpa [upperCurve] using contDiff_upperLeg G n i
  | right j => simpa [upperCurve] using contDiff_hook G n j

/-- Their normals are smooth. -/
theorem contDiff_upperNormal (r : Fin (n + G)) : ContDiff ℝ ∞ (upperNormal G n r) := by
  induction r using Fin.addCases with
  | left i => simpa [upperNormal] using (contDiff_upperLegNormal G).const_smul (sheetHeight G)⁻¹
  | right j => simpa [upperNormal] using contDiff_const

/-- The curves are regular, transversally to their normals. -/
theorem linearIndependent_upper (r : Fin (n + G)) (s : ℝ) :
    LinearIndependent ℝ ![deriv (upperCurve G n r) s, upperNormal G n r s] := by
  induction r using Fin.addCases with
  | left i =>
    simp only [upperCurve, upperNormal, Fin.addCases_left]
    have hd := deriv_upperLeg_snd G n i s
    have hy := congrArg Prod.fst hd
    have hz := congrArg Prod.snd hd
    simp only at hy hz
    rw [LinearIndependent.pair_iff]
    intro a b h
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp [upperLegNormal, ← hy, ← hz] at e2 e3
    have hH := (sheetHeight_pos G).ne'
    have hne : (deriv (upperLeg G n i) s).2.1 ^ 2 + (deriv (upperLeg G n i) s).2.2 ^ 2 ≠ 0 := by
      rcases deriv_upperLeg_ne_zero G n i s with h | h <;> positivity
    have ha : a = 0 := by
      refine (mul_eq_zero.1 (show a * ((deriv (upperLeg G n i) s).2.1 ^ 2 +
        (deriv (upperLeg G n i) s).2.2 ^ 2) = 0 from ?_)).resolve_right hne
      linear_combination (deriv (upperLeg G n i) s).2.1 * e2 + (deriv (upperLeg G n i) s).2.2 * e3
    subst ha
    refine ⟨rfl, ?_⟩
    rcases deriv_upperLeg_ne_zero G n i s with h | h
    · simpa [hH, h] using e3
    · simpa [hH, h] using e2
  | right j =>
    simp only [upperCurve, upperNormal, Fin.addCases_right]
    rw [LinearIndependent.pair_iff]
    intro a b h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp at e1 e2 e3
    have ha : a = 0 := (deriv_hook_ne_zero G n j s).elim (fun hn => e1.resolve_right hn)
      fun hn => e2.resolve_right hn
    exact ⟨ha, by simpa [ha] using e3⟩

/-- The velocity of a curve read in the cube. -/
theorem deriv_closingRead_upperCurve (r : Fin (n + G)) (s : ℝ) :
    deriv (fun t => closingRead G (upperCurve G n r t)) s =
      fderiv ℝ (closingRead G) (upperCurve G n r s) (deriv (upperCurve G n r) s) :=
  (((contDiff_closingRead G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((contDiff_upperCurve G n r).differentiable (by simp) s).hasDerivAt).deriv

/-- **The drawing of the closing.** -/
def upperDiagram : Diagram (upperBoundary G row) (Boundary.empty : Boundary C) where
  graph := upperGraph G row
  colouring := upperColouring G row m ψ
  strand r s := closingRead G (upperCurve G row.length r s)
  framing r s := fderiv ℝ (closingRead G) (upperCurve G row.length r s)
    (upperNormal G row.length r s)
  plaque _ q := closingRead G (upperSquare G q)
  boundary_covered top a ha := by
    cases top
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(Fin.castAdd G i, false), (isFree_upperGraph_iff G row _).2 ⟨i, rfl⟩, ?_⟩
      simp [upperCurve, closingRead_upperLeg_zero, level]
    · exact ha.elim
  plaque_upward c q hq := by
    rw [fderiv_read_upperSquare, fderiv_upperSquare, fderiv_closingRead_apply]
    simp only [mul_zero]
    rw [fderiv_closingDrop_upper G (by
        simp only [upperSquare]; linarith [hq.2.1, upperLevel_pos G])]
    simp only [zero_sub, neg_neg]
    exact div_pos (by norm_num) (closingSpeed_pos G)
  strand_contDiff r := (contDiff_closingRead G).comp (contDiff_upperCurve G _ r)
  framing_contDiff r := (((contDiff_infty_iff_fderiv.1 (contDiff_closingRead G)).2).comp
    (contDiff_upperCurve G _ r)).clm_apply (contDiff_upperNormal G _ r)
  plaque_contDiff _ := (contDiff_closingRead G).comp (by unfold upperSquare; fun_prop)
  framing_independent r s _ := by
    rw [deriv_closingRead_upperCurve]
    have h := (linearIndependent_upper G row.length r s).map'
      (fderiv ℝ (closingRead G) (upperCurve G row.length r s)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_fderiv_closingRead G _))
    have e : ![fderiv ℝ (closingRead G) (upperCurve G row.length r s)
        (deriv (upperCurve G row.length r) s), fderiv ℝ (closingRead G)
          (upperCurve G row.length r s) (upperNormal G row.length r s)] =
        (fderiv ℝ (closingRead G) (upperCurve G row.length r s)).toLinearMap ∘
          ![deriv (upperCurve G row.length r) s, upperNormal G row.length r s] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact h
  plaque_immersion c q _ v w h := by
    rw [fderiv_read_upperSquare, fderiv_read_upperSquare] at h
    have h' := injective_fderiv_closingRead G _ h
    rw [fderiv_upperSquare, fderiv_upperSquare] at h'
    simp only [Prod.mk.injEq, and_true] at h'
    exact Prod.ext (mul_left_cancel₀ (by linarith [(couponRight_mem G).1]) h'.1)
      (by linarith [h'.2])
  annular_periodic r h := by simp at h
  strand_injective r r' s t hs ht h := by
    replace h := injective_closingRead G h
    induction r using Fin.addCases with
    | left i =>
      induction r' using Fin.addCases with
      | left i' =>
        simp only [upperCurve, Fin.addCases_left] at h
        obtain ⟨rfl, rfl⟩ := eq_of_upperLeg_eq G _ hs ht h
        exact ⟨rfl, Or.inl rfl⟩
      | right j =>
        simp only [upperCurve, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (upperLeg_ne_hook G _ i j s t)
    | right j =>
      induction r' using Fin.addCases with
      | left i' =>
        simp only [upperCurve, Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (upperLeg_ne_hook G _ i' j t s)
      | right j' =>
        simp only [upperCurve, Fin.addCases_right] at h
        obtain ⟨rfl, rfl⟩ := eq_of_hook_eq G _ h
        exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    have h' := injective_closingRead G h
    simp only [upperSquare, Prod.mk.injEq, add_right_inj, and_true] at h'
    exact Prod.ext (mul_right_cancel₀ (by linarith [(couponRight_mem G).1]) h'.1)
      (by linarith [h'.2])
  strand_plaque r c s q hs hq h := by
    have hy : (upperCurve G row.length r s).2.1 = upperLevel G + q.2 / 10 := by
      rw [injective_closingRead G h]; rfl
    induction r using Fin.addCases with
    | left i =>
      simp only [upperCurve, Fin.addCases_left] at hy
      change upperLegOrdinate G s = _ at hy
      have h1 : s = 1 := by
        by_contra hne
        have hlt : upperLegOrdinate G s < upperLevel G := by
          rw [upperLegOrdinate]
          refine mul_lt_of_lt_one_right (upperLevel_pos G) ?_
          exact (mul_le_of_le_one_right hs.1 (smoothStep_le_one _ _ _)).trans_lt
            (lt_of_le_of_ne hs.2 hne)
        linarith [hq.2.1]
      subst h1
      rw [upperLegOrdinate_of_ge G (by norm_num), mul_one] at hy
      refine ⟨true, false, mem_legList.2 (Or.inl ⟨i, rfl⟩), by simp [level], ?_⟩
      simp [level]
      linarith
    | right j =>
      simp only [upperCurve, Fin.addCases_right] at hy
      change hookOrdinate G j s = _ at hy
      have hY : (0 : ℝ) < upperLevel G - stagger G j := by
        linarith [four_le_upperLevel G, (stagger_mem G j).2]
      simp only [hookOrdinate] at hy
      have h1 : (2 * s - 1) ^ 2 = 1 := by
        refine le_antisymm (by nlinarith [hs.1, hs.2]) ?_
        by_contra hlt
        nlinarith [hq.2.1, not_le.1 hlt]
      rw [h1] at hy
      have hq0 : q.2 = 0 := by linarith
      rcases sq_eq_one_iff.1 h1 with h | h
      · exact ⟨true, false, mem_legList.2 (Or.inr ⟨j, rfl⟩), by simp [level]; linarith,
          by simp [level, hq0]⟩
      · exact ⟨false, false, mem_legList.2 (Or.inr ⟨j, rfl⟩), by simp [level]; linarith,
          by simp [level, hq0]⟩
  legs_attached c top := by
    cases top
    · refine ⟨portList G row.length, sortedLT_portList G _, fun x hx => mem_Ioo_of_mem_portList hx,
        forall₂_legList (fun i => ?_) fun j e => ?_⟩
      · obtain ⟨a, b, hb, hd⟩ := deriv_upperLeg_one G row.length i
        simp only [upperCurve, upperNormal, Fin.addCases_left]
        refine isLegAt_upperSquare G (e := true) (a := -a) hb
          ((contDiff_upperLeg G _ i).differentiable (by simp)) ?_ ?_ ?_
        · simpa [level] using upperLeg_one G row.length i
        · simp [outward, level, hd]
        · have hy : deriv (upperLegOrdinate G) (level true) = upperLevel G :=
            deriv_upperLegOrdinate_of_gt G (by norm_num [level])
          simp [upperLegNormal, hy, sheetHeight_pos G, upperLevel_pos G]
      · obtain ⟨a, b, hb, hd⟩ := deriv_hook_level G row.length j e
        simp only [upperCurve, upperNormal, Fin.addCases_right]
        exact isLegAt_upperSquare G hb ((contDiff_hook G _ j).differentiable (by simp))
          (hook_level G _ j e) hd one_pos
    · exact ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, by simp⟩
  strand_mem_openCube r s hs h := by
    induction r using Fin.addCases with
    | left i =>
      simp only [upperCurve, Fin.addCases_left]
      have hne : s ≠ 0 := by
        simpa [level] using h false ((isFree_upperGraph_iff G row _).2 ⟨i, rfl⟩)
      exact upperLeg_mem_cube G _ i ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2⟩
    | right j =>
      simp only [upperCurve, Fin.addCases_right]
      exact hook_mem_cube G _ j hs
  plaque_mem_openCube _ q hq := upperSquare_mem_cube G hq
  free_end b hb := by
    obtain ⟨i, rfl⟩ := (isFree_upperGraph_iff G row b).1 hb
    refine ⟨false, (markCubePlace G row.length i, ((0, -(1 / (4 * G + 6))) : ℝ × ℝ), row.get i),
      ⟨i, rfl⟩, by simp [upperColouring], by simp [upward], ?_, ?_, ?_⟩
    · simp [upperCurve, closingRead_upperLeg_zero, level]
    · simp only [upperCurve, upperNormal, Fin.addCases_left, level, Bool.false_eq_true, if_false,
        upperLegNormal_of_lt (show (0 : ℝ) < 1 / 8 by norm_num), fderiv_closingRead_apply]
      have hH := (sheetHeight_pos G).ne'
      simp [hH, upperLeg_zero]
      have hx := (markPlace_mem row.length i).2
      have hY := upperLevel_pos G
      have e : closingDrop G =ᶠ[𝓝 (markPlace row.length i, (0 : ℝ))] fun _ => 0 := by
        filter_upwards [prod_mem_nhds (Iio_mem_nhds (show markPlace row.length i < 1 by linarith))
          (Iio_mem_nhds (show (0 : ℝ) < upperLevel G / 4 by linarith))] with q hq
        simp [closingDrop, smoothStep_of_le one_lt_two (le_of_lt hq.1),
          smoothStep_of_le (show upperLevel G / 4 < upperLevel G / 2 by linarith) (le_of_lt hq.2)]
      rw [e.fderiv_eq]
      simp
      field_simp
    · simp only [upperCurve, upperNormal, Fin.addCases_left, level, Bool.false_eq_true, if_false]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))]
        with s hs
      have hx := (markPlace_mem row.length i).2
      have hY := upperLevel_pos G
      rw [upperLeg_of_le i (le_of_lt hs), upperLegNormal_of_lt (show s < 1 / 8 from hs),
        upperLeg_zero, upperLegNormal_of_lt (show (0 : ℝ) < 1 / 8 by norm_num),
        fderiv_closingRead_apply, fderiv_closingRead_apply]
      simp [closingRead, markCubePlace]

/-- **The drawing read in space**: the curves, their velocities and their normals. -/
theorem closingShear_upperDiagram (r : Fin (row.length + G)) (s : ℝ) :
    closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G)
        ((upperDiagram G row m ψ).strand r s) = upperCurve G row.length r s ∧
      fderiv ℝ (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G))
        ((upperDiagram G row m ψ).strand r s) (deriv ((upperDiagram G row m ψ).strand r) s) =
          deriv (upperCurve G row.length r) s ∧
      fderiv ℝ (closingShear G closingOrigin (closingScale G) (closingSpeed G) (closingLift G))
        ((upperDiagram G row m ψ).strand r s) ((upperDiagram G row m ψ).framing r s) =
          upperNormal G row.length r s := by
  refine ⟨closingShear_closingRead G _, ?_, fderiv_closingShear_fderiv_closingRead G _ _⟩
  show fderiv ℝ _ (closingRead G (upperCurve G row.length r s))
    (deriv (fun t => closingRead G (upperCurve G row.length r t)) s) = _
  rw [deriv_closingRead_upperCurve]
  exact fderiv_closingShear_fderiv_closingRead G _ _

/-! ### The closing -/

/-- The drawing is placed by the shear as a closing. -/
theorem isClosingShear_upperDiagram :
    IsClosingShear (G := G) (markSite G row.length) markVector row.get
      closingOrigin (closingScale G) (closingSpeed G) (closingLift G) (upperDiagram G row m ψ) where
  pos := ⟨by simp [closingScale]; positivity, by simp [closingScale]; positivity,
    closingSpeed_pos G⟩
  contDiff := contDiff_closingLift G
  exists_pts := by
    refine ⟨markCubePlace G row.length, (0, -(1 / (4 * G + 6))), rfl, ?_, fun i => ?_⟩
    · have : (4 * (G : ℝ) + 6) ≠ 0 := by positivity
      simp [markVector, closingScale, mul_inv_cancel₀ this]
    have hx : Model.fillingPlace closingOrigin (closingScale G) (markCubePlace G row.length i) =
        (markPlace row.length i, 0) := by
      have h1 : (3 * (G : ℝ) + 4) ≠ 0 := by positivity
      have h2 : (4 * (G : ℝ) + 6) ≠ 0 := by positivity
      simp [Model.fillingPlace, closingOrigin, closingScale, markCubePlace, mul_div_cancel₀ _ h1,
        mul_inv_cancel₀ h2]
    refine ⟨hx, ?_⟩
    have hc : Continuous (Model.fillingPlace closingOrigin (closingScale G)) := by
      unfold Model.fillingPlace; fun_prop
    have hm := (markPlace_mem row.length i).2
    have hY := upperLevel_pos G
    have := (hc.tendsto (markCubePlace G row.length i))
    rw [hx] at this
    filter_upwards [this.eventually (prod_mem_nhds
      (Iio_mem_nhds (show markPlace row.length i < 1 by linarith))
      (Iio_mem_nhds (show (0 : ℝ) < upperLevel G / 4 by linarith)))] with q hq
    simp [closingLift, closingDrop, smoothStep_of_le one_lt_two (le_of_lt hq.1),
      smoothStep_of_le (show upperLevel G / 4 < upperLevel G / 2 by linarith) (le_of_lt hq.2)]
  notMem_solid := by
    rintro p ⟨hp, hc⟩
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      simp only [upperDiagram, closingShear_closingRead]
      induction r using Fin.addCases with
      | left i =>
        simp only [upperCurve, Fin.addCases_left]
        refine upperLeg_notMem_solid G _ i ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, hs.2⟩
        have h := hc.2.1
        rw [← h0] at h
        simp [upperDiagram, upperCurve, closingRead_upperLeg_zero] at h
      | right j =>
        simp only [upperCurve, Fin.addCases_right]
        exact hook_notMem_solid G _ j hs
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      simp only [upperDiagram, closingShear_closingRead]
      exact upperSquare_notMem_solid G hq

/-- **The closing**: the coupon beyond the disc with the legs from the marks and the hooks. -/
def upperClosing (l : Model.Lagrangian G) :
    DGGPR.DecoratedCobordism (pairingSurface G l row) DGGPR.DecoratedSurface.empty :=
  closingCobordism l (injective_markSite G row.length) (isClosingShear_upperDiagram G row m ψ)

end SkeinStructure.GraphBasis.Pairing

end
