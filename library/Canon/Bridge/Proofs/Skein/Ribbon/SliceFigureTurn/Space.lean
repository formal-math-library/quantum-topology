import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Move
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Plain

/-!
# The move of a cup or cap against its direction in a slab

Coordinates of the middle of a slab carry the move that turns a plain arc into a move of space. It
carries the plain middle to the turned one and the normals of the plain middle to turned normals,
and it fixes all points of the strands beside it.

## Main definitions

* `RibbonSkein.OtherBridge.turnPlace`, `turnCoord`, `turnSpace`: coordinates and the move.
* `RibbonSkein.OtherBridge.turnMoved`, `turnNormal`: the turned middle and its normal.

## Main results

* `RibbonSkein.OtherBridge.turnSpace_turnPlain`, `turnCoord_sideCurve`.
* `RibbonSkein.OtherBridge.fderiv_turnSpace_turnPlain`: where the normal goes.
-/

noncomputable section

open Set Function Complex Filter RibbonGraphB
open scoped ContDiff Topology

namespace RibbonSkein.OtherBridge

/-- The middle of the cube in the coordinates of the move. -/
def turnCube (top : Bool) (ξ : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ξ.1.im, 5 / 8 + outward top * ξ.1.re / 4, turnHeight top ξ.2)

/-- The middle of the slab in the coordinates of the move. -/
def turnPlace (top : Bool) (a b : ℝ) (ξ : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  slabChart a b (turnCube top ξ)

/-- The coordinates of a point of space. -/
def turnCoord (top : Bool) (a b : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  ((((outward top * (2 * z 0 - 1 / 2) : ℝ) : ℂ) + ((z 2 / 2 : ℝ) : ℂ) * I),
    turnLevel top ((z 1 - a) / (b - a)))

/-- Where the move may differ from the identity. -/
def turnBox : Set (ℂ × ℝ) :=
  (Icc (-(2 / 5)) (2 / 5) ×ℂ Icc (-(2 / 5)) (2 / 5)) ×ˢ Icc (-2) (3 / 2)

/-- The move of space. -/
def turnSpace (top : Bool) (a b s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turnPlace top a b (turnMove s (turnCoord top a b z))

/-- The turned middle. -/
def turnMoved (top : Bool) (L : ℕ) (σ : ℝ) : ℝ × ℝ × ℝ :=
  turnPlain top L σ + (((turnCurve σ).1 - (plainArc σ).1).im,
    outward top * ((turnCurve σ).1 - (plainArc σ).1).re / 4, 0)

/-- The normal of the turned middle. -/
def turnNormal (top : Bool) (σ : ℝ) : ℝ × ℝ × ℝ :=
  ((twistPoint (σ - 1)).re, -(outward top * (twistPoint (σ - 1)).im / 4), 0)

variable {top : Bool} {a b : ℝ}

theorem contDiff_turnCube (top : Bool) : ContDiff ℝ ∞ (turnCube top) :=
  (contDiff_const.add (imCLM.contDiff.comp contDiff_fst)).prodMk
    ((contDiff_const.add
        ((contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)).div_const 4)).prodMk
      ((contDiff_turnHeight top).comp contDiff_snd))

theorem contDiff_turnPlace : ContDiff ℝ ∞ (turnPlace top a b) :=
  contDiff_slabChart.comp (contDiff_turnCube top)

theorem contDiff_turnCoord : ContDiff ℝ ∞ (turnCoord top a b) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_const.mul (hp 0)).sub
    contDiff_const))).add
        ((ofRealCLM.contDiff.comp ((hp 2).div_const 2)).mul contDiff_const)).prodMk
      ((contDiff_turnLevel top).comp (((hp 1).sub contDiff_const).div_const _))

theorem turnCoord_turnPlace (hab : a < b) (ξ : ℂ × ℝ) :
    turnCoord top a b (turnPlace top a b ξ) = ξ := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · cases top <;> simp [turnCoord, turnPlace, turnCube, slabChart, outward] <;> ring
  · simp [turnCoord, turnPlace, turnCube, slabChart]
    ring
  · simp [turnCoord, turnPlace, turnCube, slabChart, (sub_pos.2 hab).ne']

theorem turnPlace_turnCoord (hab : a < b) (z : EuclideanSpace ℝ (Fin 3)) :
    turnPlace top a b (turnCoord top a b z) = z := by
  ext i
  fin_cases i
  · cases top <;> simp [turnCoord, turnPlace, turnCube, slabChart, outward] <;> ring
  · simp [turnCoord, turnPlace, turnCube, slabChart, (sub_pos.2 hab).ne']
  · simp [turnCoord, turnPlace, turnCube, slabChart]
    ring

theorem isCompact_turnBox : IsCompact turnBox :=
  (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc

theorem mem_turnBox {ξ : ℂ × ℝ} (h : normSq ξ.1 ≤ 4 / 25) (hd : ξ.2 ∈ Icc (-2 : ℝ) (3 / 2)) :
    ξ ∈ turnBox := by
  rw [normSq_apply] at h
  have hr := abs_le_of_sq_le_sq' (a := ξ.1.re) (b := 2 / 5)
    (by nlinarith [mul_self_nonneg ξ.1.im]) (by norm_num)
  have hi := abs_le_of_sq_le_sq' (a := ξ.1.im) (b := 2 / 5)
    (by nlinarith [mul_self_nonneg ξ.1.re]) (by norm_num)
  exact ⟨⟨hr, hi⟩, hd⟩

theorem turnMove_of_notMem_box (s : ℝ) {ξ : ℂ × ℝ} (h : ξ ∉ turnBox) : turnMove s ξ = ξ := by
  refine turnMove_of_notMem s ?_
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  exact h (mem_turnBox h2.le h1)

/-- Turned levels of the plain arc stay in the box. -/
theorem levelTurn_mem_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {σ : ℝ}
    (hd : (plainArc σ).2 ≤ 3 / 2) : levelTurn s (plainArc σ) ∈ turnBox := by
  have h2 : normSq (levelTurn s (plainArc σ)).1 ≤ 1 / 8 := by
    show normSq (exp ((s : ℂ) * crossLog (plainArc σ).2) * (plainArc σ).1) ≤ _
    set d := (plainArc σ).2
    have hz : normSq (crossPoint d) ≤ 2 := by
      rw [normSq_apply, crossPoint]
      have := smoothStep_nonneg (4 / 9) (5 / 9) (2 * d)
      have := smoothStep_le_one (4 / 9) (5 / 9) (2 * d)
      have := smoothStep_nonneg (1 / 9) (2 / 9) (2 * d)
      have := smoothStep_le_one (1 / 9) (2 / 9) (2 * d)
      have := smoothStep_nonneg (7 / 9) (8 / 9) (2 * d)
      have := smoothStep_le_one (7 / 9) (8 / 9) (2 * d)
      simp only
      nlinarith
    have he : normSq (exp ((s : ℂ) * crossLog d)) ≤ 2 := by
      rw [← exp_crossLog, normSq_eq_norm_sq, norm_exp] at hz
      rw [normSq_eq_norm_sq, norm_exp, re_ofReal_mul]
      rcases le_or_gt (crossLog d).re 0 with hr | hr
      · have h1 : Real.exp (s * (crossLog d).re) ≤ 1 :=
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 hr)
        nlinarith [Real.exp_pos (s * (crossLog d).re)]
      · have h1 : Real.exp (s * (crossLog d).re) ≤ Real.exp (crossLog d).re :=
          Real.exp_le_exp.2 (mul_le_of_le_one_left hr.le hs.2)
        nlinarith [Real.exp_pos (s * (crossLog d).re)]
    rw [map_mul]
    nlinarith [normSq_plainArc_le σ, normSq_nonneg (plainArc σ).1,
      normSq_nonneg (exp ((s : ℂ) * crossLog d))]
  exact mem_turnBox (h2.trans (by norm_num))
    ⟨by show -2 ≤ (plainArc σ).2; linarith [neg_half_le_plainArc_snd σ], hd⟩

theorem levelTurn_of_high (s : ℝ) {ξ : ℂ × ℝ} (h : 4 / 9 ≤ ξ.2) : levelTurn s ξ = ξ := by
  simp [levelTurn, crossLog_of_ge h]

theorem injective_levelTurn (s : ℝ) : Injective (levelTurn s) := fun ξ ξ' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [levelTurn] at h1 h2
  rw [h2] at h1
  exact Prod.ext (mul_left_cancel₀ (exp_ne_zero _) h1) h2

/-- On the plain arc and outside the box the move is injective. -/
theorem injOn_turnMove {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (turnMove s) (range plainArc ∪ turnBoxᶜ) := by
  have key : ∀ σ ξ, ξ ∉ turnBox → turnMove s (plainArc σ) = ξ → plainArc σ = ξ := fun σ ξ hξ h => by
    rw [turnMove_plainArc] at h
    have hd : ¬ (plainArc σ).2 ≤ 3 / 2 := fun hd => hξ (h ▸ levelTurn_mem_box hs hd)
    rwa [levelTurn_of_high s (by linarith [not_le.1 hd])] at h
  rintro ξ (⟨σ, rfl⟩ | hξ) ξ' (⟨σ', rfl⟩ | hξ') h
  · rw [turnMove_plainArc, turnMove_plainArc] at h
    exact injective_levelTurn s h
  · exact key σ ξ' hξ' (h.trans (turnMove_of_notMem_box s hξ'))
  · exact (key σ' ξ hξ (h.symm.trans (turnMove_of_notMem_box s hξ))).symm
  · rwa [turnMove_of_notMem_box s hξ, turnMove_of_notMem_box s hξ'] at h

theorem contDiff_turnSpace :
    ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => turnSpace top a b p.1 p.2 :=
  contDiff_turnPlace.comp (contDiff_turnMove.comp
    (contDiff_fst.prodMk (contDiff_turnCoord.comp contDiff_snd)))

theorem turnSpace_zero (hab : a < b) (z : EuclideanSpace ℝ (Fin 3)) :
    turnSpace top a b 0 z = z := by
  rw [turnSpace, turnMove_zero, turnPlace_turnCoord hab]

theorem turnSpace_of_notMem (hab : a < b) (s : ℝ) {z : EuclideanSpace ℝ (Fin 3)}
    (h : turnCoord top a b z ∉ turnBox) : turnSpace top a b s z = z := by
  rw [turnSpace, turnMove_of_notMem_box s h, turnPlace_turnCoord hab]

theorem turnSpace_of_notMem_image (hab : a < b) (s : ℝ) {z : EuclideanSpace ℝ (Fin 3)}
    (h : z ∉ turnPlace top a b '' turnBox) : turnSpace top a b s z = z :=
  turnSpace_of_notMem hab s fun hm => h ⟨_, hm, turnPlace_turnCoord hab z⟩

theorem turnPlace_mem_columnBox (hab : a < b) {ξ : ℂ × ℝ} (h : ξ ∈ turnBox) :
    turnPlace top a b ξ ∈ Canon.Skein.columnBox a b := by
  obtain ⟨⟨hre, him⟩, hd⟩ := h
  have hh := turnHeight_mem_middle top (d := ξ.2) ⟨hd.1, hd.2.trans (by norm_num)⟩
  refine ⟨abs_le.2 ?_, abs_le.2 ?_, ?_, ?_⟩ <;>
    (try cases top) <;> simp [turnPlace, turnCube, slabChart, outward] <;>
    (try constructor) <;> nlinarith [hre.1, hre.2, him.1, him.2, hh.1, hh.2]

/-- The derivative of the coordinates of the middle. -/
theorem fderiv_turnPlace (ξ v : ℂ × ℝ) : fderiv ℝ (turnPlace top a b) ξ v =
    slabLinear a b (v.1.im, outward top * v.1.re / 4, deriv (turnHeight top) ξ.2 * v.2) := by
  have h1 : HasFDerivAt (fun ξ : ℂ × ℝ => 1 / 2 + ξ.1.im)
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ξ :=
    ((imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt).const_add _
  have h2 : HasFDerivAt (fun ξ : ℂ × ℝ => 5 / 8 + outward top * ξ.1.re / 4)
      ((outward top / 4) • reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ξ := by
    have := (((outward top / 4) • reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
      (x := ξ)).const_add (5 / 8)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun ξ => ?_)
    simp
    ring
  have h3 : HasFDerivAt (fun ξ : ℂ × ℝ => turnHeight top ξ.2)
      (deriv (turnHeight top) ξ.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) ξ :=
    (((contDiff_turnHeight top).differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt ξ
      hasFDerivAt_snd
  have h : HasFDerivAt (turnPlace top a b) _ ξ :=
    (hasFDerivAt_slabChart (turnCube top ξ)).comp ξ (h1.prodMk (h2.prodMk h3))
  rw [h.fderiv]
  show slabLinear a b (v.1.im, outward top / 4 * v.1.re, deriv (turnHeight top) ξ.2 * v.2) = _
  rw [show outward top / 4 * v.1.re = outward top * v.1.re / 4 by ring]

theorem injective_fderiv_turnPlace (hab : a < b) (ξ : ℂ × ℝ) :
    Injective (fderiv ℝ (turnPlace top a b) ξ) := by
  have h := fderiv_comp ξ (f := turnPlace top a b) (g := turnCoord top a b)
    (contDiff_turnCoord.differentiable (by simp) _) (contDiff_turnPlace.differentiable (by simp) _)
  rw [show turnCoord top a b ∘ turnPlace top a b = id from funext (turnCoord_turnPlace hab),
    fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ (turnCoord top a b) (turnPlace top a b ξ))
    fun v => (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ => L v) h).symm

theorem injective_fderiv_turnCoord (hab : a < b) (z : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ (turnCoord top a b) z) := by
  have h := fderiv_comp z (f := turnCoord top a b) (g := turnPlace top a b)
    (contDiff_turnPlace.differentiable (by simp) _) (contDiff_turnCoord.differentiable (by simp) _)
  rw [show turnPlace top a b ∘ turnCoord top a b = id from funext (turnPlace_turnCoord hab),
    fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ (turnPlace top a b) (turnCoord top a b z))
    fun v => (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      h).symm

theorem fderiv_turnSpace (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (turnSpace top a b s) z =
    (fderiv ℝ (turnPlace top a b) (turnMove s (turnCoord top a b z))).comp
      ((fderiv ℝ (turnMove s) (turnCoord top a b z)).comp (fderiv ℝ (turnCoord top a b) z)) := by
  have hM : Differentiable ℝ (turnMove s) :=
    (contDiff_turnMove.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hC : Differentiable ℝ (turnCoord top a b) := contDiff_turnCoord.differentiable (by simp)
  show fderiv ℝ (turnPlace top a b ∘ (turnMove s ∘ turnCoord top a b)) z = _
  rw [fderiv_comp z (contDiff_turnPlace.differentiable (by simp) _) ((hM _).comp z (hC z)),
    fderiv_comp z (hM _) (hC z)]
  rfl

/-- Where the coordinates are on the plain arc or outside the box the move is immersive. -/
theorem injective_fderiv_turnSpace (hab : a < b) (s : ℝ) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : turnCoord top a b z ∈ range plainArc ∪ turnBoxᶜ) :
    Injective (fderiv ℝ (turnSpace top a b s) z) := by
  rw [fderiv_turnSpace]
  suffices Injective (fderiv ℝ (turnMove s) (turnCoord top a b z)) from
    (injective_fderiv_turnPlace hab _).comp (this.comp (injective_fderiv_turnCoord hab z))
  rcases hz with ⟨σ, hσ⟩ | hz
  · rw [← hσ, (hasFDerivAt_turnMove s σ).fderiv]
    exact injective_turnDiff s σ
  · have he : turnMove s =ᶠ[𝓝 (turnCoord top a b z)] id :=
      eventually_of_mem (isCompact_turnBox.isClosed.isOpen_compl.mem_nhds hz) fun ξ hξ =>
        turnMove_of_notMem_box s hξ
    rw [he.fderiv_eq, fderiv_id]
    exact injective_id

theorem fderiv_turnSpace_zero (hab : a < b) (z v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (turnSpace top a b 0) z v = v := by
  rw [show turnSpace top a b 0 = id from funext (turnSpace_zero hab), fderiv_id]
  rfl

theorem continuous_fderiv_turnSpace (z v : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun s => fderiv ℝ (turnSpace top a b s) z v := by
  have hU : ContDiff ℝ 1 (uncurry (turnSpace top a b)) := contDiff_turnSpace.of_le (by simp)
  exact (hU.fderiv_apply contDiff_const contDiff_const (n := 0) (by simp)).continuous

/-- At the levels of the move the plain middle is the plain arc. -/
theorem turnPlain_eq_turnCube (top : Bool) (L : ℕ) {σ : ℝ} (h : (plainArc σ).2 ≤ 5 / 3) :
    turnPlain top L σ = turnCube top (plainArc σ) := by
  have hm := turnHeight_mem_middle top
    (d := -arcHeight σ) ⟨by linarith [arcHeight_le_half σ], h⟩
  refine Prod.ext (by simp [turnPlain, turnCube, plainArc]) (Prod.ext ?_ rfl)
  show turnY top L σ = 5 / 8 + outward top * (plainArc σ).1.re / 4
  rw [turnY, turnRise, armY_eq_middle L 0 hm, armY_eq_middle L 1 hm]
  cases top <;> simp [turnShare, plainArc, armEnd, outward] <;> ring

theorem turnCurve_of_high {σ : ℝ} (h : 4 / 9 ≤ (plainArc σ).2) : turnCurve σ = plainArc σ := by
  simp [turnCurve, crossPoint_of_ge h]

/-- The coordinates of a point of the plain middle. -/
theorem turnCoord_turnPlain (hab : a < b) (L : ℕ) (σ : ℝ) :
    ((plainArc σ).2 ≤ 3 / 2 ∧
      turnCoord top a b (slabChart a b (turnPlain top L σ)) = plainArc σ) ∨
    (3 / 2 < (plainArc σ).2 ∧
      turnCoord top a b (slabChart a b (turnPlain top L σ)) ∉ turnBox) := by
  rcases le_or_gt (plainArc σ).2 (3 / 2) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [turnPlain_eq_turnCube top L (by linarith)]
    exact turnCoord_turnPlace hab _
  · refine Or.inr ⟨h, fun hm => ?_⟩
    have h2 : turnLevel top
        ((slabChart a b (turnPlain top L σ) 1 - a) / (b - a)) ≤ 3 / 2 := hm.2.2
    rw [slabChart_height, add_sub_cancel_left, mul_div_assoc, div_self (sub_pos.2 hab).ne',
      mul_one, show (turnPlain top L σ).2.2 = turnHeight top (plainArc σ).2 from rfl,
      turnLevel_turnHeight] at h2
    linarith

theorem turnCoord_turnPlain_mem (hab : a < b) (L : ℕ) (σ : ℝ) :
    turnCoord top a b (slabChart a b (turnPlain top L σ)) ∈ range plainArc ∪ turnBoxᶜ :=
  (turnCoord_turnPlain hab L σ).imp (fun h => ⟨σ, h.2.symm⟩) fun h => h.2

/-- **The move carries the plain middle to the turned one.** -/
theorem turnSpace_turnPlain (hab : a < b) (L : ℕ) (σ : ℝ) :
    turnSpace top a b 1 (slabChart a b (turnPlain top L σ)) =
      slabChart a b (turnMoved top L σ) := by
  rcases turnCoord_turnPlain (top := top) hab L σ with ⟨hd, hc⟩ | ⟨hd, hc⟩
  · rw [turnSpace, hc, turnMove_one_plainArc, turnPlace, turnMoved,
      turnPlain_eq_turnCube top L (by linarith)]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [turnCube]
    · simp [turnCube]; ring
    · simp [turnCube, turnCurve]
  · rw [turnSpace_of_notMem hab 1 hc, turnMoved, turnCurve_of_high (by linarith)]
    simp [← Prod.zero_eq_mk]

/-- The strands beside the elementary tangle avoid the box. -/
theorem turnCoord_sideCurve (hab : a < b) {β k : ℝ} {o o' i : ℕ}
    (h : β + k * rowPos i ≤ 1 / 2 ∨ 3 / 4 ≤ β + k * rowPos i) (t : ℝ) :
    turnCoord top a b (slabChart a b (sideCurve β k o o' i t)) ∉ turnBox := by
  rintro ⟨⟨hre, -⟩, hd⟩
  have hd' : turnLevel top t ∈ Icc (-2 : ℝ) (3 / 2) := by
    simpa [turnCoord, slabChart, sideCurve, graphCurve, (sub_pos.2 hab).ne'] using hd
  have ht := turnHeight_mem_middle top ⟨hd'.1, hd'.2.trans (by norm_num)⟩
  rw [turnHeight_turnLevel] at ht
  have hy : (sideCurve β k o o' i t).2.1 = β + k * rowPos i :=
    (wrapPath_of_mem (t := t) (P := fun _ => β + k * rowPos i) (c := rowPos (o + i))
      (c' := rowPos (o' + i)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ :)
  have hre' : outward top * (2 * (2 * (β + k * rowPos i) - 1) - 1 / 2) ∈
      Icc (-(2 / 5) : ℝ) (2 / 5) := by
    simpa [turnCoord, slabChart, ← hy] using hre
  cases top <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at hre' <;>
    rcases h with h | h <;> linarith [hre'.1, hre'.2]

/-- **Where the normal of the plain middle goes.** -/
theorem fderiv_turnSpace_turnPlain (hab : a < b) (L : ℕ) (σ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (turnSpace top a b 1) (slabChart a b (turnPlain top L σ))
      (slabLinear a b (1, 0, 0)) = c • slabLinear a b (turnNormal top σ) := by
  rcases turnCoord_turnPlain (top := top) hab L σ with ⟨hd, hc⟩ | ⟨hd, hc⟩
  · refine ⟨_, normSq_pos.2 (crossPoint_ne_zero (plainArc σ).2), ?_⟩
    have hI : fderiv ℝ (turnPlace top a b) (plainArc σ) (I, 0) = slabLinear a b (1, 0, 0) := by
      simp [fderiv_turnPlace]
    rw [turnPlain_eq_turnCube top L (by linarith), ← hI]
    show fderiv ℝ (turnSpace top a b 1) (turnPlace top a b (plainArc σ))
      (fderiv ℝ (turnPlace top a b) (plainArc σ) (I, 0)) = _
    have hM : Differentiable ℝ (turnMove 1) :=
      (contDiff_turnMove.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hP : Differentiable ℝ (turnPlace top a b) := contDiff_turnPlace.differentiable (by simp)
    have hS : Differentiable ℝ (turnSpace top a b 1) :=
      (contDiff_turnSpace.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e : turnSpace top a b 1 ∘ turnPlace top a b = turnPlace top a b ∘ turnMove 1 :=
      funext fun ξ => by simp [turnSpace, turnCoord_turnPlace hab]
    have := congrArg (fun f => fderiv ℝ f (plainArc σ) (I, 0)) e
    rw [fderiv_comp _ (hS _) (hP _), fderiv_comp _ (hP _) (hM _),
      (hasFDerivAt_turnMove 1 σ).fderiv] at this
    simp only [ContinuousLinearMap.comp_apply, turnDiff_one_normal, fderiv_turnPlace] at this
    rw [fderiv_turnPlace, this, ← map_smul]
    simp [turnNormal]
    ring
  · refine ⟨1, one_pos, ?_⟩
    have he : turnSpace top a b 1 =ᶠ[𝓝 (slabChart a b (turnPlain top L σ))] id :=
      eventually_of_mem (contDiff_turnCoord.continuous.continuousAt.preimage_mem_nhds
        (isCompact_turnBox.isClosed.isOpen_compl.mem_nhds hc)) fun z hz =>
        turnSpace_of_notMem hab 1 hz
    rw [he.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, one_smul]
    have hq : twistPoint (σ - 1) = 1 := by
      rw [← exp_twistLog]
      rcases turnLog_eq_zero_of_high (σ := σ) (by linarith) with h | h
      · rw [twistLog_of_le (by linarith), exp_zero]
      · rw [twistLog_of_ge (by linarith), neg_mul, exp_neg]
        push_cast
        rw [exp_two_pi_mul_I, inv_one]
    simp [turnNormal, hq]

theorem differentiable_turnMoved (top : Bool) (L : ℕ) : Differentiable ℝ (turnMoved top L) := by
  have hQ : Differentiable ℝ fun σ => (turnCurve σ).1 - (plainArc σ).1 := fun σ =>
    ((hasDerivAt_turnCurve σ).differentiableAt.fst).sub
      ((hasDerivAt_plainArc σ).differentiableAt.fst)
  exact ((contDiff_turnPlain top L).differentiable (by simp)).add
    ((imCLM.differentiable.comp hQ).prodMk
      ((((reCLM.differentiable.comp hQ).const_mul (outward top)).div_const 4).prodMk
        (differentiable_const 0)))

end RibbonSkein.OtherBridge
