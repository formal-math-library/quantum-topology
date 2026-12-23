/-
The model of the outer slab and column: a sheared sheet with holes.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.NestedLevels
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetLevels
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The model as a sheared sheet

In space with the coordinates `x`, `y`, `z` a sheet `x = X y` is thickened over a domain of the
`(y, z)`-plane, an ellipse of variable height with two holes, the wanted loops going round the
holes.  The outer column is the complement of the thick sheet and the outer slab the complement of
a thinner one with two more holes, the bores.  Their functions have regular levels, and the first
nests in the second.

## Main definitions and results

* `FarFloer.HaydenSundberg.SheetData`, with `colFun`, `slabFun` and `slabG`;
* `FarFloer.HaydenSundberg.SheetData.IsGood.fderiv_slabG_ne_zero`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates along the sheet. -/
def sheetPlane : E3 →L[ℝ] ℝ × ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).prod (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2)

/-- The coordinates along the sheet of a point. -/
@[simp] theorem sheetPlane_apply (p : E3) : sheetPlane p = (p 1, p 2) :=
  rfl

/-- A sheet with holes: the sheet, the half thickness, the ellipse that carries it, and four
holes by centres and half axes, the first two through both slabs, the other two the bores. -/
structure SheetData where
  /-- The sheet is the graph of this function of `y`. -/
  X : ℝ → ℝ
  /-- The unit of thickness. -/
  ε : ℝ
  /-- The middle of the domain in `y`. -/
  mid : ℝ
  /-- The half axis of the domain in `y`. -/
  len : ℝ
  /-- The middle height over each `y`. -/
  L : ℝ → ℝ
  /-- The half axis in height over each `y`. -/
  B : ℝ → ℝ
  /-- The centres of the holes. -/
  centre : Fin 4 → ℝ × ℝ
  /-- The half axes of the holes. -/
  axes : Fin 4 → ℝ × ℝ

namespace SheetData

variable (S : SheetData)

/-- The squared distance from the middle of the domain, in its axes. -/
def outerQ (v : ℝ × ℝ) : ℝ :=
  ((v.1 - S.mid) / S.len) ^ 2 + ((v.2 - S.L v.1) / S.B v.1) ^ 2

/-- The squared distance from the centre of a hole, in its axes. -/
def holeQ (i : Fin 4) (v : ℝ × ℝ) : ℝ :=
  ((v.1 - (S.centre i).1) / (S.axes i).1) ^ 2 + ((v.2 - (S.centre i).2) / (S.axes i).2) ^ 2

/-- The domain of the thick sheet. -/
def colPlanar : ℝ × ℝ → ℝ :=
  holed 3 4 S.outerQ (fun _ => 1) (fun _ => 2) fun i : Fin 2 => S.holeQ (Fin.castLE (by omega) i)

/-- The domain of the thin sheet. -/
def slabPlanar : ℝ × ℝ → ℝ :=
  holed 1 2 S.outerQ (fun _ => 3) (fun _ => 4) S.holeQ

/-- The coordinate across the sheet. -/
def across (p : E3) : ℝ :=
  (p 0 - S.X (p 1)) / S.ε

/-- The function of the outer column, which is the complement of the thick sheet. -/
def colFun (p : E3) : ℝ :=
  1/2 + 3 * sheetBump 3 4 (S.colPlanar ∘ sheetPlane) S.across p

/-- The function of the outer slab, which is the complement of the thin sheet. -/
def slabFun (p : E3) : ℝ :=
  1/2 + 3 * sheetBump 1 2 (S.slabPlanar ∘ sheetPlane) S.across p

/-- The column nested in the slab. -/
def slabG : E3 → ℝ :=
  nested S.slabFun S.colFun

/-- The conditions on the data. -/
structure IsGood : Prop where
  /-- The sheet is smooth. -/
  contDiff_X : ContDiff ℝ ∞ S.X
  /-- It has thickness. -/
  ε_pos : 0 < S.ε
  /-- The domain has length. -/
  len_pos : 0 < S.len
  /-- The middle height is smooth. -/
  contDiff_L : ContDiff ℝ ∞ S.L
  /-- The half height is smooth. -/
  contDiff_B : ContDiff ℝ ∞ S.B
  /-- The domain has height. -/
  B_pos : ∀ y, 0 < S.B y
  /-- The holes have size. -/
  axes_pos : ∀ i, 0 < (S.axes i).1 ∧ 0 < (S.axes i).2
  /-- The holes lie deep inside. -/
  inside : ∀ i v, S.holeQ i v < 4 → S.outerQ v ≤ 1
  /-- The holes are apart. -/
  apart : ∀ i j v, S.holeQ i v < 4 → S.holeQ j v < 4 → i = j

variable {S}

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The distance from the middle is smooth. -/
theorem contDiff_outerQ : ContDiff ℝ ∞ S.outerQ :=
  (((contDiff_fst.sub contDiff_const).div_const _).pow 2).add
    (((contDiff_snd.sub (H.contDiff_L.comp contDiff_fst)).div
      (H.contDiff_B.comp contDiff_fst) fun v => (H.B_pos v.1).ne').pow 2)

/-- The distance from the centre of a hole is smooth. -/
theorem contDiff_holeQ (i : Fin 4) : ContDiff ℝ ∞ (S.holeQ i) :=
  (((contDiff_fst.sub contDiff_const).div_const _).pow 2).add
    (((contDiff_snd.sub contDiff_const).div_const _).pow 2)

include H in
/-- Away from the middle the distance from it has no stationary point. -/
theorem fderiv_outerQ_ne_zero {v : ℝ × ℝ} (hv : 0 < S.outerQ v) : fderiv ℝ S.outerQ v ≠ 0 := by
  intro h
  have hd : HasFDerivAt S.outerQ (0 : ℝ × ℝ →L[ℝ] ℝ) v :=
    h ▸ ((H.contDiff_outerQ.differentiable (by simp)) v).hasFDerivAt
  have hB := (H.B_pos v.1).ne'
  have hz : HasDerivAt (fun z : ℝ => S.outerQ (v.1, z))
      (2 * ((v.2 - S.L v.1) / S.B v.1) * (1 / S.B v.1)) v.2 := by
    have h' := ((((hasDerivAt_id v.2).sub_const (S.L v.1)).div_const (S.B v.1)).pow 2).const_add
      (((v.1 - S.mid) / S.len) ^ 2)
    simpa [outerQ] using h'
  have hcz : HasDerivAt (fun z : ℝ => (v.1, z)) ((0 : ℝ), (1 : ℝ)) v.2 :=
    (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
  have e₁ := hz.unique (HasFDerivAt.comp_hasDerivAt v.2 (f := fun z => (v.1, z)) hd hcz)
  have hzL : v.2 = S.L v.1 := by
    simpa [hB, sub_eq_zero] using e₁
  have hy : HasDerivAt (fun y : ℝ => S.outerQ (y, v.2))
      (2 * ((v.1 - S.mid) / S.len) * (1 / S.len)) v.1 := by
    have hL := ((hasDerivAt_const v.1 v.2).sub
      (H.contDiff_L.differentiable (by simp) v.1).hasDerivAt).div
      (H.contDiff_B.differentiable (by simp) v.1).hasDerivAt hB
    have h' := ((((hasDerivAt_id v.1).sub_const S.mid).div_const S.len).pow 2).add (hL.pow 2)
    refine (h'.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp [hzL]
    · simp [outerQ, hzL]
  have hcy : HasDerivAt (fun y : ℝ => (y, v.2)) ((1 : ℝ), (0 : ℝ)) v.1 :=
    (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
  have e₂ := hy.unique (HasFDerivAt.comp_hasDerivAt v.1 (f := fun y => (y, v.2)) hd hcy)
  have hym : v.1 = S.mid := by
    simpa [H.len_pos.ne', sub_eq_zero] using e₂
  simp [outerQ, hzL, hym] at hv

include H in
/-- Away from the centre the distance from it has no stationary point. -/
theorem fderiv_holeQ_ne_zero (i : Fin 4) {v : ℝ × ℝ} (hv : 0 < S.holeQ i v) :
    fderiv ℝ (S.holeQ i) v ≠ 0 := by
  intro h
  have hd : HasFDerivAt (S.holeQ i) (0 : ℝ × ℝ →L[ℝ] ℝ) v :=
    h ▸ (((contDiff_holeQ i).differentiable (by simp)) v).hasFDerivAt
  obtain ⟨h₁, h₂⟩ := H.axes_pos i
  have hz : HasDerivAt (fun z : ℝ => S.holeQ i (v.1, z))
      (2 * ((v.2 - (S.centre i).2) / (S.axes i).2) * (1 / (S.axes i).2)) v.2 := by
    have h' := ((((hasDerivAt_id v.2).sub_const (S.centre i).2).div_const
      (S.axes i).2).pow 2).const_add (((v.1 - (S.centre i).1) / (S.axes i).1) ^ 2)
    simpa [holeQ] using h'
  have hy : HasDerivAt (fun y : ℝ => S.holeQ i (y, v.2))
      (2 * ((v.1 - (S.centre i).1) / (S.axes i).1) * (1 / (S.axes i).1)) v.1 := by
    have h' := ((((hasDerivAt_id v.1).sub_const (S.centre i).1).div_const
      (S.axes i).1).pow 2).add_const (((v.2 - (S.centre i).2) / (S.axes i).2) ^ 2)
    simpa [holeQ] using h'
  have hcz : HasDerivAt (fun z : ℝ => (v.1, z)) ((0 : ℝ), (1 : ℝ)) v.2 :=
    (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
  have e₁ := hz.unique (HasFDerivAt.comp_hasDerivAt v.2 (f := fun z => (v.1, z)) hd hcz)
  have hcy : HasDerivAt (fun y : ℝ => (y, v.2)) ((1 : ℝ), (0 : ℝ)) v.1 :=
    (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
  have e₂ := hy.unique (HasFDerivAt.comp_hasDerivAt v.1 (f := fun y => (y, v.2)) hd hcy)
  have a₁ : v.2 = (S.centre i).2 := by simpa [h₂.ne', sub_eq_zero] using e₁
  have a₂ : v.1 = (S.centre i).1 := by simpa [h₁.ne', sub_eq_zero] using e₂
  simp [holeQ, a₁, a₂] at hv

include H in
/-- The first two holes in the data of the thick domain. -/
theorem inside_col (i : Fin 2) (v : ℝ × ℝ) (h : S.holeQ (Fin.castLE (by omega) i) v < 2) :
    S.outerQ v ≤ 3 :=
  (H.inside _ v (by linarith)).trans (by norm_num)

include H in
/-- The first two holes are apart. -/
theorem apart_col (i j : Fin 2) (v : ℝ × ℝ) (hi : S.holeQ (Fin.castLE (by omega) i) v < 2)
    (hj : S.holeQ (Fin.castLE (by omega) j) v < 2) : i = j :=
  Fin.castLE_injective _ (H.apart _ _ v (by linarith) (by linarith))

include H in
/-- The values of the thick domain. -/
theorem colPlanar_mem (v : ℝ × ℝ) : S.colPlanar v ∈ Icc (0 : ℝ) 1 :=
  holed_mem_Icc (by norm_num) (fun _ => by norm_num) H.inside_col H.apart_col v

include H in
/-- The values of the thin domain. -/
theorem slabPlanar_mem (v : ℝ × ℝ) : S.slabPlanar v ∈ Icc (0 : ℝ) 1 :=
  holed_mem_Icc (by norm_num) (fun _ => by norm_num) H.inside H.apart v

include H in
/-- **The thin domain lies where the thick one is one.** -/
theorem colPlanar_eq_one_of_slabPlanar_pos {v : ℝ × ℝ} (hv : 0 < S.slabPlanar v) :
    S.colPlanar v = 1 := by
  obtain ⟨hE, hq⟩ := of_holed_pos (by norm_num : (1 : ℝ) < 2) (fun _ => by norm_num)
    H.inside H.apart hv
  exact holed_eq_one (by norm_num) (fun _ => by norm_num) (hE.le.trans (by norm_num)) fun i =>
    ((by norm_num : (2 : ℝ) ≤ 3).trans (hq _).le)

include H in
/-- The thick domain is smooth. -/
theorem contDiff_colPlanar : ContDiff ℝ ∞ S.colPlanar :=
  contDiff_holed H.contDiff_outerQ fun _ => contDiff_holeQ _

include H in
/-- The thin domain is smooth. -/
theorem contDiff_slabPlanar : ContDiff ℝ ∞ S.slabPlanar :=
  contDiff_holed H.contDiff_outerQ contDiff_holeQ

include H in
/-- The coordinate across is smooth. -/
theorem contDiff_across : ContDiff ℝ ∞ S.across :=
  ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).sub
    (H.contDiff_X.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))))).div_const _

include H in
/-- The column is smooth. -/
theorem contDiff_colFun : ContDiff ℝ ∞ S.colFun :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_sheetBump (H.contDiff_colPlanar.comp sheetPlane.contDiff) H.contDiff_across))

include H in
/-- The slab is smooth. -/
theorem contDiff_slabFun : ContDiff ℝ ∞ S.slabFun :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_sheetBump (H.contDiff_slabPlanar.comp sheetPlane.contDiff) H.contDiff_across))

include H in
/-- The nested function is smooth. -/
theorem contDiff_slabG : ContDiff ℝ ∞ S.slabG :=
  contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_nested H.contDiff_slabFun.contDiffAt H.contDiff_colFun.contDiffAt

include H in
/-- The values of the column. -/
theorem colFun_mem (p : E3) : S.colFun p ∈ Icc (1/2 : ℝ) (7/2) := by
  obtain ⟨h₀, h₁⟩ := sheetBump_mem_Icc (a := 3) (b := 4) (U := S.across)
    (P := S.colPlanar ∘ sheetPlane) (H.colPlanar_mem (sheetPlane p))
  constructor <;> simp only [colFun] <;> linarith

include H in
/-- The values of the slab. -/
theorem slabFun_mem (p : E3) : S.slabFun p ∈ Icc (1/2 : ℝ) (7/2) := by
  obtain ⟨h₀, h₁⟩ := sheetBump_mem_Icc (a := 1) (b := 2) (U := S.across)
    (P := S.slabPlanar ∘ sheetPlane) (H.slabPlanar_mem (sheetPlane p))
  constructor <;> simp only [slabFun] <;> linarith

include H in
/-- Where the thin sheet is present the thick one is full. -/
theorem colFun_eq_of_slabFun {p : E3} (h : 1/2 < S.slabFun p) : S.colFun p = 7/2 := by
  have hP := (H.slabPlanar_mem (sheetPlane p)).1
  have hK := hump_nonneg 1 2 (S.across p ^ 2)
  simp only [slabFun, sheetBump, Function.comp_apply] at h
  have hpos : 0 < S.slabPlanar (sheetPlane p) * hump 1 2 (S.across p ^ 2) := by linarith
  have hP' : 0 < S.slabPlanar (sheetPlane p) := pos_of_mul_pos_left hpos hK
  have hK' : 0 < hump 1 2 (S.across p ^ 2) := pos_of_mul_pos_right hpos hP
  simp only [colFun, sheetBump, Function.comp_apply, H.colPlanar_eq_one_of_slabPlanar_pos hP']
  rw [hump_eq_one (by norm_num)
    ((lt_of_hump_pos (by norm_num) hK').le.trans (by norm_num))]
  norm_num

include H in
/-- The column is deep inside the slab. -/
theorem slabFun_le_of_colFun_le {p : E3} (h : S.colFun p ≤ 7/5) : S.slabFun p ≤ 3/2 := by
  by_contra hn
  rw [H.colFun_eq_of_slabFun (by linarith [not_le.1 hn])] at h
  norm_num at h

include H in
/-- Near the column the nested function is that of the column. -/
theorem slabG_eq_colFun {p : E3} (h : S.slabG p < 11/10 ∨ S.colFun p < 11/10) :
    S.slabG p = S.colFun p := by
  rcases h with h | h
  · exact (eq_inner_of_nested_lt H.slabFun_le_of_colFun_le h).2
  · exact nested_eq_inner h.le ((H.slabFun_le_of_colFun_le (by linarith)).trans (by norm_num))

include H in
/-- The values of the nested function. -/
theorem slabG_mem (p : E3) : S.slabG p ∈ Ioo (0 : ℝ) 4 :=
  nested_mem_Ioo ⟨by linarith [(H.slabFun_mem p).1], by linarith [(H.slabFun_mem p).2]⟩
    (by linarith [(H.colFun_mem p).1])

include H in
/-- A sheared sheet over a planar domain is regular. -/
theorem fderiv_sheet_ne_zero {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hc : 0 < c) (hreg : ∀ v, F v = c → fderiv ℝ F v ≠ 0) {p : E3}
    (h : sheetBump a b (F ∘ sheetPlane) S.across p = c) :
    fderiv ℝ (sheetBump a b (F ∘ sheetPlane) S.across) p ≠ 0 := by
  have hFc : fderiv ℝ (F ∘ sheetPlane) p = (fderiv ℝ F (sheetPlane p)).comp sheetPlane := by
    rw [fderiv_comp p (hF.differentiable (by simp) _) sheetPlane.differentiableAt,
      sheetPlane.fderiv]
  refine fderiv_sheetBump_ne_zero ha hab (hF.comp sheetPlane.contDiff) H.contDiff_across
    (EuclideanSpace.single 0 1) ?_ ?_ hc (fun hP h0 => ?_) h
  · rw [hFc]
    simp
    exact map_zero _
  · intro h0
    have hd : HasFDerivAt S.across (fderiv ℝ S.across p) p :=
      (H.contDiff_across.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p
    have e₁ := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hl
    have e₂ : HasDerivAt (S.across ∘ fun t : ℝ => p + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (1 / S.ε) 0 := by
      have h' := (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).sub_const (S.X (p 1))).div_const S.ε
      simpa [across, Function.comp_def] using h'
    have := e₂.unique e₁
    rw [h0] at this
    simp [H.ε_pos.ne'] at this
  · refine hreg _ hP (ContinuousLinearMap.ext fun w => ?_)
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L !₂[0, w.1, w.2]) (hFc.symm.trans h0)
    simpa using this

include H in
/-- **The column is regular at the level one.** -/
theorem fderiv_colFun_ne_zero {p : E3} (h : S.colFun p = 1) : fderiv ℝ S.colFun p ≠ 0 := by
  have hd := (contDiff_sheetBump (a := 3) (b := 4)
    (H.contDiff_colPlanar.comp sheetPlane.contDiff) H.contDiff_across).differentiable
    (by simp) p
  rw [show S.colFun = fun q => 1/2 + 3 * sheetBump 3 4 (S.colPlanar ∘ sheetPlane) S.across q
    from rfl, fderiv_const_add, fderiv_const_mul hd, smul_ne_zero_iff]
  refine ⟨three_ne_zero, H.fderiv_sheet_ne_zero (c := 1/6) (by norm_num) (by norm_num)
    H.contDiff_colPlanar (by norm_num) (fun v hv => ?_) (by rw [colFun] at h; linarith)⟩
  exact fderiv_holed_ne_zero (by norm_num) (fun _ => by norm_num) H.inside_col H.apart_col
    H.contDiff_outerQ (fun _ => contDiff_holeQ _) (fun h _ => H.fderiv_outerQ_ne_zero (by linarith))
    (fun i h _ => H.fderiv_holeQ_ne_zero _ (by linarith)) (by show 0 < S.colPlanar v; linarith)
    (by show S.colPlanar v < 1; linarith)

include H in
/-- **The slab is regular at the level two.** -/
theorem fderiv_slabFun_ne_zero {p : E3} (h : S.slabFun p = 2) : fderiv ℝ S.slabFun p ≠ 0 := by
  have hd := (contDiff_sheetBump (a := 1) (b := 2)
    (H.contDiff_slabPlanar.comp sheetPlane.contDiff) H.contDiff_across).differentiable
    (by simp) p
  rw [show S.slabFun = fun q => 1/2 + 3 * sheetBump 1 2 (S.slabPlanar ∘ sheetPlane) S.across q
    from rfl, fderiv_const_add, fderiv_const_mul hd, smul_ne_zero_iff]
  refine ⟨three_ne_zero, H.fderiv_sheet_ne_zero (c := 1/2) (by norm_num) (by norm_num)
    H.contDiff_slabPlanar (by norm_num) (fun v hv => ?_) (by rw [slabFun] at h; linarith)⟩
  exact fderiv_holed_ne_zero (by norm_num) (fun _ => by norm_num) H.inside H.apart
    H.contDiff_outerQ contDiff_holeQ (fun h _ => H.fderiv_outerQ_ne_zero (by linarith))
    (fun i h _ => H.fderiv_holeQ_ne_zero _ (by linarith)) (by show 0 < S.slabPlanar v; linarith)
    (by show S.slabPlanar v < 1; linarith)

include H in
/-- **The nested function is regular at both levels.** -/
theorem fderiv_slabG_ne_zero {p : E3} (h : S.slabG p = 1 ∨ S.slabG p = 2) :
    fderiv ℝ S.slabG p ≠ 0 := by
  have := fderiv_nested_ne_zero (a := S.slabFun) (b := S.colFun) (p := id) (x := p) continuousAt_id
    H.contDiff_slabFun.continuous.continuousAt H.contDiff_slabG.continuous.continuousAt
    (Eventually.of_forall fun _ => H.slabFun_le_of_colFun_le)
    (fun h => H.fderiv_colFun_ne_zero h) (fun h => H.fderiv_slabFun_ne_zero h) h
  exact this

end IsGood

end SheetData

end FarFloer.HaydenSundberg

end
