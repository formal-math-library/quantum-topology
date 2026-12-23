/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.SmoothCells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PatternSigns

/-!
# The five cells of a pattern are regular

Five cells that read in the model as the tetrahedra of the ball after the reordering of corners
are smooth along the pieces, with the orientation of the reordering.  At the middle of a face each
is the affine map given by the three common points of the plane and by one level, so two cells of a
side read as one affine chart there and two cells of different sides have one germ.

## Main definitions

* `DefectTQFT.MoveBall.commonPlace`: the point of the plane under a point of a face.

## Main results

* `DefectTQFT.MoveBall.eventually_cellChart_face`: a cell at the middle of a face.
* `DefectTQFT.MoveBall.isInnerRegular_of_reslot`: regularity of the two systems.
* `DefectTQFT.MoveBall.germ_of_reslot`: the germs at the free faces agree.
* `DefectTQFT.MoveBall.isInnerRegular_patternCells`, `DefectTQFT.MoveBall.germ_patternCells`: both
  for the cells of a pattern.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary leg)
open ModelBall (point point_face_comm)
open TetraSystem (inward faceWeights succAbove_place succAbove_place_comm)

variable (o : Equiv.Perm (Fin 5)) (l : Fin 5)

theorem isPiecePoint_reslot {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) :
    IsPiecePoint (reslot o l w) := by
  have hb := corner_bijective o l
  rcases h with ⟨h₁, h₂⟩ | ⟨j, h₀, hj, h⟩
  · refine Or.inl ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [bary_reslot]; exact h₁ _
    · rw [bary_reslot, bary_reslot]; exact h₂ _ _ (hb.1.ne hab)
  · obtain ⟨a, rfl⟩ := hb.2 j
    refine Or.inr ⟨a, ?_, ?_, fun b hba => ?_⟩ <;> simp only [bary_reslot]
    exacts [h₀, hj, h _ (hb.1.ne hba)]

/-- The point of the plane under a point of the face opposite `j`. -/
def commonPlace (j : Fin 4) (u v : ℝ) : ℝ × ℝ :=
  ∑ i, faceWeights u v i • position (o.symm (l.succAbove (j.succAbove i)))

theorem facePlace_reslot {j J : Fin 4} (hJ : corner o l J = j) (u v s : ℝ) :
    facePlace (o.symm l) J (reslot o l (inward j u v s)) = commonPlace o l j u v := by
  set x := inward j u v s
  let h : Fin 4 → ℝ × ℝ := fun b =>
    (bary x b + bary x j / 3) • position (o.symm (l.succAbove b))
  have hq : ∀ a, o.symm (l.succAbove (corner o l a)) = quad (o.symm l) a := fun a => by
    rw [succAbove_corner, Equiv.symm_apply_apply]
  have hsum : ∑ i, h (corner o l (J.succAbove i)) = ∑ i, h (j.succAbove i) := by
    have e := Fin.sum_univ_succAbove (fun a => h (corner o l a)) J
    rw [(corner_bijective o l).sum_comp h, Fin.sum_univ_succAbove h j, hJ] at e
    exact (add_left_cancel e).symm
  have hx : bary x = Fin.insertNth (α := fun _ => ℝ) j (s / 4)
      (fun i => faceWeights u v i - s / 12) := TetraSystem.bary_inward j (u, v, s)
  calc facePlace (o.symm l) J (reslot o l x) = ∑ i, h (corner o l (J.succAbove i)) := by
        simp only [facePlace, h, bary_reslot, hq, hJ]
    _ = ∑ i, h (j.succAbove i) := hsum
    _ = commonPlace o l j u v := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h, hx, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        congr 1
        ring

/-- The two faces of two cells lie over one triangle of the pentagon. -/
theorem commonPlace_comm {l m : Fin 5} (h : m ≠ l) (u v : ℝ) :
    commonPlace o l (TetraSystem.place l m) u v = commonPlace o m (TetraSystem.place m l) u v := by
  simp only [commonPlace, succAbove_place_comm h]

theorem commonPlace_eq_affine (j : Fin 4) (u v : ℝ) :
    commonPlace o l j u v = commonPlace o l j 0 0 +
      u • (position (o.symm (l.succAbove (j.succAbove 0))) -
        position (o.symm (l.succAbove (j.succAbove 2)))) +
      v • (position (o.symm (l.succAbove (j.succAbove 1))) -
        position (o.symm (l.succAbove (j.succAbove 2)))) := by
  simp [commonPlace, faceWeights, Fin.sum_univ_three]
  module

/-- Three points of the pentagon are not on a line. -/
theorem cross_position_ne_zero {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ((position a).1 - (position c).1) * ((position b).2 - (position c).2) -
      ((position a).2 - (position c).2) * ((position b).1 - (position c).1) ≠ 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hac
      | norm_num [position]

/-- Faces of two stacked layers look at each other; those of the two sides the same way. -/
theorem isUpper_eq_iff {L M : Fin 5} {J J' : Fin 4} (h : quad L J = M) (h' : quad M J' = L) :
    DualModel.isUpper J = DualModel.isUpper J' ↔ layerSide L ≠ layerSide M := by
  revert L M J J'
  unfold layerSide quad DualModel.isUpper
  decide

theorem quad_of_corner {l m : Fin 5} (h : m ≠ l) {J : Fin 4}
    (hJ : corner o l J = TetraSystem.place l m) : quad (o.symm l) J = o.symm m := by
  have e := congrArg l.succAbove hJ
  rw [succAbove_corner, succAbove_place h] at e
  rw [← e, Equiv.symm_apply_apply]

variable {τ : Fin 5 → ℝ × ℝ → ℝ} (hτ : IsTilt τ) {K : Set (ℝ × ℝ × ℝ)}

/-- A point of the face opposite `j` in the coordinates of the model. -/
theorem cellChart_inward_face (f : C(stdSimplex ℝ (Fin 4), K)) (j : Fin 4) {u v : ℝ}
    (hu : |u| < 1 / 6) (hv : |v| < 1 / 6) :
    cellChart f (inward j u v 0) =
      f (stdSimplex.map j.succAbove ⟨_, TetraSystem.faceWeights_mem hu hv⟩) := by
  have e : bary (inward j u v 0) =
      (stdSimplex.map j.succAbove ⟨_, TetraSystem.faceWeights_mem hu hv⟩ : Fin 4 → ℝ) := by
    rw [TetraSystem.bary_inward_face, stdSimplex.map_coe]
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same, FunOnFinite.linearMap_apply_apply]
      simp [Fin.succAbove_ne]
    · rw [Fin.insertNth_apply_succAbove, FunOnFinite.linearMap_apply_apply]
      simp [Finset.sum_filter]
      rfl
  rw [cellChart_of_mem f (e ▸ (stdSimplex.map j.succAbove ⟨_, TetraSystem.faceWeights_mem hu hv⟩).2)]
  exact congrArg (fun y => (f y : ℝ × ℝ × ℝ)) (Subtype.ext e)

/-- **A cell at the middle of a face.** -/
theorem eventually_cellChart_face (f : C(stdSimplex ℝ (Fin 4), K))
    (hf : ∀ w ∈ solid, cellChart f w = cellMap τ (o.symm l) (reslot o l w)) {j J : Fin 4}
    (hJ : corner o l J = j) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 → cellChart f (inward j w.1 w.2.1 w.2.2) =
      ((commonPlace o l j w.1 w.2.1).1, (commonPlace o l j w.1 w.2.1).2,
        faceLevel (o.symm l) J + faceRate J * w.2.2) := by
  have hin : Continuous fun w : ℝ × ℝ × ℝ => inward j w.1 w.2.1 w.2.2 := by
    unfold inward; fun_prop
  have h0 : reslot o l (inward j 0 0 0) = leg J 1 := by
    refine DualModel.bary_injective (funext fun a => ?_)
    rw [bary_reslot, TetraSystem.bary_inward_face, TetraSystem.bary_leg_one]
    rcases Fin.eq_self_or_eq_succAbove J a with rfl | ⟨k, rfl⟩
    · rw [hJ, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq
        (show corner o l (J.succAbove k) ≠ j from fun e =>
          Fin.succAbove_ne J k ((corner_bijective o l).1 (e.trans hJ.symm)))
      rw [← hi, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      fin_cases i <;> simp [faceWeights]
  have hface := (((contDiff_reslot o l).continuous.comp hin).tendsto' 0 (leg J 1) h0).eventually
    (eventually_cellMap_face (τ := τ) (o.symm l) J)
  have hpos : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, ∀ i, 0 < faceWeights w.1 w.2.1 i - w.2.2 / 12 := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ => faceWeights w.1 w.2.1 i - w.2.2 / 12 := by
      fin_cases i <;> simp [faceWeights] <;> fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by fin_cases i <;> simp [faceWeights]))
  filter_upwards [hface, hpos] with w hw hp hz
  have hb := TetraSystem.bary_inward j w
  have hsol : inward j w.1 w.2.1 w.2.2 ∈ solid := fun a => by
    rw [hb]
    rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
    · rw [Fin.insertNth_apply_same]; positivity
    · rw [Fin.insertNth_apply_succAbove]; exact (hp i).le
  rw [hf _ hsol]
  refine (hw (reslot_mem o l hsol)).trans ?_
  simp only [Function.comp_apply]
  rw [facePlace_reslot o l hJ, bary_reslot, hJ, hb, Fin.insertNth_apply_same]
  simp [mul_div_cancel₀]

variable {o} {P : Finset (Fin 5)} (F : FiveCells ballSpace P) (σ : Bool)
  (ho : ∀ m, o m ∈ P ↔ layerSide m = false)
  (hF : ∀ l, ∀ w ∈ solid, cellChart (F.cell l) w = cellMap τ (o.symm l) (reslot o l w))

include hF in
/-- Two cells that agree on their common face have one level there. -/
theorem faceLevel_eq {l m : Fin 5} (h : m ≠ l) {J J' : Fin 4}
    (hJ : corner o l J = TetraSystem.place l m) (hJ' : corner o m J' = TetraSystem.place m l)
    (he : ∀ y y', point l y = point m y' → F.cell l y = F.cell m y') :
    faceLevel (o.symm l) J = faceLevel (o.symm m) J' := by
  have hu : |(0 : ℝ)| < 1 / 6 := by norm_num
  have e₁ := (eventually_cellChart_face o l (F.cell l) (hF l) hJ).self_of_nhds le_rfl
  have e₂ := (eventually_cellChart_face o m (F.cell m) (hF m) hJ').self_of_nhds le_rfl
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at e₁ e₂
  rw [cellChart_inward_face _ _ hu hu] at e₁ e₂
  rw [he _ _ (point_face_comm h _), e₂] at e₁
  exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e₁).symm

include ho hF in
/-- **Two cells of a side read as one affine chart across their face.** -/
theorem sew_of_reslot {i : Bool} {l m : Fin 5} (hl : l ∈ sideSet P i) (hm : m ∈ sideSet P i)
    (h : m ≠ l) :
    (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞
        (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m) (TetraSystem.place m l)) q) ∧
      det3 (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
          (TetraSystem.place m l)) 0 (1, 0, 0))
        (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
          (TetraSystem.place m l)) 0 (0, 1, 0))
        (fderiv ℝ (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
          (TetraSystem.place m l)) 0 (0, 0, 1)) ≠ 0 := by
  obtain ⟨J, hJ⟩ := (corner_bijective o l).2 (TetraSystem.place l m)
  obtain ⟨J', hJ'⟩ := (corner_bijective o m).2 (TetraSystem.place m l)
  have hlev := faceLevel_eq F hF h hJ hJ' fun y y' => (F.cell_eq_iff i l hl m hm y y').2
  have hrate : faceRate J = -faceRate J' := by
    have e := isUpper_eq_iff (quad_of_corner o h hJ) (quad_of_corner o h.symm hJ')
    rw [(mem_sideSet_iff l ho i).1 hl, (mem_sideSet_iff m ho i).1 hm] at e
    unfold faceRate
    cases hu : DualModel.isUpper J <;> cases hu' : DualModel.isUpper J' <;> simp_all
  set j := TetraSystem.place l m
  set A := position (o.symm (l.succAbove (j.succAbove 0))) -
    position (o.symm (l.succAbove (j.succAbove 2)))
  set B := position (o.symm (l.succAbove (j.succAbove 1))) -
    position (o.symm (l.succAbove (j.succAbove 2)))
  set C := commonPlace o l j 0 0
  set r := faceRate J'
  let D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (A.1, A.2, 0) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (B.1, B.2, 0) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (0, 0, r)
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (C.1, C.2, faceLevel (o.symm l) J) + D w
  have hG : ∀ (w : ℝ × ℝ × ℝ), G w = ((commonPlace o l j w.1 w.2.1).1,
      (commonPlace o l j w.1 w.2.1).2, faceLevel (o.symm l) J + r * w.2.2) := fun w => by
    rw [commonPlace_eq_affine]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [G, D, A, B, C] <;> ring
  have heq : cellSew (F.cell l) (F.cell m) j (TetraSystem.place m l) =ᶠ[𝓝 0] G := by
    have hneg : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) := by fun_prop
    filter_upwards [(hneg.tendsto' 0 0 (by simp)).eventually
      (eventually_cellChart_face o l (F.cell l) (hF l) hJ),
      eventually_cellChart_face o m (F.cell m) (hF m) hJ'] with w a b
    rw [hG, cellSew]
    split
    next hz =>
      rw [a (by simpa using hz), hrate]
      simp [r]
    next hz =>
      rw [b (not_le.1 hz).le, ← hlev, commonPlace_comm o h.symm]
  refine ⟨heq.eventuallyEq_nhds.mono fun q hq => ?_, ?_⟩
  · exact (contDiff_const.add D.contDiff).contDiffAt.congr_of_eventuallyEq hq
  · rw [heq.fderiv_eq, show fderiv ℝ G 0 = D from (D.hasFDerivAt.const_add _).fderiv]
    have hinj : Function.Injective fun i => o.symm (l.succAbove (j.succAbove i)) :=
      o.symm.injective.comp (l.succAbove_right_injective.comp j.succAbove_right_injective)
    have hX := cross_position_ne_zero (hinj.ne (show (0 : Fin 3) ≠ 1 by decide))
      (hinj.ne (show (1 : Fin 3) ≠ 2 by decide)) (hinj.ne (show (0 : Fin 3) ≠ 2 by decide))
    have hr : r ≠ 0 := by
      simp only [r, faceRate]
      cases DualModel.isUpper J' <;> simp [rate]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero hr hX)
    simp [det3, D, A, B]
    ring

include hτ hF in
/-- The cells are smooth along the pieces and keep there the sign of the reordering. -/
theorem piece_of_reslot (l : Fin 5) {p : ℝ × ℝ × ℝ} (hP : IsPiecePoint p) (c : ℝ)
    (hc : 0 < c * det3 (fderiv ℝ (reslot o l) p (1, 0, 0)) (fderiv ℝ (reslot o l) p (0, 1, 0))
      (fderiv ℝ (reslot o l) p (0, 0, 1))) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (cellChart (F.cell l)) q) ∧
      0 < c * det3 (fderiv ℝ (cellChart (F.cell l)) p (1, 0, 0))
        (fderiv ℝ (cellChart (F.cell l)) p (0, 1, 0))
        (fderiv ℝ (cellChart (F.cell l)) p (0, 0, 1)) := by
  have hR := isPiecePoint_reslot o l hP
  have hr := contDiff_reslot o l
  have heq : ∀ q ∈ DualModel.openTetrahedron,
      cellChart (F.cell l) =ᶠ[𝓝 q] cellMap τ (o.symm l) ∘ reslot o l := fun q hq => by
    filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hq] with x hx
    exact hF l x fun i => (hx i).le
  have hev := hr.continuous.continuousAt.eventually
    (eventually_contDiffAt_cellMap hτ (o.symm l) hR)
  constructor
  · filter_upwards [hev,
      DualModel.isOpen_openTetrahedron.mem_nhds hP.mem_openTetrahedron] with q hq hqT
    exact (hq.comp q hr.contDiffAt).congr_of_eventuallyEq (heq q hqT)
  · rw [(heq p hP.mem_openTetrahedron).fderiv_eq,
      fderiv_comp p (hev.self_of_nhds.differentiableAt (by simp))
        (hr.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map, mul_left_comm]
    exact mul_pos (det3_cellMap_pos hτ (o.symm l) hR) hc

include hτ ho hF in
/-- **The two systems are regular inside** when the signs are those of the reorderings. -/
theorem isInnerRegular_of_reslot (hsign : ∀ i, ∀ l ∈ sideSet P i,
    ∀ w, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot o l) w (1, 0, 0)) (fderiv ℝ (reslot o l) w (0, 1, 0))
        (fderiv ℝ (reslot o l) w (0, 0, 1))) (i : Bool) :
    (F.system σ i).IsInnerRegular :=
  F.isInnerRegular σ i (fun l hl p hp => (piece_of_reslot hτ F hF l (isPiecePoint_of_mem hp) _ (hsign i l hl p)).1)
    (fun l hl p hp => (piece_of_reslot hτ F hF l (isPiecePoint_of_mem hp) _ (hsign i l hl p)).2)
    fun _ hl _ hm hne => sew_of_reslot F ho hF hl hm hne.symm

include ho hF in
/-- **The germs at the free faces agree.** -/
theorem germ_of_reslot : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    cellChart (F.cell a) (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
      cellChart (F.cell b) (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2) := by
  intro a ha b hb
  have h : b ≠ a := fun e => hb (e ▸ ha)
  obtain ⟨J, hJ⟩ := (corner_bijective o a).2 (TetraSystem.place a b)
  obtain ⟨J', hJ'⟩ := (corner_bijective o b).2 (TetraSystem.place b a)
  have hlev := faceLevel_eq F hF h hJ hJ' (F.cell_eq_of_point_eq a ha b hb)
  have hrate : faceRate J = faceRate J' := by
    have e := isUpper_eq_iff (quad_of_corner o h hJ) (quad_of_corner o h.symm hJ')
    rw [(mem_sideSet_iff a ho false).1 ha,
      (mem_sideSet_iff b ho true).1 (Finset.mem_compl.2 hb)] at e
    rw [faceRate, faceRate, e.2 Bool.false_ne_true]
  filter_upwards [eventually_cellChart_face o a (F.cell a) (hF a) hJ,
    eventually_cellChart_face o b (F.cell b) (hF b) hJ'] with w x y hz
  rw [x hz, y hz, hlev, hrate, commonPlace_comm o h]

include hτ ho in
/-- **The systems of a pattern are regular inside.** -/
theorem isInnerRegular_patternCells (hsign : ∀ i, ∀ l ∈ sideSet P i,
    ∀ w, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot o l) w (1, 0, 0)) (fderiv ℝ (reslot o l) w (0, 1, 0))
        (fderiv ℝ (reslot o l) w (0, 0, 1))) (i : Bool) :
    ((patternCells τ (fun l => (hτ l).1.continuous) o ho).system σ i).IsInnerRegular :=
  isInnerRegular_of_reslot hτ _ σ ho
    (fun l _ hw => cellChart_patternCell τ (fun l => (hτ l).1.continuous) o l hw) hsign i

include hτ ho in
/-- **The germs of a pattern at the free faces agree.** -/
theorem germ_patternCells : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    cellChart ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell a)
        (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
      cellChart ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell b)
        (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2) :=
  germ_of_reslot _ ho fun l _ hw =>
    cellChart_patternCell τ (fun l => (hτ l).1.continuous) o l hw

end DefectTQFT.MoveBall

end
