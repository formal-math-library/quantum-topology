/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.SmoothSew

/-!
# The cells of a pattern squeezed towards their centres

The model tetrahedron is squeezed radially: a ball around the centre is scaled down by the factor
`1 / 50` and a neighbourhood of the boundary stays.  Five cells read after the squeeze are five
cells, with the same points on the faces, and those of a pattern stay regular along the pieces,
across the faces and at the free faces.

## Main definitions

* `DefectTQFT.MoveBall.squeeze`: the squeeze.
* `DefectTQFT.MoveBall.squeezeCoord`: the squeeze in barycentric coordinates.
* `DefectTQFT.MoveBall.FiveCells.precompose`: five cells read after a map fixing the faces.
* `DefectTQFT.MoveBall.squeezedCells`: the squeezed cells of a pattern.

## Main results

* `DefectTQFT.MoveBall.squeeze_bijOn`, `DefectTQFT.MoveBall.det3_squeeze_pos`.
* `DefectTQFT.MoveBall.piece_squeezedCells`, `DefectTQFT.MoveBall.sew_squeezedCells`,
  `DefectTQFT.MoveBall.germ_squeezedCells`, `DefectTQFT.MoveBall.isInnerRegular_squeezedCells`.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)
open TetraSystem (inward)
open ModelBall (point point_apply)

/-! ### The squeeze -/

/-- The square of the Euclidean distance from the centre of the model. -/
def radiusSq (w : ℝ × ℝ × ℝ) : ℝ :=
  w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2

/-- The square of the radius up to which the squeeze is linear. -/
def innerRadiusSq : ℝ :=
  (17 / 40) ^ 2

/-- The square of the radius from which on the squeeze is the identity. -/
def outerRadiusSq : ℝ :=
  (89 / 200) ^ 2

/-- The factor of the squeeze at a squared distance. -/
def squeezeRate (s : ℝ) : ℝ :=
  1 / 50 + 49 / 50 *
    Real.smoothTransition ((s - innerRadiusSq) / (outerRadiusSq - innerRadiusSq))

/-- **The squeeze towards the centre.** -/
def squeeze (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeezeRate (radiusSq w) • w

theorem squeezeRate_mem (s : ℝ) : squeezeRate s ∈ Icc (1 / 50 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg ((s - innerRadiusSq) / (outerRadiusSq - innerRadiusSq))
  have h₁ := Real.smoothTransition.le_one ((s - innerRadiusSq) / (outerRadiusSq - innerRadiusSq))
  constructor <;> unfold squeezeRate <;> linarith

theorem squeezeRate_pos (s : ℝ) : 0 < squeezeRate s :=
  lt_of_lt_of_le (by norm_num) (squeezeRate_mem s).1

theorem monotone_squeezeRate : Monotone squeezeRate := fun s t h => by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  have := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h innerRadiusSq) hd.le)
  unfold squeezeRate
  linarith

theorem contDiff_squeezeRate : ContDiff ℝ ∞ squeezeRate :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- Near the centre the squeeze is linear. -/
theorem squeeze_eq_smul {w : ℝ × ℝ × ℝ} (h : radiusSq w ≤ innerRadiusSq) :
    squeeze w = (1 / 50 : ℝ) • w := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeeze, squeezeRate, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero, add_zero]

/-- Away from the centre the squeeze is the identity. -/
theorem squeeze_eq_self {w : ℝ × ℝ × ℝ} (h : outerRadiusSq ≤ radiusSq w) : squeeze w = w := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeeze, squeezeRate, Real.smoothTransition.one_of_one_le
    ((one_le_div hd).2 (by linarith))]
  norm_num

theorem squeeze_zero : squeeze 0 = 0 :=
  smul_zero _

theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by
  unfold radiusSq
  fun_prop

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  (contDiff_squeezeRate.comp contDiff_radiusSq).smul contDiff_id

theorem radiusSq_squeeze (w : ℝ × ℝ × ℝ) :
    radiusSq (squeeze w) = squeezeRate (radiusSq w) ^ 2 * radiusSq w := by
  simp only [squeeze, radiusSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem squeeze_injective : Function.Injective squeeze := fun w w' h => by
  have hr := congrArg radiusSq h
  rw [radiusSq_squeeze, radiusSq_squeeze] at hr
  have mono : ∀ {s t : ℝ}, 0 ≤ s → s < t → squeezeRate s ^ 2 * s < squeezeRate t ^ 2 * t :=
    fun {s t} hs hst => by
    have := squeezeRate_pos s
    have h₂ : squeezeRate s ^ 2 ≤ squeezeRate t ^ 2 :=
      pow_le_pow_left₀ this.le (monotone_squeezeRate hst.le) 2
    calc squeezeRate s ^ 2 * s < squeezeRate s ^ 2 * t := by
          exact mul_lt_mul_of_pos_left hst (by positivity)
      _ ≤ squeezeRate t ^ 2 * t := mul_le_mul_of_nonneg_right h₂ (hs.trans hst.le)
  have hn : ∀ x : ℝ × ℝ × ℝ, 0 ≤ radiusSq x := fun x => by unfold radiusSq; positivity
  have e : radiusSq w = radiusSq w' := by
    rcases lt_trichotomy (radiusSq w) (radiusSq w') with hlt | he | hlt
    · exact absurd hr (mono (hn w) hlt).ne
    · exact he
    · exact absurd hr.symm (mono (hn w') hlt).ne
  simp only [squeeze, e] at h
  exact smul_right_injective _ (squeezeRate_pos _).ne' h

theorem bary_smul (c : ℝ) (w : ℝ × ℝ × ℝ) (i : Fin 4) :
    bary (c • w) i = c * bary w i + (1 - c) / 4 := by
  fin_cases i <;> simp [bary] <;> ring

/-- A point outside or next to the boundary is not near the centre. -/
theorem outerRadiusSq_le {w : ℝ × ℝ × ℝ} {i : Fin 4} (h : bary w i ≤ 1 / 1000) :
    outerRadiusSq ≤ radiusSq w := by
  simp only [outerRadiusSq, radiusSq]
  fin_cases i <;> simp [bary] at h <;>
    nlinarith [sq_nonneg (w.2.1 + 2 * w.2.2), sq_nonneg (w.2.1 - 2 * w.2.2),
      sq_nonneg (w.1 + 2 * w.2.2), sq_nonneg (w.1 - 2 * w.2.2), sq_nonneg w.1, sq_nonneg w.2.1]

/-- The squeeze fixes the boundary. -/
theorem squeeze_boundary {w : ℝ × ℝ × ℝ} {i : Fin 4} (h : bary w i = 0) : squeeze w = w :=
  squeeze_eq_self (outerRadiusSq_le (h.le.trans (by norm_num)))

theorem squeeze_mem {w : ℝ × ℝ × ℝ} (hw : w ∈ solid) : squeeze w ∈ solid := fun i => by
  rw [squeeze, bary_smul]
  obtain ⟨h₀, h₁⟩ := squeezeRate_mem (radiusSq w)
  exact add_nonneg (mul_nonneg (squeezeRate_pos _).le (hw i)) (by linarith)

theorem squeeze_mem_iff {w : ℝ × ℝ × ℝ} : squeeze w ∈ solid ↔ w ∈ solid := by
  refine ⟨fun h => by_contra fun hn => ?_, squeeze_mem⟩
  obtain ⟨i, hi⟩ := not_forall.1 hn
  rw [squeeze_eq_self (outerRadiusSq_le ((not_le.1 hi).le.trans (by norm_num)))] at h
  exact hn h

/-- **The squeeze is a bijection of the tetrahedron.** -/
theorem squeeze_bijOn : BijOn squeeze solid solid := by
  refine ⟨fun _ => squeeze_mem, squeeze_injective.injOn, fun y hy => ?_⟩
  have hc : Continuous fun t : ℝ => t * squeezeRate (radiusSq (t • y)) :=
    continuous_id.mul ((contDiff_squeezeRate.comp contDiff_radiusSq).continuous.comp
      (continuous_id.smul continuous_const))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 50 by norm_num) hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa using (squeezeRate_mem _).2,
      by linarith [(squeezeRate_mem (radiusSq ((50 : ℝ) • y))).1]⟩)
  have e : squeeze (t • y) = y := by
    rw [squeeze, smul_smul, mul_comm, show t * _ = 1 from ht, one_smul]
  exact ⟨t • y, squeeze_mem_iff.1 (e.symm ▸ hy), e⟩

/-- **The squeeze keeps the orientation.** -/
theorem det3_squeeze_pos (w : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ squeeze w (1, 0, 0)) (fderiv ℝ squeeze w (0, 1, 0))
      (fderiv ℝ squeeze w (0, 0, 1)) := by
  set d := deriv squeezeRate (radiusSq w)
  have hv : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ squeeze w v = squeezeRate (radiusSq w) • v +
      (d * (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2))) • w := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have h₁ : HasDerivAt (fun t : ℝ => squeeze (w + t • v)) (fderiv ℝ squeeze w v) 0 :=
      (contDiff_squeeze.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
        (by simp)
    have hq : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * (a * b)) 0 := fun a b => by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a |>.fun_pow 2).congr_deriv ?_
      simp
      ring
    have hr : HasDerivAt (fun t : ℝ => radiusSq (w + t • v))
        (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2)) 0 := by
      refine (((hq w.1 v.1).add (hq w.2.1 v.2.1)).add (hq w.2.2 v.2.2)).congr_deriv ?_
      ring
    have h₂ : HasDerivAt (fun t : ℝ => squeeze (w + t • v)) (squeezeRate (radiusSq w) • v +
        (d * (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2))) • w) 0 := by
      refine ((((contDiff_squeezeRate.differentiable (by simp) (radiusSq w)).hasDerivAt
        |>.comp_of_eq 0 hr (by simp)).smul hl)).congr_deriv ?_
      simp [d]
    exact h₁.unique h₂
  have hpos := squeezeRate_pos (radiusSq w)
  have hd : 0 ≤ d * radiusSq w :=
    mul_nonneg monotone_squeezeRate.deriv_nonneg (by unfold radiusSq; positivity)
  rw [hv, hv, hv]
  refine lt_of_lt_of_eq
    (mul_pos (pow_pos hpos 2) (show 0 < squeezeRate (radiusSq w) + 2 * (d * radiusSq w) by
      linarith)) ?_
  simp [det3, radiusSq]
  ring

/-- Scaling down keeps the points of the pieces. -/
theorem IsPiecePoint.smul {w : ℝ × ℝ × ℝ} (h : IsPiecePoint w) {c : ℝ} (h₀ : 0 < c)
    (h₁ : c ≤ 1) : IsPiecePoint (c • w) := by
  rcases h with ⟨ha, hb⟩ | ⟨j, hj₀, hj, h⟩
  · refine Or.inl ⟨fun i => ?_, fun i k hik => ?_⟩ <;> simp only [bary_smul]
    · nlinarith [ha i]
    · nlinarith [hb i k hik]
  · have e : ∀ i ≠ j, bary (c • w) i = (1 - bary (c • w) j) / 3 := fun i hi => by
      rw [bary_smul, bary_smul, h i hi]
      ring
    have hp : 0 < bary (c • w) j := by
      rw [bary_smul]
      nlinarith
    have hle : bary (c • w) j ≤ 1 / 4 := by
      rw [bary_smul]
      nlinarith
    rcases le_or_gt (bary (c • w) j) (1 / 400) with hs | hs
    · exact Or.inr ⟨j, hp, hs, e⟩
    · have hb : ∀ i ≠ j, 1 / 4 ≤ bary (c • w) i := fun i hi => by rw [e i hi]; linarith
      refine Or.inl ⟨fun i => ?_, fun i k hik => ?_⟩
      · rcases eq_or_ne i j with rfl | hi
        exacts [hs, by linarith [hb i hi]]
      · rcases eq_or_ne i j with rfl | hi
        · linarith [hb k hik.symm]
        · rcases eq_or_ne k j with rfl | hk
          · linarith [hb i hi]
          · linarith [hb i hi, hb k hk]

/-- Near the middle of a face the squeeze is the identity. -/
theorem eventually_squeeze_inward (j : Fin 4) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0,
      squeeze (inward j w.1 w.2.1 w.2.2) = inward j w.1 w.2.1 w.2.2 := by
  have hc : Continuous fun w : ℝ × ℝ × ℝ => w.2.2 / 4 := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show ((0 : ℝ × ℝ × ℝ).2.2) / 4 < 1 / 1000 by norm_num))] with w hw
  refine squeeze_eq_self (outerRadiusSq_le (i := j) ?_)
  rw [TetraSystem.bary_inward, Fin.insertNth_apply_same]
  exact hw.le

/-- The squeeze in barycentric coordinates. -/
def squeezeCoord : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) where
  toFun y := ⟨bary (squeeze (∑ i, y i • vertex i)),
    squeeze_mem fun i => by
      rw [DualModel.bary_combination _ (stdSimplex.sum_eq_one y)]
      exact stdSimplex.zero_le y i,
    DualModel.sum_bary _⟩
  continuous_toFun := (DualModel.continuous_bary.comp (contDiff_squeeze.continuous.comp
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const))).subtype_mk _

theorem squeezeCoord_bary {w : ℝ × ℝ × ℝ} (h : bary w ∈ stdSimplex ℝ (Fin 4)) :
    squeezeCoord ⟨bary w, h⟩ =
      ⟨bary (squeeze w), squeeze_mem h.1, DualModel.sum_bary _⟩ := by
  refine Subtype.ext ?_
  show bary (squeeze (∑ i, bary w i • vertex i)) = bary (squeeze w)
  rw [DualModel.sum_bary_smul_vertex]

theorem exists_bary_eq (y : stdSimplex ℝ (Fin 4)) :
    ∃ w : ℝ × ℝ × ℝ, ∃ h : bary w ∈ stdSimplex ℝ (Fin 4), y = ⟨bary w, h⟩ := by
  have e := DualModel.bary_combination _ (stdSimplex.sum_eq_one y)
  exact ⟨∑ i, y i • vertex i, e.symm ▸ y.2, Subtype.ext e.symm⟩

theorem squeezeCoord_bijective : Function.Bijective squeezeCoord := by
  constructor
  · intro y y' h
    obtain ⟨w, hw, rfl⟩ := exists_bary_eq y
    obtain ⟨w', hw', rfl⟩ := exists_bary_eq y'
    rw [squeezeCoord_bary, squeezeCoord_bary, Subtype.ext_iff] at h
    exact Subtype.ext (congrArg bary (squeeze_injective (DualModel.bary_injective h)))
  · intro y
    obtain ⟨w, hw, rfl⟩ := exists_bary_eq y
    obtain ⟨x, hx, e⟩ := squeeze_bijOn.surjOn (show w ∈ solid from hw.1)
    exact ⟨_, (squeezeCoord_bary (w := x) ⟨hx, DualModel.sum_bary x⟩).trans
      (Subtype.ext (congrArg bary e))⟩

theorem squeezeCoord_fix (y : stdSimplex ℝ (Fin 4)) (i : Fin 4) (h : y i = 0) :
    squeezeCoord y = y := by
  obtain ⟨w, hw, rfl⟩ := exists_bary_eq y
  rw [squeezeCoord_bary]
  exact Subtype.ext (congrArg bary (squeeze_boundary h))

theorem cellChart_comp_squeezeCoord {K : Set (ℝ × ℝ × ℝ)} (f : C(stdSimplex ℝ (Fin 4), K)) :
    cellChart (f.comp squeezeCoord) = cellChart f ∘ squeeze := by
  funext w
  by_cases h : bary w ∈ stdSimplex ℝ (Fin 4)
  · rw [cellChart_of_mem _ h, Function.comp_apply,
      cellChart_of_mem f (w := squeeze w) ⟨squeeze_mem h.1, DualModel.sum_bary _⟩,
      ContinuousMap.comp_apply, squeezeCoord_bary]
  · have hn : squeeze w = w := by
      obtain ⟨i, hi⟩ := not_forall.1 fun hw => h ⟨hw, DualModel.sum_bary w⟩
      exact squeeze_eq_self (outerRadiusSq_le ((not_le.1 hi).le.trans (by norm_num)))
    have hc : bary (0 : ℝ × ℝ × ℝ) = fun _ => 1 / 4 := by
      funext i
      fin_cases i <;> simp [bary]
    have h0 : bary (0 : ℝ × ℝ × ℝ) ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun i => by rw [hc]; norm_num, DualModel.sum_bary _⟩
    have hcentre : squeezeCoord TetraSystem.centre = TetraSystem.centre := by
      have e : TetraSystem.centre = ⟨bary (0 : ℝ × ℝ × ℝ), h0⟩ := Subtype.ext hc.symm
      rw [e, squeezeCoord_bary]
      exact Subtype.ext (congrArg bary squeeze_zero)
    rw [Function.comp_apply, hn, cellChart, cellChart, dif_neg h, dif_neg h,
      ContinuousMap.comp_apply, hcentre]

/-! ### Five cells after a map that fixes the faces -/

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P)

/-- **Five cells read after a bijection of the simplex that fixes its faces.** -/
def precompose (φ : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4))) (hφ : Function.Bijective φ)
    (hfix : ∀ y i, y i = 0 → φ y = y) : FiveCells K P :=
  have hback : ∀ {y i}, φ y i = 0 → φ y = y := fun {y i} h => hφ.1 (hfix (φ y) i h)
  have hzero : ∀ {l m : Fin 5}, m ≠ l → ∀ {y}, point l (φ y) m = 0 ∨ point l y m = 0 →
      φ y = y := fun {l m} hm {y} h => by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hm
    simp only [point_apply] at h
    exact h.elim hback (hfix y a)
  have hpoint : ∀ {l l' : Fin 5} {y y'}, point l (φ y) = point l' (φ y') ↔
      point l y = point l' y' := fun {l l' y y'} => by
    rcases eq_or_ne l l' with rfl | hne
    · exact ⟨fun h => by rw [hφ.1 (ModelBall.point_injective l h)],
        fun h => by rw [ModelBall.point_injective l h]⟩
    constructor <;> intro h
    · have e₁ : φ y = y := hzero hne.symm (Or.inl (by rw [h, ModelBall.point_apply_self]))
      have e₂ : φ y' = y' := hzero hne (Or.inl (by rw [← h, ModelBall.point_apply_self]))
      rwa [e₁, e₂] at h
    · rw [hzero hne.symm (y := y) (Or.inr (by rw [h, ModelBall.point_apply_self])),
        hzero hne (y := y') (Or.inr (by rw [← h, ModelBall.point_apply_self]))]
      exact h
  { cell := fun l => (F.cell l).comp φ
    cell_eq_iff := fun i l hl l' hl' y y' => (F.cell_eq_iff i l hl l' hl' _ _).trans hpoint
    exists_cell := fun i x => by
      obtain ⟨l, hl, y, hy⟩ := F.exists_cell i x
      obtain ⟨y, rfl⟩ := hφ.2 y
      exact ⟨l, hl, y, hy⟩
    mem_frontier_iff := fun i l hl y => by
      refine (F.mem_frontier_iff i l hl (φ y)).trans ⟨?_, ?_⟩ <;> rintro ⟨m, hm, h⟩
      · exact ⟨m, hm, by rwa [hzero (fun e => hm (by rw [e]; exact hl)) (Or.inl h)] at h⟩
      · exact ⟨m, hm, by rwa [hzero (fun e => hm (by rw [e]; exact hl)) (Or.inr h)]⟩
    cell_eq_of_point_eq := fun l hl l' hl' _ _ h =>
      F.cell_eq_of_point_eq l hl l' hl' _ _ (hpoint.2 h)
    point_eq_of_cell_eq := fun l hl l' hl' _ _ e hf =>
      hpoint.1 (F.point_eq_of_cell_eq l hl l' hl' _ _ e hf) }

end FiveCells

/-! ### The squeezed cells of a pattern -/

variable {τ : Fin 5 → ℝ × ℝ → ℝ} (hτ : IsTilt τ) {o : Equiv.Perm (Fin 5)} {P : Finset (Fin 5)}
  (ho : ∀ m, o m ∈ P ↔ layerSide m = false) (σ : Bool)

/-- **The squeezed cells of a pattern.** -/
def squeezedCells : FiveCells ballSpace P :=
  (patternCells τ (fun l => (hτ l).1.continuous) o ho).precompose squeezeCoord
    squeezeCoord_bijective squeezeCoord_fix

theorem cellChart_squeezedCells (l : Fin 5) : cellChart ((squeezedCells hτ ho).cell l) =
    cellChart ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell l) ∘ squeeze :=
  cellChart_comp_squeezeCoord _

theorem eventually_cellChart_squeezedCells (l : Fin 5) (j : Fin 4) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0,
      cellChart ((squeezedCells hτ ho).cell l) (inward j w.1 w.2.1 w.2.2) =
        cellChart ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell l)
          (inward j w.1 w.2.1 w.2.2) :=
  (eventually_squeeze_inward j).mono fun w hw => by
    rw [cellChart_squeezedCells, Function.comp_apply, hw]

/-- **Two squeezed cells of a side read as one chart across their face.** -/
theorem sew_squeezedCells {i : Bool} {l m : Fin 5} (hl : l ∈ sideSet P i) (hm : m ∈ sideSet P i)
    (h : m ≠ l) :
    (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (cellSew ((squeezedCells hτ ho).cell l)
        ((squeezedCells hτ ho).cell m) (TetraSystem.place l m) (TetraSystem.place m l)) q) ∧
      det3 (fderiv ℝ (cellSew ((squeezedCells hτ ho).cell l) ((squeezedCells hτ ho).cell m)
          (TetraSystem.place l m) (TetraSystem.place m l)) 0 (1, 0, 0))
        (fderiv ℝ (cellSew ((squeezedCells hτ ho).cell l) ((squeezedCells hτ ho).cell m)
          (TetraSystem.place l m) (TetraSystem.place m l)) 0 (0, 1, 0))
        (fderiv ℝ (cellSew ((squeezedCells hτ ho).cell l) ((squeezedCells hτ ho).cell m)
          (TetraSystem.place l m) (TetraSystem.place m l)) 0 (0, 0, 1)) ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := sew_of_reslot (patternCells τ (fun l => (hτ l).1.continuous) o ho) ho
    (fun l _ hw => cellChart_patternCell τ (fun l => (hτ l).1.continuous) o l hw) hl hm h
  have e : cellSew ((squeezedCells hτ ho).cell l) ((squeezedCells hτ ho).cell m)
      (TetraSystem.place l m) (TetraSystem.place m l) =ᶠ[𝓝 0]
      cellSew ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell l)
        ((patternCells τ (fun l => (hτ l).1.continuous) o ho).cell m)
        (TetraSystem.place l m) (TetraSystem.place m l) := by
    have hneg : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) := by fun_prop
    filter_upwards [(hneg.tendsto' 0 0 (by simp)).eventually
      (eventually_cellChart_squeezedCells hτ ho l (TetraSystem.place l m)),
      eventually_cellChart_squeezedCells hτ ho m (TetraSystem.place m l)] with w a b
    simp only [cellSew]
    split
    exacts [a, b]
  refine ⟨(h₁.and e.eventuallyEq_nhds).mono fun q hq => hq.1.congr_of_eventuallyEq hq.2, ?_⟩
  rwa [e.fderiv_eq]

/-- **Along the pieces the squeezed cells are smooth and have the signs of the reorderings.** -/
theorem piece_squeezedCells (l : Fin 5) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) (c : ℝ)
    (hc : ∀ w, 0 < c * det3 (fderiv ℝ (reslot o l) w (1, 0, 0))
      (fderiv ℝ (reslot o l) w (0, 1, 0)) (fderiv ℝ (reslot o l) w (0, 0, 1))) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (cellChart ((squeezedCells hτ ho).cell l)) q) ∧
      0 < c * det3 (fderiv ℝ (cellChart ((squeezedCells hτ ho).cell l)) p (1, 0, 0))
        (fderiv ℝ (cellChart ((squeezedCells hτ ho).cell l)) p (0, 1, 0))
        (fderiv ℝ (cellChart ((squeezedCells hτ ho).cell l)) p (0, 0, 1)) := by
  have hP : IsPiecePoint (squeeze p) := (isPiecePoint_of_mem hp).smul (squeezeRate_pos _)
    (squeezeRate_mem _).2
  obtain ⟨h₁, h₂⟩ := piece_of_reslot hτ (patternCells τ (fun l => (hτ l).1.continuous) o ho)
    (fun l _ hw => cellChart_patternCell τ (fun l => (hτ l).1.continuous) o l hw) l hP c (hc _)
  rw [cellChart_squeezedCells]
  have hs := contDiff_squeeze
  refine ⟨(hs.continuous.continuousAt.eventually h₁).mono fun q hq => hq.comp q hs.contDiffAt, ?_⟩
  rw [fderiv_comp p (h₁.self_of_nhds.differentiableAt (by simp))
    (hs.differentiable (by simp) p)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map, ← mul_assoc]
  exact mul_pos h₂ (det3_squeeze_pos p)

/-- **The systems of squeezed cells are regular inside.** -/
theorem isInnerRegular_squeezedCells (hsign : ∀ i, ∀ l ∈ sideSet P i,
    ∀ w, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot o l) w (1, 0, 0)) (fderiv ℝ (reslot o l) w (0, 1, 0))
        (fderiv ℝ (reslot o l) w (0, 0, 1))) (i : Bool) :
    ((squeezedCells hτ ho).system σ i).IsInnerRegular :=
  (squeezedCells hτ ho).isInnerRegular σ i
    (fun l hl _ hp => (piece_squeezedCells hτ ho l hp _ (hsign i l hl)).1)
    (fun l hl _ hp => (piece_squeezedCells hτ ho l hp _ (hsign i l hl)).2)
    fun _ hl _ hm hne => sew_squeezedCells hτ ho hl hm hne.symm

/-- **The germs of squeezed cells at the free faces agree.** -/
theorem germ_squeezedCells : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    cellChart ((squeezedCells hτ ho).cell a) (inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
      cellChart ((squeezedCells hτ ho).cell b)
        (inward (TetraSystem.place b a) w.1 w.2.1 w.2.2) := by
  intro a ha b hb
  filter_upwards [germ_patternCells hτ ho a ha b hb,
    eventually_cellChart_squeezedCells hτ ho a (TetraSystem.place a b),
    eventually_cellChart_squeezedCells hτ ho b (TetraSystem.place b a)] with w e ea eb hz
  rw [ea, eb, e hz]

end DefectTQFT.MoveBall

end
