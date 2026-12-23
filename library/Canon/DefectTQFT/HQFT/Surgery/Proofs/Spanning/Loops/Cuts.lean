/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Place
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionBall
import Canon.Homfly.GraphBasis.Proofs.Spanning.Stretch
import Canon.Lemmas.RibbonGraph.DiscFrames

/-!
# Meridian windows of the loops

A neighbourhood of the loops and the sector of their coupon in the drawing space, and a column
across every loop away from the sector, which meets this neighbourhood in the middle square.

## Main definitions

* `ShortProofs.SurgeryHQFT.polarColumn`: a column in the coordinates of `loopPlace`.
* `ShortProofs.SurgeryHQFT.windowColumn`: the columns of the windows.
* `ShortProofs.SurgeryHQFT.loopNear`: the neighbourhood.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isChartInto_polarColumn`: such columns are embedded.
* `ShortProofs.SurgeryHQFT.windowColumn_mem_loopNear_iff`: what the windows cut out.
-/

open scoped ContDiff Topology
open Set Filter CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

/-- The column whose heights follow the first coordinate, whose radius is `F` at the other two
and whose angle is `φ` at the last. -/
def polarColumn (g : ℕ) (F : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  loopPlace g (sheetHeight g / 2 * (2 * p.1 - 1), F p.2, φ p.2.2)

/-- An increasing smooth map through the angles of the two ends of a window and of its middle. -/
theorem exists_windowAngle : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    φ (-1) = -(23 / 32 * Real.pi) ∧ φ (3 / 8) = -(11 / 16 * Real.pi) ∧
      φ (5 / 8) = 11 / 16 * Real.pi ∧ φ 2 = 23 / 32 * Real.pi := by
  have hpi := Real.pi_pos
  obtain ⟨φ, h₁, h₂, h₃, -⟩ := exists_strictMono_through ![-1, 3 / 8, 5 / 8, (2 : ℝ)]
    ![-(23 / 32 * Real.pi), -(11 / 16 * Real.pi), 11 / 16 * Real.pi, 23 / 32 * Real.pi]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith) one_pos
  exact ⟨φ, h₁, h₂, h₃ 0, h₃ 1, h₃ 2, h₃ 3⟩

/-- The angle along a window. -/
def windowTurn : ℝ → ℝ :=
  exists_windowAngle.choose

/-- The radius across the window of the loop `i`. -/
def windowSpan (i : ℕ) (q : ℝ × ℝ) : ℝ :=
  loopRadius i + (q.1 - 1 / 2) / 15

/-- The column of the window across the loop `i`. -/
def windowColumn (g i : ℕ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  polarColumn g (windowSpan i) windowTurn

/-- The coordinates of the points near the loops and the sector. -/
def nearPlaces (g : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < sheetHeight g / 4 ∧ ((∃ i < g, |p.2.1 - loopRadius i| < 1 / 60) ∨
    (p.2.1 ∈ Ioo (innerRadius - 1 / 30) (outerRadius g + 1 / 30) ∧
      p.2.2 ∈ Ioo (23 / 32 * Real.pi) (41 / 32 * Real.pi)))}

/-- The neighbourhood of the loops and the sector. -/
def loopNear (g : ℕ) : Set (ℝ × ℝ × ℝ) :=
  loopPlace g '' nearPlaces g

variable {g : ℕ}

/-- The angle along a window is smooth. -/
theorem contDiff_windowTurn : ContDiff ℝ ∞ windowTurn :=
  exists_windowAngle.choose_spec.1

/-- The angle along a window grows. -/
theorem deriv_windowTurn_pos (t : ℝ) : 0 < deriv windowTurn t :=
  exists_windowAngle.choose_spec.2.1 t

/-- The angle along a window is strictly increasing. -/
theorem strictMono_windowTurn : StrictMono windowTurn :=
  strictMono_of_deriv_pos deriv_windowTurn_pos

/-- The angles at the ends of a window and of its middle. -/
theorem windowTurn_values : windowTurn (-1) = -(23 / 32 * Real.pi) ∧
    windowTurn (3 / 8) = -(11 / 16 * Real.pi) ∧ windowTurn (5 / 8) = 11 / 16 * Real.pi ∧
      windowTurn 2 = 23 / 32 * Real.pi :=
  exists_windowAngle.choose_spec.2.2

/-- Near the sector and near the loops the radii are positive. -/
theorem radius_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ nearPlaces g) : 0 < p.2.1 := by
  rcases hp.2 with ⟨i, -, h⟩ | ⟨h, -⟩
  · have := (abs_lt.1 h).1
    simp only [loopRadius] at this
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · simp only [innerRadius] at h
    linarith [h.1]

/-- The place in the plane of a point given by its coordinates. -/
theorem fst_snd_polarSpace (p : ℝ × ℝ × ℝ) : ((polarSpace p).1, (polarSpace p).2.1) =
    FieldTheoryResults.SurgeryHQFT.planePoint ((p.2.1 : ℂ) * Complex.exp ((p.2.2 : ℂ) * Complex.I)) := by
  simp [polarSpace, FieldTheoryResults.SurgeryHQFT.planePoint, Complex.exp_re, Complex.exp_im]

/-- The radii near the sector on its side lie over the flat part. -/
theorem flat_of_sector {r φ : ℝ} (hr : r ∈ Icc (innerRadius - 1 / 10) (outerRadius g + 1 / 10))
    (hφ : φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2)) :
    0 < r ∧
      FieldTheoryResults.SurgeryHQFT.planePoint ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
        Model.flat g := by
  have hr₀ : 0 < r := by
    simp only [innerRadius] at hr
    linarith [hr.1]
  have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr₀.le]
  refine ⟨hr₀, planePoint_mem_flat_of_re_nonpos ?_ ?_ (hn.le.trans hr.2)⟩
  · rw [re_polar]
    exact mul_nonpos_of_nonneg_of_nonpos hr₀.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2, Real.pi_pos]))
  · rw [hn]
    simp only [innerRadius] at hr
    linarith [hr.1]

/-- The radii near a loop lie over the flat part. -/
theorem flat_of_band {i : ℕ} (hi : i < g) {r : ℝ} (hr : |r - loopRadius i| ≤ 1 / 30) (φ : ℝ) :
    0 < r ∧
      FieldTheoryResults.SurgeryHQFT.planePoint ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∈
        Model.flat g := by
  have hr₀ : 0 < r := by
    have := (abs_le.1 hr).1
    simp only [loopRadius] at this
    linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨hr₀, planePoint_mem_flat_of_near hi ?_⟩
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr₀.le]

/-- Near the sector and near the loops the plane is flat. -/
theorem flat_of_mem_nearPlaces {p : ℝ × ℝ × ℝ} (hp : p ∈ nearPlaces g) :
    FieldTheoryResults.SurgeryHQFT.planePoint ((p.2.1 : ℂ) * Complex.exp ((p.2.2 : ℂ) * Complex.I)) ∈
      Model.flat g := by
  rcases hp.2 with ⟨i, hi, h⟩ | ⟨h, h'⟩
  · exact (flat_of_band hi (h.le.trans (by norm_num)) _).2
  · exact (flat_of_sector ⟨by linarith [h.1], by linarith [h.2]⟩
      ⟨by linarith [h'.1, Real.pi_pos], by linarith [h'.2, Real.pi_pos]⟩).2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- Below the sheets over the flat part the points are in the drawing space. -/
theorem loopPlace_mem_drawingSpace {p : ℝ × ℝ × ℝ} (hz : |p.1| < sheetHeight g)
    (hf : FieldTheoryResults.SurgeryHQFT.planePoint ((p.2.1 : ℂ) * Complex.exp ((p.2.2 : ℂ) * Complex.I)) ∈
      Model.flat g) :
    loopPlace g p ∈ drawingSpace (loopModel (C := C) g) := by
  rw [← fst_snd_polarSpace] at hf
  obtain ⟨h₁, h₂⟩ := SkeinStructure.GraphBasis.abs_lt_halfSide g hf
  have hc : loopPlace g p ∈ openCube := toCube_mem_openCube g h₁ h₂ hz
  refine ⟨⟨hc, ?_⟩, hc⟩
  show cubeShear g (loopPlace g p) ∈ Model.openSolid g
  rw [cubeShear_loopPlace]
  exact mem_openSolid_of_flat hf hz

/-- **Columns in these coordinates are embedded** when the radius grows across, the angle grows
along by less than a turn, and the column lies over the flat part. -/
theorem exists_isChartInto_polarColumn {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFd : ∀ y t, 0 < deriv (fun y => F (y, t)) y) (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ t, 0 < deriv φ t) (hturn : φ 2 - φ (-1) < 2 * Real.pi)
    (hcol : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 2, 0 < F (y, t) ∧
      FieldTheoryResults.SurgeryHQFT.planePoint ((F (y, t) : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I)) ∈
        Model.flat g) :
    ∃ U, IsChartInto (drawingSpace (loopModel (C := C) g)) column U (polarColumn g F φ) := by
  have hH := sheetHeight_pos g
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (sheetHeight g / 2 * (2 * p.1 - 1), F p.2, φ p.2.2) with hQ
  have hQs : ContDiff ℝ ∞ Q := by
    rw [hQ]
    fun_prop
  have hs : ContDiff ℝ ∞ (polarColumn g F φ) := (contDiff_loopPlace g).comp hQs
  set m : ℝ := (φ (-1) + φ 2) / 2 with hm
  set U : Set (ℝ × ℝ × ℝ) := {p | 0 < F p.2} ∩ {p | |φ p.2.2 - m| < Real.pi} ∩
    polarColumn g F φ ⁻¹' drawingSpace (loopModel (C := C) g) with hU
  refine ⟨U, ?_, ?_, hs.contDiffOn, ?_, fun p hp => hp.2, ?_⟩
  · exact ((isOpen_lt continuous_const (hF.continuous.comp continuous_snd)).inter
      (isOpen_lt ((hφ.continuous.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).abs continuous_const)).inter
      ((isOpen_drawingSpace _).preimage hs.continuous)
  · rintro ⟨x, y, t⟩ ⟨⟨hx, hy⟩, ht⟩
    obtain ⟨hpos, hflat⟩ := hcol y hy t ht
    refine ⟨⟨hpos, ?_⟩, loopPlace_mem_drawingSpace ?_ hflat⟩
    · have hmono := (strictMono_of_deriv_pos hφd).monotone
      have h₁ := hmono ht.1
      have h₂ := hmono ht.2
      simp only [mem_ofPred_eq, hm, abs_lt]
      constructor <;> linarith
    · show |sheetHeight g / 2 * (2 * x - 1)| < sheetHeight g
      rw [abs_mul, abs_of_pos (half_pos hH)]
      nlinarith [abs_le.2 (⟨by linarith [hx.1], by linarith [hx.2]⟩ :
        -1 ≤ 2 * x - 1 ∧ 2 * x - 1 ≤ 1)]
  · rintro ⟨x, y, t⟩ ⟨⟨hp, hpt⟩, -⟩ ⟨x', y', t'⟩ ⟨⟨hq, hqt⟩, -⟩ h
    obtain ⟨e₁, e₂, k, e₃⟩ := (loopPlace_eq_iff (show 0 < (Q (x, y, t)).2.1 from hp)
      (show 0 < (Q (x', y', t')).2.1 from hq)).1 h
    simp only [mem_ofPred_eq, abs_lt] at hpt hqt
    simp only [hQ] at e₁ e₂ e₃
    have hpi := Real.pi_pos
    have hk : k = 0 := by
      have h₁ : (k : ℝ) < 1 := by nlinarith [hpt.1, hpt.2, hqt.1, hqt.2]
      have h₂ : (-1 : ℝ) < k := by nlinarith [hpt.1, hpt.2, hqt.1, hqt.2]
      have h₁' : k < 1 := by exact_mod_cast h₁
      have h₂' : -1 < k := by exact_mod_cast h₂
      omega
    subst hk
    obtain rfl : t = t' := (strictMono_of_deriv_pos hφd).injective (by simpa using e₃)
    obtain rfl : y = y' := (strictMono_of_deriv_pos fun y => hFd y t).injective e₂
    have hx : x = x' := by
      have := mul_left_cancel₀ (half_pos hH).ne' e₁
      linarith
    rw [hx]
  · intro p hp
    have hlp := ((contDiff_loopPlace g).differentiable (by simp) (Q p)).hasFDerivAt
    have hdF := (hF.differentiable (by simp) p.2).hasFDerivAt
    have hdQ : HasFDerivAt Q _ p :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 2).sub_const 1 |>.const_mul
        (sheetHeight g / 2)).prodMk ((hdF.comp p hasFDerivAt_snd).prodMk
          ((hφ.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p
            hasFDerivAt_snd.snd))
    have hd : HasFDerivAt (polarColumn g F φ) _ p := hlp.comp p hdQ
    have hy : deriv (fun y => F (y, p.2.2)) p.2.1 = fderiv ℝ F p.2 (1, 0) :=
      (hdF.comp_hasDerivAt p.2.1
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))).deriv
    set L := fderiv ℝ (loopPlace g) (Q p) with hL
    have e₁ : fderiv ℝ (polarColumn g F φ) p (1, 0, 0) = sheetHeight g • L (1, 0, 0) := by
      rw [hd.fderiv, ← map_smul]
      simp [hL, hQ, Prod.mk_zero_zero]
    have e₂ : fderiv ℝ (polarColumn g F φ) p (0, 1, 0) =
        fderiv ℝ F p.2 (1, 0) • L (0, 1, 0) := by
      rw [hd.fderiv, ← map_smul]
      simp [hL, hQ]
    have e₃ : fderiv ℝ (polarColumn g F φ) p (0, 0, 1) =
        fderiv ℝ F p.2 (0, 1) • L (0, 1, 0) + deriv φ p.2.2 • L (0, 0, 1) := by
      rw [hd.fderiv, ← map_smul, ← map_smul, ← map_add]
      simp [hL, hQ]
    rw [e₁, e₂, e₃]
    have h0 := det3_fderiv_loopPlace_pos g (show 0 < (Q p).2.1 from hp.1.1)
    rw [← hL] at h0
    calc (0 : ℝ) < sheetHeight g * fderiv ℝ F p.2 (1, 0) * deriv φ p.2.2 *
          det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) :=
        mul_pos (mul_pos (mul_pos hH (hy ▸ hFd p.2.1 p.2.2)) (hφd _)) h0
      _ = _ := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring

/-- The neighbourhood is open. -/
theorem isOpen_loopNear : IsOpen (loopNear g) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  have hop : IsOpen (nearPlaces g) := by
    refine (isOpen_lt continuous_fst.abs continuous_const).inter
      (IsOpen.union ?_ ((isOpen_Ioo.preimage continuous_snd.fst).inter
        (isOpen_Ioo.preimage continuous_snd.snd)))
    refine isOpen_iff_mem_nhds.2 ?_
    rintro q ⟨i, hi, h⟩
    exact mem_of_superset ((isOpen_lt (continuous_snd.fst.sub continuous_const).abs
      continuous_const).mem_nhds h) fun q' hq' => ⟨i, hi, hq'⟩
  have hd := ((contDiff_loopPlace g).contDiffAt (x := p)).hasStrictFDerivAt (by simp)
  have hsurj : (fderiv ℝ (loopPlace g) p).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun q => ?_
    obtain ⟨x, y, z, e⟩ :=
      exists_combination_of_det3_ne_zero (det3_fderiv_loopPlace_pos g (radius_pos hp)).ne' q
    exact ⟨x • (1, 0, 0) + y • (0, 1, 0) + z • (0, 0, 1), by
      rw [e, map_add, map_add, map_smul, map_smul, map_smul]
      rfl⟩
  rw [← hd.map_nhds_eq_of_surj hsurj]
  exact image_mem_map (hop.mem_nhds hp)

/-- The neighbourhood lies in the drawing space. -/
theorem loopNear_subset_drawingSpace : loopNear g ⊆ drawingSpace (loopModel (C := C) g) := by
  rintro _ ⟨p, hp, rfl⟩
  exact loopPlace_mem_drawingSpace (by linarith [hp.1, sheetHeight_pos g])
    (flat_of_mem_nearPlaces hp)

/-- The neighbourhood holds the loops and the sector. -/
theorem toCube_loopSupport_subset : toCube g '' loopSupport g ⊆ loopNear g := by
  rintro _ ⟨p, ⟨hz, h⟩, rfl⟩
  have hH := sheetHeight_pos g
  have hpi := Real.pi_pos
  set w := planeCoord (p.1, p.2.1) with hw
  have key : ∀ φ : ℝ, (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = w →
      loopPlace g (0, ‖w‖, φ) = toCube g p := fun φ hφ => by
    have e := fst_snd_polarSpace ((0 : ℝ), ‖w‖, φ)
    rw [hφ, hw, planePoint_planeCoord, Prod.mk.injEq] at e
    rw [loopPlace]
    exact congrArg (toCube g) (Prod.ext e.1 (Prod.ext e.2 hz.symm))
  have h0 : |(0 : ℝ)| < sheetHeight g / 4 := by
    rw [abs_zero]
    linarith
  rcases h with ⟨i, hi, hr⟩ | ⟨hr, ha⟩
  · exact ⟨(0, ‖w‖, Complex.arg w), ⟨h0, Or.inl ⟨i, hi, by rw [hr, sub_self, abs_zero]; norm_num⟩⟩,
      key _ (Complex.norm_mul_exp_arg_mul_I w)⟩
  · obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
    refine ⟨(0, ‖w‖, Complex.arg (-w) + Real.pi),
      ⟨h0, Or.inr ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith, by linarith⟩⟩, key _ ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg] at this
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
      mul_neg, this, neg_neg]

/-- The columns of the windows are embedded. -/
theorem exists_isChartInto_windowColumn {i : ℕ} (hi : i < g) :
    ∃ U, IsChartInto (drawingSpace (loopModel (C := C) g)) column U (windowColumn g i) := by
  obtain ⟨h₁, -, -, h₂⟩ := windowTurn_values
  refine exists_isChartInto_polarColumn (by unfold windowSpan; fun_prop) (fun y t => ?_)
    contDiff_windowTurn deriv_windowTurn_pos (by rw [h₁, h₂]; linarith [Real.pi_pos])
    fun y hy t _ => flat_of_band hi ?_ _
  · have hd : HasDerivAt (fun y => windowSpan i (y, t)) (1 / 15) y := by
      exact (((hasDerivAt_id y).sub_const (1 / 2)).div_const 15).const_add (loopRadius i)
    rw [hd.deriv]
    norm_num
  · simp only [windowSpan, add_sub_cancel_left, abs_le]
    constructor <;> linarith [hy.1, hy.2]

/-- Two loops have radii far apart. -/
theorem eq_of_radius_near {i j : ℕ} {r : ℝ} (h : |r - loopRadius i| ≤ 1 / 30)
    (h' : |r - loopRadius j| ≤ 1 / 30) : i = j := by
  simp only [loopRadius, abs_le] at h h'
  have h₁ : (i : ℝ) < j + 1 := by linarith [h.1, h.2, h'.1, h'.2]
  have h₂ : (j : ℝ) < i + 1 := by linarith [h.1, h.2, h'.1, h'.2]
  have h₁' : i < j + 1 := by exact_mod_cast h₁
  have h₂' : j < i + 1 := by exact_mod_cast h₂
  omega

/-- The radii across a window are near that of its loop. -/
theorem abs_windowSpan_sub {i : ℕ} {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    |windowSpan i q - loopRadius i| ≤ 1 / 30 := by
  simp only [windowSpan, add_sub_cancel_left, abs_le]
  constructor <;> linarith [hq.1, hq.2]

/-- The windows are disjoint. -/
theorem disjoint_windowColumn {i j : ℕ} (hij : i ≠ j) :
    Disjoint (windowColumn g i '' column) (windowColumn g j '' column) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h₁ := abs_windowSpan_sub (i := i) (q := p.2) hp.1.2
  have h₂ := abs_windowSpan_sub (i := j) (q := q.2) hq.1.2
  have hpos : ∀ {l : ℕ} {r : ℝ}, |r - loopRadius l| ≤ 1 / 30 → 0 < r := fun {l r} h => by
    have := (abs_le.1 h).1
    simp only [loopRadius] at this
    linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨-, e, -⟩ := (loopPlace_eq_iff (hpos h₂) (hpos h₁)).1 h
  simp only at e
  rw [e] at h₂
  exact hij (eq_of_radius_near h₁ h₂)

/-- **A window meets the neighbourhood in the middle square.** -/
theorem windowColumn_mem_loopNear_iff {i : ℕ} (hi : i < g) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    windowColumn g i p ∈ loopNear g ↔ |p.1 - 1 / 2| < 1 / 4 ∧ |p.2.1 - 1 / 2| < 1 / 4 := by
  have hH := sheetHeight_pos g
  have hr := abs_windowSpan_sub (i := i) (q := p.2) hp.1.2
  have hx : |sheetHeight g / 2 * (2 * p.1 - 1)| < sheetHeight g / 4 ↔ |p.1 - 1 / 2| < 1 / 4 := by
    rw [show sheetHeight g / 2 * (2 * p.1 - 1) = sheetHeight g * (p.1 - 1 / 2) by ring, abs_mul,
      abs_of_pos hH, div_eq_mul_one_div (sheetHeight g), mul_lt_mul_iff_right₀ hH]
  have hy : |windowSpan i p.2 - loopRadius i| < 1 / 60 ↔ |p.2.1 - 1 / 2| < 1 / 4 := by
    rw [windowSpan, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 15),
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 15)]
    norm_num
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨e₁, e₂, m, e₃⟩ := (loopPlace_eq_iff (radius_pos hq)
      (show 0 < windowSpan i p.2 from (flat_of_band hi hr 0).1)).1 h
    have hq₁ := hq.1
    simp only at e₁
    rw [e₁] at hq₁
    refine ⟨hx.1 hq₁, ?_⟩
    rcases hq.2 with ⟨j, hj, hj'⟩ | ⟨-, hq₂⟩
    · simp only at e₂
      rw [e₂] at hj'
      obtain rfl := eq_of_radius_near hr (hj'.le.trans (by norm_num))
      exact hy.1 hj'
    · exfalso
      obtain ⟨v₁, -, -, v₂⟩ := windowTurn_values
      have t₁ := strictMono_windowTurn.monotone hp.2.1
      have t₂ := strictMono_windowTurn.monotone hp.2.2
      rw [v₁] at t₁
      rw [v₂] at t₂
      simp only at e₃
      have hpi := Real.pi_pos
      have h₁ : (m : ℝ) < 1 := by nlinarith [hq₂.1, hq₂.2]
      have h₂ : (0 : ℝ) < m := by nlinarith [hq₂.1, hq₂.2]
      have h₁' : m < 1 := by exact_mod_cast h₁
      have h₂' : 0 < m := by exact_mod_cast h₂
      omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, ⟨hx.2 h₁, Or.inl ⟨i, hi, hy.2 h₂⟩⟩, rfl⟩

end ShortProofs.SurgeryHQFT

end
