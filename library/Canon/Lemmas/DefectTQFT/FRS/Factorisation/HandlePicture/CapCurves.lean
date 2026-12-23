/-
The three curves of the picture in one cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleLeg
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Lines

/-!
# The picture in one cap

With legs from the pole the picture shows in a cap the leg, the curve `ρ = r φ` on the side of
the first module and the segment `x = 2/5` on that of the second.  In the thin window
`-w ≤ side b * z` of the open half-disc these are the leg without its start and two arcs of the
curve of depth one, each from the coupon to the height `-w`.

## Main definitions

* `DefectTQFT.FRS.capPlaneInv b`: the point of the column over a point of a cap.
* `DefectTQFT.FRS.capSide b`: the curves in the cap `b`: leg, first and second module.
* `DefectTQFT.FRS.capTimes b w`: the times at which they are in the window.
* `DefectTQFT.FRS.capEnd b k`: the base of the rectangle at which a module arrives.

## Main results

* `DefectTQFT.FRS.sideLines_eq_iUnion`: the lines of a cap as those of three curves.
* `DefectTQFT.FRS.mem_capTimes_iff`: the window.
* `DefectTQFT.FRS.image_capTimes_arch`, `DefectTQFT.FRS.image_capTimes_line`: the two arcs.
* `DefectTQFT.FRS.capTimes_eq_Icc`, `DefectTQFT.FRS.exists_capTimes_eq`,
  `DefectTQFT.FRS.eq_level_of_mem_poleSquare`: the two modules against the rectangle.
-/

open Set Filter Real RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace DefectTQFT.FRS

/-- The point of the column over a point of the cap `b`. -/
def capPlaneInv (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + 5 / 8 * p.1, 1 / 2 + (side b - p.2) / 3)

theorem capPlanePoint_capPlaneInv (b : Bool) (p : ℝ × ℝ) :
    capPlanePoint b (capPlaneInv b p) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [capPlanePoint, capPlaneInv] <;> ring

theorem capPlaneInv_capPlanePoint (b : Bool) (p : ℝ × ℝ) :
    capPlaneInv b (capPlanePoint b p) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [capPlanePoint, capPlaneInv] <;> ring

theorem capPlanePoint_injective (b : Bool) : Function.Injective (capPlanePoint b) :=
  Function.LeftInverse.injective (capPlaneInv_capPlanePoint b)

theorem hasDerivAt_capPlaneInv (b : Bool) {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}
    (h : HasDerivAt p v s) :
    HasDerivAt (fun s => capPlaneInv b (p s)) (5 / 8 * v.1, -v.2 / 3) s := by
  have h1 : HasDerivAt (fun s => (p s).1) v.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have h2 : HasDerivAt (fun s => (p s).2) v.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  exact ((h1.const_mul _).const_add _).prodMk (((h2.const_sub _).div_const _).const_add _)

/-- The curves of the picture in the cap `b`: the leg and the two modules. -/
def capSide (b : Bool) : Fin 3 → Fin 6 :=
  if b then ![3, 4, 5] else ![1, 2, 0]

/-- The lines of a cap are those of its three curves. -/
theorem sideLines_eq_iUnion {C : Type u} (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ)
    (col : Fin 6 → C) (b : Bool) : sideLines r q τ col b =
      ⋃ k, curveLines (pictureCurve r q τ (capSide b k)) (Icc 0 1) (col (capSide b k)) := by
  have h : ∀ i : Fin 6, decide (3 ≤ (i : ℕ)) = b → ∃ k, capSide b k = i := by
    cases b <;> decide
  refine Set.ext fun e => ?_
  simp only [sideLines, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨k, rfl⟩ := h i hi
    exact ⟨k, he⟩
  · rintro ⟨k, he⟩
    exact ⟨capSide b k, by cases b <;> fin_cases k <;> rfl, he⟩

/-- The angle of the curve on the side of the first module. -/
def capArchAngle (b : Bool) (s : ℝ) : ℝ :=
  if b then archFinish + (archStart - archFinish) * s
  else archStart + (archFinish - archStart) * s

/-- The height over the chord along the segment `x = 2/5`. -/
def capHeight (b : Bool) (s : ℝ) : ℝ :=
  if b then poleLow b - (poleLow b + 1 / 2) * s else -(1 / 2) + (poleLow b + 1 / 2) * s

variable {r : ℝ → ℝ} {q : Bool → ℝ → ℝ} {b : Bool} {w : ℝ}

theorem pictureCurve_arch (s : ℝ) : pictureCurve r q 0 (capSide b 1) s =
    capPlaneInv b (capPolar b (r (capArchAngle b s)) (capArchAngle b s)) := by
  cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [pictureCurve, capSide, picturePoint, capArchAngle, capGrid, capArchPoint, capPlaneInv,
      capPolar, side] <;> ring

theorem pictureCurve_line (s : ℝ) : pictureCurve r q 0 (capSide b 2) s =
    capPlaneInv b (2 / 5, side b * capHeight b s) := by
  cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [pictureCurve, capSide, picturePoint, capHeight, capPlaneInv, poleLow, side] <;> ring

/-- With the directions of the band the leg is that of the band. -/
theorem pictureCurve_leg {δ κ : ℝ} (B : CapBand b r δ κ)
    (hq : ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = B.angle t (π / 2)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pictureCurve r q 0 (capSide b 0) s = capPlaneInv b (B.legPoint (s * legTime b)) := by
  have hd : legDepth b 0 s = s * legTime b := by
    cases b <;> simp [legDepth, legEnd, legTime] <;> ring
  have hT : legEnd b = legTime b := by cases b <;> rfl
  have hT1 : 0 ≤ legTime b ∧ legTime b ≤ 1 := by cases b <;> norm_num [legTime]
  have ht : s * legTime b ∈ Icc (0 : ℝ) (legEnd b) :=
    ⟨mul_nonneg hs.1 hT1.1, by rw [hT]; exact mul_le_of_le_one_left hT1.1 hs.2⟩
  rw [CapBand.legPoint, B.radius_band _ ⟨ht.1, ht.2.trans (hT ▸ hT1.2)⟩, ← hq _ ht, capPolar,
    ← hd]
  cases b <;> refine Prod.ext ?_ ?_ <;>
    simp [pictureCurve, capSide, picturePoint, capGrid, legPoint, capPlaneInv, side] <;> ring

theorem contDiff_pictureCurve (hr : IsLineRadius r) (hq : ∀ b, IsLegCot b (q b)) (i : Fin 6) :
    ContDiff ℝ ∞ (pictureCurve r q 0 i) := by
  have h := contDiff_picturePoint (τ := 0) hr hq i
  exact (h.fst.div_const 40).prodMk (h.snd.div_const 40)

theorem capAngle_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capArchAngle b s ∈ Icc archStart archFinish := by
  have h : archStart ≤ archFinish := by linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  cases b <;> simp only [capArchAngle, Bool.false_eq_true, if_false, if_true] <;> constructor <;>
    nlinarith [hs.1, hs.2]

theorem capHeight_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capHeight b s ∈ Icc (-(1 / 2) : ℝ) (poleLow b) := by
  cases b <;> simp only [capHeight, poleLow, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> nlinarith [hs.1, hs.2]

/-- The curves of a cap are regular. -/
theorem pictureCurve_regular (hr : IsLineRadius r) (hq : ∀ b, IsLegCot b (q b)) (k : Fin 3)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (pictureCurve r q 0 (capSide b k)) s ∧
      deriv (pictureCurve r q 0 (capSide b k)) s ≠ 0 := by
  refine ⟨(contDiff_pictureCurve hr hq _).differentiable (by simp) s, ?_⟩
  have key : ∀ {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ}, HasDerivAt p v s → v ≠ 0 →
      pictureCurve r q 0 (capSide b k) =ᶠ[nhds s] (fun u => capPlaneInv b (p u)) →
      deriv (pictureCurve r q 0 (capSide b k)) s ≠ 0 := fun {p v} hp hv he h0 => by
    rw [he.deriv_eq, (hasDerivAt_capPlaneInv b hp).deriv] at h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    exact hv (Prod.ext (by simpa using h1) (by simpa using h2))
  fin_cases k
  · obtain ⟨v, hv, hne⟩ := hr.exists_legVelocity (hq b).contDiff
      (t := legDepth b 0 s) (by
        cases b <;> simp only [legDepth, legEnd, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [hs.1, hs.2])
    have hl := hasDerivAt_picture_leg (τ := 0) hr (hq b) s
    rw [hv.deriv] at hl
    have hd : legEnd b - 0 ≠ 0 := by cases b <;> norm_num [legEnd]
    refine key (p := fun u => ((legPoint r (q b (legDepth b 0 u)) (legDepth b 0 u)).1,
        side b * (legPoint r (q b (legDepth b 0 u)) (legDepth b 0 u)).2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hl).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hl).const_mul (side b)))
      (fun e => ?_) (Eventually.of_forall fun u => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj e
      refine smul_ne_zero hd hne (Prod.ext h1 ?_)
      exact (mul_eq_zero.1 h2).resolve_left (by cases b <;> simp [side])
    · cases b <;> refine Prod.ext ?_ ?_ <;>
        simp [pictureCurve, capSide, picturePoint, capGrid, capPlaneInv, side] <;> ring
  · obtain ⟨v, hv, hne⟩ := hr.exists_archVelocity (capArchAngle b s)
    obtain ⟨d, hd0, hd⟩ : ∃ d ≠ 0, HasDerivAt (capArchAngle b) d s := by
      have h : archFinish - archStart ≠ 0 := by
        linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
      cases b
      · exact ⟨_, h, (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)⟩
      · exact ⟨_, by rwa [ne_eq, sub_eq_zero, eq_comm, ← sub_eq_zero],
          (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)⟩
    have hc := hv.scomp s hd
    refine key (p := fun u => ((capArchPoint r (capArchAngle b u)).1,
        side b * (capArchPoint r (capArchAngle b u)).2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hc).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hc).const_mul (side b)))
      (fun e => ?_) (Eventually.of_forall fun u => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj e
      refine smul_ne_zero hd0 hne (Prod.ext h1 ?_)
      exact (mul_eq_zero.1 h2).resolve_left (by cases b <;> simp [side])
    · exact pictureCurve_arch u
  · obtain ⟨d, hd0, hd⟩ : ∃ d ≠ 0, HasDerivAt (capHeight b) d s := by
      cases b
      · exact ⟨_, by norm_num [poleLow],
          (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)⟩
      · exact ⟨-(poleLow true + 1 / 2), by norm_num [poleLow],
          (((hasDerivAt_id' s).const_mul _).const_sub _).congr_deriv (by rw [mul_one])⟩
    refine key (p := fun u => ((2 / 5 : ℝ), side b * capHeight b u))
      ((hasDerivAt_const s _).prodMk (hd.const_mul (side b))) (fun e => ?_)
      (Eventually.of_forall fun u => pictureCurve_line u)
    exact hd0 ((mul_eq_zero.1 (Prod.mk.inj e).2).resolve_left (by cases b <;> simp [side]))

/-- The curves of a cap are injective. -/
theorem injOn_pictureCurve (hr : IsLineRadius r) {δ κ : ℝ} (B : CapBand b r δ κ)
    (hq : ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = B.angle t (π / 2)) (k : Fin 3) :
    InjOn (pictureCurve r q 0 (capSide b k)) (Icc 0 1) := by
  have hinv := Function.LeftInverse.injective (capPlanePoint_capPlaneInv b)
  intro s hs s' hs' e
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at e
  · rw [pictureCurve_leg B hq hs, pictureCurve_leg B hq hs'] at e
    have hT : 0 < legTime b ∧ legTime b ≤ 1 := by cases b <;> norm_num [legTime]
    exact mul_right_cancel₀ hT.1.ne' (B.legPoint_injOn
      ⟨mul_nonneg hs.1 hT.1.le, (mul_le_of_le_one_left hT.1.le hs.2).trans hT.2⟩
      ⟨mul_nonneg hs'.1 hT.1.le, (mul_le_of_le_one_left hT.1.le hs'.2).trans hT.2⟩ (hinv e))
  · rw [pictureCurve_arch, pictureCurve_arch] at e
    obtain ⟨a1, a2, a3, a4⟩ := arch_angles
    have h : ∀ u ∈ Icc (0 : ℝ) 1, capArchAngle b u ∈ Ioc (-(π / 2)) (3 * π / 2) := fun u hu =>
      ⟨by linarith [(capAngle_mem (b := b) hu).1, pi_pos],
        by linarith [(capAngle_mem (b := b) hu).2, pi_pos]⟩
    have h' := congrArg (capCoords b) (hinv e)
    rw [capCoords_capPolar b (lt_of_lt_of_le (by norm_num) (hr.mem _).1) (h s hs),
      capCoords_capPolar b (lt_of_lt_of_le (by norm_num) (hr.mem _).1) (h s' hs')] at h'
    have h'' := (Prod.mk.inj h').2
    have hne : archFinish - archStart ≠ 0 := by linarith
    cases b <;> simp only [capArchAngle, Bool.false_eq_true, if_false, if_true] at h''
    · exact mul_left_cancel₀ hne (by linarith)
    · exact mul_left_cancel₀ hne (by linarith)
  · rw [pictureCurve_line, pictureCurve_line] at e
    have h := mul_left_cancel₀ (by cases b <;> simp [side]) (Prod.mk.inj (hinv e)).2
    cases b <;> simp only [capHeight, poleLow, Bool.false_eq_true, if_false, if_true] at h <;>
      linarith

/-- The times at which the curves of a cap are in the window `-w ≤ side b * z`. -/
def capTimes (b : Bool) (w : ℝ) : Fin 3 → Set ℝ
  | 0 => Ioc 0 1
  | 1 => if b then Icc ((archFinish - π - arctan (5 / 2 * w)) / (archFinish - archStart)) 1
      else Icc 0 ((π + arctan (5 / 2 * w) - archStart) / (archFinish - archStart))
  | 2 => if b then Icc 0 ((poleLow b + w) / (poleLow b + 1 / 2))
      else Icc ((1 / 2 - w) / (poleLow b + 1 / 2)) 1

theorem arctan_window_le (hw : w ∈ Icc (0 : ℝ) (1 / 2)) :
    arctan (5 / 2 * w) ∈ Icc 0 (archFinish - π) := by
  refine ⟨arctan_nonneg.2 (by linarith [hw.1]), ?_⟩
  show _ ≤ π + arctan (5 / 4) - π
  rw [add_sub_cancel_left]
  exact arctan_strictMono.monotone (by linarith [hw.2])

theorem capTimes_arch_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ capTimes b w 1 ↔ capArchAngle b s ≤ π + arctan (5 / 2 * w) := by
  have hpos : 0 < archFinish - archStart := by
    linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  cases b <;> simp only [capTimes, capArchAngle, Bool.false_eq_true, if_false, if_true, mem_Icc,
    hs.1, hs.2, true_and, and_true]
  · rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith

theorem capTimes_line_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ capTimes b w 2 ↔ -w ≤ capHeight b s := by
  cases b <;> simp only [capTimes, capHeight, Bool.false_eq_true, if_false, if_true, mem_Icc,
    hs.1, hs.2, true_and, and_true]
  · rw [div_le_iff₀ (by norm_num [poleLow])]
    constructor <;> intro h <;> linarith
  · rw [le_div_iff₀ (by norm_num [poleLow])]
    constructor <;> intro h <;> linarith

theorem capTimes_subset (hw : w ∈ Icc (0 : ℝ) (1 / 2)) (k : Fin 3) :
    capTimes b w k ⊆ Icc 0 1 := by
  have hpos : 0 < archFinish - archStart := by
    linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  have ha := arctan_window_le hw
  fin_cases k
  · exact Ioc_subset_Icc_self
  · cases b <;> simp only [capTimes, Bool.false_eq_true, if_false, if_true]
    · exact Icc_subset_Icc le_rfl ((div_le_one hpos).2 (by linarith [ha.2]))
    · exact Icc_subset_Icc (div_nonneg (by linarith [ha.2]) hpos.le) le_rfl
  · cases b <;> simp only [capTimes, poleLow, Bool.false_eq_true, if_false,
      if_true]
    · exact Icc_subset_Icc (div_nonneg (by linarith [hw.2]) (by norm_num)) le_rfl
    · exact Icc_subset_Icc le_rfl ((div_le_one (by norm_num)).2 (by linarith [hw.2]))

/-- Below the chord near the ends the height of the curve is `2/5` times the tangent. -/
theorem IsLineRadius.le_mul_sin_iff (hr : IsLineRadius r) {χ : ℝ}
    (hχ : χ ∈ Icc π archFinish) : -w ≤ r χ * sin χ ↔ χ ≤ π + arctan (5 / 2 * w) := by
  obtain ⟨-, hpt, -⟩ := hr.hasDerivAt_arch_low hχ
  rw [show r χ * sin χ = -(2 / 5) * tan χ from congrArg Prod.snd hpt,
    show χ = χ - π + π by ring, tan_periodic]
  have h1 : χ - π < π / 2 := by linarith [hχ.2, arch_angles.2.2.2, pi_pos]
  have hat : arctan (tan (χ - π)) = χ - π := arctan_tan (by linarith [hχ.1, pi_pos]) h1
  constructor <;> intro h
  · linarith [arctan_strictMono.monotone (show tan (χ - π) ≤ 5 / 2 * w by linarith)]
  · by_contra hc
    linarith [arctan_strictMono (show 5 / 2 * w < tan (χ - π) by linarith)]

/-- **The window.** -/
theorem mem_capTimes_iff (hr : IsLineRadius r) {δ κ : ℝ} (B : CapBand b r δ κ)
    (hq : ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = B.angle t (π / 2))
    (hw : w ∈ Icc (0 : ℝ) (1 / 2)) (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((capPlanePoint b (pictureCurve r q 0 (capSide b k) s)).1 ^ 2 +
        (capPlanePoint b (pictureCurve r q 0 (capSide b k) s)).2 ^ 2 < 1 ∧
      -w ≤ side b * (capPlanePoint b (pictureCurve r q 0 (capSide b k) s)).2) ↔
      s ∈ capTimes b w k := by
  have hside : side b * side b = 1 := by cases b <;> simp [side]
  have hpol : ∀ ρ φ, (capPolar b ρ φ).1 ^ 2 + (capPolar b ρ φ).2 ^ 2 = ρ ^ 2 := fun ρ φ => by
    show (ρ * cos φ) ^ 2 + (side b * (ρ * sin φ)) ^ 2 = ρ ^ 2
    linear_combination ρ ^ 2 * sin_sq_add_cos_sq φ + (ρ * sin φ) ^ 2 * hside
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [pictureCurve_leg B hq hs, capPlanePoint_capPlaneInv]
    have hT : 0 < legTime b ∧ legTime b ≤ 1 := by cases b <;> norm_num [legTime]
    have ht : s * legTime b ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 hT.1.le, (mul_le_of_le_one_left hT.1.le hs.2).trans hT.2⟩
    rw [CapBand.legPoint, hpol, side_mul_capPolar_snd, B.radius_band _ ht]
    obtain ⟨ha0, ha1⟩ := B.leg_mem _ ht
    obtain ⟨-, -, hpos⟩ := hr.radius_pos ht (B.angle (s * legTime b) (π / 2))
    constructor
    · rintro ⟨h, -⟩
      refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, hs.2⟩
      rw [← h0] at h
      norm_num at h
    · intro h
      refine ⟨?_, le_trans (by linarith [hw.1]) (mul_nonneg hpos.le
        (sin_nonneg_of_nonneg_of_le_pi ha0.le (by linarith [pi_pos])))⟩
      have := mul_pos (mul_pos h.1 hT.1)
        (sub_pos.2 (hr.mem (B.angle (s * legTime b) (π / 2))).2)
      nlinarith
  · rw [pictureCurve_arch, capPlanePoint_capPlaneInv, hpol, side_mul_capPolar_snd,
      capTimes_arch_iff hs]
    obtain ⟨h0, h1⟩ := hr.mem (capArchAngle b s)
    rw [and_iff_right (by nlinarith : r (capArchAngle b s) ^ 2 < 1)]
    have hA := capAngle_mem (b := b) hs
    rcases le_or_gt π (capArchAngle b s) with h | h
    · exact hr.le_mul_sin_iff ⟨h, hA.2⟩
    · refine iff_of_true ?_ (by linarith [(arctan_window_le hw).1])
      exact le_trans (by linarith [hw.1]) (mul_nonneg (by linarith)
        (sin_nonneg_of_nonneg_of_le_pi (arch_angles.1.le.trans hA.1) h.le))
  · rw [pictureCurve_line, capPlanePoint_capPlaneInv, capTimes_line_iff hs]
    simp only [← mul_assoc, hside, one_mul]
    have hH := capHeight_mem (b := b) hs
    have hlo : poleLow b ≤ 1 / 2 := by cases b <;> norm_num [poleLow]
    refine and_iff_right ?_
    rw [mul_pow, sq (side b), hside, one_mul]
    nlinarith [hH.1, hH.2]

/-- **The arc on the side of the first module.** -/
theorem image_capTimes_arch (hw : w ∈ Icc (0 : ℝ) (1 / 2)) :
    (fun s => capPlanePoint b (pictureCurve r q 0 (capSide b 1) s)) '' capTimes b w 1 =
      (fun χ => capPolar b (r χ) χ) '' Icc archStart (π + arctan (5 / 2 * w)) := by
  have hpos : 0 < archFinish - archStart := by
    linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hs01 := capTimes_subset hw 1 hs
    exact ⟨capArchAngle b s, ⟨(capAngle_mem hs01).1, (capTimes_arch_iff hs01).1 hs⟩,
      by simp only [pictureCurve_arch, capPlanePoint_capPlaneInv]⟩
  · rintro ⟨χ, hχ, rfl⟩
    have hle : χ ≤ archFinish := by linarith [hχ.2, (arctan_window_le hw).2]
    obtain ⟨s, hs, hsχ⟩ : ∃ s ∈ Icc (0 : ℝ) 1, capArchAngle b s = χ := by
      cases b
      · refine ⟨(χ - archStart) / (archFinish - archStart), ⟨div_nonneg (by linarith [hχ.1])
          hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
        simp only [capArchAngle, Bool.false_eq_true, if_false]
        field_simp
        ring
      · refine ⟨(archFinish - χ) / (archFinish - archStart), ⟨div_nonneg (by linarith) hpos.le,
          (div_le_one hpos).2 (by linarith [hχ.1])⟩, ?_⟩
        simp only [capArchAngle, if_true]
        field_simp
        ring
    exact ⟨s, (capTimes_arch_iff hs).2 (hsχ ▸ hχ.2),
      by simp only [pictureCurve_arch, capPlanePoint_capPlaneInv, hsχ]⟩

/-- **The arc on the side of the second module.** -/
theorem image_capTimes_line (hr : IsLineRadius r) (hw : w ∈ Icc (0 : ℝ) (1 / 2)) :
    (fun s => capPlanePoint b (pictureCurve r q 0 (capSide b 2) s)) '' capTimes b w 2 =
      (fun χ => capPolar b (r χ) χ) '' Icc (-arctan (5 / 2 * w)) (slotAngle (poleLow b)) := by
  have hlo : poleLow b ∈ Icc (0 : ℝ) (3 / 8) := by cases b <;> norm_num [poleLow]
  have hlow : 0 < poleLow b + 1 / 2 := by linarith [hlo.1]
  have hcos : ∀ ζ ∈ Icc (-(1 / 2) : ℝ) (3 / 8), 1 / 2 ≤ cos (arctan (5 / 2 * ζ)) := fun ζ hζ => by
    rw [cos_arctan, le_div_iff₀ (by positivity)]
    have : √(1 + (5 / 2 * ζ) ^ 2) ≤ 2 := by
      rw [sqrt_le_left (by norm_num)]
      nlinarith [hζ.1, hζ.2]
    linarith
  have heq : ∀ ζ ∈ Icc (-(1 / 2) : ℝ) (3 / 8),
      capPolar b (r (slotAngle ζ)) (slotAngle ζ) = (2 / 5, side b * ζ) := fun ζ hζ => by
    rw [slotAngle, line_eq b hr (hcos ζ hζ), tan_arctan]
    refine Prod.ext rfl ?_
    show side b * (2 / 5 * (5 / 2 * ζ)) = side b * ζ
    ring
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hs01 := capTimes_subset hw 2 hs
    have hH := capHeight_mem (b := b) hs01
    refine ⟨slotAngle (capHeight b s), ⟨?_, ?_⟩, ?_⟩
    · rw [← arctan_neg]
      exact arctan_strictMono.monotone (by linarith [(capTimes_line_iff hs01).1 hs])
    · exact arctan_strictMono.monotone (by linarith [hH.2])
    · simp only [pictureCurve_line, capPlanePoint_capPlaneInv]
      exact heq _ ⟨hH.1, hH.2.trans hlo.2⟩
  · rintro ⟨χ, hχ, rfl⟩
    set ζ := 2 / 5 * tan χ
    have h1 : -(π / 2) < χ := lt_of_lt_of_le (by linarith [arctan_lt_pi_div_two (5 / 2 * w)]) hχ.1
    have h2 : χ < π / 2 := hχ.2.trans_lt (arctan_lt_pi_div_two _)
    have hχζ : χ = slotAngle ζ := by
      rw [slotAngle, show 5 / 2 * ζ = tan χ by simp only [ζ]; ring, arctan_tan h1 h2]
    have hζ0 : -w ≤ ζ := by
      by_contra h
      have := arctan_strictMono (show 5 / 2 * ζ < -(5 / 2 * w) by linarith [not_le.1 h])
      rw [arctan_neg] at this
      linarith [hχ.1, show χ = arctan (5 / 2 * ζ) from hχζ]
    have hζ1 : ζ ≤ poleLow b := by
      by_contra h
      have := arctan_strictMono (show 5 / 2 * poleLow b < 5 / 2 * ζ by linarith [not_le.1 h])
      linarith [hχ.2, show χ = arctan (5 / 2 * ζ) from hχζ,
        show slotAngle (poleLow b) = arctan (5 / 2 * poleLow b) from rfl]
    obtain ⟨s, hs, hsζ⟩ : ∃ s ∈ Icc (0 : ℝ) 1, capHeight b s = ζ := by
      cases b
      · refine ⟨(ζ + 1 / 2) / (poleLow false + 1 / 2), ⟨div_nonneg (by linarith [hw.2]) hlow.le,
          (div_le_one hlow).2 (by linarith)⟩, ?_⟩
        simp only [capHeight, Bool.false_eq_true, if_false]
        linarith [mul_div_cancel₀ (ζ + 1 / 2) hlow.ne']
      · refine ⟨(poleLow true - ζ) / (poleLow true + 1 / 2), ⟨div_nonneg (by linarith) hlow.le,
          (div_le_one hlow).2 (by linarith [hw.2])⟩, ?_⟩
        simp only [capHeight, if_true]
        linarith [mul_div_cancel₀ (poleLow true - ζ) hlow.ne']
    refine ⟨s, (capTimes_line_iff hs).2 (hsζ ▸ hζ0), ?_⟩
    simp only [pictureCurve_line, capPlanePoint_capPlaneInv, hsζ]
    rw [hχζ]
    exact (heq ζ ⟨by linarith [hw.2], hζ1.trans hlo.2⟩).symm

/-- The base of the rectangle at which the module curve `k` of the cap `b` arrives: `true` for
the top. -/
def capEnd (b : Bool) (k : Fin 3) : Bool :=
  if k = 1 then !b else b

theorem pictureColours_leg {C : Type u} (M N U U' : C) (b : Bool) :
    pictureColours M N U U' (capSide b 0) = bif b then U else U' := by
  cases b <;> rfl

/-- A module arriving at the top is the target of the field, one at the bottom its source. -/
theorem pictureColours_module {C : Type u} (M N U U' : C) (b : Bool) {k : Fin 3} (hk : k ≠ 0) :
    pictureColours M N U U' (capSide b k) =
      if capEnd b k then (if b then N else M) else (if b then M else N) := by
  fin_cases k
  · exact absurd rfl hk
  all_goals cases b <;> rfl

/-- The times of a module in the window are an interval up to its arrival at the rectangle. -/
theorem capTimes_eq_Icc (hw : w ∈ Icc (0 : ℝ) (1 / 2)) {k : Fin 3} (hk : k ≠ 0) :
    ∃ c d, c < d ∧ capTimes b w k = Icc c d ∧
      level (!capEnd b k) = if capEnd b k then c else d := by
  have hpos : 0 < archFinish - archStart := by
    linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  have ha := arctan_window_le hw
  have hlt : archStart < π := by linarith [arch_angles.2.1, pi_pos]
  fin_cases k
  · exact absurd rfl hk
  · cases b
    · exact ⟨0, (π + arctan (5 / 2 * w) - archStart) / (archFinish - archStart),
        div_pos (by linarith [ha.1]) hpos, by simp [capTimes], by simp [capEnd, level]⟩
    · exact ⟨(archFinish - π - arctan (5 / 2 * w)) / (archFinish - archStart), 1,
        (div_lt_one hpos).2 (by linarith [ha.1]), by simp [capTimes], by simp [capEnd, level]⟩
  · cases b
    · exact ⟨(1 / 2 - w) / (poleLow false + 1 / 2), 1,
        (div_lt_one (by norm_num [poleLow])).2 (by norm_num [poleLow]; linarith [hw.1]),
        by simp [capTimes], by simp [capEnd, level]⟩
    · exact ⟨0, (poleLow true + w) / (poleLow true + 1 / 2),
        div_pos (by norm_num [poleLow]; linarith [hw.1]) (by norm_num [poleLow]),
        by simp [capTimes], by simp [capEnd, level]⟩

/-- A module arrives in the middle line of the rectangle. -/
theorem pictureCurve_level (hr : IsLineRadius r) {k : Fin 3} (hk : k ≠ 0) :
    capPlanePoint b (pictureCurve r q 0 (capSide b k) (level (!capEnd b k))) =
      (poleSquare b (poleSlot b, level (capEnd b k)) 0,
        poleSquare b (poleSlot b, level (capEnd b k)) 1) := by
  fin_cases k
  · exact absurd rfl hk
  · simp only [Fin.mk_one]
    rw [pictureCurve_arch, capPlanePoint_capPlaneInv, ← line_base b hr]
    have e : capArchAngle b (level (!capEnd b 1)) =
        slotAngle (if capEnd b 1 then poleTop b else poleBottom b) := by
      cases b <;> simp [capArchAngle, capEnd, level, slotAngle, poleTop, poleBottom, archStart] <;>
        norm_num
    rw [e]
  · simp only [Fin.reduceFinMk]
    rw [pictureCurve_line, capPlanePoint_capPlaneInv, poleSquare_apply]
    cases b <;>
      simp [capHeight, capEnd, level, poleSlot, poleWidth, poleBottom, poleTop, poleLow] <;>
      norm_num

/-- Near the half turn the sine is positive only in it. -/
theorem mem_Icc_of_sin_pos {χ : ℝ} (hχ : χ ∈ Ioo (-π) (2 * π)) (h : 0 < sin χ) :
    χ ∈ Icc 0 π := by
  refine ⟨?_, ?_⟩ <;> by_contra hc
  · linarith [sin_neg_of_neg_of_neg_pi_lt (not_le.1 hc) hχ.1]
  · have := sin_pos_of_pos_of_lt_pi (show 0 < χ - π by linarith [not_le.1 hc])
      (by linarith [hχ.2])
    rw [sin_sub_pi] at this
    linarith

/-- The modules in the window are on the curve of depth one, at angles near the half turn. -/
theorem exists_mem_Icc_of_mem_capTimes (hr : IsLineRadius r) (hw : w ∈ Icc (0 : ℝ) (1 / 2))
    {k : Fin 3} (hk : k ≠ 0) {a : ℝ} (ha : 5 / 2 * w ≤ a / 4) {s : ℝ} (hs : s ∈ capTimes b w k) :
    ∃ χ ∈ Icc (-a / 4) (π + a / 4),
      capPlanePoint b (pictureCurve r q 0 (capSide b k) s) = capPolar b (r χ) χ := by
  have h0 : (0 : ℝ) ≤ 5 / 2 * w := by linarith [hw.1]
  have h1 := le_tan (arctan_nonneg.2 h0) (arctan_lt_pi_div_two _)
  rw [tan_arctan] at h1
  have h2 := arctan_nonneg.2 h0
  fin_cases k
  · exact absurd rfl hk
  · obtain ⟨χ, hχ, hp⟩ :=
      (image_capTimes_arch (r := r) (q := q) hw).subset (mem_image_of_mem _ hs)
    exact ⟨χ, ⟨by linarith [hχ.1, arch_angles.1], by linarith [hχ.2]⟩, hp.symm⟩
  · obtain ⟨χ, hχ, hp⟩ :=
      (image_capTimes_line (q := q) hr hw).subset (mem_image_of_mem _ hs)
    have h3 : slotAngle (poleLow b) < π / 2 := arctan_lt_pi_div_two _
    exact ⟨χ, ⟨by linarith [hχ.1], by linarith [hχ.2, pi_pos]⟩, hp.symm⟩

/-- **A module meets the rectangle only where it arrives.** -/
theorem eq_level_of_mem_poleSquare (hr : IsLineRadius r) (hw : w ∈ Icc (0 : ℝ) (1 / 2))
    {k : Fin 3} (hk : k ≠ 0) {s : ℝ} (hs : s ∈ capTimes b w k)
    (h : (!₂[(capPlanePoint b (pictureCurve r q 0 (capSide b k) s)).1,
      (capPlanePoint b (pictureCurve r q 0 (capSide b k) s)).2] : Net.Plane) ∈
        poleSquare b '' unitSquare) :
    capPlanePoint b (pictureCurve r q 0 (capSide b k) s) =
      capPlanePoint b (pictureCurve r q 0 (capSide b k) (level (!capEnd b k))) := by
  rw [pictureCurve_level hr hk, ← line_base b hr]
  obtain ⟨e, he⟩ : ∃ e, e = slotAngle (if capEnd b k then poleTop b else poleBottom b) :=
    ⟨_, rfl⟩
  rw [← he]
  have hat := arctan_lt_pi_div_two (5 / 2 * w)
  obtain ⟨χ, hmem, heq, hside⟩ : ∃ χ ∈ Icc (-arctan (5 / 2 * w)) (π + arctan (5 / 2 * w)),
      capPlanePoint b (pictureCurve r q 0 (capSide b k) s) = capPolar b (r χ) χ ∧
        (e ≤ χ ∧ e = slotAngle (3 / 8) ∨ χ ≤ e ∧ e = slotAngle (poleLow b)) := by
    fin_cases k
    · exact absurd rfl hk
    · obtain ⟨χ, hχ, hp⟩ :=
        (image_capTimes_arch (r := r) (q := q) hw).subset (mem_image_of_mem _ hs)
      have e1 : e = slotAngle (3 / 8) := by cases b <;> simp [he, capEnd, poleTop, poleBottom]
      have e2 : slotAngle (3 / 8) = archStart := by rw [slotAngle, archStart]; norm_num
      exact ⟨χ, ⟨by linarith [hχ.1, arch_angles.1, (arctan_window_le hw).1], hχ.2⟩, hp.symm,
        Or.inl ⟨by rw [e1, e2]; exact hχ.1, e1⟩⟩
    · obtain ⟨χ, hχ, hp⟩ := (image_capTimes_line (q := q) hr hw).subset (mem_image_of_mem _ hs)
      have e1 : e = slotAngle (poleLow b) := by
        cases b <;> simp [he, capEnd, poleTop, poleBottom, poleLow]
      refine ⟨χ, ⟨hχ.1, ?_⟩, hp.symm, Or.inr ⟨by rw [e1]; exact hχ.2, e1⟩⟩
      have : slotAngle (poleLow b) < π / 2 := arctan_lt_pi_div_two _
      linarith [hχ.2, pi_pos, (arctan_window_le hw).1]
  rw [heq] at h ⊢
  have hpos : 0 < sin χ := by
    obtain ⟨x, hx, he'⟩ := h
    have h2 := (poleSquare_inside b hx).2
    rw [he'] at h2
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, side_mul_capPolar_snd] at h2
    exact pos_of_mul_pos_right h2 (by linarith [(hr.mem χ).1])
  have hχ := (line_mem_poleSquare_iff b hr (mem_Icc_of_sin_pos
    ⟨by linarith [hmem.1, pi_pos], by linarith [hmem.2, pi_pos]⟩ hpos)).1 h
  · rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [le_antisymm (hχ.2.trans_eq h2.symm) h1]
    · rw [le_antisymm h1 (h2.trans_le hχ.1)]

/-- **The curve of depth one in the window off the rectangle** is in the two modules. -/
theorem exists_capTimes_eq (hr : IsLineRadius r) (hw : w ∈ Icc (0 : ℝ) (1 / 2)) {χ : ℝ}
    (hχ : χ ∈ Icc (-(1 / 2) : ℝ) (π + 1 / 2)) (hlow : -w ≤ r χ * sin χ)
    (hout : χ ∉ Ioo (slotAngle (poleLow b)) (slotAngle (3 / 8))) :
    ∃ k ≠ 0, ∃ s ∈ capTimes b w k,
      capPlanePoint b (pictureCurve r q 0 (capSide b k) s) = capPolar b (r χ) χ := by
  have hfin : (1 / 2 : ℝ) ≤ archFinish - π := by
    show _ ≤ π + arctan (5 / 4) - π
    rw [add_sub_cancel_left]
    have h1 := arctan_strictMono.monotone (show (1 : ℝ) ≤ 5 / 4 by norm_num)
    rw [arctan_one] at h1
    linarith [two_le_pi]
  have ha := (arctan_window_le hw).1
  rcases le_or_gt (slotAngle (3 / 8)) χ with h | h
  · have e : slotAngle (3 / 8) = archStart := by rw [slotAngle, archStart]; norm_num
    have hmem : χ ∈ Icc archStart (π + arctan (5 / 2 * w)) := by
      refine ⟨e ▸ h, ?_⟩
      rcases le_or_gt χ π with h' | h'
      · linarith
      · exact (hr.le_mul_sin_iff ⟨h'.le, by linarith [hχ.2]⟩).1 hlow
    obtain ⟨s, hs, hp⟩ :=
      (image_capTimes_arch (r := r) (q := q) (b := b) hw).superset (mem_image_of_mem _ hmem)
    exact ⟨1, one_ne_zero, s, hs, hp⟩
  · have h' : χ ≤ slotAngle (poleLow b) := not_lt.1 fun h' => hout ⟨h', h⟩
    have hmem : χ ∈ Icc (-arctan (5 / 2 * w)) (slotAngle (poleLow b)) := by
      refine ⟨?_, h'⟩
      rcases le_or_gt 0 χ with h0 | h0
      · linarith
      · have h1 := (hr.le_mul_sin_iff (χ := π - χ) ⟨by linarith, by linarith [hχ.1]⟩).1
          (by rw [hr.mirror, sin_pi_sub]; exact hlow)
        linarith
    obtain ⟨s, hs, hp⟩ :=
      (image_capTimes_line (q := q) (b := b) hr hw).superset (mem_image_of_mem _ hmem)
    exact ⟨2, by decide, s, hs, hp⟩

end DefectTQFT.FRS

end
