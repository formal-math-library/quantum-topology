/-
Smoothings of a crossing drawn with different profiles and heights.
-/
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Bridge.Proofs.Skein.Marked.CrossingCube

/-!
# The profiles of a smoothed crossing

In the cube a smoothing is given by the excess of the square of the coordinate across over that of
the coordinate along, and by a height over the plane; both vanish on the straight parts.  A
compactly supported displacement, linear in its strength, carries one such picture onto any other
and keeps verticals vertical.

## Main definitions and results

* `Skein.MarkedBridge.profileModel`, `Skein.MarkedBridge.IsProfile`: such pictures.
* `Skein.MarkedBridge.image_profileDisplacement`: the displacement carries one onto the other.
* `Skein.MarkedBridge.smoothingModel_eq_profileModel`,
  `Skein.MarkedBridge.cubeMap_image_smoothingCores`: the two pictures of the bridge.
-/

noncomputable section

open Set Filter Function
open Canon.Skein (modelBox vertical bend)
open Skein.OtherBridge
open scoped ContDiff Topology

namespace Skein.MarkedBridge

/-- The two arcs with the given excess of the square across over the square along, at the given
height over the plane. -/
def profileModel (κ : ℝ) (P : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | acrossCoord κ (q 0) (q 1) ^ 2 =
      alongCoord κ (q 0) (q 1) ^ 2 + P (alongCoord κ (q 0) (q 1)) ∧ q 2 = f (q 0, q 1)}

/-- An excess and a height which give a smoothing that is straight and flat near the faces of the
cube. -/
structure IsProfile (P : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  contDiff_excess : ContDiff ℝ ∞ P
  contDiff_height : ContDiff ℝ ∞ f
  pos : ∀ w, 0 < w ^ 2 + P w
  excess_le : ∀ w, P w ≤ 1 / 4
  excess_eq_zero : ∀ w, 1 / 2 ≤ |w| → P w = 0
  abs_height_le : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |f (x, y)| ≤ 1 / 4
  height_eq_zero : ∀ x y, x = 0 ∨ y = 0 → 1 / 2 ≤ |x| + |y| → f (x, y) = 0

/-- The distance of the arcs from their axis. -/
def profileWidth (P : ℝ → ℝ) (w : ℝ) : ℝ := √(w ^ 2 + P w)

/-- The factor by which the coordinate across changes. -/
def widthRatio (P Q : ℝ → ℝ) (w : ℝ) : ℝ := profileWidth Q w / profileWidth P w

/-- The change of the coordinate across. -/
def widthShift (κ : ℝ) (P Q : ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  acrossCoord κ w.1 w.2 * (widthRatio P Q (alongCoord κ w.1 w.2) - 1)

/-- The displacement of the plane of a smoothing. -/
def profileMove (κ : ℝ) (P Q : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(κ * widthShift κ P Q w) / 2, widthShift κ P Q w / 2,
    g (w.1 - κ * widthShift κ P Q w / 2, w.2 + widthShift κ P Q w / 2) - f w]

/-- The displacement of space, cut off near the faces of the cube. -/
def profileDisplacement (κ : ℝ) (P Q : ℝ → ℝ) (f g : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  boxCut q • profileMove κ P Q f g (horizontal q)

variable {κ : ℝ} {P Q : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

namespace IsProfile

variable (hP : IsProfile P f) (hQ : IsProfile Q g)

include hP

/-- The width is positive. -/
theorem width_pos (w : ℝ) : 0 < profileWidth P w := Real.sqrt_pos.2 (hP.pos w)

/-- The square of the width. -/
theorem sq_width (w : ℝ) : profileWidth P w ^ 2 = w ^ 2 + P w := Real.sq_sqrt (hP.pos w).le

/-- The width is smooth. -/
theorem contDiff_width : ContDiff ℝ ∞ (profileWidth P) :=
  ((contDiff_id.pow 2).add hP.contDiff_excess).sqrt fun w => (hP.pos w).ne'

/-- The straight parts have the absolute value as their width. -/
theorem width_eq_abs {w : ℝ} (h : 1 / 2 ≤ |w|) : profileWidth P w = |w| := by
  rw [profileWidth, hP.excess_eq_zero w h, add_zero, Real.sqrt_sq_eq_abs]

/-- The square of the width is at most one half over the middle. -/
theorem sq_width_le {w : ℝ} (h : |w| ≤ 1 / 2) : profileWidth P w ^ 2 ≤ 1 / 2 := by
  rw [hP.sq_width]
  nlinarith [hP.excess_le w, sq_abs w, abs_nonneg w]

include hQ

/-- The factor is positive. -/
theorem ratio_pos (w : ℝ) : 0 < widthRatio P Q w := div_pos (hQ.width_pos w) (hP.width_pos w)

/-- The factor on the straight parts. -/
theorem ratio_eq_one {w : ℝ} (h : 1 / 2 ≤ |w|) : widthRatio P Q w = 1 := by
  rw [widthRatio, hQ.width_eq_abs h, ← hP.width_eq_abs h, div_self (hP.width_pos w).ne']

/-- Part of the factor is positive. -/
theorem part_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    0 < 1 + u * (widthRatio P Q w - 1) := by
  have := hP.ratio_pos hQ w
  rcases hu.2.eq_or_lt with h | h
  · rw [h]
    linarith
  · nlinarith [mul_nonneg hu.1 this.le]

/-- The factor is smooth. -/
theorem contDiff_ratio : ContDiff ℝ ∞ (widthRatio P Q) :=
  hQ.contDiff_width.div hP.contDiff_width fun w => (hP.width_pos w).ne'

/-- The displacement of the plane is smooth. -/
theorem contDiff_move (κ : ℝ) : ContDiff ℝ ∞ (profileMove κ P Q f g) := by
  have ha : ContDiff ℝ ∞ (widthShift κ P Q) := by
    unfold widthShift acrossCoord alongCoord
    exact (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).mul
      (((hP.contDiff_ratio hQ).comp (contDiff_snd.add (contDiff_const.mul contDiff_fst))).sub
        contDiff_const)
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul ha).neg).div_const 2
  · exact ha.div_const 2
  · exact (hQ.contDiff_height.comp (f := fun w : ℝ × ℝ =>
      ((w.1 - κ * widthShift κ P Q w / 2, w.2 + widthShift κ P Q w / 2) : ℝ × ℝ))
      ((contDiff_fst.sub ((contDiff_const.mul ha).div_const 2)).prodMk
        (contDiff_snd.add (ha.div_const 2)))).sub hP.contDiff_height

/-- The displacement is smooth. -/
theorem contDiff_displacement (κ : ℝ) : ContDiff ℝ ∞ (profileDisplacement κ P Q f g) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (EuclideanSpace ℝ (Fin 3)) => plateau (q i) := by
    intro i
    unfold plateau
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2)).mul contDiff_const)
  exact (((hp 0).mul (hp 1)).mul (hp 2)).smul
    ((hP.contDiff_move hQ κ).comp horizontal.contDiff)

/-- At a point of the picture either the cut-off is one nearby or nothing moves. -/
theorem near_or_still (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) :
    (|alongCoord κ (q 0) (q 1)| < 1 / 2 ∧ |q 0| < 3 / 4 ∧ |q 1| < 3 / 4 ∧ |q 2| < 3 / 4) ∨
      profileMove κ P Q f g (horizontal q) = 0 := by
  obtain ⟨⟨hA, hz⟩, hb⟩ := hq
  rcases lt_or_ge |alongCoord κ (q 0) (q 1)| (1 / 2) with hl | hl
  · have hsq : acrossCoord κ (q 0) (q 1) ^ 2 ≤ 1 / 2 := by
      rw [hA]
      nlinarith [hP.excess_le (alongCoord κ (q 0) (q 1)), sq_abs (alongCoord κ (q 0) (q 1)),
        abs_nonneg (alongCoord κ (q 0) (q 1))]
    obtain ⟨h0, h1⟩ := abs_lt_one_of_profile hκ hl hsq
    refine .inl ⟨hl, h0, h1, ?_⟩
    rw [hz]
    exact (hP.abs_height_le _ _ (hb 0).le (hb 1).le).trans_lt (by norm_num)
  · rw [hP.excess_eq_zero _ hl, add_zero] at hA
    have ha : widthShift κ P Q (q 0, q 1) = 0 := by
      rw [widthShift, hP.ratio_eq_one hQ hl, sub_self, mul_zero]
    have hxy := eq_zero_or_eq_zero_of_across hκ hA
    have hs : 1 / 2 ≤ |q 0| + |q 1| := by
      refine hl.trans ((abs_add_le _ _).trans (le_of_eq ?_))
      rw [abs_mul, show |κ| = 1 by rcases hκ with h | h <;> simp [h], one_mul]
      ring
    refine .inr (space_ext (by simp [profileMove, ha]) (by simp [profileMove, ha]) ?_)
    simp [profileMove, ha, hQ.height_eq_zero _ _ hxy hs, hP.height_eq_zero _ _ hxy hs]

/-- At a point of the picture the cut-off plays no part. -/
theorem displacement_eq (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) :
    profileDisplacement κ P Q f g q = profileMove κ P Q f g (horizontal q) := by
  rcases hP.near_or_still hQ hκ hq with ⟨-, h0, h1, h2⟩ | h
  · rw [profileDisplacement, boxCut, plateau_of_le h0.le, plateau_of_le h1.le, plateau_of_le h2.le]
    simp
  · rw [profileDisplacement, h, smul_zero]

/-- The derivative of the displacement at a point of the picture. -/
theorem exists_hasFDerivAt_displacement (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) :
    ∃ c ∈ Icc (0 : ℝ) 1, HasFDerivAt (profileDisplacement κ P Q f g)
      (c • (fderiv ℝ (profileMove κ P Q f g) (horizontal q)).comp horizontal) q := by
  have hm : HasFDerivAt (fun p : (EuclideanSpace ℝ (Fin 3)) => profileMove κ P Q f g (horizontal p))
      ((fderiv ℝ (profileMove κ P Q f g) (horizontal q)).comp horizontal) q :=
    (((hP.contDiff_move hQ κ).differentiable (by simp) _).hasFDerivAt).comp q horizontal.hasFDerivAt
  rcases hP.near_or_still hQ hκ hq with ⟨-, h0, h1, h2⟩ | h
  · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [one_smul]
    refine hm.congr_of_eventuallyEq ?_
    have hcont : ∀ i : Fin 3, ContinuousAt (fun p : (EuclideanSpace ℝ (Fin 3)) => |p i|) q :=
      fun i => (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).continuousAt
    filter_upwards [(hcont 0).eventually_lt_const h0, (hcont 1).eventually_lt_const h1,
      (hcont 2).eventually_lt_const h2] with p k0 k1 k2
    rw [profileDisplacement, boxCut, plateau_of_le k0.le, plateau_of_le k1.le,
      plateau_of_le k2.le]
    simp
  · refine ⟨boxCut q, ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)
    · refine mul_le_one₀ (mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    · have hc : DifferentiableAt ℝ boxCut q := by
        unfold boxCut plateau
        fun_prop
      refine (hc.hasFDerivAt.smul hm).congr_fderiv ?_
      simp only [h, ContinuousLinearMap.smulRight_zero, add_zero]

omit hP hQ in
/-- The coordinates of a point moved part of the way. -/
theorem moved_coord (hκ : κ = 1 ∨ κ = -1) (q : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    let p := q + u • profileMove κ P Q f g (horizontal q)
    alongCoord κ (p 0) (p 1) = alongCoord κ (q 0) (q 1) ∧
      acrossCoord κ (p 0) (p 1) = acrossCoord κ (q 0) (q 1) *
        (1 + u * (widthRatio P Q (alongCoord κ (q 0) (q 1)) - 1)) := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  simp only [profileMove, horizontal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · simp only [alongCoord]
    linear_combination (-u * widthShift κ P Q (q 0, q 1) / 2) * hκ2
  · simp only [widthShift, acrossCoord]
    linear_combination
      (u * ((q 1 - κ * q 0) * (widthRatio P Q (alongCoord κ (q 0) (q 1)) - 1)) / 2) * hκ2

/-- Moving part of the way stays in the cube. -/
theorem moved_mem_modelBox (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    q + u • profileDisplacement κ P Q f g q ∈ modelBox := by
  rw [hP.displacement_eq hQ hκ hq]
  rcases hP.near_or_still hQ hκ hq with ⟨hl, -⟩ | h
  swap
  · rw [h, smul_zero, add_zero]
    exact hq.2
  obtain ⟨⟨hA, hz⟩, hb⟩ := hq
  have hxy : ∀ v ∈ Icc (0 : ℝ) 1,
      |(q + v • profileMove κ P Q f g (horizontal q)) 0| < 3 / 4 ∧
        |(q + v • profileMove κ P Q f g (horizontal q)) 1| < 3 / 4 := fun v hv => by
    obtain ⟨hP', hQ'⟩ := moved_coord hκ q v
    refine abs_lt_one_of_profile hκ (hP' ▸ hl) ?_
    set w := alongCoord κ (q 0) (q 1)
    rw [hQ', mul_pow, hA, ← hP.sq_width, ← mul_pow]
    have e : profileWidth P w * (1 + v * (widthRatio P Q w - 1)) =
        (1 - v) * profileWidth P w + v * profileWidth Q w := by
      rw [widthRatio]
      field_simp [(hP.width_pos w).ne']
      ring
    rw [e]
    nlinarith [hP.sq_width_le hl.le, hQ.sq_width_le hl.le, mul_nonneg hv.1 (sub_nonneg.2 hv.2),
      sq_nonneg (profileWidth P w - profileWidth Q w), hv.1, hv.2]
  obtain ⟨h10, h11⟩ := hxy 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨hu0, hu1⟩ := hxy u hu
  intro i
  fin_cases i
  · exact hu0.trans (by norm_num)
  · exact hu1.trans (by norm_num)
  · simp only [profileMove, horizontal_apply, one_smul, PiLp.add_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
    show |(q + u • profileMove κ P Q f g (horizontal q)) 2| < 1
    simp only [profileMove, horizontal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val, hz]
    have k1 := hP.abs_height_le (q 0) (q 1) (hb 0).le (hb 1).le
    have k2 := hQ.abs_height_le (q 0 - κ * widthShift κ P Q (q 0, q 1) / 2)
      (q 1 + widthShift κ P Q (q 0, q 1) / 2)
      (le_trans (le_of_eq (by ring_nf)) (h10.le.trans (by norm_num)))
      (le_trans (le_of_eq (by ring_nf)) (h11.le.trans (by norm_num)))
    rw [abs_le] at k1 k2
    rw [abs_lt]
    constructor <;> nlinarith [hu.1, hu.2]

/-- Moving part of the way is injective on a picture. -/
theorem injOn_moved (hκ : κ = 1 ∨ κ = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (fun q => q + u • profileDisplacement κ P Q f g q)
      (profileModel κ P f ∩ modelBox) := by
  intro q hq q' hq' h
  simp only [hP.displacement_eq hQ hκ hq, hP.displacement_eq hQ hκ hq'] at h
  obtain ⟨hA, hB⟩ := moved_coord hκ q u
  obtain ⟨hA', hB'⟩ := moved_coord hκ q' u
  rw [h] at hA hB
  have eA := hA.symm.trans hA'
  have eB := hB.symm.trans hB'
  rw [eA] at eB
  have eB' := mul_right_cancel₀ (hP.part_pos hQ hu _).ne' eB
  simp only [alongCoord, acrossCoord] at eA eB'
  have e1 : q 1 = q' 1 := by linarith
  have e0 : q 0 = q' 0 := mul_left_cancel₀
    (show κ ≠ 0 by rcases hκ with h | h <;> norm_num [h]) (by linarith)
  exact space_ext e0 e1 (by rw [hq.1.2, hq'.1.2, e0, e1])

/-- Moving part of the way keeps the vertical vector. -/
theorem fderiv_moved_vertical (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) (u : ℝ) :
    fderiv ℝ (fun p => p + u • profileDisplacement κ P Q f g p) q vertical = vertical := by
  obtain ⟨c, -, hd⟩ := hP.exists_hasFDerivAt_displacement hQ hκ hq
  have h := (hasFDerivAt_id q).add (hd.const_smul u)
  have hv : horizontal vertical = 0 := by simp [vertical]
  rw [show fderiv ℝ (fun p => p + u • profileDisplacement κ P Q f g p) q = _ from h.fderiv]
  simp [hv]

/-- Moving part of the way is immersive at the picture. -/
theorem injective_fderiv_moved (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ profileModel κ P f ∩ modelBox) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Injective (fderiv ℝ (fun p => p + u • profileDisplacement κ P Q f g p) q) := by
  obtain ⟨c, hc, hd⟩ := hP.exists_hasFDerivAt_displacement hQ hκ hq
  rw [show fderiv ℝ (fun p => p + u • profileDisplacement κ P Q f g p) q = _ from
    ((hasFDerivAt_id q).add (hd.const_smul u)).fderiv]
  set t := u * c
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 hc.1, mul_le_one₀ hu.2 hc.1 hc.2⟩
  set J := fderiv ℝ (profileMove κ P Q f g) (horizontal q)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : v + t • J (horizontal v) = 0 := by simpa [t, smul_smul] using hv
  set w := alongCoord κ (q 0) (q 1) with hw
  set d := deriv (widthRatio P Q) w
  have hr : HasDerivAt (widthRatio P Q) d w :=
    ((hP.contDiff_ratio hQ).differentiable (by simp) w).hasDerivAt
  let Lp : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + κ • ContinuousLinearMap.fst ℝ ℝ ℝ
  let Lq : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - κ • ContinuousLinearMap.fst ℝ ℝ ℝ
  set A := acrossCoord κ (q 0) (q 1)
  let dA : ℝ × ℝ →L[ℝ] ℝ := A • (d • Lp) + (widthRatio P Q w - 1) • Lq
  have hA : HasFDerivAt (widthShift κ P Q) dA (horizontal q) := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => acrossCoord κ z.1 z.2) Lq (horizontal q) :=
      Lq.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => alongCoord κ z.1 z.2) Lp (horizontal q) :=
      Lp.hasFDerivAt
    exact h1.mul ((hr.comp_hasFDerivAt (f := fun z : ℝ × ℝ => alongCoord κ z.1 z.2)
      (horizontal q) h2).sub_const 1)
  have hJ : HasFDerivAt (profileMove κ P Q f g) J (horizontal q) :=
    ((hP.contDiff_move hQ κ).differentiable (by simp) _).hasFDerivAt
  have hJi : ∀ i : Fin 3, HasFDerivAt (fun z => profileMove κ P Q f g z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp J) (horizontal q) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (horizontal q) hJ
  have e0 : J (horizontal v) 0 = (-(κ / 2)) * dA (horizontal v) := by
    have h : HasFDerivAt (fun z => profileMove κ P Q f g z 0) ((-(κ / 2)) • dA)
        (horizontal q) := by
      refine (hA.const_mul (-(κ / 2))).congr_of_eventuallyEq (.of_eq (funext fun z => ?_))
      simp [profileMove]
      ring
    exact DFunLike.congr_fun ((hJi 0).unique h) (horizontal v)
  have e1 : J (horizontal v) 1 = 1 / 2 * dA (horizontal v) := by
    have h : HasFDerivAt (fun z => profileMove κ P Q f g z 1) ((1 / 2 : ℝ) • dA)
        (horizontal q) := by
      refine (hA.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_eq (funext fun z => ?_))
      simp [profileMove]
      ring
    exact DFunLike.congr_fun ((hJi 1).unique h) (horizontal v)
  have hc0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hv'
  have hc1 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) hv'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, e0, e1] at hc0 hc1
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  have hLp : v 1 + κ * v 0 = 0 := by
    linear_combination hc1 + κ * hc0 + (t * dA (horizontal v) / 2) * hκ2
  have hdA : dA (horizontal v) = (widthRatio P Q w - 1) * (v 1 - κ * v 0) := by
    show A * (d * (v 1 + κ * v 0)) + (widthRatio P Q w - 1) * (v 1 - κ * v 0) = _
    rw [hLp]
    ring
  have hLq : (v 1 - κ * v 0) * (1 + t * (widthRatio P Q w - 1)) = 0 := by
    linear_combination hc1 - κ * hc0 - t * hdA - (t * dA (horizontal v) / 2) * hκ2
  have hLq0 := (mul_eq_zero.1 hLq).resolve_right (hP.part_pos hQ ht w).ne'
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.1 (show κ * v 0 = 0 by linarith)).resolve_left
      (by rcases hκ with h | h <;> norm_num [h])
  rw [show horizontal v = 0 by simp [hv0, hv1], map_zero, smul_zero, add_zero] at hv'
  exact hv'

/-- **The displacement** carries one picture onto the other. -/
theorem image_profileDisplacement (hκ : κ = 1 ∨ κ = -1) :
    (fun q => q + profileDisplacement κ P Q f g q) '' (profileModel κ P f ∩ modelBox) =
      profileModel κ Q g ∩ modelBox := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ2
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hb := hP.moved_mem_modelBox hQ hκ hq (right_mem_Icc.2 zero_le_one)
    obtain ⟨hA, hB⟩ := moved_coord hκ q 1
    rw [one_smul] at hb hA hB
    simp only [hP.displacement_eq hQ hκ hq] at hb ⊢
    refine ⟨⟨?_, ?_⟩, hb⟩
    · rw [hB, hA, one_mul, add_sub_cancel, mul_pow, hq.1.1, ← hP.sq_width, ← mul_pow,
        ← hQ.sq_width, widthRatio,
        mul_div_cancel₀ _ (hP.width_pos (alongCoord κ (q 0) (q 1))).ne']
    · simp only [profileMove, horizontal_apply, PiLp.add_apply, Fin.isValue, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, hq.1.2]
      ring_nf
  · rintro ⟨⟨hA, hz⟩, hb⟩
    set w := alongCoord κ (p 0) (p 1) with hwdef
    set A := acrossCoord κ (p 0) (p 1) / widthRatio P Q w with hAdef
    let x := κ * (w - A) / 2
    let y := (w + A) / 2
    let q : EuclideanSpace ℝ (Fin 3) := !₂[x, y, f (x, y)]
    have hqw : alongCoord κ (q 0) (q 1) = w := by
      simp [q, x, y, alongCoord]
      linear_combination ((w - A) / 2) * hκ2
    have hqA : acrossCoord κ (q 0) (q 1) = A := by
      simp [q, x, y, acrossCoord]
      linear_combination (-(w - A) / 2) * hκ2
    have hA2 : A ^ 2 = w ^ 2 + P w := by
      rw [hAdef, div_pow, hA, ← hQ.sq_width, ← hP.sq_width, widthRatio, div_pow]
      field_simp [(hQ.width_pos w).ne', (hP.width_pos w).ne']
    have hmem : q ∈ profileModel κ P f := ⟨by rw [hqw, hqA, hA2], by simp [q]⟩
    have hxy : |q 0| < 1 ∧ |q 1| < 1 := by
      rcases le_or_gt (1 / 2) |w| with hl | hl
      · have hA' : A = acrossCoord κ (p 0) (p 1) := by
          rw [hAdef, hP.ratio_eq_one hQ hl, div_one]
        have e0 : q 0 = p 0 := by
          simp [q, x, hA', hwdef, alongCoord, acrossCoord]
          linear_combination (p 0) * hκ2
        have e1 : q 1 = p 1 := by
          simp [q, y, hA', hwdef, alongCoord, acrossCoord]
        rw [e0, e1]
        exact ⟨hb 0, hb 1⟩
      · have h2 : acrossCoord κ (q 0) (q 1) ^ 2 ≤ 1 / 2 := by
          rw [hqA, hA2]
          nlinarith [hP.excess_le w, sq_abs w, abs_nonneg w]
        obtain ⟨a, b⟩ := abs_lt_one_of_profile hκ (by rw [hqw]; exact hl) h2
        exact ⟨by linarith, by linarith⟩
    have hbox : q ∈ modelBox := fun i => by
      fin_cases i
      · exact hxy.1
      · exact hxy.2
      · show |f (x, y)| < 1
        exact (hP.abs_height_le x y (by simpa [q] using hxy.1.le)
          (by simpa [q] using hxy.2.le)).trans_lt (by norm_num)
    refine ⟨q, ⟨hmem, hbox⟩, ?_⟩
    show q + profileDisplacement κ P Q f g q = p
    rw [hP.displacement_eq hQ hκ ⟨hmem, hbox⟩]
    obtain ⟨hP', hQ'⟩ := moved_coord hκ q 1
    rw [one_smul, hqw] at hP'
    rw [one_smul, hqw, hqA, one_mul, add_sub_cancel, hAdef,
      div_mul_cancel₀ _ (hP.ratio_pos hQ w).ne'] at hQ'
    set p' := q + profileMove κ P Q f g (horizontal q) with hp'
    simp only [hwdef, alongCoord, acrossCoord] at hP' hQ'
    have e1 : p' 1 = p 1 := by linarith
    have e0 : p' 0 = p 0 := mul_left_cancel₀ hκ0 (by linarith)
    refine space_ext e0 e1 ?_
    rw [hz, ← e0, ← e1]
    simp [hp', profileMove, q]
    ring_nf

end IsProfile

/-- The displacement vanishes outside its support. -/
theorem profileDisplacement_of_notMem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∉ displacementBox) :
    profileDisplacement κ P Q f g q = 0 := by
  simp only [displacementBox, mem_ofPred_eq, not_forall, not_le] at hq
  obtain ⟨i, hi⟩ := hq
  have hp : plateau (q i) = 0 := plateau_of_ge hi.le
  have : boxCut q = 0 := by
    fin_cases i <;> simp_all [boxCut]
  rw [profileDisplacement, this, zero_smul]

/-! ### The pictures of the bridge -/

/-- The excess of the smoothing models. -/
def bendExcess (w : ℝ) : ℝ := 4 * bend (w ^ 2)

/-- The smoothing models are flat. -/
theorem smoothingModel_eq_profileModel (κ : ℝ) :
    smoothingModel κ = profileModel κ bendExcess 0 := by
  ext q
  simp [smoothingModel, profileModel, bendExcess, Canon.Skein.sq_smoothingWidth]

/-- The excess of the smoothing models gives a profile. -/
theorem isProfile_bendExcess : IsProfile bendExcess 0 where
  contDiff_excess := contDiff_const.mul (Canon.Skein.contDiff_bend.comp (contDiff_id.pow 2))
  contDiff_height := contDiff_const
  pos := Canon.Skein.sq_add_bend_pos
  excess_le w := by
    rw [bendExcess]
    linarith [Canon.Skein.bend_le (w ^ 2)]
  excess_eq_zero w h := by
    rw [bendExcess, Canon.Skein.bend_eq_zero (by nlinarith [sq_abs w]), mul_zero]
  abs_height_le _ _ _ _ := by simp
  height_eq_zero _ _ _ _ := rfl

/-- The excess of a standard smoothing at the scale `k`. -/
def cubeExcess (k w : ℝ) : ℝ := k ^ 2 * Real.smoothTransition (2 - (w / k) * (w / k))

/-- The height of the plane of the smoothings in the cube at the scale `k`. -/
def cubePlane (k : ℝ) (w : ℝ × ℝ) : ℝ := -cubeShift k (w.1 / k) (w.2 / k) / 32

/-- A standard smoothing gives a profile. -/
theorem isProfile_cube {k : ℝ} (hk : 1 / 8 ≤ k) (hk' : k ≤ 1 / 3) :
    IsProfile (cubeExcess k) (cubePlane k) := by
  have hk0 : 0 < k := by linarith
  refine ⟨?_, ?_, fun w => ?_, fun w => ?_, fun w hw => ?_, fun x y _ _ => ?_,
    fun x y h hs => ?_⟩
  · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.div_const k).mul (contDiff_id.div_const k))))
  · exact ((contDiff_cubeShift k).comp ((contDiff_fst.div_const k).prodMk
      (contDiff_snd.div_const k))).neg.div_const 32
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [cubeExcess, Real.smoothTransition.one_of_one_le, hk0]
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (mul_nonneg (sq_nonneg k) (Real.smoothTransition.nonneg _))
  · have := Real.smoothTransition.le_one (2 - (w / k) * (w / k))
    have := Real.smoothTransition.nonneg (2 - (w / k) * (w / k))
    unfold cubeExcess
    nlinarith
  · have : 3 / 2 ≤ |w / k| := by
      rw [abs_div, abs_of_pos hk0, le_div_iff₀ hk0]
      linarith
    rw [cubeExcess, Real.smoothTransition.zero_of_nonpos
      (by nlinarith [abs_mul_abs_self (w / k)]), mul_zero]
  · have := abs_cubeShift_le k (x / k) (y / k)
    rw [cubePlane, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
    linarith
  · have hb : bend 0 = 1 / 16 := by simp [bend, Real.smoothTransition.one_of_one_le]
    have hh : ∀ z : ℝ, 1 / 2 ≤ |z| → hill (z / k) = 0 := fun z hz => hill_of_one_le (by
      rw [abs_div, abs_of_pos hk0, le_div_iff₀ hk0]
      linarith)
    rcases h with rfl | rfl
    · rw [abs_zero, zero_add] at hs
      simp [cubePlane, cubeShift, hh y hs, hill_zero, hb]
      norm_num
    · rw [abs_zero, add_zero] at hs
      have e : k * (x / k) = x := by field_simp
      simp [cubePlane, cubeShift, hh x hs, hill_zero, e,
        Canon.Skein.bend_eq_zero (show 1 / 4 ≤ x ^ 2 by nlinarith [sq_abs x])]

/-- The change of coordinates carries the cores of a standard smoothing to the arcs of that
profile. -/
theorem cubeMap_image_smoothingCores {k : ℝ} (hk : 0 < k) (κ : ℝ) :
    cubeMap k '' smoothingCores κ = profileModel κ (cubeExcess k) (cubePlane k) := by
  have hsq : ∀ u : ℝ, smoothAbs u ^ 2 = u * u + Real.smoothTransition (2 - u * u) := fun u =>
    Real.sq_sqrt (add_nonneg (mul_self_nonneg u) (Real.smoothTransition.nonneg _))
  have hsc : ∀ X Y, alongCoord κ (k * X) (k * Y) = k * alongCoord κ X Y ∧
      acrossCoord κ (k * X) (k * Y) = k * acrossCoord κ X Y := fun X Y => by
    simp only [alongCoord, acrossCoord]
    constructor <;> ring
  ext p
  constructor
  · rintro ⟨q, ⟨hz, hq⟩, rfl⟩
    have hq0 : q = !₂[q 0, q 1, 0] := space_ext (by simp) (by simp) (by simp [hz])
    have e : cubeMap k q = !₂[k * q 0, k * q 1, -cubeShift k (q 0) (q 1) / 32] := by
      conv_lhs => rw [hq0]
      rw [cubeMap_plane]
    rw [e]
    obtain ⟨ha, hb⟩ := hsc (q 0) (q 1)
    refine ⟨?_, ?_⟩
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb, cubeExcess]
      rw [mul_div_cancel_left₀ _ hk.ne', mul_pow, ← sq_abs (acrossCoord κ _ _), hq, hsq]
      ring
    · simp only [cubePlane, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [mul_div_cancel_left₀ _ hk.ne', mul_div_cancel_left₀ _ hk.ne']
  · rintro ⟨hA, hz⟩
    refine ⟨!₂[p 0 / k, p 1 / k, 0], ⟨by simp, ?_⟩, ?_⟩
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain ⟨ha, hb⟩ := hsc (p 0 / k) (p 1 / k)
      rw [mul_div_cancel₀ _ hk.ne', mul_div_cancel₀ _ hk.ne'] at ha hb
      rw [ha, hb, cubeExcess, mul_div_cancel_left₀ _ hk.ne'] at hA
      rw [← sq_eq_sq₀ (abs_nonneg _) (smoothAbs_pos _).le, sq_abs, hsq]
      refine mul_left_cancel₀ (pow_ne_zero 2 hk.ne') ?_
      linear_combination hA
    · rw [cubeMap_plane]
      refine space_ext ?_ ?_ ?_ <;> simp [hz, cubePlane, mul_div_cancel₀ _ hk.ne']

end Skein.MarkedBridge
