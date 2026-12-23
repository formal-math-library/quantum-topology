/-
A network of the disc with one boundary insertion.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.DefectTQFT.FRS.Witnesses.Disc
import Canon.DefectTQFT.FRS.Witnesses.SpiralGeometry
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The graph of a disc with one boundary field

The disc with boundary condition `M` and one boundary field `ψ : M ⊗ U ⟶ M` has the network with
one coupon, whose module ribbon runs once around the circle `r = 1/2` with the boundary on its
right and whose `U`-ribbon comes from the insertion along a line of the collar.

## Main definitions

* `DefectTQFT.FRS.SpiralDisc.sheet`: the world sheet.
* `DefectTQFT.FRS.SpiralDisc.network`: its network.

## Main results

* `DefectTQFT.FRS.SpiralDisc.isFRS_network_iff`: the network is made by the prescription exactly
  when its coupon carries the field.
-/

open CategoryTheory MonoidalCategory MonObj Set Manifold Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SpiralDisc

open DiscWitness

/-- The point of the disc under a vector of norm at most one; the centre for the others. -/
def toDisc (v : Plane) : Disc :=
  if h : ‖v‖ ≤ 1 then ClosedBall.mk v h else ClosedBall.mk 0 (by simp)

theorem val_toDisc {v : Plane} (h : ‖v‖ ≤ 1) : (toDisc v).val = v := by
  rw [toDisc, dif_pos h, ClosedBall.val_mk]

theorem toDisc_val (x : Disc) : toDisc x.val = x := ClosedBall.ext (val_toDisc x.norm_val_le)

theorem toDisc_inj {v w : Plane} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : toDisc v = toDisc w) :
    v = w := by
  rw [← val_toDisc hv, h, val_toDisc hw]

theorem contMDiffOn_toDisc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Plane} {s : Set E} (hc : ContDiffOn ℝ ∞ c s) (hb : ∀ x ∈ s, ‖c x‖ ≤ 1) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => toDisc (c x)) s :=
  ClosedBall.contMDiffOn_of_val ((contMDiffOn_iff_contDiffOn.2 hc).congr fun x hx =>
    val_toDisc (hb x hx))

theorem planeVector_injective (p : Disc) : Function.Injective (planeVector p) :=
  fun _ _ h => (ClosedBall.bijective_mfderiv_val p).1 h

/-- The coordinates in the preferred chart at `p` of the tangent vector with image `w` in the
plane. -/
def chartCoord (p : Disc) (w : Plane) : Plane := discVector p w

theorem chartCoord_combination (p : Disc) (a b : ℝ) (u w : Plane) :
    a • chartCoord p u + b • chartCoord p w = chartCoord p (a • u + b • w) := by
  have h : ∀ z, planeVector p (chartCoord p z) = z := planeVector_discVector p
  refine planeVector_injective p ?_
  rw [h]
  show planeVector p (a • (discVector p u) + b • (discVector p w)) = _
  simp only [planeVector, map_add, map_smul]
  exact congrArg₂ (fun x y => a • x + b • y) (h u) (h w)

theorem mfderivWithin_toDisc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Plane} {s : Set E} (hc : ContDiff ℝ ∞ c) (hb : ∀ x ∈ s, ‖c x‖ ≤ 1) {x : E}
    (hx : x ∈ s) (hu : UniqueDiffWithinAt ℝ s x) (v : E) :
    mfderivWithin 𝓘(ℝ, E) (𝓡∂ 2) (fun x => toDisc (c x)) s x v =
      discVector (toDisc (c x)) (fderiv ℝ c x v) := by
  apply planeVector_injective
  rw [planeVector_discVector]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓡∂ 2) (fun x => toDisc (c x)) s x :=
    (contMDiffOn_toDisc_comp hc.contDiffOn hb x hx).mdifferentiableWithinAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) (ClosedBall.val : Disc → Plane)
      (toDisc (c x)) := (ClosedBall.contMDiff_val _).mdifferentiableAt (by simp)
  have h := DFunLike.congr_fun
    (mfderiv_comp_mfderivWithin x hval hd hu.uniqueMDiffWithinAt) v
  have he : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, Plane)
      ((ClosedBall.val : Disc → Plane) ∘ fun x => toDisc (c x)) s x = fderiv ℝ c x :=
    (mfderivWithin_eq_fderivWithin).trans ((fderivWithin_congr' (fun y hy => val_toDisc (hb y hy))
      hx).trans ((hc.differentiable (by simp) x).fderivWithin hu))
  rw [he] at h
  exact h.symm

/-! ### The curves and the square -/

/-- The module ribbon, once around the circle `r = 1/2` with the boundary on its right. -/
def moduleArc (s : ℝ) : Plane := polar (1 / 2) (mid + 1 / 2 + (2 * π - 1) * s)

/-- The ribbon of the insertion, along a line of the collar. -/
def fieldArc (s : ℝ) : Plane := polar (1 - 3 / 8 * s) (3 / 4 * s)

/-- The square of the coupon. -/
def square (q : ℝ × ℝ) : Plane :=
  polar (1 / 4 + q.1 / 2) (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2))

theorem contDiff_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => polar (f x) (g x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [polar] using hf.mul hg.cos
  · simpa [polar] using hf.mul hg.sin

theorem contDiff_moduleArc : ContDiff ℝ ∞ moduleArc := contDiff_polar (by fun_prop) (by fun_prop)

theorem contDiff_fieldArc : ContDiff ℝ ∞ fieldArc := contDiff_polar (by fun_prop) (by fun_prop)

theorem contDiff_square : ContDiff ℝ ∞ square := contDiff_polar (by fun_prop) (by fun_prop)

theorem norm_moduleArc (s : ℝ) : ‖moduleArc s‖ = 1 / 2 := norm_polar (by norm_num) _

theorem norm_fieldArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖fieldArc s‖ = 1 - 3 / 8 * s :=
  norm_polar (by linarith [hs.2]) _

theorem norm_square {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    ‖square q‖ = 1 / 4 + q.1 / 2 :=
  norm_polar (by linarith [hq.1.1]) _

theorem norm_square_le {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) : ‖square q‖ ≤ 1 := by
  rw [norm_square hq]
  linarith [hq.1.2]

theorem norm_fieldArc_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖fieldArc s‖ ≤ 1 := by
  rw [norm_fieldArc hs]
  linarith [hs.1]

theorem fderiv_moduleArc (s : ℝ) :
    fderiv ℝ moduleArc s 1 =
      (1 / 2 * (2 * π - 1)) • polar 1 (mid + 1 / 2 + (2 * π - 1) * s + π / 2) := by
  rw [fderiv_apply_one_eq_deriv]
  refine ((hasDerivAt_polar (hasDerivAt_const s (1 / 2 : ℝ))
    (((hasDerivAt_id s).const_mul (2 * π - 1)).const_add (mid + 1 / 2))).congr_deriv ?_).deriv
  simp

theorem fderiv_fieldArc (s : ℝ) :
    fderiv ℝ fieldArc s 1 = (-(3 / 8 : ℝ)) • polar 1 (3 / 4 * s) +
      ((1 - 3 / 8 * s) * (3 / 4)) • polar 1 (3 / 4 * s + π / 2) := by
  rw [fderiv_apply_one_eq_deriv]
  refine ((hasDerivAt_polar (((hasDerivAt_id s).const_mul (3 / 8 : ℝ)).const_sub 1)
    ((hasDerivAt_id s).const_mul (3 / 4 : ℝ))).congr_deriv ?_).deriv
  simp

theorem fderiv_square (q : ℝ × ℝ) :
    fderiv ℝ square q (1, 0) =
        (1 / 2 : ℝ) • polar 1 (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2)) +
          ((1 / 4 + q.1 / 2) * ((2 * q.2 - 1) / 2)) •
            polar 1 (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2) + π / 2) ∧
      fderiv ℝ square q (0, 1) = (2 * (1 / 4 + q.1 / 2) ^ 2) •
        polar 1 (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2) + π / 2) := by
  have hd := (contDiff_square.differentiable (by simp) q).hasFDerivAt
  constructor
  · have hc : HasDerivAt (fun u : ℝ => (q.1 + u, q.2)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id 0).const_add q.1).prodMk (hasDerivAt_const _ _)
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have h2 := hasDerivAt_polar ((((hasDerivAt_id (0 : ℝ)).const_add q.1).div_const 2).const_add
      (1 / 4)) (((((hasDerivAt_id (0 : ℝ)).const_add q.1).div_const 2).const_add
        (1 / 4)).const_mul (2 * q.2 - 1) |>.const_add mid)
    refine (h1.unique h2).trans ?_
    simp only [id_eq, add_zero]
    congr 2
    ring
  · have hc : HasDerivAt (fun u : ℝ => (q.1, q.2 + u)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id 0).const_add q.2)
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have h2 := hasDerivAt_polar (hasDerivAt_const (0 : ℝ) (1 / 4 + q.1 / 2))
      (((((hasDerivAt_id (0 : ℝ)).const_add q.2).const_mul 2).sub_const 1).mul_const
        (1 / 4 + q.1 / 2) |>.const_add mid)
    refine (h1.unique h2).trans ?_
    simp only [id_eq, add_zero, zero_smul, zero_add]
    congr 1
    ring

theorem square_injOn {q q' : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (hq' : q' ∈ RibbonGraphB.unitSquare) (h : square q = square q') : q = q' := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  obtain ⟨⟨a0', a1'⟩, b0', b1'⟩ := hq'
  obtain ⟨hr, hθ⟩ := polar_inj (by linarith) (by linarith)
    (abs_lt.2 ⟨by nlinarith [pi_gt_three], by nlinarith [pi_gt_three]⟩) h
  have h1 : q.1 = q'.1 := by linarith
  rw [h1] at hθ
  exact Prod.ext h1 (mul_right_cancel₀ (show (2 : ℝ) * (1 / 4 + q'.1 / 2) ≠ 0 by positivity)
    (by linarith))

theorem moduleArc_injOn {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : moduleArc s = moduleArc s') : s = s' := by
  have hπ := pi_gt_three
  obtain ⟨-, hθ⟩ := polar_inj (by norm_num) (by norm_num)
    (abs_lt.2 ⟨by nlinarith [hs.1, hs'.2], by nlinarith [hs.2, hs'.1]⟩) h
  exact mul_left_cancel₀ (show 2 * π - 1 ≠ 0 by linarith) (by linarith)

/-- The module ribbon meets the square only with its ends on the two bases. -/
theorem moduleArc_eq_square {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ RibbonGraphB.unitSquare) (h : moduleArc s = square q) :
    (s = 0 ∧ q.2 = 1) ∨ (s = 1 ∧ q.2 = 0) := by
  have hn := congrArg norm h
  rw [norm_moduleArc, norm_square hq] at hn
  have h1 : q.1 = 1 / 2 := by linarith
  have hπ := pi_gt_three
  have hs2 : (2 * π - 1) * s ≤ 2 * π - 1 := by nlinarith [hs.2]
  have hs0 : 0 ≤ (2 * π - 1) * s := by nlinarith [hs.1]
  simp only [moduleArc, square, h1] at h
  rcases lt_or_eq_of_le (show 1 / 2 + (2 * π - 1) * s - (2 * q.2 - 1) * (1 / 2) ≤ 2 * π by
    linarith [hq.2.1]) with hlt | heq
  · obtain ⟨-, hθ⟩ := polar_inj (by norm_num) (by norm_num)
      (abs_lt.2 ⟨by linarith [hq.2.2], by linarith⟩) h
    exact Or.inl ⟨by
      have : (2 * π - 1) * s = 0 := by linarith [hq.2.2]
      exact (mul_eq_zero.1 this).resolve_left (by linarith), by linarith [hq.2.2]⟩
  · exact Or.inr ⟨mul_left_cancel₀ (show 2 * π - 1 ≠ 0 by linarith) (by linarith [hq.2.1]),
      by linarith [hq.2.1]⟩

/-- The ribbon of the insertion meets the square only with its end on the bottom base. -/
theorem fieldArc_eq_square {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ RibbonGraphB.unitSquare) (h : fieldArc s = square q) : s = 1 ∧ q.2 = 0 := by
  have hn := congrArg norm h
  rw [norm_fieldArc hs, norm_square hq] at hn
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  simp only [fieldArc, square, ← hn] at h
  have hπ := pi_gt_three
  obtain ⟨-, hθ⟩ := polar_inj (by linarith [hs.2]) (by linarith [hs.2])
    (abs_lt.2 ⟨by rw [mid_eq]; nlinarith [hs.1, hs.2],
      by rw [mid_eq]; nlinarith [hs.1, hs.2]⟩) h
  rw [mid_eq] at hθ
  have h1 : s = 1 := by nlinarith [hs.1, hs.2]
  subst h1
  exact ⟨rfl, by linarith⟩

/-- The square crosses the circle `r = 1/2` along its middle vertical line. -/
theorem depth_square {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    (4 / 3 * (1 - ‖square q‖ ^ 2) = 1 ↔ q.1 = 1 / 2) ∧
      (4 / 3 * (1 - ‖square q‖ ^ 2) < 1 ↔ 1 / 2 < q.1) := by
  rw [norm_square hq]
  have := hq.1.1
  constructor <;> constructor <;> intro h <;> nlinarith

/-- A point inside the circle `r = 1/2` is in the square exactly when it is beyond the radius of
the face. -/
theorem exists_square_iff {v : Plane} (hv : ‖v‖ < 1 / 2) :
    (∃ q ∈ RibbonGraphB.unitSquare, square q = v) ↔ faceRadius v ≤ ‖v‖ := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [norm_square hq] at hv ⊢
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
    refine (min_le_right _ _).trans (max_le (by linarith) ?_)
    have hb : |(2 * q.2 - 1) * (1 / 4 + q.1 / 2)| ≤ 1 / 4 + q.1 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [square, angleFromMid_polar (by linarith)
      (by rw [add_sub_cancel_left]; linarith [pi_gt_three]), add_sub_cancel_left]
    exact hb
  · intro h
    rw [faceRadius, min_le_iff, or_iff_right (by linarith), max_le_iff] at h
    obtain ⟨θ, hθ, hv'⟩ := exists_polar v (mid - π)
    have hr : 0 < ‖v‖ := by linarith [h.1]
    have hab : |θ - mid| ≤ π := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hle : |θ - mid| ≤ ‖v‖ := by
      refine le_of_eq_of_le ?_ h.2
      rw [← angleFromMid_polar hr hab, ← hv']
    rw [abs_le] at hle
    refine ⟨(2 * ‖v‖ - 1 / 2, ((θ - mid) / ‖v‖ + 1) / 2), ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ (θ - mid) / ‖v‖ := by rw [le_div_iff₀ hr]; linarith
      simp only
      linarith
    · have : (θ - mid) / ‖v‖ ≤ 1 := by rw [div_le_one hr]; linarith
      simp only
      linarith
    · rw [square]
      convert hv'.symm using 2
      · ring
      · field_simp
        ring

/-- The line of the collar over the right end of the diameter lies in the ribbon of the insertion
and in the square. -/
theorem exists_of_spiral {r : ℝ} (h0 : 1 / 2 ≤ r) (h1 : r ≤ 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, fieldArc s = polar r (2 * (1 - r))) ∨
      ∃ q ∈ RibbonGraphB.unitSquare, square q = polar r (2 * (1 - r)) := by
  rcases le_total (5 / 8) r with h | h
  · refine Or.inl ⟨8 / 3 * (1 - r), ⟨by linarith, by linarith⟩, ?_⟩
    rw [fieldArc]
    congr 1 <;> ring
  · refine Or.inr ⟨(2 * r - 1 / 2, ((2 * (1 - r) - mid) / r + 1) / 2),
      ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ (2 * (1 - r) - mid) / r := by
        rw [le_div_iff₀ (by linarith), mid_eq]
        linarith
      simp only
      linarith
    · have : (2 * (1 - r) - mid) / r ≤ 1 := by
        rw [div_le_one (by linarith), mid_eq]
        linarith
      simp only
      linarith
    · rw [square]
      congr 1
      · ring
      · field_simp
        ring

/-- The circle `r = 1/2` is covered by the square and the module ribbon. -/
theorem exists_of_norm_eq_half {v : Plane} (hv : ‖v‖ = 1 / 2) :
    (∃ s ∈ Icc (0 : ℝ) 1, moduleArc s = v) ∨
      ∃ q ∈ RibbonGraphB.unitSquare, square q = v := by
  obtain ⟨θ, hθ, h⟩ := exists_polar v (mid - 1 / 2)
  rw [hv] at h
  rcases le_total θ (mid + 1 / 2) with h' | h'
  · refine Or.inr ⟨(1 / 2, θ - mid + 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · exact ⟨by linarith [hθ.1], by linarith⟩
    · rw [h, square]
      congr 1 <;> ring
  · have hπ : 0 < 2 * π - 1 := by linarith [pi_gt_three]
    refine Or.inl ⟨(θ - mid - 1 / 2) / (2 * π - 1),
      ⟨div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith [hθ.2])⟩, ?_⟩
    rw [h, moduleArc]
    congr 1
    field_simp
    ring

/-! ### The collar -/

/-- The depth. -/
def depth (x : Disc) : ℝ := 4 / 3 * (1 - ‖x.val‖ ^ 2)

/-- The projection of the collar. -/
def proj (x : Disc) : Disc := toDisc (spiralProj x.val)

theorem depth_le_one_iff (x : Disc) : depth x ≤ 1 ↔ 1 / 2 ≤ ‖x.val‖ := by
  have := norm_nonneg x.val
  constructor <;> intro h <;> unfold depth at * <;> nlinarith

theorem isBoundaryDefining_depth : IsBoundaryDefining depth := by
  have hF : ContDiff ℝ ∞ fun v : Plane => 4 / 3 * (1 - ‖v‖ ^ 2) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  refine ⟨hF.comp_contMDiff (ClosedBall.contMDiff_val), fun x => ?_, fun x => ?_, fun x hx h => ?_⟩
  · have := x.norm_val_le
    have := norm_nonneg x.val
    unfold depth
    nlinarith
  · rw [ClosedBall.boundary_eq, mem_ofPred_eq]
    have := norm_nonneg x.val
    constructor <;> intro h <;> unfold depth at * <;> nlinarith
  · rw [ClosedBall.boundary_eq, mem_ofPred_eq] at hx
    have h1 := DFunLike.congr_fun (mfderiv_comp x
      ((hF.differentiable (by simp) x.val).mdifferentiableAt)
      ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp))) (discVector x x.val)
    rw [show ((fun v : Plane => 4 / 3 * (1 - ‖v‖ ^ 2)) ∘ (ClosedBall.val : Disc → Plane)) = depth
      from rfl, h, mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun v : Plane => 4 / 3 * (1 - ‖v‖ ^ 2)) x.val x.val = (0 : ℝ) :=
      (congrArg (fderiv ℝ (fun v : Plane => 4 / 3 * (1 - ‖v‖ ^ 2)) x.val)
        (planeVector_discVector x x.val)).symm.trans h1.symm
    rw [((((hasStrictFDerivAt_norm_sq x.val).hasFDerivAt).const_sub 1).const_mul
      (4 / 3)).fderiv] at h2
    simp [hx] at h2

theorem contMDiff_proj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ proj :=
  contMDiffOn_univ.1 (ClosedBall.contMDiffOn_of_val
    ((contDiff_spiralProj.comp_contMDiff ClosedBall.contMDiff_val).contMDiffOn.congr
      fun _ _ => val_toDisc (norm_spiralProj_le _)))

theorem unspiral_proj {x : Disc} (h : 1 / 5 ≤ ‖x.val‖ ^ 2) :
    unspiral ((proj x).val, depth x) = x.val := by
  rw [proj, val_toDisc (norm_spiralProj_le _)]
  exact unspiral_spiralProj h

theorem isCollar : IsCollar depth proj := by
  refine ⟨isBoundaryDefining_depth, fun x _ => contMDiff_proj x, fun x hx => ?_, ?_, ?_⟩
  · rw [ClosedBall.boundary_eq, mem_ofPred_eq] at hx
    apply ClosedBall.ext
    rw [proj, val_toDisc (norm_spiralProj_le _), spiralProj,
      sqrt_sqSoft (by rw [hx]; norm_num), hx, inv_one, one_smul, sub_self, mul_zero, rot_zero]
  · intro x hx v h₁ h₂
    rw [depth_le_one_iff] at hx
    have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) depth x :=
      (isBoundaryDefining_depth.contMDiff x).mdifferentiableAt (by simp)
    have hval : ∀ y, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) (ClosedBall.val : Disc → Plane) y :=
      fun y => (ClosedBall.contMDiff_val y).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) proj x :=
      (contMDiff_proj x).mdifferentiableAt (by simp)
    let pair : Disc → Plane × ℝ := fun y => ((proj y).val, depth y)
    have hpair : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Plane × ℝ) pair x
        (((mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) ClosedBall.val (proj x)).comp
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) proj x)).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth x)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((hval _).hasMFDerivAt.comp x hp.hasMFDerivAt).prodMk hd.hasMFDerivAt
    have hdu : DifferentiableAt ℝ unspiral (pair x) := by
      have hpos : 1 - 3 / 4 * (pair x).2 ≠ 0 := by
        simp only [pair, depth]
        nlinarith
      have hs : DifferentiableAt ℝ (fun p : Plane × ℝ => sqrt (1 - 3 / 4 * p.2)) (pair x) :=
        (by fun_prop : DifferentiableAt ℝ (fun p : Plane × ℝ => 1 - 3 / 4 * p.2) (pair x)).sqrt hpos
      refine hs.smul ((differentiableAt_euclidean).2 fun i => ?_)
      have ha := ((differentiableAt_const (1 : ℝ)).sub hs).const_mul (2 : ℝ)
      have hc : ∀ i : Fin 2, DifferentiableAt ℝ (fun p : Plane × ℝ => p.1 i) (pair x) :=
        fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ differentiableAt_fst
      fin_cases i
      · simpa [rot] using (ha.cos.fun_mul (hc 0)).fun_sub (ha.sin.fun_mul (hc 1))
      · simpa [rot] using (ha.sin.fun_mul (hc 0)).fun_add (ha.cos.fun_mul (hc 1))
    have heq : (ClosedBall.val : Disc → Plane) =ᶠ[𝓝 x] unspiral ∘ pair := by
      filter_upwards [((ClosedBall.continuous_val.norm.pow 2).tendsto x).eventually
        (lt_mem_nhds (show 1 / 5 < ‖x.val‖ ^ 2 by nlinarith))] with y hy
      exact (unspiral_proj hy.le).symm
    have hcomp := (hdu.hasFDerivAt.hasMFDerivAt.comp x hpair).congr_of_eventuallyEq heq
    have hv : mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) ClosedBall.val x v = 0 := by
      rw [hcomp.mfderiv]
      show fderiv ℝ unspiral (pair x)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) ClosedBall.val (proj x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) proj x v),
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth x v) = 0
      rw [h₁, h₂, map_zero]
      exact map_zero _
    exact (ClosedBall.bijective_mfderiv_val x).1 (hv.trans (map_zero _).symm)
  · refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx y hy h => ?_, ?_⟩
    · rw [mem_ofPred_eq, depth_le_one_iff] at hx
      rw [ClosedBall.boundary_eq, mem_ofPred_eq]
      show ‖(proj x).val‖ = 1
      rw [proj, val_toDisc (norm_spiralProj_le _), norm_spiralProj (by nlinarith)]
    · exact ⟨isBoundaryDefining_depth.nonneg x, hx⟩
    · rw [mem_ofPred_eq, depth_le_one_iff] at hx hy
      simp only [Prod.mk.injEq] at h
      apply ClosedBall.ext
      rw [← unspiral_proj (x := x) (by nlinarith), ← unspiral_proj (x := y) (by nlinarith),
        h.1, h.2]
    · rintro ⟨p, δ⟩ ⟨hp, h0, h1⟩
      rw [ClosedBall.boundary_eq, mem_ofPred_eq] at hp
      dsimp only at hp h0 h1
      set r := sqrt (1 - 3 / 4 * δ) with hr
      have hr2 : r ^ 2 = 1 - 3 / 4 * δ := sq_sqrt (by linarith)
      have hn : ‖unspiral (p.val, δ)‖ = r := by
        rw [unspiral, norm_smul, norm_rot, hp, Real.norm_eq_abs,
          abs_of_nonneg (sqrt_nonneg _), _root_.mul_one]
      have hle : ‖unspiral (p.val, δ)‖ ≤ 1 := by
        rw [hn, hr, sqrt_le_one]
        linarith
      have hhalf : 1 / 2 ≤ r := by nlinarith [sqrt_nonneg (1 - 3 / 4 * δ)]
      refine ⟨toDisc (unspiral (p.val, δ)), ?_, Prod.ext (ClosedBall.ext ?_) ?_⟩
      · rw [mem_ofPred_eq, depth_le_one_iff, val_toDisc hle, hn]
        exact hhalf
      · show (proj _).val = p.val
        rw [proj, val_toDisc (norm_spiralProj_le _), val_toDisc hle, spiralProj,
          sqrt_sqSoft (by rw [hn]; nlinarith), hn, unspiral, ← hr, rot_smul, rot_rot, smul_smul,
          inv_mul_cancel₀ (by linarith), one_smul,
          show 2 * (r - 1) + 2 * (1 - r) = 0 by ring, rot_zero]
      · show depth _ = δ
        rw [depth, val_toDisc hle, hn, hr2]
        ring

/-! ### The world sheet and the network -/

section Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] (M : Mod C A) (U : C)
  (ψ : boundaryFields k M M U)

/-- The disc with the boundary field `(M, M, U, ψ)` at the right end of the diameter, its germ
downwards. -/
abbrev sheet : WorldSheet k A where
  carrier := Disc
  orientation := ClosedBall.orientation 2
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Unit
  bdryPt _ := diameterEnd true
  bdryPt_boundary _ := diameterEnd_mem_boundary true
  bdryPt_injective _ _ _ := rfl
  bdryVec _ := discVector _ (-EuclideanSpace.single 1 1)
  bdryVec_ne_zero _ := discVector_ne_zero _ (by simp)
  bdryVec_tangent _ :=
    (chart_zero_iff (norm_diameterEnd true) (discVector _ (-EuclideanSpace.single 1 1))).1.2 (by
      rw [planeVector_discVector]
      simp [val_diameterEnd, EuclideanSpace.inner_single_left])
  bdryColour _ := U
  bdrySource _ := M
  bdryTarget _ := M
  bdryField _ := ψ.1
  bdryField_mem _ := ψ.2
  segmentLabel _ := M
  isLocallyConstant_segmentLabel := IsLocallyConstant.const M
  segmentLabel_near _ _ _ :=
    ⟨univ, Filter.univ_mem, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Two ribbons at one coupon: the first from its top base to its bottom base, the second into
its bottom base. -/
abbrev graph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [(0, false)] else [(0, true), (1, true)]
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> first
      | exact (h (congrArg (·, _) (Subsingleton.elim c c'))).elim
      | simp
  annular_not_leg _ _ _ _ h := by simp at h

/-- The plane curves of the two ribbons. -/
def arc (r : Fin 2) : ℝ → Plane := ![moduleArc, fieldArc] r

theorem contDiff_arc (r : Fin 2) : ContDiff ℝ ∞ (arc r) := by
  fin_cases r <;> first | exact contDiff_moduleArc | exact contDiff_fieldArc

theorem norm_arc_le {r : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖arc r s‖ ≤ 1 := by
  fin_cases r
  · exact (norm_moduleArc s).le.trans (by norm_num)
  · exact norm_fieldArc_le hs

theorem curveVelocity_arc (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun s => (toDisc (arc r s), (0 : ℝ))) s =
      (chartCoord (toDisc (arc r s)) (fderiv ℝ (arc r) s 1), 0) := by
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => toDisc (arc r s)) (Icc 0 1) s :=
    (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn (fun _ h => norm_arc_le h) s
      hs).mdifferentiableWithinAt (by simp)
  unfold curveVelocity
  erw [(hd.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin
    hu.uniqueMDiffWithinAt]
  exact Prod.ext (mfderivWithin_toDisc_comp (contDiff_arc r) (fun _ h => norm_arc_le h) hs hu 1)
    rfl

theorem squareDeriv_square {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) (v : ℝ × ℝ) :
    squareDeriv (fun q => toDisc (square q)) q v =
      chartCoord (toDisc (square q)) (fderiv ℝ square q v) :=
  mfderivWithin_toDisc_comp contDiff_square (fun _ h => norm_square_le h) hq
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq) v

theorem isAttachedAt_arc (r : Fin 2) (e top : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (heq : arc r (RibbonGraphB.level e) = square (x, RibbonGraphB.level top)) (a : ℝ) {β : ℝ}
    (hβ : 0 < β)
    (hvel : -RibbonGraphB.outward e • fderiv ℝ (arc r) (RibbonGraphB.level e) 1 =
      a • fderiv ℝ square (x, RibbonGraphB.level top) (1, 0) +
        (β * RibbonGraphB.outward top) • fderiv ℝ square (x, RibbonGraphB.level top) (0, 1)) :
    IsAttachedAt (fun s => (toDisc (arc r s), (0 : ℝ))) (fun _ => (0, 1))
      (fun q => toDisc (square q)) e top x := by
  have hl : ∀ b : Bool, RibbonGraphB.level b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [RibbonGraphB.level]
  have hq : (x, RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := ⟨hx, hl top⟩
  refine ⟨by simp [heq], ⟨a, β, hβ, ?_⟩, rfl⟩
  rw [curveVelocity_arc r (hl e), squareDeriv_square hq, squareDeriv_square hq, heq, Prod.smul_mk,
    smul_zero]
  refine Prod.ext ?_ rfl
  refine Eq.trans ?_ (chartCoord_combination _ _ _ _ _).symm
  rw [← hvel]
  have := chartCoord_combination (toDisc (square (x, RibbonGraphB.level top)))
    (-RibbonGraphB.outward e) 0 (fderiv ℝ (arc r) (RibbonGraphB.level e) 1) 0
  simpa using this

/-- The network. -/
abbrev network (f : M.X ⊗ U ⟶ M.X) : Network (sheet M U ψ) where
  graph := graph
  colouring := ⟨![M.X, U], fun _ => f⟩
  kind _ := .boundaryField ()
  strand r s := (toDisc (arc r s), 0)
  framing _ _ := (0, 1)
  plaque _ q := toDisc (square q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r :=
    (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn fun _ h => norm_arc_le h).prodMk
      contMDiffOn_const
  framing_continuousOn r := by
    have h1 : ContinuousOn
        (fun s : ℝ => (⟨toDisc (arc r s), 0⟩ : TangentBundle (𝓡∂ 2) Disc)) (Icc 0 1) :=
      (Bundle.contMDiff_zeroSection ℝ (fun x : Disc => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        (contMDiffOn_toDisc_comp (contDiff_arc r).contDiffOn fun _ h =>
          norm_arc_le h).continuousOn
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := Disc)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
      (h1.prodMk (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  framing_independent r s hs := by
    erw [curveVelocity_arc r hs]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Prod.mk_eq_zero,
      smul_eq_mul, _root_.mul_one] at hab
    refine ⟨(smul_eq_zero.1 hab.1).resolve_right (discVector_ne_zero _ ?_), by simpa using hab.2⟩
    intro h
    fin_cases r
    · change fderiv ℝ moduleArc s 1 = 0 at h
      rw [fderiv_moduleArc] at h
      have := congrArg norm h
      rw [norm_smul, norm_polar zero_le_one, norm_zero] at this
      simp at this
      linarith [pi_gt_three]
    · change fderiv ℝ fieldArc s 1 = 0 at h
      rw [fderiv_fieldArc] at h
      have h0 := congrArg (fun v : Plane => v 0 * cos (3 / 4 * s) + v 1 * sin (3 / 4 * s)) h
      simp [polar, cos_add_pi_div_two, sin_add_pi_div_two] at h0
      nlinarith [sin_sq_add_cos_sq (3 / 4 * s)]
  plaque_contMDiffOn _ :=
    contMDiffOn_toDisc_comp contDiff_square.contDiffOn fun _ h => norm_square_le h
  plaque_interior _ q hq := by
    show toDisc (square q) ∈ (𝓡∂ 2).interior Disc
    rw [ClosedBall.interior_eq, mem_ofPred_eq, val_toDisc (norm_square_le hq), norm_square hq]
    linarith [hq.1.2]
  plaque_positive _ q hq := by
    refine (isPositivePair_iff (toDisc (square q)) _ _).2 ?_
    erw [squareDeriv_square hq, squareDeriv_square hq, planeVector_discVector,
      planeVector_discVector, (fderiv_square q).1, (fderiv_square q).2]
    have hq0 := hq.1.1
    simp only [area, PiLp.add_apply, PiLp.smul_apply, polar, cos_add_pi_div_two,
      sin_add_pi_div_two, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sin_sq_add_cos_sq (mid + (2 * q.2 - 1) * (1 / 4 + q.1 / 2))]
  plaque_injective c c' q hq q' hq' h :=
    ⟨Subsingleton.elim (α := Fin 1) c c',
      square_injOn hq hq' (toDisc_inj (norm_square_le hq) (norm_square_le hq') h)⟩
  strand_injective r r' s hs s' hs' h := by
    have h' := toDisc_inj (norm_arc_le hs) (norm_arc_le hs') (congrArg Prod.fst h)
    fin_cases r <;> fin_cases r'
    · exact ⟨rfl, moduleArc_injOn hs hs' h'⟩
    · change moduleArc s = fieldArc s' at h'
      have hn := congrArg norm h'
      rw [norm_moduleArc, norm_fieldArc hs'] at hn
      linarith [hs'.2]
    · change fieldArc s = moduleArc s' at h'
      have hn := congrArg norm h'
      rw [norm_moduleArc, norm_fieldArc hs] at hn
      linarith [hs.2]
    · change fieldArc s = fieldArc s' at h'
      have hn := congrArg norm h'
      rw [norm_fieldArc hs, norm_fieldArc hs'] at hn
      exact ⟨rfl, by linarith⟩
  strand_plaque r c s hs q hq h := by
    have h' := toDisc_inj (norm_arc_le hs) (norm_square_le hq) (congrArg Prod.fst h)
    fin_cases r
    · rcases moduleArc_eq_square hs hq h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, true, by simp [graph], by simp [h1, RibbonGraphB.level],
          by simp [h2, RibbonGraphB.level]⟩
      · exact ⟨true, false, by simp [graph], by simp [h1, RibbonGraphB.level],
          by simp [h2, RibbonGraphB.level]⟩
    · obtain ⟨h1, h2⟩ := fieldArc_eq_square hs hq h'
      exact ⟨true, false, by simp [graph], by simp [h1, RibbonGraphB.level],
        by simp [h2, RibbonGraphB.level]⟩
  legs_attached c top := by
    have hper : ∀ θ : ℝ, polar 1 (θ + 2 * π) = polar 1 θ := fun θ => by
      simpa using polar_add_int_mul 1 θ 1
    cases top
    · refine ⟨[1 / 2, 3 / 4], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
      simp only [graph, Bool.false_eq_true, if_false, List.forall₂_cons,
        List.Forall₂.nil, and_true]
      refine ⟨isAttachedAt_arc 0 true false (by norm_num) ?_ 0
          (β := 2 * π - 1) (by linarith [pi_gt_three]) ?_,
        isAttachedAt_arc 1 true false (by norm_num) ?_ (3 / 4) (β := 3 / 10) (by norm_num) ?_⟩
      · show moduleArc 1 = square (1 / 2, 0)
        rw [moduleArc, square,
          show (mid + 1 / 2 + (2 * π - 1) * 1 : ℝ) = mid - 1 / 2 + ((1 : ℤ) : ℝ) * (2 * π) by
            push_cast; ring, polar_add_int_mul]
        congr 1 <;> ring
      · show (-1 : ℝ) • fderiv ℝ moduleArc 1 1 = (0 : ℝ) • fderiv ℝ square (1 / 2, 0) (1, 0) +
          ((2 * π - 1) * -1) • fderiv ℝ square (1 / 2, 0) (0, 1)
        rw [(fderiv_square _).2, fderiv_moduleArc, zero_smul, zero_add, smul_smul, smul_smul,
          show mid + 1 / 2 + (2 * π - 1) * 1 + π / 2 =
            mid + (2 * (0 : ℝ) - 1) * (1 / 4 + 1 / 2 / 2) + π / 2 + 2 * π by ring, hper]
        congr 1
        ring
      · show fieldArc 1 = square (3 / 4, 0)
        rw [fieldArc, square, mid_eq]
        congr 1 <;> ring
      · show (-1 : ℝ) • fderiv ℝ fieldArc 1 1 = (3 / 4 : ℝ) • fderiv ℝ square (3 / 4, 0) (1, 0) +
          ((3 / 10) * -1 : ℝ) • fderiv ℝ square (3 / 4, 0) (0, 1)
        rw [(fderiv_square _).2, (fderiv_square _).1, fderiv_fieldArc, mid_eq,
          show (11 / 8 : ℝ) + (2 * 0 - 1) * (1 / 4 + 3 / 4 / 2) = 3 / 4 * 1 by norm_num]
        module
    · refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (by simp), by norm_num, ?_⟩
      simp only [graph, if_true, List.forall₂_cons, List.Forall₂.nil, and_true]
      refine isAttachedAt_arc 0 false true (by norm_num) ?_ 0
        (β := 2 * π - 1) (by linarith [pi_gt_three]) ?_
      · show moduleArc 0 = square (1 / 2, 1)
        rw [moduleArc, square]
        congr 1 <;> ring
      · show -(-1 : ℝ) • fderiv ℝ moduleArc 0 1 = (0 : ℝ) • fderiv ℝ square (1 / 2, 1) (1, 0) +
          ((2 * π - 1) * 1) • fderiv ℝ square (1 / 2, 1) (0, 1)
        rw [(fderiv_square _).2, fderiv_moduleArc, zero_smul, zero_add, smul_smul, smul_smul,
          show mid + 1 / 2 + (2 * π - 1) * 0 + π / 2 =
            mid + (2 * (1 : ℝ) - 1) * (1 / 4 + 1 / 2 / 2) + π / 2 by ring]
        congr 1
        ring

variable (f : M.X ⊗ U ⟶ M.X)

theorem isPlanar (r : Fin 2) : (network M U ψ f).IsPlanar r := fun p => p.elim

theorem isBoundaryLeg_iff {b : (sheet M U ψ).Bdry} {r : Fin 2} :
    (network M U ψ f).IsBoundaryLeg b r ↔ r = 1 := by
  constructor
  · rintro ⟨c, -, h⟩
    simpa [network, graph, eq_comm] using h
  · rintro rfl
    exact ⟨(0 : Fin 1), rfl, rfl⟩

theorem endsAsModule_iff {r : Fin 2} : (network M U ψ f).EndsAsModule r ↔ r = 0 := by
  constructor
  · rintro ⟨c, -, h⟩
    simpa [network, graph, eq_comm] using h
  · rintro rfl
    exact ⟨(0 : Fin 1), Or.inr ⟨(), rfl⟩, rfl⟩

theorem isAssembled_iff : (network M U ψ f).IsAssembled ↔ f = ψ.1 := by
  refine ⟨fun h => ?_, fun hf => ?_⟩
  · obtain ⟨bot, top, -, -, -, he⟩ := h.1 (0 : Fin 1)
    exact (Arrow.mk_inj _ _).1 he
  subst hf
  refine ⟨fun c => ⟨[(0 : Fin 2), 1], [(0 : Fin 2)], ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, fun b => b.elim,
    fun b => b.elim, fun b => ⟨(0 : Fin 1), rfl, fun c _ => Subsingleton.elim c (0 : Fin 1)⟩,
    fun c i r h => ?_, ?_⟩
  · obtain rfl : r = (0 : Fin 2) := by
      match i, h with
      | 0, h => simpa [network, graph, eq_comm] using h
      | i + 1, h => simp [network, graph] at h
    exact (endsAsModule_iff M U ψ ψ.1).2 rfl
  · intro r e
    constructor
    · rintro ⟨-, h⟩
      have h0 := h (0 : Fin 1)
      fin_cases r <;> cases e
      · exact absurd (by simp [network, graph]) (h0 true)
      · exact absurd (by simp [network, graph]) (h0 false)
      · exact ⟨rfl, Or.inr ⟨(), (isBoundaryLeg_iff M U ψ ψ.1).2 rfl⟩⟩
      · exact absurd (by simp [network, graph]) (h0 false)
    · rintro ⟨rfl, ⟨p, -, -⟩ | ⟨b, hb⟩⟩
      · exact p.elim
      · rw [isBoundaryLeg_iff] at hb
        subst hb
        exact ⟨rfl, fun c top => by cases top <;> simp [network, graph]⟩

omit [RightRigidCategory C] in
theorem isBoundaryPositive_germ (b : (sheet M U ψ).Bdry) :
    IsBoundaryPositive (sheet M U ψ).orientation ((sheet M U ψ).bdryPt b)
      ((sheet M U ψ).bdryVec b) := by
  refine (isBoundaryPositive_iff (norm_diameterEnd true) _).2 ⟨?_, ?_⟩
  · rw [planeVector_discVector]
    simp [val_diameterEnd, EuclideanSpace.inner_single_left]
  · rw [planeVector_discVector]
    simp [area, val_diameterEnd]

theorem isPlacedIn (h : (sheet M U ψ).carrier → ℝ) : (network M U ψ f).IsPlacedIn h := by
  refine ⟨fun r _ => ⟨fun _ _ => rfl, fun s hs => ?_⟩, fun _ _ _ _ _ => rfl, fun b r hr => ?_,
    Empty.elim, Empty.elim, fun p => p.elim, fun p => p.elim⟩
  · show toDisc (arc r s) ∈ (𝓡∂ 2).interior Disc
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    rw [ClosedBall.interior_eq, mem_ofPred_eq, val_toDisc (norm_arc_le hs')]
    fin_cases r
    · exact (norm_moduleArc s).le.trans_lt (by norm_num)
    · exact (norm_fieldArc hs').le.trans_lt (by linarith [hs.1])
  · rw [isBoundaryLeg_iff] at hr
    subst hr
    refine ⟨Prod.ext (ClosedBall.ext ?_) rfl,
      fun hn => absurd (isBoundaryPositive_germ M U ψ b) hn⟩
    show (toDisc (arc 1 0)).val = (diameterEnd true).val
    rw [val_toDisc (norm_arc_le (by simp)), val_diameterEnd]
    simp [arc, fieldArc, polar_one_zero]

/-- Inside the circle `r = 1/2` the shadow is the square. -/
theorem mem_shadow_iff {x : Disc} (hx : ‖x.val‖ < 1 / 2) :
    x ∈ (network M U ψ f).shadow ↔ faceRadius x.val ≤ ‖x.val‖ := by
  rw [← exists_square_iff hx]
  constructor
  · rintro (h | h)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact ⟨q, hq, (val_toDisc (norm_square_le hq)).symm⟩
    · obtain ⟨r, h⟩ := mem_iUnion.1 h
      obtain ⟨-, s, hs, rfl⟩ := mem_iUnion.1 h
      change ‖(toDisc (arc r s)).val‖ < _ at hx
      rw [val_toDisc (norm_arc_le hs)] at hx
      fin_cases r
      · exact absurd hx (norm_moduleArc s).ge.not_gt
      · change ‖fieldArc s‖ < _ at hx
        rw [norm_fieldArc hs] at hx
        linarith [hs.2]
  · rintro ⟨q, hq, hqx⟩
    refine Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, ?_⟩)
    show toDisc (square q) = x
    rw [hqx, toDisc_val]

theorem isOnBoundaryLine_of_depth_eq_one {x : Disc} (hx : depth x = 1) :
    (network M U ψ f).IsOnBoundaryLine x := by
  have hn : ‖x.val‖ = 1 / 2 := by
    have := norm_nonneg x.val
    unfold depth at hx
    nlinarith
  rcases exists_of_norm_eq_half hn with ⟨s, hs, h⟩ | ⟨q, hq, h⟩
  · refine Or.inl ⟨(0 : Fin 2), (endsAsModule_iff M U ψ f).2 rfl, s, hs, ?_⟩
    show toDisc (moduleArc s) = x
    rw [h, toDisc_val]
  · refine Or.inr ⟨(0 : Fin 1), Or.inr ⟨(), rfl⟩, q, hq, ?_⟩
    show toDisc (square q) = x
    rw [h, toDisc_val]

theorem isShiftedBoundary : (network M U ψ f).IsShiftedBoundary depth proj := by
  refine ⟨fun x hx => isOnBoundaryLine_of_depth_eq_one M U ψ f hx, fun r hr s hs => ?_,
    fun c _ => ⟨1 / 2, by norm_num, fun q hq => ?_, fun y hy => ?_⟩, fun b x hx => ?_,
    fun x hx => ?_⟩
  · rw [endsAsModule_iff] at hr
    subst hr
    show depth (toDisc (moduleArc s)) = 1
    rw [depth, val_toDisc (by rw [norm_moduleArc]; norm_num), norm_moduleArc]
    norm_num
  · show (depth (toDisc (square q)) = 1 ↔ _) ∧ (depth (toDisc (square q)) < 1 ↔ _)
    rw [depth, val_toDisc (norm_square_le hq)]
    exact depth_square hq
  · exact absurd hy (by simp)
  · obtain ⟨hd, hp⟩ := hx
    rw [depth_le_one_iff] at hd
    change proj x = diameterEnd true at hp
    have hv : x.val = polar ‖x.val‖ (2 * (1 - ‖x.val‖)) := by
      conv_lhs => rw [← unspiral_proj (x := x) (by nlinarith), hp, val_diameterEnd, if_pos rfl,
        ← polar_one_zero, unspiral]
      have hs : sqrt (1 - 3 / 4 * depth x) = ‖x.val‖ := by
        rw [depth, show 1 - 3 / 4 * (4 / 3 * (1 - ‖x.val‖ ^ 2)) = ‖x.val‖ ^ 2 by ring,
          sqrt_sq (norm_nonneg _)]
      rw [hs, rot_polar, smul_polar, zero_add, _root_.mul_one]
    rcases exists_of_spiral hd x.norm_val_le with ⟨s, hs, h⟩ | ⟨q, hq, h⟩
    · refine Or.inl ⟨(1 : Fin 2), (isBoundaryLeg_iff M U ψ f).2 rfl, s, hs, ?_⟩
      show toDisc (fieldArc s) = x
      rw [h, ← hv, toDisc_val]
    · refine Or.inr ⟨(0 : Fin 1), rfl, q, hq, ?_⟩
      show toDisc (square q) = x
      rw [h, ← hv, toDisc_val]
  · rcases hx.1 with h | h
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact Or.inl (Or.inr ⟨c, Or.inr ⟨(), rfl⟩, h⟩)
    · obtain ⟨r, h⟩ := mem_iUnion.1 h
      obtain ⟨-, h⟩ := mem_iUnion.1 h
      fin_cases r
      · exact Or.inl (Or.inl ⟨(0 : Fin 2), (endsAsModule_iff M U ψ f).2 rfl, h⟩)
      · exact Or.inr ⟨(), (1 : Fin 2), (isBoundaryLeg_iff M U ψ f).2 rfl, h⟩

theorem hasDiscFaces : HasDiscFaces depth (network M U ψ f).shadow := by
  intro x hx hd
  let S := (network M U ψ f).shadow
  let F : Set Disc := {y | ‖y.val‖ < faceRadius y.val}
  have hFhalf : ∀ y ∈ F, ‖y.val‖ < 1 / 2 := fun y hy =>
    lt_of_lt_of_le hy (min_le_left _ _)
  have hr : ‖x.val‖ < 1 / 2 := by
    by_contra h
    exact absurd ((depth_le_one_iff x).2 (not_lt.1 h)) (not_le.2 hd)
  let e : F ≃ₜ {v : Plane | ‖v‖ < faceRadius v} :=
    { toFun := fun y => ⟨y.1.val, y.2⟩
      invFun := fun v => ⟨toDisc v.1, by
        have h : ‖v.1‖ ≤ 1 := v.2.le.trans ((min_le_left _ _).trans (by norm_num))
        show ‖(toDisc v.1).val‖ < faceRadius (toDisc v.1).val
        rw [val_toDisc h]
        exact v.2⟩
      left_inv := fun y => Subtype.ext (toDisc_val y.1)
      right_inv := fun v => Subtype.ext
        (val_toDisc (v.2.le.trans ((min_le_left _ _).trans (by norm_num))))
      continuous_toFun := (ClosedBall.continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (ClosedBall.isEmbedding_val.continuous_iff.2 ?_) _
        exact continuous_subtype_val.congr fun v =>
          (val_toDisc (v.2.le.trans ((min_le_left _ _).trans (by norm_num)))).symm }
  have hxF : x ∈ F := by
    show ‖x.val‖ < faceRadius x.val
    by_contra h
    exact hx ((mem_shadow_iff M U ψ f hr).2 (not_lt.1 h))
  have hFS : F ⊆ Sᶜ := fun y hy hyS =>
    absurd ((mem_shadow_iff M U ψ f (hFhalf y hy)).1 hyS) (not_le.2 hy)
  have hpre : IsPreconnected F := by
    have : PreconnectedSpace F :=
      (e.trans faceHomeomorph).symm.surjective.denseRange.preconnectedSpace
        (e.trans faceHomeomorph).symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  have heq : connectedComponentIn Sᶜ x = F := by
    refine Subset.antisymm (fun y hy => ?_)
      (hpre.subset_connectedComponentIn hxF hFS)
    have hyS : y ∉ S := connectedComponentIn_subset _ _ hy
    have hylt : ‖y.val‖ < 1 / 2 := by
      by_contra h
      obtain ⟨z, hz, hz2⟩ := isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn hx) hy ClosedBall.continuous_val.norm.continuousOn
        ⟨hr.le, not_lt.1 h⟩
      have hdz : depth z = 1 := by
        rw [depth, show ‖z.val‖ = 1 / 2 from hz2]
        norm_num
      refine connectedComponentIn_subset _ _ hz ?_
      rcases isOnBoundaryLine_of_depth_eq_one M U ψ f hdz with ⟨r, -, h⟩ | ⟨c, -, h⟩
      · exact Or.inr (mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨isPlanar M U ψ f r, h⟩⟩)
      · exact Or.inl (mem_iUnion.2 ⟨c, h⟩)
    show ‖y.val‖ < faceRadius y.val
    by_contra h
    exact hyS ((mem_shadow_iff M U ψ f hylt).2 (not_lt.1 h))
  exact ⟨((Homeomorph.setCongr heq).trans e).trans faceHomeomorph⟩

/-- The network is made by the prescription, whatever the double, exactly when its coupon carries
the field. -/
theorem isFRS_network_iff (D : Double (sheet M U ψ)) : (network M U ψ f).IsFRS D ↔ f = ψ.1 :=
  ⟨fun h => (isAssembled_iff M U ψ f).1 h.1, fun h => ⟨(isAssembled_iff M U ψ f).2 h,
    isPlacedIn M U ψ f D.height, depth, proj, isCollar, isShiftedBoundary M U ψ f,
    hasDiscFaces M U ψ f⟩⟩

end Network

end DefectTQFT.FRS.SpiralDisc

end
