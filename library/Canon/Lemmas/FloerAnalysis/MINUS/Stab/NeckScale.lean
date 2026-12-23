/-
A coordinate shrunk by a factor, and the function that reads the long neck at the puncture.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PinchMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The long neck

A coordinate `ζ` with image the disc of radius four, divided by `l`, is the coordinate of a
stabilised surface whose neck is `l / 4 < |ζ| < 4 l`, long against every fixed radius.  For a
cut-off `β` that is one on `|ζ| ≤ r` and zero off `|ζ| < 2 r` the function `β(ζ) l / ζ` can be
read at the puncture, and its derivative is of the order of `l / |ζ|²`.

## Main definitions

* `FloerAnalysis.Stab.IsShrunkCoordinate c c₀ l`: the coordinate `c` is `c₀` divided by `l`.
* `FloerAnalysis.Stab.IsNeckCutoff β B r`: the cut-off.
* `FloerAnalysis.Stab.neckFunction c₀ β l`: the function.

## Main results

* `FloerAnalysis.Stab.exists_isShrunkCoordinate`: shrunk coordinates exist.
* `FloerAnalysis.Stab.IsShrunkCoordinate.isPinchFunction`: the function can be read at the
  puncture.
* `FloerAnalysis.Stab.IsNeckCutoff.norm_fderiv_mul_inv_le`: the derivative.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The coordinate of `c` is that of `c₀` divided by `l`, on the points at which the latter is
below `4 l`. -/
structure IsShrunkCoordinate (c c₀ : BoundaryCoordinates X 1) (l : ℝ) : Prop where
  /-- The factor is positive. -/
  pos : 0 < l
  /-- It is at most one. -/
  le_one : l ≤ 1
  /-- The image is the disc of radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- The image of the coordinate it comes from is the same disc. -/
  target₀ : (c₀.coord 0).target = ball 0 4
  /-- The domain. -/
  mem_source : ∀ x, x ∈ (c.coord 0).source ↔ x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ < 4 * l
  /-- The value. -/
  coord_eq : ∀ x, x ∈ (c.coord 0).source → c₀.coord 0 x = l * c.coord 0 x

/-- Shrunk coordinates exist. -/
theorem exists_isShrunkCoordinate (c₀ : BoundaryCoordinates X 1)
    (h₀ : (c₀.coord 0).target = ball 0 4) {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) :
    ∃ c : BoundaryCoordinates X 1, IsShrunkCoordinate c c₀ l ∧ c.point 0 = c₀.point 0 := by
  have hk : ((l : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hl.ne')
  have hn : ‖((l : ℂ))⁻¹‖ = l⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have ht : (scaledChart (c₀.coord 0) 0 hk).target = ball 0 4 := by
    refine scaledChart_target _ _ _ ?_
    rw [h₀, hn, div_inv_eq_mul]
    exact ball_subset_ball (by linarith)
  refine ⟨{ point := c₀.point
            coord := fun _ => scaledChart (c₀.coord 0) 0 hk
            coord_mem := fun _ => scaledChart_mem_maximalAtlas (c₀.coord_mem 0) 0 hk
            point_mem := fun i => by
              obtain rfl := Subsingleton.elim i 0
              refine (mem_scaledChart_source _ 0 hk _).2 ⟨c₀.point_mem 0, ?_⟩
              rw [c₀.coord_point 0]
              simp
            coord_point := fun i => by
              obtain rfl := Subsingleton.elim i 0
              rw [scaledChart_apply, c₀.coord_point 0]
              simp
            closedBall_subset := fun _ => ht ▸ closedBall_subset_ball (by norm_num)
            pairwise_disjoint := fun a b h => absurd (Subsingleton.elim a b) h },
    ⟨hl, hl₁, ht, h₀, fun x => ?_, fun x _ => ?_⟩, rfl⟩
  · refine (mem_scaledChart_source _ 0 hk x).trans (and_congr_right fun _ => ?_)
    rw [sub_zero, norm_mul, hn, ← div_eq_inv_mul, div_lt_iff₀ hl]
  · rw [scaledChart_apply, sub_zero, mul_inv_cancel_left₀ (by exact_mod_cast hl.ne')]

/-- A cut-off of the neck: one on `|ζ| ≤ r`, zero off `|ζ| < 2 r`, between zero and one, with
derivative at most `B / |ζ|`. -/
structure IsNeckCutoff (β : ℂ → ℝ) (B r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- It is small against the disc. -/
  le_one : r ≤ 1
  /-- The constant is not negative. -/
  nonneg : 0 ≤ B
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ β
  /-- It lies between zero and one. -/
  mem_Icc : ∀ ζ, β ζ ∈ Icc (0 : ℝ) 1
  /-- It is one inside. -/
  eq_one : ∀ ζ, ‖ζ‖ ≤ r → β ζ = 1
  /-- It vanishes outside. -/
  eq_zero : ∀ ζ, 2 * r ≤ ‖ζ‖ → β ζ = 0
  /-- The bound on the derivative. -/
  norm_fderiv_le : ∀ ζ, ‖fderiv ℝ β ζ‖ * ‖ζ‖ ≤ B

open Classical in
/-- The function read at the puncture: `β(ζ) l / ζ` in the coordinate, zero outside it. -/
def neckFunction (c₀ : BoundaryCoordinates X 1) (β : ℂ → ℝ) (l : ℝ) (x : X) : ℂ :=
  if x ∈ (c₀.coord 0).source then β (c₀.coord 0 x) * (l / c₀.coord 0 x) else 0

variable {β : ℂ → ℝ} {B r : ℝ} (hβ : IsNeckCutoff β B r)
include hβ

/-- The function of the neck is smooth off the origin. -/
theorem IsNeckCutoff.contDiffAt_mul_inv (l : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (β w : ℂ) * (l / w)) ζ :=
  (Complex.ofRealCLM.contDiff.comp hβ.contDiff).contDiffAt.mul
    ((contDiffAt_const (c := (l : ℂ))).mul (contDiffAt_inv ℝ hζ))

/-- The derivative of the function of the neck is of the order of `l / |ζ|²`. -/
theorem IsNeckCutoff.norm_fderiv_mul_inv_le {l : ℝ} (hl : 0 ≤ l) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖fderiv ℝ (fun w : ℂ => (β w : ℂ) * (l / w)) ζ‖ ≤ (B + 1) * (l / ‖ζ‖ ^ 2) := by
  have hd₁ : HasFDerivAt (fun w : ℂ => (β w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ β ζ)) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ
      (hβ.contDiff.differentiable (by simp) ζ).hasFDerivAt
  have hd₂ : HasFDerivAt (fun w : ℂ => (l : ℂ) / w)
      ((ContinuousLinearMap.mul ℝ ℂ) ((l : ℂ) * -(ζ ^ 2)⁻¹)) ζ := by
    have h := ((hasDerivAt_inv hζ).const_mul (l : ℂ)).hasFDerivAt.restrictScalars ℝ
    refine h.congr_fderiv ?_
    ext w
    simp [mul_comm]
  rw [show (fun w : ℂ => (β w : ℂ) * (l / w)) = ((fun w : ℂ => (β w : ℂ)) * fun w : ℂ => (l : ℂ) / w)
    from rfl, (hd₁.mul hd₂).fderiv]
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by linarith [hβ.nonneg]) (by positivity)) fun w => ?_
  have hb : ‖fderiv ℝ β ζ w‖ ≤ B / ‖ζ‖ * ‖w‖ := by
    refine ((fderiv ℝ β ζ).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    rw [le_div_iff₀ hpos]
    exact hβ.norm_fderiv_le ζ
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, norm_inv, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hl, Real.norm_of_nonneg (hβ.mem_Icc ζ).1]
  calc β ζ * (l * (‖ζ‖ ^ 2)⁻¹ * ‖w‖) + l / ‖ζ‖ * ‖fderiv ℝ β ζ w‖
      ≤ 1 * (l * (‖ζ‖ ^ 2)⁻¹ * ‖w‖) + l / ‖ζ‖ * (B / ‖ζ‖ * ‖w‖) := by
        gcongr
        exact (hβ.mem_Icc ζ).2
    _ = (B + 1) * (l / ‖ζ‖ ^ 2) * ‖w‖ := by field_simp; ring

variable {c c₀ : BoundaryCoordinates X 1} {l : ℝ} (hc : IsShrunkCoordinate c c₀ l)
include hc

/-- **The function can be read at the puncture**, when the cut-off is one on the neck. -/
theorem IsShrunkCoordinate.isPinchFunction (hlr : 4 * l ≤ r) :
    IsPinchFunction c (neckFunction c₀ β l) := by
  have hout : ∀ x, x ∈ (oldMap c).source → x ∈ (c₀.coord 0).source →
      l / 4 < ‖c₀.coord 0 x‖ := by
    intro x hx hx₀
    by_contra hle
    push Not at hle
    rw [oldMap_source c] at hx
    have hxc : x ∈ (c.coord 0).source :=
      (hc.mem_source x).2 ⟨hx₀, hle.trans_lt (by linarith [hc.pos])⟩
    refine hx ⟨c.coord 0 x, ?_, (c.coord 0).left_inv hxc⟩
    rw [hc.coord_eq x hxc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.pos.le] at hle
    rw [mem_closedBall_zero_iff]
    exact le_of_mul_le_mul_left (by linarith) hc.pos
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hxc => ?_⟩
  · by_cases hx₀ : x ∈ (c₀.coord 0).source
    · have hne : c₀.coord 0 x ≠ 0 := fun h => by
        have := hout x hx hx₀
        rw [h, norm_zero] at this
        linarith [hc.pos]
      have hco : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c₀.coord 0) x :=
        (contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0))).contMDiffAt
          ((c₀.coord 0).open_source.mem_nhds hx₀)
      refine ((((hβ.contDiffAt_mul_inv l hne).contMDiffAt).comp x hco).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [(c₀.coord 0).open_source.mem_nhds hx₀] with y hy
      simp [neckFunction, hy]
    · have hK : IsClosed ((c₀.coord 0).symm '' closedBall 0 2) := by
        refine ((isCompact_closedBall _ _).image_of_continuousOn
          ((c₀.coord 0).continuousOn_symm.mono ?_)).isClosed
        rw [hc.target₀]
        exact closedBall_subset_ball (by norm_num)
      refine ((contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      have hxK : x ∉ (c₀.coord 0).symm '' closedBall 0 2 := by
        rintro ⟨w, hw, rfl⟩
        refine hx₀ ((c₀.coord 0).map_target ?_)
        rw [hc.target₀]
        exact closedBall_subset_ball (by norm_num) hw
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      rw [neckFunction]
      split_ifs with h
      · have h2 : 2 * r ≤ ‖c₀.coord 0 y‖ := by
          by_contra hlt
          push Not at hlt
          exact hy ⟨_, mem_closedBall_zero_iff.2 (by linarith [hβ.le_one]),
            (c₀.coord 0).left_inv h⟩
        simp [hβ.eq_zero _ h2]
      · rfl
  · rw [neckFunction]
    split_ifs with h
    · have h1 := hout x hx h
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hβ.mem_Icc _).1, Real.norm_of_nonneg hc.pos.le]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (div_nonneg hc.pos.le (norm_nonneg _)) (hβ.mem_Icc _).2) ?_
      rw [div_lt_iff₀ (lt_trans (by linarith [hc.pos]) h1)]
      linarith
    · simp
  · obtain ⟨hx₀, hlt⟩ := (hc.mem_source x).1 hxc
    rw [neckFunction, if_pos hx₀, hβ.eq_one _ (hlt.le.trans hlr), hc.coord_eq x hxc]
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hc.pos.ne'
    push_cast
    field_simp

end FloerAnalysis.Stab
