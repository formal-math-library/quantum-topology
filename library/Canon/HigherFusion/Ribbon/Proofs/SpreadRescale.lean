/-
Framed spread tubes with a rescaled radius.
-/
import Canon.HigherFusion.Ribbon.Proofs.PictureSpread
import Canon.Lemmas.HigherFusion.Ribbon.Clock

/-!
# Rescaling framed spread tubes

Dividing the normal coordinates of a spread tube by a power in `[0, 1]` of the radius and the
radius by the same and by a power of two gives a spread tube on any open set that keeps the points
within the new radius; stretched matrices frame it.  Along two such families a framed spread tube
is joined to the framed spread tube of its picture.

## Main definitions

* `HigherFusion.Rescaling a`: the data of one rescaling of a framed spread tube.
* `HigherFusion.Rescaling.result`: the rescaled framed spread tube.

## Main results

* `HigherFusion.fibreHomotopic_spreadPicture_pictureSpread`
-/

open CategoryTheory Simplicial Opposite HigherBord Set MonoidalCategory CartesianMonoidalCategory

open scoped ContDiff Matrix Topology

noncomputable section

namespace HigherFusion

variable {J : Cell} {p q : ℕ}

/-- A rescaling of a framed spread tube: the new set, the power of the radius, the power of one
half, and the coefficients of the third row of the new matrices. -/
structure Rescaling (a : FramedSpreadSimplex J p) where
  /-- The new set. -/
  W : Set (SpacePoint p)
  /-- The power of the radius. -/
  power : ExtSimplex p → ℝ
  /-- The power of one half. -/
  halves : ExtSimplex p → ℝ
  /-- The coefficient of the third row of the frame. -/
  rowCoeff : SpacePoint p → unitInterval → ℝ
  /-- The coefficient of the cross product. -/
  crossCoeff : SpacePoint p → unitInterval → ℝ
  isOpen : IsOpen W
  subset : W ⊆ a.W
  power_mem : ∀ s, power s ∈ Icc (0 : ℝ) 1
  halves_mem : ∀ s, halves s ∈ Icc (0 : ℝ) 1
  contDiff_power : ContDiff ℝ ∞ fun v : Fin (p + 1) → ℝ => power (retractToSimplex v)
  contDiff_halves : ContDiff ℝ ∞ fun v : Fin (p + 1) → ℝ => halves (retractToSimplex v)
  inside_of_power : ∀ x ∈ W, power x.2 ≠ 0 → ‖a.φ x‖ ≤ Real.exp (a.δ x)
  mem_of_le : ∀ x ∈ a.W, ‖a.φ x‖ ≤ Real.exp (a.δ x - halves x.2 * Real.log 2) → x ∈ W
  continuousOn_rowCoeff :
    ContinuousOn (fun z : SpacePoint p × unitInterval => rowCoeff z.1 z.2) (W ×ˢ univ)
  continuousOn_crossCoeff :
    ContinuousOn (fun z : SpacePoint p × unitInterval => crossCoeff z.1 z.2) (W ×ˢ univ)
  rowCoeff_nonneg : ∀ x ∈ W, ∀ t, 0 ≤ rowCoeff x t
  back_eq_zero : ∀ x ∈ W, ∀ t, 0 < rowCoeff x t → slideBack (power x.2) (t : ℝ) = 0
  crossCoeff_nonneg : ∀ x ∈ W, ∀ t, 0 ≤ crossCoeff x t
  pos : ∀ x ∈ W, ∀ t, 0 < rowCoeff x t ∨ 0 < crossCoeff x t
  rowCoeff_one : ∀ x ∈ W, rowCoeff x 1 = 1
  crossCoeff_one : ∀ x ∈ W, crossCoeff x 1 = 0

namespace Rescaling

variable {a : FramedSpreadSimplex J p} (r : Rescaling a)

/-- The rescaled coordinates. -/
def coord : SpacePoint p → Fin 2 → ℝ :=
  r.W.indicator fun x => Real.exp (-(r.power x.2 * a.δ x)) • a.φ x

/-- The rescaled logarithm of the radius. -/
def log (x : SpacePoint p) : ℝ :=
  (1 - r.power x.2) * a.δ x - r.halves x.2 * Real.log 2

/-- The derivative of the rescaled coordinates. -/
theorem sliceDeriv_coord {x : SpacePoint p} (hx : x ∈ r.W) (v : Fin 3 → ℝ) :
    sliceDeriv r.coord x v = Real.exp (-(r.power x.2 * a.δ x)) •
      (sliceDeriv a.φ x v - (r.power x.2 * sliceDeriv a.δ x v) • a.φ x) := by
  have he : (fun y => r.coord (y, x.2)) =ᶠ[𝓝 x.1]
      fun y => Real.exp (-(r.power x.2 * a.δ (y, x.2))) • a.φ (y, x.2) :=
    Filter.eventually_of_mem ((r.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show (x.1, x.2) ∈ r.W from hx)) fun y hy => indicator_of_mem (s := r.W) hy _
  have hd : HasFDerivAt (fun y => Real.exp (-(r.power x.2 * a.δ (y, x.2))) • a.φ (y, x.2))
      (Real.exp (-(r.power x.2 * a.δ x)) • sliceDeriv a.φ x +
        (Real.exp (-(r.power x.2 * a.δ x)) • -(r.power x.2 • sliceDeriv a.δ x)).smulRight (a.φ x))
      x.1 :=
    (((a.isSpreadTube.hasFDerivAt_log (a.isSpreadTube.subset (r.subset hx)).1).const_mul
      (r.power x.2)).neg.exp.smul (a.isSpreadTube.hasFDerivAt_slice (r.subset hx)) :)
  refine (DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).fderiv :) v).trans ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_eq_mul]
  module

/-- The derivative of the rescaled logarithm. -/
theorem sliceDeriv_log {x : SpacePoint p} (hx : x ∈ boxFamily (J.restrictParam a.param).I)
    (v : Fin 3 → ℝ) : sliceDeriv r.log x v = (1 - r.power x.2) * sliceDeriv a.δ x v := by
  have hd := ((a.isSpreadTube.hasFDerivAt_log hx).const_mul (1 - r.power x.2)).sub_const
    (r.halves x.2 * Real.log 2)
  exact DFunLike.congr_fun (hd.fderiv :) v

/-- The points within the new radius. -/
theorem norm_coord_le_iff {x : SpacePoint p} (hx : x ∈ r.W) :
    ‖r.coord x‖ ≤ Real.exp (r.log x) ↔
      ‖a.φ x‖ ≤ Real.exp (a.δ x - r.halves x.2 * Real.log 2) := by
  have h : r.coord x = Real.exp (-(r.power x.2 * a.δ x)) • a.φ x :=
    indicator_of_mem (s := r.W) hx _
  have h' : Real.exp (r.log x) = Real.exp (-(r.power x.2 * a.δ x)) *
      Real.exp (a.δ x - r.halves x.2 * Real.log 2) := by
    rw [← Real.exp_add, log]
    congr 1
    ring
  rw [h, h', norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_le_mul_iff_right₀ (Real.exp_pos _)]

/-- The points within the new radius are within the old one. -/
theorem norm_le {x : SpacePoint p} (hx : x ∈ r.W) (h : ‖r.coord x‖ ≤ Real.exp (r.log x)) :
    ‖a.φ x‖ ≤ Real.exp (a.δ x) :=
  ((r.norm_coord_le_iff hx).1 h).trans (Real.exp_le_exp.2 (sub_le_self _
    (mul_nonneg (r.halves_mem _).1 (Real.log_nonneg one_le_two))))

/-- The rescaled spread tube. -/
theorem isSpreadTube : IsSpreadTube (J.restrictParam a.param) r.W r.coord r.log := by
  have hsnd : ∀ {f : ExtSimplex p → ℝ},
      ContDiff ℝ ∞ (fun v : Fin (p + 1) → ℝ => f (retractToSimplex v)) →
        ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (p + 1) → ℝ) => f (spaceRetract v).2 :=
    fun hf => hf.comp contDiff_snd
  have hbox : ∀ {x}, x ∈ r.W → x ∈ boxFamily (J.restrictParam a.param).I := fun hx =>
    (a.isSpreadTube.subset (r.subset hx)).1
  have hcomb : ∀ x ∈ r.W, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v,
      sliceDeriv r.coord x v - (u * sliceDeriv r.log x v) • r.coord x =
        Real.exp (-(r.power x.2 * a.δ x)) • (sliceDeriv a.φ x v -
          ((r.power x.2 + u * (1 - r.power x.2)) * sliceDeriv a.δ x v) • a.φ x) := by
    intro x hx u _ v
    rw [r.sliceDeriv_coord hx, r.sliceDeriv_log (hbox hx),
      show r.coord x = _ from indicator_of_mem (s := r.W) hx _]
    module
  have hmem : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, r.power x + u * (1 - r.power x) ∈ Icc (0 : ℝ) 1 :=
    fun x u hu => ⟨add_nonneg (r.power_mem x).1 (mul_nonneg hu.1 (sub_nonneg.2 (r.power_mem x).2)),
      by nlinarith [(r.power_mem x).2, hu.2]⟩
  refine ⟨r.isOpen, fun x hx => a.isSpreadTube.subset (r.subset hx),
    fun x hx => indicator_of_notMem hx _, ?_, ?_, fun x hx w => ?_, fun x hxb hx => ?_,
    fun x hx hle t ht w => ?_, fun x hx hle hs t ht w => ?_⟩
  · have hδ := a.isSpreadTube.smooth_log.mono fun v (hv : v ∈ spaceRetract ⁻¹' r.W) => hbox hv
    exact ((((hsnd r.contDiff_power).contDiffOn.mul hδ).neg.exp).smul
      (a.isSpreadTube.smooth.mono fun v hv => r.subset hv)).congr
        fun v hv => indicator_of_mem (s := r.W) hv _
  · exact ((contDiffOn_const.sub (hsnd r.contDiff_power).contDiffOn).mul
      a.isSpreadTube.smooth_log).sub ((hsnd r.contDiff_halves).contDiffOn.mul contDiffOn_const)
  · have hscale : ∀ v, Real.exp (r.power x.2 * a.δ x) • w =
        sliceDeriv a.φ x v - (r.power x.2 * sliceDeriv a.δ x v) • a.φ x →
          sliceDeriv r.coord x v = w := fun v hv => by
      rw [r.sliceDeriv_coord hx, ← hv, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
    rcases eq_or_ne (r.power x.2) 0 with h | h
    · obtain ⟨v, hv, hv'⟩ := a.isSpreadTube.submersion x (r.subset hx)
        (Real.exp (r.power x.2 * a.δ x) • w)
      refine ⟨v, hscale v ?_, hv'⟩
      rw [show (r.power x.2 * sliceDeriv a.δ x v) = 0 by rw [h]; exact zero_mul _, zero_smul,
        sub_zero]
      exact hv.symm
    · by_cases hs : (J.restrictParam a.param).InSlab 2 x
      · obtain ⟨v, hv2, hv⟩ := a.isSpreadTube.onto_horizontal x (r.subset hx)
          (r.inside_of_power x hx h) hs _ (r.power_mem x.2)
          (Real.exp (r.power x.2 * a.δ x) • w)
        exact ⟨v, hscale v hv.symm, fun _ => hv2⟩
      · obtain ⟨v, hv⟩ := a.isSpreadTube.onto x (r.subset hx)
          (r.inside_of_power x hx h) _ (r.power_mem x.2) (Real.exp (r.power x.2 * a.δ x) • w)
        exact ⟨v, hscale v hv.symm, fun h => absurd h hs⟩
  · -- closedness
    let S : Set (SpacePoint p) := {y | y ∈ r.W ∧ ‖r.coord y‖ ≤ Real.exp (r.log y)}
    obtain ⟨hxW, -⟩ := a.isSpreadTube.closed x hxb
      (closure_mono (fun y (hy : y ∈ S) =>
        show y ∈ a.W ∧ ‖a.φ y‖ ≤ Real.exp (a.δ y) from ⟨r.subset hy.1, r.norm_le hy.1 hy.2⟩) hx)
    have hgoal : ‖a.φ x‖ ≤ Real.exp (a.δ x - r.halves x.2 * Real.log 2) := by
      let g : SpacePoint p → ℝ := fun y =>
        ‖a.φ y‖ - Real.exp (a.δ y - r.halves y.2 * Real.log 2)
      have hc : ContinuousWithinAt g S x := by
        have hh : Continuous fun y : SpacePoint p => r.halves y.2 * Real.log 2 := by
          have : Continuous r.halves := by
            refine ((r.contDiff_halves.continuous).comp' continuous_subtype_val).congr fun s => ?_
            exact congrArg r.halves (retractToSimplex_val s)
          exact (this.comp' continuous_snd).mul continuous_const
        exact (((a.isSpreadTube.continuousOn.continuousAt
          (a.isSpreadTube.isOpen.mem_nhds hxW)).norm).sub (Real.continuous_exp.continuousAt.comp
            ((a.isSpreadTube.continuousOn_log.continuousAt
              ((J.restrictParam a.param).isOpen_box.mem_nhds hxb)).sub
                hh.continuousAt))).continuousWithinAt
      have : g x ∈ closure (Iic (0 : ℝ)) :=
        hc.mem_closure hx fun y hy => sub_nonpos.2 ((r.norm_coord_le_iff hy.1).1 hy.2)
      rw [isClosed_Iic.closure_eq] at this
      exact sub_nonpos.1 this
    have hxr := r.mem_of_le x hxW hgoal
    exact ⟨hxr, (r.norm_coord_le_iff hxr).2 hgoal⟩
  · obtain ⟨v, hv⟩ := a.isSpreadTube.onto x (r.subset hx) (r.norm_le hx hle) _
      (hmem x.2 t ht) (Real.exp (r.power x.2 * a.δ x) • w)
    refine ⟨v, ((hcomb x hx t ht v).trans
      (congrArg (Real.exp (-(r.power x.2 * a.δ x)) • ·) hv)).trans ?_⟩
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · obtain ⟨v, hv2, hv⟩ := a.isSpreadTube.onto_horizontal x (r.subset hx) (r.norm_le hx hle) hs _
      (hmem x.2 t ht) (Real.exp (r.power x.2 * a.δ x) • w)
    refine ⟨v, hv2, ((hcomb x hx t ht v).trans
      (congrArg (Real.exp (-(r.power x.2 * a.δ x)) • ·) hv)).trans ?_⟩
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- The rescaled matrices. -/
def matrices : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  r.W.indicator fun x t =>
    a.slideFrame (r.power x.2) (r.rowCoeff x t) (r.crossCoeff x t) x (t : ℝ)

/-- The rescaled matrices frame the rescaled spread tube. -/
theorem isFrameOn_matrices : IsFrameOn r.W a.rot r.matrices (sliceDeriv r.coord) := by
  have he : ∀ x ∈ r.W, ∀ t, r.matrices x t =
      a.slideFrame (r.power x.2) (r.rowCoeff x t) (r.crossCoeff x t) x (t : ℝ) :=
    fun x hx t => congrFun (indicator_of_mem hx _) t
  refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t,
    (FramedSpreadSimplex.continuousOn_slideFrame r.subset (τ := fun x => r.power x.2) ?_
      r.continuousOn_rowCoeff r.continuousOn_crossCoeff).congr fun z hz => he _ hz.1 _,
    fun x hx t => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (((r.contDiff_power.continuous).comp'
      (continuous_subtype_val.comp' continuous_snd)).congr fun y =>
        congrArg r.power (retractToSimplex_val y.2)).continuousOn
  · rw [he x hx]
    exact FramedSpreadSimplex.det_slideFrame_pos (r.power_mem _) t.2.1 (r.subset hx)
      (fun h => r.inside_of_power x hx fun h' => h (le_antisymm
        ((slideBack_le (r.power_mem x.2).1 t.2.1).trans_eq h') (slideBack_nonneg _ _)))
      (r.rowCoeff_nonneg x hx t) (r.back_eq_zero x hx t) (r.crossCoeff_nonneg x hx t)
      (r.pos x hx t)
  · refine (he x hx 1).trans (Eq.trans ?_
      (FramedSpreadSimplex.slideFrame_one (a := a) (r.power x.2) (r.subset hx)))
    simp [r.rowCoeff_one x hx, r.crossCoeff_one x hx]
  · refine ((congrArg planeRows (he x hx 0)).trans (planeRows_frameMatrix _ _)).trans
      (ContinuousLinearMap.ext fun v => ?_)
    refine (FramedSpreadSimplex.slideRows_of_time_eq_zero
      (slideTime_start (r.power_mem x.2).1) (r.subset hx) v).trans ?_
    rw [r.sliceDeriv_coord hx, slideBack_start (r.power_mem x.2).1]

/-- The rescaled framed spread tube. -/
def result : FramedSpreadSimplex J p :=
  ⟨⟨a.param, r.W, r.coord, r.log, r.isSpreadTube⟩, a.rot, r.matrices, r.isFrameOn_matrices⟩

/-- Rescalings with the same data give restricted results. -/
theorem result_restrict (α : Fin (q + 1) →o Fin (p + 1)) (r' : Rescaling (a.restrict α))
    (hW : r'.W = overParam α ⁻¹' r.W)
    (hp : ∀ s, r'.power s = r.power (ExtSimplex.map α s))
    (hh : ∀ s, r'.halves s = r.halves (ExtSimplex.map α s))
    (hA : ∀ x t, r'.rowCoeff x t = r.rowCoeff (overParam α x) t)
    (hk : ∀ x t, r'.crossCoeff x t = r.crossCoeff (overParam α x) t) :
    r'.result = r.result.restrict α := by
  refine FramedSpreadSimplex.ext' (SpreadSimplex.ext' rfl hW (funext fun x => ?_)
    (funext fun x => ?_)) rfl (funext fun x => ?_)
  · change r'.W.indicator (fun x => Real.exp (-(r'.power x.2 * a.δ (overParam α x))) •
      a.φ (overParam α x)) x = r.coord (overParam α x)
    rw [hW]
    simp only [hp]
    exact indicator_comp_right (s := r.W) (overParam α)
      (g := fun x => Real.exp (-(r.power x.2 * a.δ x)) • a.φ x)
  · change (1 - r'.power x.2) * a.δ (overParam α x) - r'.halves x.2 * Real.log 2 = _
    rw [hp, hh]
    rfl
  · change r'.W.indicator (fun x (t : unitInterval) => a.slideFrame (r'.power x.2)
      (r'.rowCoeff x t) (r'.crossCoeff x t) (overParam α x) t) x = r.matrices (overParam α x)
    rw [hW]
    simp only [hp, hA, hk]
    exact indicator_comp_right (s := r.W) (overParam α) (g := fun x (t : unitInterval) =>
      a.slideFrame (r.power x.2) (r.rowCoeff x t) (r.crossCoeff x t) x (t : ℝ))

/-- Rescalings with the same data on the new set give the same framed spread tube. -/
theorem result_ext {b : FramedSpreadSimplex J p} (hθ : a.param = b.param) (hrot : a.rot = b.rot)
    (hW : r.W = b.W)
    (hφ : ∀ x ∈ r.W, Real.exp (-(r.power x.2 * a.δ x)) • a.φ x = b.φ x)
    (hδ : ∀ x, r.log x = b.δ x)
    (hG : ∀ x ∈ r.W, ∀ t : unitInterval,
      a.slideFrame (r.power x.2) (r.rowCoeff x t) (r.crossCoeff x t) x t = b.frame x t) :
    r.result = b := by
  refine FramedSpreadSimplex.ext' (SpreadSimplex.ext' hθ hW (funext fun x => ?_) (funext hδ)) hrot
    (funext fun x => ?_)
  · let g : SpacePoint p → Fin 2 → ℝ := fun y => Real.exp (-(r.power y.2 * a.δ y)) • a.φ y
    by_cases hx : x ∈ r.W
    · exact (indicator_of_mem hx g).trans (hφ x hx)
    · exact (indicator_of_notMem hx g).trans (b.isSpreadTube.eq_zero x (hW ▸ hx)).symm
  · let g : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun y t =>
      a.slideFrame (r.power y.2) (r.rowCoeff y t) (r.crossCoeff y t) y (t : ℝ)
    by_cases hx : x ∈ r.W
    · exact funext fun t => (congrFun (indicator_of_mem hx g) t).trans (hG x hx t)
    · exact (indicator_of_notMem hx g).trans
        (funext fun t => (b.isFrame.eq_zero x (hW ▸ hx) t).symm)

end Rescaling

/-- Shrinking the set to the points within the radius. -/
def FramedSpreadSimplex.shrinking (a : FramedSpreadSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    Rescaling a where
  W := {x ∈ a.W | clock β x.2 < 1 ∨ ‖a.φ x‖ < Real.exp (a.δ x)}
  power _ := 0
  halves := clock β
  rowCoeff x t := 1 - clock β x.2 + clock β x.2 * t
  crossCoeff x t := clock β x.2 * (1 - (t : ℝ))
  isOpen := by
    have h1 : IsOpen {x : SpacePoint p | clock β x.2 < 1} :=
      isOpen_Iio.preimage ((continuous_clock β).comp' continuous_snd)
    have h2 : IsOpen {x ∈ a.W | ‖a.φ x‖ < Real.exp (a.δ x)} := a.isSpreadTube.isOpen_inside
    have he : {x : SpacePoint p | x ∈ a.W ∧ (clock β x.2 < 1 ∨ ‖a.φ x‖ < Real.exp (a.δ x))} =
        a.W ∩ {x : SpacePoint p | clock β x.2 < 1} ∪
          {x ∈ a.W | ‖a.φ x‖ < Real.exp (a.δ x)} :=
      Set.ext fun x => and_or_left
    exact he ▸ (a.isSpreadTube.isOpen.inter h1).union h2
  subset _ hx := hx.1
  power_mem _ := ⟨le_rfl, zero_le_one⟩
  halves_mem s := ⟨clock_nonneg β s, clock_le_one β s⟩
  contDiff_power := contDiff_const
  contDiff_halves := contDiff_clock β
  inside_of_power _ _ h := absurd rfl h
  mem_of_le x hx h := by
    refine ⟨hx, (clock_le_one β x.2).lt_or_eq.imp_right fun h1 => h.trans_lt ?_⟩
    rw [h1, one_mul]
    exact Real.exp_lt_exp.2 (sub_lt_self _ (Real.log_pos one_lt_two))
  continuousOn_rowCoeff := by
    have := continuous_clock β
    fun_prop
  continuousOn_crossCoeff := by
    have := continuous_clock β
    fun_prop
  rowCoeff_nonneg x _ t := add_nonneg (sub_nonneg.2 (clock_le_one β _))
    (mul_nonneg (clock_nonneg β _) t.2.1)
  back_eq_zero x _ t _ := slideBack_zero t.2.1
  crossCoeff_nonneg x _ t := mul_nonneg (clock_nonneg β _) (sub_nonneg.2 t.2.2)
  pos x _ t := by
    rcases (clock_le_one β x.2).lt_or_eq with h | h
    · exact Or.inl (add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg (clock_nonneg β _) t.2.1))
    · rcases eq_or_lt_of_le t.2.1 with ht | ht
      · exact Or.inr (by rw [h, ← ht]; norm_num)
      · exact Or.inl (by rw [h]; linarith)
  rowCoeff_one x _ := by simp
  crossCoeff_one x _ := by simp

/-- Stretching the coordinates by the powers of the radius. -/
def FramedSpreadSimplex.stretching (a : FramedSpreadSimplex J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    Rescaling a where
  W := a.inside
  power := clock β
  halves _ := 1
  rowCoeff x t := slideTime (clock β x.2) t
  crossCoeff x t := (1 - clock β x.2) * (1 - slideTime (clock β x.2) t) +
    clock β x.2 * ((1 - slideTime (clock β x.2) t) * t + (1 - (t : ℝ)))
  isOpen := a.isSpreadTube.isOpen_inside
  subset _ hx := hx.1
  power_mem s := ⟨clock_nonneg β s, clock_le_one β s⟩
  halves_mem _ := ⟨zero_le_one, le_rfl⟩
  contDiff_power := contDiff_clock β
  contDiff_halves := contDiff_const
  inside_of_power _ hx _ := hx.2.le
  mem_of_le x hx h := by
    refine ⟨hx, h.trans_lt ?_⟩
    rw [one_mul]
    exact Real.exp_lt_exp.2 (sub_lt_self _ (Real.log_pos one_lt_two))
  continuousOn_rowCoeff := by
    have := continuous_clock β
    unfold slideTime
    fun_prop
  continuousOn_crossCoeff := by
    have := continuous_clock β
    unfold slideTime
    fun_prop
  rowCoeff_nonneg _ _ _ := slideTime_nonneg _ _
  back_eq_zero _ _ _ h := slideBack_eq_zero h
  crossCoeff_nonneg x _ t := by
    have h1 := clock_nonneg β x.2
    have h2 := sub_nonneg.2 (clock_le_one β x.2)
    have h3 := sub_nonneg.2 (slideTime_le_one (clock_nonneg β x.2) t.2.2)
    have h4 := sub_nonneg.2 t.2.2
    exact add_nonneg (mul_nonneg h2 h3) (mul_nonneg h1 (add_nonneg (mul_nonneg h3 t.2.1) h4))
  pos x _ t := by
    rcases eq_or_lt_of_le (slideTime_nonneg (clock β x.2) (t : ℝ)) with h | h
    · exact Or.inr (by simp [← h])
    · exact Or.inl h
  rowCoeff_one _ _ := slideTime_end _
  crossCoeff_one _ _ := by simp [slideTime_end]

variable (J)

/-- The homotopy that shrinks the sets. -/
def shrinkingHomotopy : framedSpreadSSet J ⊗ Δ[1] ⟶ framedSpreadSSet J where
  app _ := TypeCat.ofHom fun z => (FramedSpreadSimplex.shrinking z.1 z.2).result
  naturality _ _ f := by
    ext z : 3
    exact Rescaling.result_restrict _ f.unop.toOrderHom _
      (Set.ext fun x => and_congr_right fun _ => or_congr_left
        (iff_of_eq (congrArg (· < 1) (clock_map f.unop.toOrderHom z.2 x.2))))
      (fun _ => rfl) (fun s => clock_map f.unop.toOrderHom z.2 s)
      (fun x t => congrArg (fun c => 1 - c + c * (t : ℝ)) (clock_map f.unop.toOrderHom z.2 x.2))
      fun x t => congrArg (fun c => c * (1 - (t : ℝ))) (clock_map f.unop.toOrderHom z.2 x.2)

/-- The homotopy that stretches the coordinates. -/
def stretchingHomotopy : framedSpreadSSet J ⊗ Δ[1] ⟶ framedSpreadSSet J where
  app _ := TypeCat.ofHom fun z => (FramedSpreadSimplex.stretching z.1 z.2).result
  naturality _ _ f := by
    ext z : 3
    exact Rescaling.result_restrict _ f.unop.toOrderHom _ rfl
      (fun s => clock_map f.unop.toOrderHom z.2 s) (fun _ => rfl)
      (fun x t => congrArg (fun c => slideTime c (t : ℝ)) (clock_map f.unop.toOrderHom z.2 x.2))
      fun x t => congrArg (fun c => (1 - c) * (1 - slideTime c (t : ℝ)) +
        c * ((1 - slideTime c (t : ℝ)) * t + (1 - (t : ℝ))))
          (clock_map f.unop.toOrderHom z.2 x.2)

/-- A framed spread tube at the start of the shrinking. -/
theorem shrinking_start (a : FramedSpreadSimplex J p) :
    (a.shrinking (SSet.stdSimplex.const 1 0 (op ⦋p⦌))).result = a := by
  refine Rescaling.result_ext _ rfl rfl
    (Set.ext fun x => and_iff_left (Or.inl (by rw [clock_const_zero]; exact zero_lt_one)))
    (fun x _ => ?_) (fun x => ?_) fun x _ t => ?_
  · simp [FramedSpreadSimplex.shrinking]
  · simp [Rescaling.log, FramedSpreadSimplex.shrinking, clock_const_zero]
  · simp only [FramedSpreadSimplex.shrinking, clock_const_zero]
    rw [FramedSpreadSimplex.slideFrame,
      FramedSpreadSimplex.slideRows_of_back_eq_zero (slideBack_zero t.2.1),
      slideTime_zero t.2.1, FramedSpreadSimplex.frameAt, Set.projIcc_val]
    simp [frameMatrix_planeRows]

/-- The end of the shrinking is the start of the stretching. -/
theorem shrinking_end (a : FramedSpreadSimplex J p) :
    (a.shrinking (SSet.stdSimplex.const 1 1 (op ⦋p⦌))).result =
      (a.stretching (SSet.stdSimplex.const 1 0 (op ⦋p⦌))).result := by
  refine Rescaling.result_ext _ rfl rfl
    (Set.ext fun x => and_congr_right fun _ =>
      ⟨fun h => h.resolve_left (by rw [clock_const_one]; exact lt_irrefl 1), Or.inr⟩)
    (fun x hx => ?_) (fun x => ?_) fun x hx t => ?_
  · have hx' : x ∈ a.inside :=
      ⟨hx.1, hx.2.resolve_left (by rw [clock_const_one]; exact lt_irrefl 1)⟩
    refine Eq.trans ?_ (indicator_of_mem (s := a.inside) hx' fun y => Real.exp
      (-(clock (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) y.2 * a.δ y)) • a.φ y).symm
    simp [FramedSpreadSimplex.shrinking, clock_const_zero]
  · simp [Rescaling.log, Rescaling.result, FramedSpreadSimplex.shrinking,
      FramedSpreadSimplex.stretching, clock_const_zero, clock_const_one]
  · have hx' : x ∈ a.inside :=
      ⟨hx.1, hx.2.resolve_left (by rw [clock_const_one]; exact lt_irrefl 1)⟩
    refine Eq.trans ?_ (congrFun (indicator_of_mem (s := a.inside) hx' fun y (u : unitInterval) =>
      a.slideFrame (clock (SSet.stdSimplex.const 1 0 (op ⦋p⦌)) y.2)
        ((a.stretching (SSet.stdSimplex.const 1 0 (op ⦋p⦌))).rowCoeff y u)
        ((a.stretching (SSet.stdSimplex.const 1 0 (op ⦋p⦌))).crossCoeff y u) y u) t).symm
    simp [FramedSpreadSimplex.shrinking, FramedSpreadSimplex.stretching, clock_const_zero,
      clock_const_one, slideTime_zero t.2.1]

/-- A framed spread tube at the end of the stretching is that of its picture. -/
theorem stretching_end (a : FramedSpreadSimplex J p) :
    (a.stretching (SSet.stdSimplex.const 1 1 (op ⦋p⦌))).result =
      a.toPicture.toFramedSpread := by
  refine Rescaling.result_ext _ rfl rfl rfl (fun x hx => ?_) (fun x => ?_) fun x hx t => ?_
  · refine funext fun i => Eq.trans ?_ (congrFun (indicator_of_mem (s := a.inside) hx
      (rescaledMap a.φ a.δ)) i.castSucc).symm
    simp only [FramedSpreadSimplex.stretching, clock_const_one, one_mul, Pi.smul_apply,
      smul_eq_mul]
    fin_cases i <;> rfl
  · simp [Rescaling.log, FramedSpreadSimplex.stretching, clock_const_one,
      FramedSpreadSimplex.toPicture, PictureSimplex.toFramedSpread, PictureSimplex.toSpread]
  · refine Eq.trans ?_ (congrFun (indicator_of_mem (s := a.inside) hx a.toPicture.pushedFrame)
      t).symm
    change _ = pushThird (a.pictureFrame x t) (1 - (t : ℝ))
    rw [show a.pictureFrame x t =
      a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t from
        congrFun (indicator_of_mem hx _) t]
    simp only [FramedSpreadSimplex.stretching, clock_const_one, pushThird,
      FramedSpreadSimplex.slideFrame, planeRows_frameMatrix, frameMatrix_two, sub_self,
      zero_mul, zero_add, one_mul]
    congr 1
    module

/-- **Through pictures, framed spread tubes are homotopic to themselves over the parameters.** -/
theorem fibreHomotopic_spreadPicture_pictureSpread :
    FibreHomotopic (framedSpreadProj J) (framedSpreadProj J) (spreadPicture J ≫ pictureSpread J)
      (𝟙 (framedSpreadSSet J)) := by
  refine .symm _ _ (.trans _ (SSet.ι₁ ≫ shrinkingHomotopy J) _
    (.rel _ _ ⟨shrinkingHomotopy J, rfl, ?_, rfl⟩)
    (.rel _ _ ⟨stretchingHomotopy J, rfl, ?_, ?_⟩))
  · ext L a : 4
    exact shrinking_start J a
  · ext L a : 4
    exact (shrinking_end J a).symm
  · ext L a : 4
    exact stretching_end J a

end HigherFusion

end
