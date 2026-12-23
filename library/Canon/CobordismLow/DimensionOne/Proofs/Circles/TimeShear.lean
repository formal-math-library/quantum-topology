import Canon.CobordismLow.DimensionOne.Proofs.Circles.GapBump
import Canon.CobordismLow.Structured.Proofs.Generic.Move

/-!
# Shearing the time in the gaps

The times of the points in the gaps between the intervals are moved by a small function of the
first `N` coordinates times the gap bump: `t ↦ t + b χ (t) F (x)`.  This is a move of the ambient
space over the parameters which fixes all times on the intervals and outside the box.

## Main definitions

* `CobordismLow.DimensionOne.TimeShear`: the data of a shear.
* `CobordismLow.DimensionOne.TimeShear.toMove`: the move.
-/

open Set Filter Canon.Bordism
open CobordismLow.Generic (Move)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionOne

/-- The data of a shear of the time in the gaps: an amount for each parameter and a profile, so
small that the sheared time still increases. -/
structure TimeShear {k l : ℕ} (I : IntervalFamily k l) (N : ℕ) where
  /-- The amount of the shear at each parameter. -/
  amount : C(Canon.TopologicalSimplex l, unitInterval)
  /-- The profile in the coordinates of the position. -/
  profile : (Fin N → ℝ) → ℝ
  contDiff : ContDiff ℝ ∞ profile
  small : ∀ t s x, |gapBump I (t, s) * profile x| ≤ 1 / 2 ∧
    |deriv (fun r => gapBump I (r, s)) t * profile x| ≤ 1 / 2

namespace TimeShear

variable {k l N : ℕ} {I : IntervalFamily k l} (F : TimeShear I N)

/-- The change of the time `t` at the position `x` and the parameter `s`. -/
def change (t : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) : ℝ :=
  F.amount s * (gapBump I (t, s) * F.profile x)

/-- The change is at most a half. -/
theorem abs_change_le (t : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) :
    |F.change t s x| ≤ 1 / 2 := by
  rw [change, abs_mul]
  calc |(F.amount s : ℝ)| * |gapBump I (t, s) * F.profile x| ≤ 1 * (1 / 2) :=
        mul_le_mul ((abs_of_nonneg (F.amount s).2.1).trans_le (F.amount s).2.2) (F.small t s x).1
          (abs_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- The derivative of the change in the time. -/
def slope (t : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) : ℝ :=
  F.amount s * (deriv (fun r => gapBump I (r, s)) t * F.profile x)

/-- The derivative of the change in the time is at most a half. -/
theorem abs_slope_le (t : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) :
    |F.slope t s x| ≤ 1 / 2 := by
  rw [slope, abs_mul]
  calc |(F.amount s : ℝ)| * |deriv (fun r => gapBump I (r, s)) t * F.profile x| ≤ 1 * (1 / 2) :=
        mul_le_mul ((abs_of_nonneg (F.amount s).2.1).trans_le (F.amount s).2.2) (F.small t s x).2
          (abs_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- The bump is differentiable in the time. -/
theorem hasDerivAt_gapBump (t : ℝ) (s : Canon.TopologicalSimplex l) :
    HasDerivAt (fun r => gapBump I (r, s)) (deriv (fun r => gapBump I (r, s)) t) t :=
  (((isSmoothAlongFibres_gapBump I).1 (t, s) trivial).differentiableAt (by simp)).hasDerivAt

/-- The change is differentiable in the time, with derivative the slope. -/
theorem hasDerivAt_change (t : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) :
    HasDerivAt (fun r => F.change r s x) (F.slope t s x) t :=
  ((hasDerivAt_gapBump t s).mul_const _).const_mul _

/-- The change of the time is a contraction in the time. -/
theorem abs_change_sub_le (t t' : ℝ) (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) :
    |F.change t s x - F.change t' s x| ≤ 1 / 2 * |t - t'| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => F.change r s x)
    (f' := fun r => F.slope r s x) (fun r _ => (F.hasDerivAt_change r s x).hasDerivWithinAt)
    (fun r _ => F.abs_slope_le r s x) convex_univ trivial trivial

/-- The sheared time is injective in the time. -/
theorem injective_add_change (s : Canon.TopologicalSimplex l) (x : Fin N → ℝ) :
    Function.Injective fun t => t + F.change t s x := fun t t' h => by
  have h' := F.abs_change_sub_le t t' s x
  have h0 : F.change t s x - F.change t' s x = t' - t := by simp only at h; linarith
  rw [h0, abs_sub_comm] at h'
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

/-- The sheared times as a change of the first coordinates and the time. -/
def moveChange (q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l) :
    (Fin N → ℝ) × (Fin 1 → ℝ) :=
  (0, fun _ => F.change (q.1.2 0) q.2 q.1.1)

/-- The change is smooth along the ambient space. -/
theorem isSmoothAlongFibres_moveChange : IsSmoothAlongFibres F.moveChange univ := by
  let g : ((Fin N → ℝ) × (Fin 1 → ℝ)) × (ℝ × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ))) →
      (Fin N → ℝ) × (Fin 1 → ℝ) := fun z =>
    (0, fun _ => z.2.1 * (gapProfile k (z.1.2 0, z.2.2) * F.profile z.1.1))
  have hg : ContDiff ℝ ∞ g := by
    have h₁ := contDiff_gapProfile k
    have h₂ := F.contDiff
    exact contDiff_const.prodMk (contDiff_pi.2 fun _ => by fun_prop)
  exact IsSmoothAlongFibres.of_contDiff_param hg
    ((continuous_subtype_val.comp F.amount.continuous).prodMk (continuous_ends I)) univ

/-- The derivative of the change. -/
theorem fibreDeriv_moveChange_apply
    (q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l)
    (v : (Fin N → ℝ) × (Fin 1 → ℝ)) :
    fibreDeriv F.moveChange q v = (0, fun _ => F.slope (q.1.2 0) q.2 q.1.1 * v.2 0 +
      F.amount q.2 * (gapBump I (q.1.2 0, q.2) * fderiv ℝ F.profile q.1.1 v.1)) := by
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))
  have hτ : HasFDerivAt (fun e : (Fin N → ℝ) × (Fin 1 → ℝ) => e.2 0) τ q.1 := τ.hasFDerivAt
  have hb := (hasDerivAt_gapBump (I := I) (q.1.2 0) q.2).comp_hasFDerivAt q.1 hτ
  have hF : HasFDerivAt (fun e : (Fin N → ℝ) × (Fin 1 → ℝ) => F.profile e.1)
      ((fderiv ℝ F.profile q.1.1).comp (ContinuousLinearMap.fst ℝ _ _)) q.1 :=
    (F.contDiff.differentiable (by simp) q.1.1).hasFDerivAt.comp q.1 hasFDerivAt_fst
  have h : HasFDerivAt (fun e => F.moveChange (e, q.2)) _ q.1 :=
    (hasFDerivAt_const (0 : Fin N → ℝ) q.1).prodMk
      (hasFDerivAt_pi.2 fun _ : Fin 1 => (hb.mul hF).const_mul (F.amount q.2 : ℝ))
  change fderiv ℝ (fun e => F.moveChange (e, q.2)) q.1 v = _
  rw [h.fderiv]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [τ, slope]
  ring

/-- The shear as a move. -/
def toMove : Move 1 N (Canon.TopologicalSimplex l) where
  change := F.moveChange
  isSmoothAlongFibres := F.isSmoothAlongFibres_moveChange
  injective s x x' h := by
    have h₁ : x.1 = x'.1 := by simpa [moveChange] using congrArg Prod.fst h
    refine Prod.ext h₁ (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    have h₂ := congrFun (congrArg Prod.snd h) 0
    simp only [moveChange, Prod.snd_add, Pi.add_apply, h₁] at h₂
    exact F.injective_add_change s x'.1 h₂
  injective_fibreDeriv q v v' h := by
    simp only [F.fibreDeriv_moveChange_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      add_zero] at h
    refine Prod.ext h.1 (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    have h₂ := congrFun h.2 0
    simp only [Pi.add_apply, h.1] at h₂
    have hs := abs_le.1 (F.abs_slope_le (q.1.2 0) q.2 q.1.1)
    exact mul_left_cancel₀ (show 1 + F.slope (q.1.2 0) q.2 q.1.1 ≠ 0 by linarith) (by linarith)
  bounded := ⟨1 / 2, fun q => max_le (by simp [moveChange]) (pi_norm_le_iff_of_nonneg
    (by norm_num) |>.2 fun _ => F.abs_change_le _ _ _)⟩

/-- The time of a sheared point. -/
theorem time_apply (p : Point 1 l) :
    (F.toMove.apply p).1.2 0 = p.1.2 0 + F.change (p.1.2 0) p.2 (projLinear 1 N p.1).1 :=
  rfl

/-- Where the bump vanishes the shear is the identity, and nothing else is moved there. -/
theorem time_apply_eq_iff {p : Point 1 l} {t : ℝ} (h : gapBump I (t, p.2) = 0) :
    (F.toMove.apply p).1.2 0 = t ↔ p.1.2 0 = t := by
  have h0 : ∀ x, F.change t p.2 x = 0 := fun x => by simp [change, h]
  rw [F.time_apply]
  refine ⟨fun he => ?_, fun he => by rw [he, h0, add_zero]⟩
  exact F.injective_add_change p.2 (projLinear 1 N p.1).1
    (show p.1.2 0 + F.change (p.1.2 0) p.2 _ = t + F.change t p.2 _ by rw [h0, add_zero]; exact he)

/-- Where the bump vanishes the derivative keeps the time of vectors. -/
theorem time_tangentMap {p : Point 1 l} (h : gapBump I (p.1.2 0, p.2) = 0)
    (v : Canon.Bordism.Ambient 1) : (F.toMove.tangentMap p v).2 0 = v.2 0 := by
  change v.2 0 + (fibreDeriv F.moveChange (projLinear 1 N p.1, p.2) (projLinear 1 N v)).2 0 = v.2 0
  rw [F.fibreDeriv_moveChange_apply]
  simp [slope, projLinear, h, deriv_gapBump_eq_zero I h]

end TimeShear

end CobordismLow.DimensionOne
