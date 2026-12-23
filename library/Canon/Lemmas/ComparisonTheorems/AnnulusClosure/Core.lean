/-
The core circle of the annulus, run clockwise.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.Satellite.CoreLink

/-!
# The core circle, run clockwise

## Main results

* `ComparisonTheorems.AnnulusClosure.clockwiseCore`: the circle at a given height, a framed link over the
  annulus.
* `ComparisonTheorems.AnnulusClosure.hasWinding_clockwiseCore`: its winding number is `-1`.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Braid.ClosedBraid (cyl)
open Homfly.Annulus (region)
open scoped ContDiff

/-- The velocity of the core circle at the height `h`. -/
theorem hasDerivAt_core_height (h c t : ℝ) :
    HasDerivAt (fun t => cyl (3 / 2, h) (c * t)) (c • coreVelocity (c * t)) t := by
  have e : (fun t => cyl (3 / 2, h) (c * t)) =
      fun t => cyl (3 / 2, 0) (c * t) + !₂[0, 0, h] := by
    funext t
    ext i
    fin_cases i <;> simp [cyl]
  exact e ▸ (hasDerivAt_core c t).add_const _

/-- The core circle of the annulus at the height `h`, run clockwise, with the vertical field. -/
def clockwiseCore (h : ℝ) : ClosedLink region := by
  refine ⟨⟨0, 1, Fin.elim0, fun _ =>
      (fun t => cyl (3 / 2, h) (-(2 * Real.pi) * t), fun _ => vertical)⟩,
    fun i => i.elim0, fun j => ⟨?_, contDiff_const, ?_, fun _ => rfl, fun t => ⟨?_, ?_⟩⟩,
    fun i => i.elim0, fun j j' t ht t' ht' e => ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j t => ?_, by simp, by simp, fun i => i.elim0⟩
  · rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [cyl] <;> fun_prop
  · intro t
    ext k
    fin_cases k <;> simp [cyl, mul_add, ← sub_eq_add_neg]
  · show deriv (fun t => cyl (3 / 2, h) (-(2 * Real.pi) * t)) t ≠ 0
    rw [(hasDerivAt_core_height h _ t).deriv]
    exact smul_ne_zero (neg_ne_zero.2 Real.two_pi_pos.ne') (coreVelocity_ne_zero _)
  · intro a e
    replace e : vertical = a • deriv (fun t => cyl (3 / 2, h) (-(2 * Real.pi) * t)) t := e
    rw [(hasDerivAt_core_height h _ t).deriv] at e
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) e
    simp [coreVelocity, vertical] at this
  · have e' : cyl (3 / 2, 0) (-(2 * Real.pi) * t) = cyl (3 / 2, 0) (-(2 * Real.pi) * t') := by
      ext k
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y k) e
      fin_cases k
      · exact this
      · exact this
      · rfl
    obtain ⟨m, hm⟩ := cyl_core_inj e'
    have h1 : t' - t = m := by
      have := Real.pi_pos
      nlinarith
    have hlt : |(m : ℝ)| < 1 := by
      rw [← h1, abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    simpa [sub_eq_zero, eq_comm] using h1
  · rw [Annulus.mem_thickening_region]
    show 1 < ‖shadow (cyl (3 / 2, 0) _)‖ ∧ ‖shadow (cyl (3 / 2, 0) _)‖ < 2
    rw [Annulus.norm_shadow_core]
    norm_num

/-- The clockwise core circle winds `-1` times around the axis. -/
theorem hasWinding_clockwiseCore (h : ℝ) : SkeinCount.HasWinding (clockwiseCore h) (-1) := by
  have hθ : ∀ θ : ℝ, shadow (cyl (3 / 2, h) θ) = 3 / 2 * Complex.exp (θ * Complex.I) := fun θ => by
    apply Complex.ext <;> simp [shadow, cyl, Complex.exp_re, Complex.exp_im]
  have hs : (fun t : ℝ => shadow (cyl (3 / 2, h) (-(2 * Real.pi) * t))) =
      fun t : ℝ => 3 / 2 * Complex.exp (-(2 * Real.pi * Complex.I) * t) := by
    funext t
    rw [hθ]
    push_cast
    ring_nf
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => shadow (cyl (3 / 2, h) (-(2 * Real.pi) * t))) t /
      shadow (cyl (3 / 2, h) (-(2 * Real.pi) * t)) = -(2 * Real.pi * Complex.I) := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 3 / 2 * Complex.exp (-(2 * Real.pi * Complex.I) * t))
        (3 / 2 * (Complex.exp (-(2 * Real.pi * Complex.I) * t) *
          (-(2 * Real.pi * Complex.I) * 1))) t :=
      ((Complex.ofRealCLM.hasDerivAt.const_mul _).cexp).const_mul _
    rw [congrFun hs t, hs, h1.deriv]
    field_simp
  show ∑ _ : Fin 1, ∫ t in (0 : ℝ)..1,
    deriv (fun t => shadow (cyl (3 / 2, h) (-(2 * Real.pi) * t))) t /
      shadow (cyl (3 / 2, h) (-(2 * Real.pi) * t)) = _
  simp only [hd]
  simp

end ComparisonTheorems.AnnulusClosure
