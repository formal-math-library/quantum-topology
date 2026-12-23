/-
Windows of space in a vertical column of the cube.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Model
import Canon.Lemmas.CGP.TubeChart
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Canon.RibbonGraph.SpaceOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Windows in a column

The plane is squashed onto a small disc, and space is moved into a column of the cube over such a
disc, with a change of height.

## Main definitions

* `DGGPR.Finger.squash w`: the plane squashed onto the disc of radius `w`.
* `DGGPR.Finger.windowMap c w h`: space in the column over the disc of radius `w` about `c`, with
  the heights `h`.

## Main results

* `DGGPR.Finger.det_fderiv_squash_pos`, `DGGPR.Finger.injective_fderiv_windowMap`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open CGP (planeEuclid)

noncomputable section

namespace DGGPR.Finger

/-- The plane, as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The first two coordinates of a point of space. -/
def planePart : E3 →L[ℝ] E2 :=
  (planeEuclid : ℝ × ℝ →L[ℝ] E2).comp
    ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 3)))

@[simp]
theorem planePart_apply_zero (p : E3) : planePart p 0 = p 0 := by
  simp [planePart]

@[simp]
theorem planePart_apply_one (p : E3) : planePart p 1 = p 1 := by
  simp [planePart]

theorem planePart_eq (p : E3) : planePart p = !₂[p 0, p 1] := by
  ext i
  fin_cases i <;> simp

/-- A point of space is its plane part and its height. -/
theorem ext_planePart {p q : E3} (h : planePart p = planePart q) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · simpa using congrArg (fun a : E2 => a 0) h
  · simpa using congrArg (fun a : E2 => a 1) h
  · exact h2

/-- The plane squashed onto the open disc of radius `w`. -/
def squash (w : ℝ) : E2 → E2 :=
  OpenPartialHomeomorph.univBall (0 : E2) w

variable {w : ℝ}

theorem contDiff_squash (w : ℝ) : ContDiff ℝ ∞ (squash w) :=
  OpenPartialHomeomorph.contDiff_univBall

@[simp]
theorem squash_zero (w : ℝ) : squash w 0 = 0 :=
  OpenPartialHomeomorph.univBall_apply_zero _ _

theorem injective_squash (w : ℝ) : Injective (squash w) := fun a b h =>
  (OpenPartialHomeomorph.univBall (0 : E2) w).injOn
    (by simp [OpenPartialHomeomorph.univBall_source])
    (by simp [OpenPartialHomeomorph.univBall_source]) h

theorem squash_mem_ball (hw : 0 < w) (a : E2) : squash w a ∈ ball (0 : E2) w := by
  rw [← OpenPartialHomeomorph.univBall_target (0 : E2) hw]
  exact (OpenPartialHomeomorph.univBall (0 : E2) w).map_source
    (by simp [OpenPartialHomeomorph.univBall_source])

/-- The radial map of a Euclidean space onto a ball has an injective differential. -/
theorem injective_fderiv_univBall {n : ℕ} {r : ℝ} (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin n)) :
    Injective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r) a) := by
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r with hb
  have hsrc : a ∈ b.source := by simp [hb, OpenPartialHomeomorph.univBall_source]
  have hsymm : DifferentiableAt ℝ b.symm (b a) := by
    refine (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).differentiableOn (by simp)
      |>.differentiableAt (isOpen_ball.mem_nhds ?_)
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin n)) hr]
    exact b.map_source hsrc
  have h := fderiv_comp a hsymm
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) a)
  rw [show (⇑b.symm ∘ ⇑b) = id from funext fun x => b.left_inv
    (by simp [hb, OpenPartialHomeomorph.univBall_source]), fderiv_id] at h
  exact fun x y e => (DFunLike.congr_fun h x).trans
    ((congrArg (fderiv ℝ b.symm (b a)) e).trans (DFunLike.congr_fun h y).symm)

/-- The radial map of a Euclidean space onto a ball keeps its orientation. -/
theorem det_fderiv_univBall_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (a : EuclideanSpace ℝ (Fin n)) :
    0 < (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r) a).det := by
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin n)) r with hb
  have hne : ∀ x, (fderiv ℝ b x).det ≠ 0 := fun x h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (bot_lt_iff_ne_bot.1 (LinearMap.bot_lt_ker_of_det_eq_zero h))
    exact hv0 (injective_fderiv_univBall hr x ((LinearMap.mem_ker.1 hv).trans (map_zero _).symm))
  have h0 : 0 < (fderiv ℝ b 0).det := by
    have hd : HasFDerivAt b (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
      have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => 1 + ‖x‖ ^ 2)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
        simpa using ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).norm_sq.const_add 1)
      have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => (√(1 + ‖x‖ ^ 2))⁻¹)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
        simpa [Function.comp_def] using
          ((hasDerivAt_inv (x := √(1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2))
            (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin n)) (hn.sqrt (by simp)))
      have h := (hs.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n)))).const_smul r
      rw [show (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun x =>
          r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) from funext fun x => by
        simp [hb, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hr]]
      exact (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
    exact pow_pos hr _
  have hc : Continuous fun x => (fderiv ℝ b x).det :=
    ContinuousLinearMap.continuous_det.comp
      ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).continuous_fderiv (by simp))
  by_contra! hle
  obtain ⟨x, -, hx⟩ := (isPreconnected_univ (α := EuclideanSpace ℝ (Fin n))).intermediate_value
    (mem_univ a) (mem_univ 0) hc.continuousOn ⟨hle, h0.le⟩
  exact hne x hx

/-- The differential of the squashed plane is injective. -/
theorem injective_fderiv_squash (hw : 0 < w) (a : E2) : Injective (fderiv ℝ (squash w) a) :=
  injective_fderiv_univBall hw a

/-- The squashed plane keeps the orientation of the plane. -/
theorem det_fderiv_squash_pos (hw : 0 < w) (a : E2) : 0 < (fderiv ℝ (squash w) a).det :=
  det_fderiv_univBall_pos hw a

/-- Space in the column over the disc of radius `w` about `c`, with the heights `h`. -/
def windowMap (c : ℝ × ℝ) (w : ℝ) (h : ℝ → ℝ) (p : E3) : ℝ × ℝ × ℝ :=
  (c.1 + squash w (planePart p) 0, c.2 + squash w (planePart p) 1, h (p 2))

variable {c : ℝ × ℝ} {h : ℝ → ℝ}

theorem contDiff_windowMap (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (windowMap c w h) := by
  have hs : ContDiff ℝ ∞ fun p : E3 => squash w (planePart p) :=
    (contDiff_squash w).comp planePart.contDiff
  exact (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hs)).prodMk
    ((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hs)).prodMk
      (hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

theorem injective_windowMap (hh : Injective h) : Injective (windowMap c w h) := fun p q e => by
  simp only [windowMap, Prod.mk.injEq, add_right_inj] at e
  refine ext_planePart (injective_squash w ?_) (hh e.2.2)
  ext i
  fin_cases i
  exacts [e.1, e.2.1]

/-- The derivative of a window. -/
theorem fderiv_windowMap (hh : ContDiff ℝ ∞ h) (p v : E3) :
    fderiv ℝ (windowMap c w h) p v = (fderiv ℝ (squash w) (planePart p) (planePart v) 0,
      fderiv ℝ (squash w) (planePart p) (planePart v) 1, v 2 * deriv h (p 2)) := by
  have hs : HasFDerivAt (fun p : E3 => squash w (planePart p))
      ((fderiv ℝ (squash w) (planePart p)).comp planePart) p :=
    ((contDiff_squash w).differentiable (by simp) _).hasFDerivAt.comp p planePart.hasFDerivAt
  have h0 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp p hs).const_add c.1
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp p hs).const_add c.2
  have h2 := (hh.differentiable (by simp) (p 2)).hasDerivAt.hasFDerivAt.comp p
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have H : HasFDerivAt (windowMap c w h) _ p := h0.prodMk (h1.prodMk h2)
  rw [H.fderiv]
  simp [mul_comm]

theorem injective_fderiv_windowMap (hw : 0 < w) (hh : ContDiff ℝ ∞ h) {p : E3}
    (hd : deriv h (p 2) ≠ 0) : Injective (fderiv ℝ (windowMap c w h) p) := fun u v e => by
  rw [fderiv_windowMap hh, fderiv_windowMap hh] at e
  simp only [Prod.mk.injEq, mul_eq_mul_right_iff, hd, or_false] at e
  refine ext_planePart (injective_fderiv_squash hw (planePart p) ?_) e.2.2
  ext i
  fin_cases i
  exacts [e.1, e.2.1]

end DGGPR.Finger

end
