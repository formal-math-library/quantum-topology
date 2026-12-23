/-
The annulus `Circle × [0, 1]`: shears, and the winding of arcs that join its two boundary circles.
-/
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Knot.CircleWinding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Shears of the annulus and the winding of arcs

The annulus `Circle × [0, 1]` is the simplest manifold with boundary in which ambient isotopy
relative to the end points differs from ambient isotopy: an arc that joins the two boundary
circles winds a definite number of times around the annulus as long as its end points are held
fixed, and it can be unwound when one end point is allowed to turn around its boundary circle.

* `Clasper.annulusShear`: the diffeomorphisms `(z, s) ↦ (exp (t * b s) * z, s)` of the annulus,
  which depend smoothly on the time `t`.
* `Circle.angle_sub_eq_of_homotopy_rel`: a homotopy of paths in the circle relative to the end
  points keeps the increment of the angle along the path.
-/

open scoped Manifold ContDiff

namespace Circle

/-- A homotopy of paths in the circle relative to the end points keeps the increment of the
angle.  Here `F (t, ·)` is the path at the time `t`, restricted to `[0, 1]`: its end points
`F (t, 0)` and `F (t, 1)` do not depend on `t`, the path at the time `0` has the continuous angle
function `β` and the path at the time `1` the continuous angle function `β'`. -/
theorem angle_sub_eq_of_homotopy_rel {F : ℝ × ℝ → Circle} (hF : Continuous F)
    (h0 : ∀ t, F (t, 0) = F (0, 0)) (h1 : ∀ t, F (t, 1) = F (0, 1)) {β β' : ℝ → ℝ}
    (hβ : Continuous β) (hβ' : Continuous β') (hF0 : ∀ s, F (0, s) = exp (β s))
    (hF1 : ∀ s, F (1, s) = exp (β' s)) : β 1 - β 0 = β' 1 - β' 0 := by
  obtain ⟨G, hG⟩ := exists_lift_plane ⟨F, hF⟩
  have hG' : ∀ p, exp (G p) = F p := hG
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  -- the lift is constant along the two sides `s = 0` and `s = 1`
  have hside : ∀ s₀ : ℝ, (∀ t, F (t, s₀) = F (0, s₀)) → ∀ t, G (t, s₀) = G (0, s₀) := by
    intro s₀ hs₀
    obtain ⟨m, hm⟩ := exists_int_forall_eq_add (f := fun t : ℝ => G (t, s₀))
      (g := fun _ : ℝ => G (0, s₀)) (G.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const (fun t => by rw [hG', hG', hs₀ t])
    have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by
      have := hm 0
      linarith
    intro t
    rw [hm t, hm0, add_zero]
  have hs0 := hside 0 h0
  have hs1 := hside 1 h1
  -- along the times `0` and `1` the lift is the angle function up to a constant
  obtain ⟨n, hn⟩ := exists_int_forall_eq_add (f := fun s : ℝ => G (0, s)) (g := β)
    (G.continuous.comp (continuous_const.prodMk continuous_id)) hβ
    (fun s => by rw [hG', hF0])
  obtain ⟨n', hn'⟩ := exists_int_forall_eq_add (f := fun s : ℝ => G (1, s)) (g := β')
    (G.continuous.comp (continuous_const.prodMk continuous_id)) hβ'
    (fun s => by rw [hG', hF1])
  have e1 := hn 0
  have e2 := hn 1
  have e3 := hn' 0
  have e4 := hn' 1
  have e5 := hs0 1
  have e6 := hs1 1
  linarith

end Circle

noncomputable section

namespace Clasper

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The product of the exponential of a smooth real function and of a smooth map to the circle is
smooth. -/
theorem contMDiff_circleExp_mul {τ : N → ℝ} {z : N → Circle} (hτ : ContMDiff J 𝓘(ℝ, ℝ) ∞ τ)
    (hz : ContMDiff J (𝓡 1) ∞ z) : ContMDiff J (𝓡 1) ∞ fun n => Circle.exp (τ n) * z n :=
  (contMDiff_circleExp.comp hτ).mul hz

/-- The shear of the annulus `Circle × [0, 1]` along the angle function `b`, at the time `t`: the
circle at the height `s` is rotated by the angle `t * b s`. -/
def annulusShear (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (Circle × Set.Icc (0 : ℝ) 1) where
  toFun q := (Circle.exp (t * b q.2) * q.1, q.2)
  invFun q := (Circle.exp (-(t * b q.2)) * q.1, q.2)
  left_inv q := by
    refine Prod.ext ?_ rfl
    change Circle.exp (-(t * b q.2)) * (Circle.exp (t * b q.2) * q.1) = q.1
    rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
  right_inv q := by
    refine Prod.ext ?_ rfl
    change Circle.exp (t * b q.2) * (Circle.exp (-(t * b q.2)) * q.1) = q.1
    rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  contMDiff_toFun := by
    have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : Circle × Set.Icc (0 : ℝ) 1 => t * b q.2) :=
      (contDiff_const.mul hb).contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    exact (contMDiff_circleExp_mul h1 contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := by
    have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : Circle × Set.Icc (0 : ℝ) 1 => -(t * b q.2)) :=
      (contDiff_const.mul hb).neg.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    exact (contMDiff_circleExp_mul h1 contMDiff_fst).prodMk contMDiff_snd

/-- The value of the shear of the annulus. -/
@[simp]
theorem annulusShear_apply (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (t : ℝ)
    (q : Circle × Set.Icc (0 : ℝ) 1) :
    annulusShear b hb t q = (Circle.exp (t * b q.2) * q.1, q.2) := rfl

/-- At the time `0` the shear of the annulus is the identity. -/
theorem annulusShear_zero (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) :
    annulusShear b hb 0 =
      Diffeomorph.refl ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) ∞ := by
  ext q : 1
  simp

/-- The shear of the annulus is smooth in the time and the point jointly. -/
theorem contMDiff_annulusShear (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => annulusShear b hb p.1 p.2) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => b p.2.2) :=
    hb.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd))
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => p.1 * b p.2.2) :=
    contMDiff_fst.mul h0
  exact (contMDiff_circleExp_mul h1 (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)

end Clasper
