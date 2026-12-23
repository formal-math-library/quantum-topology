/-
A wall with a flat lid is a locally flat surface.
-/
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lids

The wall over a circle, up to some level, is closed by a flat disc at this level.  The surface has
an edge, but a homeomorphism of space carries it to a plane.

## Main results

* `TopManifold.hasFlatChartAt_lid`: the surface is locally flat.
-/

open Set Topology Real

noncomputable section

namespace TopManifold

/-- A homeomorphism of space that carries the wall over the unit circle below the level `0`, closed
by the unit disc at the level `0`, to the plane at the level `0`. -/
def lidHomeo : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun p := (exp (-p.2) • p.1, log (max ‖p.1‖ (exp p.2)))
  invFun p := (exp (p.2 - log (max ‖p.1‖ 1)) • p.1, p.2 - log (max ‖p.1‖ 1))
  left_inv := fun ⟨z, t⟩ => by
    have h : max ‖exp (-t) • z‖ 1 = exp (-t) * max ‖z‖ (exp t) := by
      rw [mul_max_of_nonneg _ _ (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero, norm_smul,
        norm_of_nonneg (exp_pos _).le]
    have h' : log (max ‖z‖ (exp t)) - log (max ‖exp (-t) • z‖ 1) = t := by
      rw [h, log_mul (exp_pos _).ne' (lt_max_of_lt_right (exp_pos t)).ne', log_exp]
      ring
    simp only [h', smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  right_inv := fun ⟨w, m⟩ => by
    generalize ht : m - log (max ‖w‖ 1) = t
    have h : max ‖exp t • w‖ (exp t) = exp t * max ‖w‖ 1 := by
      rw [mul_max_of_nonneg _ _ (exp_pos _).le, norm_smul, norm_of_nonneg (exp_pos _).le, mul_one]
    simp only [ht, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul, h]
    rw [log_mul (exp_pos _).ne' (lt_max_of_lt_right one_pos).ne', log_exp, ← ht]
    simp
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.log (by fun_prop) fun p => ?_)
    exact (lt_max_of_lt_right (exp_pos _)).ne'
  continuous_invFun := by
    have h : Continuous fun p : ℂ × ℝ => log (max ‖p.1‖ 1) :=
      Continuous.log (by fun_prop) fun p => (lt_max_of_lt_right one_pos).ne'
    fun_prop

theorem lidHomeo_snd_eq_zero {p : ℂ × ℝ} :
    (lidHomeo p).2 = 0 ↔ ‖p.1‖ = 1 ∧ p.2 ≤ 0 ∨ ‖p.1‖ ≤ 1 ∧ p.2 = 0 := by
  change log (max ‖p.1‖ (exp p.2)) = 0 ↔ _
  have h : 0 < max ‖p.1‖ (exp p.2) := lt_max_of_lt_right (exp_pos p.2)
  rw [log_eq_zero, or_iff_right h.ne', or_iff_left (by linarith), max_eq_iff,
    exp_eq_one_iff]
  refine or_congr ?_ ?_
  · exact and_congr_right fun h => by rw [h, exp_le_one_iff]
  · rw [and_comm]
    exact and_congr_left fun h => by rw [h, exp_zero]

/-- The wall over the unit circle below the level `0`, closed by the unit disc at the level `0`. -/
def lid : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ p.2 ≤ 0 ∨ ‖p.1‖ ≤ 1 ∧ p.2 = 0}

/-- The wall with its lid is locally flat. -/
theorem hasFlatChartAt_lid (p : ℂ × ℝ) : HasFlatChartAt 3 2 lid p := by
  let e : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun y => (⟨y 0, y 1⟩, y 2)
      left_inv := fun p => rfl
      right_inv := fun y => by
        refine PiLp.ext fun i => ?_
        fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk ?_ (by fun_prop)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1)) (by fun_prop) }
  refine ⟨(lidHomeo.trans e).toOpenPartialHomeomorph, mem_univ _,
    image_source_inter_eq_of_mem_iff _ _ _ fun q _ => ?_⟩
  change _ ↔ e (lidHomeo q) ∈ coordPlane 3 2
  refine lidHomeo_snd_eq_zero.symm.trans ⟨fun h i hi => ?_, fun h => h 2 le_rfl⟩
  obtain rfl : i = 2 := by omega
  exact h

end TopManifold
