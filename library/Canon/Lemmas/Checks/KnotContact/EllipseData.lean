/-
Generic data on the ellipse.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.UnknotTorus
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density

/-!
# The ellipse has generic data

The ellipse with semi-axes two and one is an unknot with four nondegenerate chords, and a line meets
it in two points at most.  So there are generic almost complex structures near the standard one.

## Main results

* `Checks.ConormalDGA.ellipse_isotopicB_unknot`
* `Checks.ConormalDGA.exists_isStandardRegular_ellipse`
-/

namespace Checks.ConormalDGA

open KnotContact
open scoped ContDiff

/-- The ellipse is an unknot. -/
theorem ellipse_isotopicB_unknot : ellipse.IsotopicB Knot.unknot := by
  have hder (u t : ℝ) : HasDerivAt (fun t => (!₂[(2 - u) * Real.cos t, Real.sin t, 0] : Space))
      !₂[-((2 - u) * Real.sin t), Real.cos t, 0] t :=
    hasDerivAt_vec (((Real.hasDerivAt_cos t).const_mul _).congr_deriv (by ring))
      (Real.hasDerivAt_sin t) (hasDerivAt_const t 0)
  refine Knot.Link.isotopic_of_curveFamily _ _
    (fun u _ t => !₂[(2 - u) * Real.cos t, Real.sin t, 0]) (fun _ => ?_) (fun u _ _ t => by simp)
    (fun u hu _ t h => ?_) (fun u hu i j s t h => ⟨Subsingleton.elim i j, ?_⟩)
    (fun i t => ?_) fun i t => ?_
  · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
          fun_prop)
  · rw [(hder u t).deriv] at h
    have h1 : Real.sin t = 0 := by
      have h2 : 2 - u ≠ 0 := by linarith [hu.2]
      simpa [h2] using congrArg (fun v : Space => v 0) h
    have h2 : Real.cos t = 0 := by simpa using congrArg (fun v : Space => v 1) h
    simpa [h1, h2] using Real.sin_sq_add_cos_sq t
  · have h2 : 2 - u ≠ 0 := by linarith [hu.2]
    have hc : Real.cos s = Real.cos t := by simpa [h2] using congrArg (fun v : Space => v 0) h
    have hs : Real.sin s = Real.sin t := by simpa using congrArg (fun v : Space => v 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = t)
    exact ⟨k, by linarith⟩
  · rw [Subsingleton.elim i 0, ellipse_apply, sub_zero]
  · rw [Subsingleton.elim i 0, unknot_zero_apply]
    norm_num

/-- A line meets the ellipse in two points at most. -/
theorem hasSimpleLines_ellipse : HasSimpleLines (unitConormal ellipse) := by
  intro x hx σ τ hσ hτ h h'
  have key {ρ : ℝ} (hρ : 0 < ρ) (h : reebFlow ρ x ∈ unitConormal ellipse) :
      ρ • x.2 = -x.1 - x.1 := by
    obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_ends ⟨x, ρ, hρ, hx, h⟩
    have h3 : ellipse 0 t = -ellipse 0 s := by
      rw [ellipse_apply, ellipse_apply, h1, h2]
      ext i
      fin_cases i <;> simp
    exact eq_sub_of_add_eq' (ht.symm.trans (h3.trans (congrArg _ hs)))
  have hx0 : x.2 ≠ 0 := fun h0 => by
    obtain ⟨-, -, hn, -⟩ := hx
    simp [h0] at hn
  exact smul_left_injective ℝ hx0 ((key hσ h).trans (key hτ h').symm)

/-- **The ellipse has generic data.** -/
theorem exists_isStandardRegular_ellipse : ∃ J, IsStandardRegular ellipse J := by
  obtain ⟨p, hp, hpK, hl⟩ := exists_point_hasMorseLinkChords det_hessian_ellipse_ne_zero
    hasSimpleLines_ellipse Metric.isOpen_ball ⟨0, Metric.mem_ball_self three_pos⟩
  have hJ₀ : IsAdmissible StructureModels.standard :=
    ⟨StructureModels.isCylindrical_standard, 0, fun x _ _ v => StructureModels.standard_apply x v⟩
  have hR (s : ℝ) : ‖ellipse 0 s‖ < 3 := by
    have h1 := Real.sin_sq_add_cos_sq s
    rw [← abs_norm, ← sq_lt_sq₀ (abs_nonneg _) three_pos.le, sq_abs, EuclideanSpace.norm_sq_eq,
      ellipse_apply]
    simp [Fin.sum_univ_three]
    nlinarith [sq_nonneg (Real.sin s)]
  obtain ⟨J, -, hJ⟩ := hJ₀.exists_isRegularStructure (ι := Unit) (fun _ => hpK) (fun _ => hl)
    fun _ => ⟨hR, mem_ball_zero_iff.1 hp⟩
  exact ⟨_, (hJ 0 ()).1⟩

end Checks.ConormalDGA
