/-
Two parallel longitudes and a meridian on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# A triple with two parallel circles

The longitudes `x = 0` and `x = π` cut the torus into two annuli, and the meridian `y = 0` crosses
both.  The indicator of the annulus `π < x < 2π` vanishes at `(π / 2, π)`, jumps by `1` and `-1`
across the two longitudes and does not jump across the meridian.

## Main results

* `FloerAnalysis.ParallelTriple.annulus`: the function.
* `FloerAnalysis.ParallelTriple.eventually_jump`: its jumps next to the three circles.
-/

noncomputable section

namespace FloerAnalysis.ParallelTriple

open Set HeegaardFloer TorusCircles Filter TorusTriple
open scoped Real Topology

/-- The longitude `x = 0`. -/
def curveA : Fin 1 → Circle → AngleTorus := longitudeCurve 1

/-- The longitude `x = π`. -/
def curveB : Fin 1 → Circle → AngleTorus := longitudeCurve (Circle.exp π)

/-- The meridian `y = 0`. -/
def curveC : Fin 1 → Circle → AngleTorus := meridianCurve 1

/-- The basepoint `(π / 2, π)`. -/
def point : AngleTorus := AngleTorus.proj ⟨π / 2, π⟩

/-- The indicator of the annulus `π < x < 2π`. -/
def annulus (p : AngleTorus) : ℤ := if ((p.1 : Circle) : ℂ).im < 0 then 1 else 0

/-- The indicator at a point over the plane. -/
theorem annulus_proj (w : ℂ) :
    annulus (AngleTorus.proj w) = if Real.sin w.re < 0 then 1 else 0 := by
  simp only [annulus, AngleTorus.proj, AngleTorus.mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The indicator vanishes at the basepoint. -/
theorem annulus_point : annulus point = 0 := by
  rw [point, annulus_proj]
  simp

/-- The point off the meridian where a longitude is tested. -/
theorem longitude_notMem (c : Circle) :
    AngleTorus.mk c (Circle.exp π) ∉ Manifold3.circleSet curveC := by
  intro h
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  have h1 : (1 : Circle) = Circle.exp π := congrArg Prod.snd hu
  have := congrArg (fun z : Circle => (z : ℂ).re) h1
  norm_num [Circle.coe_exp] at this

/-- Two longitudes with different angles are disjoint. -/
theorem longitude_notMem_other {c c' : Circle} (h : c ≠ c') (u : Circle) :
    AngleTorus.mk c u ∉ Manifold3.circleSet (longitudeCurve c') := by
  intro hm
  obtain ⟨i, v, hv⟩ := mem_iUnion.1 hm
  exact h (congrArg Prod.fst hv).symm

/-- The indicator is constant on the regions of the three circles. -/
theorem annulus_eq_of_mem_region {x y : AngleTorus}
    (hy : y ∈ connectedComponentIn
      (Manifold3.circleSet curveA ∪ Manifold3.circleSet curveB ∪ Manifold3.circleSet curveC)ᶜ x) :
    annulus y = annulus x := by
  set U := (Manifold3.circleSet curveA ∪ Manifold3.circleSet curveB ∪
    Manifold3.circleSet curveC)ᶜ with hU
  have hxU : x ∈ U := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy
    exact hy
  refine isPreconnected_connectedComponentIn.constant (fun p hp => ?_) hy
    (mem_connectedComponentIn hxU)
  have hpU : p ∈ U := connectedComponentIn_subset _ _ hp
  have hf : Continuous fun q : AngleTorus => ((q.1 : Circle) : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_fst)
  have hne : ((p.1 : Circle) : ℂ).im ≠ 0 := by
    intro h0
    have hs := Complex.sq_norm ((p.1 : Circle) : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, h0] at hs
    have hre : ((p.1 : Circle) : ℂ).re = 1 ∨ ((p.1 : Circle) : ℂ).re = -1 := by
      have := mul_self_eq_mul_self_iff.1 (show ((p.1 : Circle) : ℂ).re * ((p.1 : Circle) : ℂ).re =
        1 * 1 by linarith)
      tauto
    refine hpU (Or.inl ?_)
    rcases hre with h | h
    · refine Or.inl (mem_iUnion.2 ⟨0, p.2, Prod.ext ?_ rfl⟩)
      exact Subtype.ext (show (1 : ℂ) = (p.1 : ℂ) from Complex.ext (by simp [h]) (by simp [h0]))
    · refine Or.inr (mem_iUnion.2 ⟨0, p.2, Prod.ext ?_ rfl⟩)
      exact Subtype.ext (show (Circle.exp π : ℂ) = (p.1 : ℂ) from
        Complex.ext (by simp [Circle.coe_exp, h]) (by simp [Circle.coe_exp, h0]))
  refine ((continuousAt_const (y := annulus p)).congr ?_).continuousWithinAt
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hf.continuousAt.eventually_lt_const h] with q hq
    simp only [annulus, if_pos hq, if_pos h]
  · filter_upwards [hf.continuousAt.eventually_const_lt h] with q hq
    simp only [annulus, if_neg hq.not_gt, if_neg h.not_gt]

/-- The jumps next to the three circles, off the others. -/
theorem eventually_jump (s : Circle) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      annulus ((chartAt ℂ (curveA 0 s)).symm (chartAt ℂ (curveA 0 s) (curveA 0 s) +
          r * (Complex.I * velocity (curveA 0) s))) -
        annulus ((chartAt ℂ (curveA 0 s)).symm (chartAt ℂ (curveA 0 s) (curveA 0 s) -
          r * (Complex.I * velocity (curveA 0) s))) = 1) ∧
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      annulus ((chartAt ℂ (curveB 0 s)).symm (chartAt ℂ (curveB 0 s) (curveB 0 s) +
          r * (Complex.I * velocity (curveB 0) s))) -
        annulus ((chartAt ℂ (curveB 0 s)).symm (chartAt ℂ (curveB 0 s) (curveB 0 s) -
          r * (Complex.I * velocity (curveB 0) s))) = -1) ∧
    ∀ r : ℝ,
      annulus ((chartAt ℂ (curveC 0 s)).symm (chartAt ℂ (curveC 0 s) (curveC 0 s) +
          r * (Complex.I * velocity (curveC 0) s))) -
        annulus ((chartAt ℂ (curveC 0 s)).symm (chartAt ℂ (curveC 0 s) (curveC 0 s) -
          r * (Complex.I * velocity (curveC 0) s))) = 0 := by
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < Real.sin r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds Real.pi_pos)] with r hr hr'
    exact Real.sin_pos_of_pos_of_lt_pi hr hr'
  have eA : curveA 0 s = AngleTorus.proj ⟨0, (s : ℂ).arg⟩ :=
    Prod.ext Circle.exp_zero.symm (Circle.exp_arg s).symm
  have eB : curveB 0 s = AngleTorus.proj ⟨π, (s : ℂ).arg⟩ :=
    Prod.ext rfl (Circle.exp_arg s).symm
  have eC : curveC 0 s = AngleTorus.proj ⟨(s : ℂ).arg, 0⟩ :=
    Prod.ext (Circle.exp_arg s).symm Circle.exp_zero.symm
  refine ⟨?_, ?_, fun r => ?_⟩
  · filter_upwards [small] with r hr
    rw [eA]
    simp only [sub_eq_add_neg, chartAt_symm_add, annulus_proj, curveA, velocity_longitudeCurve]
    simp [hr, hr.not_gt]
  · filter_upwards [small] with r hr
    rw [eB]
    simp only [sub_eq_add_neg, chartAt_symm_add, annulus_proj, curveB, velocity_longitudeCurve]
    have h1 : Real.sin (π + -r) = Real.sin r := by rw [← sub_eq_add_neg, Real.sin_pi_sub]
    have h2 : Real.sin (π + r) = -Real.sin r := by rw [add_comm, Real.sin_add_pi]
    simp [h1, h2, hr, hr.not_gt]
  · rw [eC]
    simp only [sub_eq_add_neg, chartAt_symm_add, annulus_proj, curveC, velocity_meridianCurve]
    simp

/-- The longitude `x = π` and the meridian cross once. -/
theorem curveB_eq_curveC_iff (s t : Circle) :
    curveB 0 s = curveC 0 t ↔ s = 1 ∧ t = Circle.exp π := by
  refine ⟨fun h => ⟨congrArg Prod.snd h, (congrArg Prod.fst h).symm⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

end FloerAnalysis.ParallelTriple
