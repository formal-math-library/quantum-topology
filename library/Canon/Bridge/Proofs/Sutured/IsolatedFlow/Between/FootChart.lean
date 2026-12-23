/-
Charts of a tube from a chart at the foot and a coordinate across the sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.TubeField
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve

/-!
# Charts at a point over the sheet

In a tube about a sheet the two coordinates along the sheet of a chart at the foot of a point and
any function whose differential vanishes only on directions keeping the angle make a chart at the
point.

## Main results

* `Canon.Sutured.SheetTube.exists_foot_chart`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The coordinates of the differential of a map to the space are the rates of its coordinates. -/
theorem mfderiv_apply_coordinate {F : N → EuclideanSpace ℝ (Fin 3)} {y : N}
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F y) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (show E3 from mfderiv (𝓡 3) (𝓡 3) F y v) k = rateAlong (fun _ => v) (fun z => F z k) y := by
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (𝕜 := ℝ) k) (F y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp_apply y hp hF v
  rw [rateAlong]
  refine Eq.trans ?_ h1.symm
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

variable [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {φ : N → ℂ}

/-- **A chart from the foot.**  Two coordinates of a chart in which the sheet is a plane, read at
the foot, and a function whose differential vanishes only where that of the angle does make a
chart. -/
theorem SheetTube.exists_foot_chart (T : SheetTube h φ)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (hsheet : ∀ q ∈ c.source, 0 ≤ h q → φ q = 1 → c q 2 = 0) {p : N} (hp : 0 < h p)
    (ha : |(φ p).arg| < T.width) (hpc : T.foot p ∈ c.source) (hc0 : c (T.foot p) = 0)
    {g : N → ℝ} {U : Set N} (hU : IsOpen U) (hpU : p ∈ U)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U) (hg0 : g p = 0)
    (hker : ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) g p = 0 →
      rateAlong (fun _ => v) (fun y => (φ y).arg) p = 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
      ∀ y ∈ e.source, y ∈ U ∧ 0 < h y ∧ |(φ y).arg| < T.width ∧ T.foot y ∈ c.source ∧
        φ (T.foot y) = 1 ∧ e y 0 = c (T.foot y) 0 ∧ e y 1 = c (T.foot y) 1 ∧ e y 2 = g y := by
  have hD : ∀ {y : N}, 0 ≤ h y → |(φ y).arg| ≤ T.width → y ∈ T.domain := fun hy hy' =>
    (T.cover _ hy hy').1
  -- where the coordinates are defined
  set W := {y | y ∈ T.domain ∧ y ∈ U ∧ 0 < h y ∧ |(φ y).arg| < T.width ∧ T.foot y ∈ c.source}
  have hfoot : ∀ {y : N}, y ∈ T.domain → ContMDiffAt (𝓡 3) (𝓡 3) ∞ T.foot y := fun hy =>
    T.contMDiffOn_foot.contMDiffAt (T.isOpen_domain.mem_nhds hy)
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨h0, h1, h2, h3, h4⟩ => ?_
    have hc1 := ((T.contMDiffOn_arg.contMDiffAt
      (T.isOpen_domain.mem_nhds h0)).continuousAt.abs).eventually_lt_const h3
    have hc2 := (hfoot h0).continuousAt.eventually (c.open_source.mem_nhds h4)
    filter_upwards [T.isOpen_domain.mem_nhds h0, hU.mem_nhds h1,
      T.contMDiff_height.continuous.continuousAt.eventually (lt_mem_nhds h2), hc1, hc2]
      with w w0 w1 w2 w3 w4 using ⟨w0, w1, w2, w3, w4⟩
  have hpW : p ∈ W := ⟨hD hp.le ha.le, hpU, hp, ha, hpc⟩
  have h1 : ∀ y ∈ W, φ (T.foot y) = 1 ∧ c (T.foot y) 2 = 0 := fun y ⟨_, _, h2, h3, h4⟩ => by
    obtain ⟨hx, hx1, -⟩ := T.foot_spec h2.le h3.le
    exact ⟨hx1, hsheet _ h4 hx hx1⟩
  have hcf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun y => c (T.foot y)) W :=
    (contMDiffOn_of_mem_maximalAtlas hc).comp (T.contMDiffOn_foot.mono fun y hy => hy.1)
      fun y hy => hy.2.2.2.2
  set F : N → E3 := fun y => WithLp.toLp 2 ![c (T.foot y) 0, c (T.foot y) 1, g y] with hFdef
  have hFs : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ F W := by
    refine (PiLp.contDiff_toLp.contMDiff).comp_contMDiffOn (contMDiffOn_pi_space.2 fun l => ?_)
    fin_cases l
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.comp_contMDiffOn hcf
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contMDiff.comp_contMDiffOn hcf
    · exact hg.mono fun y hy => hy.2.1
  have hFd : MDifferentiableAt (𝓡 3) (𝓡 3) F p :=
    (hFs.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp)
  have hcfd : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => c (T.foot y)) p :=
    (hcf.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp)
  have hzero : ∀ v : E3, mfderiv (𝓡 3) (𝓡 3) F p v = (0 : E3) → v = 0 := fun v hv => by
    have hk : ∀ k, rateAlong (fun _ => v) (fun w => F w k) p = 0 := fun k => by
      rw [← mfderiv_apply_coordinate hFd v k]
      show (show E3 from mfderiv (𝓡 3) (𝓡 3) F p v) k = _
      rw [hv]
      rfl
    have hs0 := hker v (by simpa [hFdef] using hk 2)
    have hcf0 : mfderiv (𝓡 3) (𝓡 3) (fun y => c (T.foot y)) p v = (0 : E3) := by
      refine PiLp.ext fun k => (mfderiv_apply_coordinate hcfd v k).trans ?_
      fin_cases k
      · simpa [hFdef] using hk 0
      · simpa [hFdef] using hk 1
      · have he : (fun w => c (T.foot w) 2) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          filter_upwards [hW.mem_nhds hpW] with w hw' using (h1 w hw').2
        show rateAlong (fun _ => v) (fun w => c (T.foot w) 2) p = 0
        rw [rateAlong, he.mfderiv_eq, mfderiv_const]
        rfl
    have hdc : mfderiv (𝓡 3) (𝓡 3) (fun y => c (T.foot y)) p v =
        mfderiv (𝓡 3) (𝓡 3) c (T.foot p) (mfderiv (𝓡 3) (𝓡 3) T.foot p v) :=
      mfderiv_comp_apply p ((MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hpc)
        ((hfoot hpW.1).mdifferentiableAt (by simp)) v
    rw [hdc] at hcf0
    have hf0 : mfderiv (𝓡 3) (𝓡 3) T.foot p v = (0 : E3) :=
      (MorseDynamics.mdifferentiable_chart hc).mfderiv_injective hpc
        (hcf0.trans (map_zero _).symm)
    have hflow : mfderiv (𝓡 3) (𝓡 3) (T.flow (-(φ p).arg)) p v = (0 : E3) := by
      have h2 := T.mfderiv_foot hpW.1 (fun _ => v)
      rw [hf0, hs0] at h2
      let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) (T.flow (-(φ p).arg)) p
      have h3 : (0 : E3) = (-0 : ℝ) • T.field (T.foot p) + D v := h2
      rw [neg_zero, zero_smul, zero_add] at h3
      exact h3.symm
    let L : E3 →L[ℝ] E3 :=
      mfderiv (𝓡 3) (𝓡 3) (T.flow (-(-(φ p).arg))) (T.flow (-(φ p).arg) p)
    have h3 : L (mfderiv (𝓡 3) (𝓡 3) (T.flow (-(φ p).arg)) p v) = v :=
      mfderiv_flow_neg T.isFlow (-(φ p).arg) p v
    rw [hflow, map_zero] at h3
    exact h3.symm
  have hb : Bijective (fderiv ℝ (F ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p)) := by
    have he : ∀ v : E3, (show E3 from mfderiv (𝓡 3) (𝓡 3) F p v) =
        fderiv ℝ (F ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p) v := fun v => by
      rw [hFd.mfderiv]; simp [writtenInExtChartAt, Function.comp_def]; rfl
    have hinj : Injective (fderiv ℝ (F ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p)) :=
      (injective_iff_map_eq_zero _).2 fun v hv => hzero v ((he v).trans hv)
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (F ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p)).toLinearMap)).1
        hinj⟩
  obtain ⟨e, hpe, hsub, hev, he, hei⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hW hpW hFs hb
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn he hei, hpe, ?_, fun y hy => ?_⟩
  · rw [hev p hpe]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [hFdef, hc0, hg0]
  · obtain ⟨-, hyU, h2, h3, h4⟩ := (hsub hy).1
    refine ⟨hyU, h2, h3, h4, (h1 y (hsub hy).1).1, ?_, ?_, ?_⟩ <;> rw [hev y hy] <;> simp [hFdef]

end Canon.Sutured

end
