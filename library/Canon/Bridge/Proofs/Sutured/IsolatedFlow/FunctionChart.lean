/-
Charts of a three-manifold with two given functions as the first coordinates.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Charts with given first coordinates

Two functions with independent differentials at a point are the first two coordinates of a chart
at that point, and a function with nonzero differential is the first one.

## Main results

* `Canon.Sutured.exists_chart_two_functions`
* `Canon.Sutured.exists_chart_function`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Two functions that are smooth near a point and submersive there as a pair are
the first two coordinates of a chart of the smooth structure centred on the third axis. -/
theorem exists_chart_two_functions {f g : N → ℝ} {U : Set N} (hU : IsOpen U) {x : N} (hx : x ∈ U)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧ e.source ⊆ U ∧ e x 2 = 0 ∧
      ∀ y ∈ e.source, e y 0 = f y ∧ e y 1 = g y := by
  set c := extChartAt (𝓡 3) x with hc
  have hfx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    (hg.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fderiv ℝ (f ∘ c.symm) (c x) with hA
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fderiv ℝ (g ∘ c.symm) (c x) with hB
  have hAm : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) = A v := fun v => by
    rw [hfx.mfderiv]; simp [hA, hc, writtenInExtChartAt, Function.comp_def]; rfl
  have hBm : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) = B v := fun v => by
    rw [hgx.mfderiv]; simp [hB, hc, writtenInExtChartAt, Function.comp_def]; rfl
  -- the kernel of the pair is a line, and some coordinate does not vanish on it
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) B
  have hP : Surjective P := fun z => by
    obtain ⟨v, hv⟩ := hs z
    refine ⟨v, ?_⟩
    have h := mfderiv_pair_apply hfx hgx v
    rw [hAm v, hBm v] at h
    exact h.symm.trans hv
  have hker : finrank ℝ (LinearMap.ker P) = 1 := by
    have h := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hP, finrank_top, finrank_euclideanSpace_fin,
      Module.finrank_prod, Module.finrank_self] at h
    omega
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨k, hk⟩ : ∃ k, (w : EuclideanSpace ℝ (Fin 3)) k ≠ 0 := by
    by_contra! h
    exact hw0 (Subtype.ext (PiLp.ext fun k => h k))
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  let F : N → EuclideanSpace ℝ (Fin 3) := fun y =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![f y, g y, π (c y) - π (c x)]
  set W := U ∩ c.source with hW
  have hWo : IsOpen W := hU.inter (isOpen_extChartAt_source x)
  have hxW : x ∈ W := ⟨hx, mem_extChartAt_source x⟩
  have hπ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => π (c y) - π (c x)) W := by
    have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c W :=
      (contMDiffOn_extChartAt (x := x)).mono fun y hy => by
        rw [← extChartAt_source (I := 𝓡 3)]; exact hy.2
    exact (π.contDiff.contMDiff.comp_contMDiffOn h1).sub contMDiffOn_const
  have hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ F W := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff).comp_contMDiffOn ?_
    refine contMDiffOn_pi_space.2 fun l => ?_
    fin_cases l
    · exact hf.mono inter_subset_left
    · exact hg.mono inter_subset_left
    · exact hπ
  have hfd : DifferentiableAt ℝ (f ∘ c.symm) (c x) :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (c x)
      (by rw [hc, extChartAt_to_inv]; exact hfx)
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
          |>.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)))
  have hgd : DifferentiableAt ℝ (g ∘ c.symm) (c x) :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (c x)
      (by rw [hc, extChartAt_to_inv]; exact hgx)
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
          |>.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)))
  have hd : HasFDerivAt (F ∘ c.symm)
      (((EuclideanSpace.equiv (Fin 3) ℝ).symm :
          (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (ContinuousLinearMap.pi ![A, B, π]))
      (c x) := by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt).comp (c x) ?_
    refine hasFDerivAt_pi.2 fun l => ?_
    fin_cases l
    · exact hfd.hasFDerivAt
    · exact hgd.hasFDerivAt
    · refine (π.hasFDerivAt.sub_const (π (c x))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
      show π (c (c.symm z)) - _ = _
      rw [c.right_inv hz]
  have hb : Bijective (fderiv ℝ (F ∘ c.symm) (c x)) := by
    rw [hd.fderiv]
    have hinj : Injective (fun v => ![A v, B v, π v]) := by
      intro u v huv
      have h0 := congrFun huv 0
      have h1 := congrFun huv 1
      have h2 := congrFun huv 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      have hm : u - v ∈ LinearMap.ker P := by
        simp [P, h0, h1]
      obtain ⟨r, hr⟩ := hw ⟨_, hm⟩
      have hr' : r • (w : EuclideanSpace ℝ (Fin 3)) = u - v := congrArg Subtype.val hr
      have hπ0 : r * (w : EuclideanSpace ℝ (Fin 3)) k = 0 := by
        have := congrArg π hr'
        rwa [map_smul, map_sub, h2, sub_self] at this
      have hr0 : r = 0 := (mul_eq_zero.1 hπ0).resolve_right hk
      rw [hr0, zero_smul] at hr'
      exact sub_eq_zero.1 hr'.symm
    have hbi : Injective (((EuclideanSpace.equiv (Fin 3) ℝ).symm :
        (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (ContinuousLinearMap.pi ![A, B, π])) := by
      intro u v huv
      refine hinj ?_
      have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective huv
      funext l
      have hl := congrFun h l
      fin_cases l <;> simpa using hl
    exact ⟨hbi, (LinearMap.injective_iff_surjective
      (f := ((((EuclideanSpace.equiv (Fin 3) ℝ).symm :
        (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (ContinuousLinearMap.pi ![A, B, π])) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hbi⟩
  obtain ⟨e, hxe, hsub, hev, he, hei⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hWo hxW hF hb
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn he hei, hxe,
    fun y hy => (hsub hy).1.1, ?_, fun y hy => ?_⟩
  · rw [hev x hxe]; simp [F]
  · rw [hev y hy]; simp [F]

/-- A function with nonzero differential is the first coordinate of a chart of the smooth
structure. -/
theorem exists_chart_function {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : N}
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧ e x 1 = 0 ∧ e x 2 = 0 ∧
      ∀ y ∈ e.source, e y 0 = f y := by
  set c := extChartAt (𝓡 3) x with hc
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x with hA
  obtain ⟨v, hv0, hv⟩ : ∃ v, v ≠ 0 ∧ A v = 0 := by
    have h := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    have hle : finrank ℝ (LinearMap.range (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    rw [finrank_euclideanSpace_fin] at h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show LinearMap.ker (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ≠ ⊥ from fun hb => by
        rw [hb, finrank_bot] at h; omega)
    exact ⟨v, hv0, hv⟩
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv0 (PiLp.ext fun k => h k)
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  set g : N → ℝ := fun y => π (c y) - π (c x) with hg
  have hgs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g c.source := by
    have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c c.source :=
      (contMDiffOn_extChartAt (x := x)).mono fun y hy => by
        rw [← extChartAt_source (I := 𝓡 3)]; exact hy
    exact (π.contDiff.contMDiff.comp_contMDiffOn h1).sub contMDiffOn_const
  have hgx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    (hgs.contMDiffAt ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x))).mdifferentiableAt (by simp)
  have hgv : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) = v k := by
    rw [Chartwise.mfderiv_eq_fderiv_chartAt hgx]
    have he : HasFDerivAt (g ∘ c.symm) π (c x) := by
      refine (π.hasFDerivAt.sub_const (π (c x))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
      show π (c (c.symm z)) - _ = _
      rw [c.right_inv hz]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) he.fderiv
  obtain ⟨e, he, hxe, -, he2, hev⟩ := exists_chart_two_functions (isOpen_extChartAt_source x)
    (mem_extChartAt_source x) hf.contMDiffOn hgs
    (surjective_mfderiv_pair ((hf x).mdifferentiableAt (by simp)) hgx hd (v := v) hv
      (fun h0 => hk (hgv.symm.trans h0)))
  refine ⟨e, he, hxe, ?_, he2, fun y hy => (hev y hy).1⟩
  rw [(hev x hxe).2]
  simp [hg]

end Canon.Sutured

end
