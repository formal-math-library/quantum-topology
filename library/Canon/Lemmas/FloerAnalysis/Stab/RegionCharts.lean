/-
Plane charts inside a region of a Riemann surface, and moving points inside a region.
-/
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Charts and motions inside a region

Every point of a Riemann surface has, in each of its neighbourhoods, an orientation preserving
coordinate whose image is the whole plane.  Pushing along such coordinates shows that any point of
a connected open set is moved to any other by an orientation preserving diffeomorphism of the
surface that fixes the points outside the set.

## Main results

* `FloerAnalysis.Stab.exists_planeParametrisation`: the coordinate, as a parametrisation.
* `FloerAnalysis.Stab.exists_diffeomorph_moving`: the motion of a point.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Stab

/-- The radial map of the plane onto a disc preserves orientation. -/
theorem det_fderiv_univBall_pos {c : ℂ} {r : ℝ} (hr : 0 < r) (u : ℂ) :
    0 < (fderiv ℝ (OpenPartialHomeomorph.univBall c r) u).det := by
  set φ := OpenPartialHomeomorph.univBall c r with hφdef
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univBall
  have hmem : ∀ w, φ w ∈ ball c r := fun w =>
    OpenPartialHomeomorph.univBall_target c hr ▸ φ.map_source (by simp [φ])
  have hne : ∀ w, (fderiv ℝ φ w).det ≠ 0 := fun w h => by
    have hd : DifferentiableAt ℝ φ.symm (φ w) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).differentiableOn
        (by simp)).differentiableAt (isOpen_ball.mem_nhds (hmem w))
    have h1 := fderiv_comp w hd (hφ.differentiable (by simp) w)
    rw [show φ.symm ∘ φ = id from funext fun v => φ.left_inv (by simp [φ]), fderiv_id] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [det_comp_clm, h, mul_zero] at h2
    simp [ContinuousLinearMap.det] at h2
  have h0 : HasFDerivAt φ (r • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hn : HasFDerivAt (fun x : ℂ => 1 + ‖x‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
      simpa using ((hasFDerivAt_id (0 : ℂ)).norm_sq.const_add 1)
    have hs : HasFDerivAt (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) (0 : ℂ →L[ℝ] ℝ) 0 := by
      simpa [Function.comp_def] using
        ((hasDerivAt_inv (x := √(1 + ‖(0 : ℂ)‖ ^ 2))
          (by simp)).comp_hasFDerivAt (0 : ℂ) (hn.sqrt (by simp)))
    have h := ((hs.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).const_smul r).add_const c
    refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [φ, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hr]
  have hc : Continuous fun w => (fderiv ℝ φ w).det :=
    ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv (by simp))
  by_contra! hle
  obtain ⟨w, hw⟩ := intermediate_value_univ u 0 hc ⟨hle, by
    show 0 ≤ (fderiv ℝ φ 0).det
    rw [h0.fderiv]
    simp [ContinuousLinearMap.det, sq_nonneg]⟩
  exact hne w hw

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Every neighbourhood of a point holds an orientation preserving parametrisation by the whole
plane that sends `0` to the point. -/
theorem exists_planeParametrisation {p : S} {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph ℂ S, e.source = univ ∧ e 0 = p ∧ e.target ⊆ W ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      (∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det) ∧
      ∀ x ∈ e.target, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm x : ℂ →L[ℝ] ℂ).det := by
  set κ := chartAt ℂ p
  have hp : p ∈ κ.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (κ.open_target.mem_nhds (κ.map_source hp))
    ((κ.continuousAt_symm (κ.map_source hp)).preimage_mem_nhds (t := W) (by rwa [κ.left_inv hp])))
  set φ := OpenPartialHomeomorph.univBall (κ p) r with hφ
  have hmem : ∀ z, φ z ∈ κ.target ∩ κ.symm ⁻¹' W := fun z => hsub
    (OpenPartialHomeomorph.univBall_target (κ p) hr ▸ φ.map_source (by simp [φ]))
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (κ.symm ∘ φ) := contMDiffOn_univ.1
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).comp
      (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff.contMDiffOn
      fun z _ => (hmem z).1)
  have hd : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (κ.symm ∘ φ) z : ℂ →L[ℝ] ℂ).det := fun z => by
    rw [det_mfderiv_comp (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) (hmem z).1)
      (((OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).differentiable
        (by simp) z).mdifferentiableAt), mfderiv_eq_fderiv]
    exact mul_pos (det_mfderiv_chartAt_symm_pos (hmem z).1) (det_fderiv_univBall_pos hr z)
  obtain ⟨e, hsrc, hcoe, hsymm, hdsymm⟩ := exists_openPartialHomeomorph_of_det_pos isOpen_univ
    hs.contMDiffOn
    (fun a _ b _ h => φ.injOn (by simp [φ]) (by simp [φ])
      (κ.symm.injOn (hmem a).1 (hmem b).1 h)) fun z _ => hd z
  refine ⟨e, hsrc, ?_, fun x hx => ?_, by rwa [hcoe], hsymm, by rwa [hcoe], hdsymm⟩
  · rw [hcoe]
    simp [φ, κ.left_inv hp]
  · rw [← e.right_inv hx, hcoe]
    exact (hmem _).2

/-- A point is moved to every point near it by an orientation preserving diffeomorphism with
support in a given neighbourhood. -/
theorem eventually_exists_diffeomorph_moving {a : S} {W : Set S} (hW : W ∈ 𝓝 a) :
    ∀ᶠ b in 𝓝 a, ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m x : ℂ →L[ℝ] ℂ).det) ∧ m a = b ∧ ∀ x ∉ W, m x = x := by
  obtain ⟨e, hsrc, he0, htgt, hes, -, hed, -⟩ := exists_planeParametrisation hW
  obtain ⟨ε, T, hε, hT, hT', hTid, hTtr, hT0⟩ :=
    BumpTranslation.exists_family (0 : ℂ) (r := 1) one_pos
  have hdisc : BP.IsDisc e univ :=
    ⟨isOpen_univ, hes.contMDiffOn, hsrc ▸ e.injOn, fun z _ => hed z⟩
  have hnear : e '' ball 0 ε ∈ 𝓝 a :=
    he0 ▸ (e.isOpen_image_of_subset_source isOpen_ball (hsrc ▸ subset_univ _)).mem_nhds
      (mem_image_of_mem e (mem_ball_self hε))
  filter_upwards [hnear] with b hb
  obtain ⟨v, hv, rfl⟩ := hb
  have hΘ : Manifold.IsSupportedFamily univ fun (t : ℝ) y => T (t • v) y :=
    ⟨hT.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd),
      fun y => by simp [hT0],
      ⟨fun t y => (T (t • v)).symm y,
        hT'.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd),
        fun t y => ⟨(T (t • v)).symm_apply_apply y, (T (t • v)).apply_symm_apply y⟩⟩,
      closedBall 0 (2 * 1), isCompact_closedBall _ _, subset_univ _,
      fun t y hy => hTid _ _ fun h => hy (ball_subset_closedBall h)⟩
  obtain ⟨m, hmd, hm, hmfix⟩ := BP.exists_diffeomorph_of_supportedFamily hdisc subset_rfl hΘ
  refine ⟨m, hmd, ?_, fun x hx => hmfix x ?_⟩
  · rw [← he0, hm 0 (mem_univ _)]
    congr 1
    rw [one_smul, hTtr v (mem_ball_zero_iff.1 hv).le 0 (mem_closedBall_self zero_le_one), zero_add]
  · rintro ⟨z, -, rfl⟩
    exact hx (htgt (e.map_source (hsrc ▸ mem_univ z)))

/-- **Moving a point inside a region.**  Any point of a connected open set is moved to any other
by an orientation preserving diffeomorphism of the surface which fixes the points outside. -/
theorem exists_diffeomorph_moving {W : Set S} (hWo : IsOpen W)
    (hW : IsPreconnected W) {a b : S} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m x : ℂ →L[ℝ] ℂ).det) ∧ m a = b ∧ ∀ x ∉ W, m x = x := by
  refine hW.induction₂' (fun x y => ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
    (∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m z : ℂ →L[ℝ] ℂ).det) ∧ m x = y ∧ ∀ z ∉ W, m z = z)
    (fun x hx => ?_) ?_ ha hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_exists_diffeomorph_moving (hWo.mem_nhds hx))] with y hy
    obtain ⟨m, hmd, hm, hmW⟩ := hy
    refine ⟨⟨m, hmd, hm, hmW⟩, m.symm, fun z => ?_, hm ▸ m.symm_apply_apply x,
      fun z hz => by rw [← congrArg m.symm (hmW z hz), m.symm_apply_apply]⟩
    have h := det_mfderiv_pos_of_leftInverse (g := m.symm) (f := m) (x := m.symm z)
      (m.symm.contMDiff.mdifferentiable (by simp) _) (m.contMDiff.mdifferentiable (by simp) _)
      (Eventually.of_forall m.symm_apply_apply) (hmd _)
    rwa [m.apply_symm_apply] at h
  · rintro x y z - - - ⟨m, hmd, hm, hmW⟩ ⟨n, hnd, hn, hnW⟩
    refine ⟨m.trans n, fun w => ?_, by show n (m x) = z; rw [hm, hn],
      fun w hw => by show n (m w) = w; rw [hmW w hw, hnW w hw]⟩
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (n ∘ m) w : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (n.contMDiff.mdifferentiable (by simp) _)
      (m.contMDiff.mdifferentiable (by simp) _)]
    exact mul_pos (hnd _) (hmd _)

end FloerAnalysis.Stab
