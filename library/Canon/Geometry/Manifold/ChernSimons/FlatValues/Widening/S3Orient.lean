import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McField

open scoped Manifold ContDiff
open ThreeSphere

namespace ChernSimons.FlatValuesS3

/-- `J y` after the coordinate change from the chart at `x` to the chart at `y` is the
derivative of `G x` (the inverse of the chart at `x` followed by the inclusion). -/
theorem J_comp_tangentCoordChange (x y : S3) (hy : y ∈ (chartAt E3 x).source) :
    (J y).comp (tangentCoordChange (𝓡 3) x y y) = fderiv ℝ (G x) (extChartAt (𝓡 3) x y) := by
  have hyx : y ∈ (extChartAt (𝓡 3) x).source := by rwa [extChartAt_source]
  have hyy : y ∈ (extChartAt (𝓡 3) y).source := mem_extChartAt_source y
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := x) (y := y) (z := y)
    ⟨hyx, hyy⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hT
  have hpt : (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x y) =
      extChartAt (𝓡 3) y y := by
    simp only [Function.comp_apply, (extChartAt (𝓡 3) x).left_inv hyx]
  have hGy : HasFDerivAt (G y) (J y)
      ((extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x y)) := by
    rw [hpt, J_eq]
    exact (((G_contDiff y).differentiable (by simp)) _).hasFDerivAt
  have hc := hGy.comp (extChartAt (𝓡 3) x y) hT
  have hev : (G y ∘ (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm)) =ᶠ[nhds
      (extChartAt (𝓡 3) x y)] G x := by
    have hcont : ContinuousAt (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x y) :=
      continuousAt_extChartAt_symm'' ((extChartAt (𝓡 3) x).map_source hyx)
    have hopen : (chartAt E3 y).source ∈ nhds ((extChartAt (𝓡 3) x).symm
        (extChartAt (𝓡 3) x y)) := by
      rw [(extChartAt (𝓡 3) x).left_inv hyx]
      exact (chartAt E3 y).open_source.mem_nhds (mem_chart_source E3 y)
    filter_upwards [hcont.preimage_mem_nhds hopen] with w hw
    simp only [Function.comp_apply]
    exact G_chart y _ hw
  exact (hc.congr_of_eventuallyEq hev.symm).fderiv.symm

/-- The standard basis of the model space `E3`. -/
noncomputable def e3Basis : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The orientation of `S³` as an `HQFT.ManifoldOrientation`: the sign at `y` is that of
`det (y, J y e₁, J y e₂, J y e₃)` in `ℝ⁴` (position vector first; agreement with
`ThreeSphere.orientation` not proved). -/
noncomputable def s3Orientation : HQFT.ManifoldOrientation (𝓡 3) S3 where
  sign y := if 0 < form (y : E4) (J y) e3Basis then 1 else -1
  eventually_coherent x := by
    set g : E3 → ℝ := fun w ↦ eta x w e3Basis with hg
    have hgc : Continuous g := continuous_eta x e3Basis
    have hgx : g (extChartAt (𝓡 3) x x) = form (x : E4) (J x) e3Basis := by
      rw [hg, form_J_eq]
    have hc0 : form (x : E4) (J x) e3Basis ≠ 0 := form_basis_ne_zero x e3Basis
    have hcont : ContinuousAt (fun y : S3 ↦ g (extChartAt (𝓡 3) x y) *
        form (x : E4) (J x) e3Basis) x :=
      ((hgc.continuousAt).comp (continuousAt_extChartAt x)).mul continuousAt_const
    have hev : ∀ᶠ y in nhds x, 0 < g (extChartAt (𝓡 3) x y) * form (x : E4) (J x) e3Basis := by
      refine hcont.eventually_mem (Ioi_mem_nhds ?_)
      simp only [hgx]
      exact mul_self_pos.2 hc0
    have hsrc : ∀ᶠ y in nhds x, y ∈ (chartAt E3 x).source :=
      (chartAt E3 x).open_source.mem_nhds (mem_chart_source E3 x)
    filter_upwards [hev, hsrc] with y hy hys
    have hkey : g (extChartAt (𝓡 3) x y) =
        form (y : E4) (J y) e3Basis * LinearMap.det
          (tangentCoordChange (𝓡 3) x y y : E3 →ₗ[ℝ] E3) := by
      have h1 : g (extChartAt (𝓡 3) x y) =
          form (y : E4) (J y) (fun i ↦ tangentCoordChange (𝓡 3) x y y (e3Basis i)) := by
        rw [hg]
        simp only [eta, form_apply]
        rw [← J_comp_tangentCoordChange x y hys, G_chart x y hys]
        rfl
      rw [h1, form_eq_mul _ e3Basis]
      congr 1
      have := e3Basis.det_comp (tangentCoordChange (𝓡 3) x y y : E3 →ₗ[ℝ] E3) e3Basis
      rw [Module.Basis.det_self, mul_one] at this
      exact this
    have hcy : form (y : E4) (J y) e3Basis ≠ 0 := form_basis_ne_zero y e3Basis
    rw [hkey] at hy
    generalize form (y : E4) (J y) e3Basis = fy at hy hcy ⊢
    generalize form (x : E4) (J x) e3Basis = fx at hy hc0 ⊢
    generalize LinearMap.det (tangentCoordChange (𝓡 3) x y y : E3 →ₗ[ℝ] E3) = d at hy ⊢
    have h' : 0 < (fy * fx) * d := by
      rw [show fy * fx * d = fy * d * fx by ring]
      exact hy
    rcases lt_or_gt_of_ne hc0 with hfx | hfx <;> rcases lt_or_gt_of_ne hcy with hfy | hfy
    · have hd := pos_of_mul_pos_right h' (mul_pos_of_neg_of_neg hfy hfx).le
      rw [if_neg (not_lt.2 hfx.le), if_neg (not_lt.2 hfy.le)]
      push_cast
      linarith
    · have hd := neg_of_mul_pos_right h' (mul_neg_of_pos_of_neg hfy hfx).le
      rw [if_neg (not_lt.2 hfx.le), if_pos hfy]
      push_cast
      linarith
    · have hd := neg_of_mul_pos_right h' (mul_neg_of_neg_of_pos hfy hfx).le
      rw [if_pos hfx, if_neg (not_lt.2 hfy.le)]
      push_cast
      linarith
    · have hd := pos_of_mul_pos_right h' (mul_pos hfy hfx).le
      rw [if_pos hfx, if_pos hfy]
      push_cast
      linarith

end ChernSimons.FlatValuesS3
