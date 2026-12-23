/-
The derivative of the pinch of the model of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckScale
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The derivative of the pinch

On the new piece the pinch is holomorphic.  At a point of the old piece its derivative, in the
charts of the surface and of the torus, is a quarter of that of the function read at the
puncture, and for the function of the neck it is complex linear where the cut-off is locally
constant and is of the order of `l / |ζ|²` times the length of the image in the coordinate.

## Main results

* `FloerAnalysis.Stab.torusDeriv_mul_I`: the derivative of a holomorphic map.
* `FloerAnalysis.Stab.torusDeriv_pinchMap_oldMap`: a point of the old piece.
* `FloerAnalysis.Stab.norm_torusDeriv_pinchMap_le`: the bound in the neck.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- The derivative of a holomorphic map to the torus commutes with `i`. -/
theorem torusDeriv_mul_I {π : S → AngleTorus} {q : S}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π q) (ξ : ℂ) :
    torusDeriv π q (Complex.I * ξ) = Complex.I * torusDeriv π q ξ :=
  ModuliTransport.mfderiv_real_smul_I h ξ

omit [RiemannSurface S] in
/-- A map that is the centre near a point has derivative zero there. -/
theorem torusDeriv_eq_zero {π : S → AngleTorus} {q : S} (h : π =ᶠ[𝓝 q] fun _ => torusCenter) :
    torusDeriv π q = 0 := by
  rw [torusDeriv, h.mfderiv_eq, mfderiv_const]
  rfl

variable {c : BoundaryCoordinates S 1}

/-- The pinch is holomorphic at the points of the new piece. -/
theorem mdifferentiableAt_pinchMap_of_mem (g : S → ℂ) {z : ModelSurface c}
    (hz : z ∈ (newMap c).target) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pinchMap c g) z :=
  ((((contMDiffOn_newMap c).2 z hz).contMDiffAt ((newMap c).open_target.mem_nhds hz)
    ).mdifferentiableAt (by simp)).congr_of_eventuallyEq (by
      filter_upwards [(newMap c).open_target.mem_nhds hz] with w hw
      rw [pinchMap, if_pos hw])

/-- Near a point the chart at it of the point with a given coordinate at the puncture is a quarter
of the coordinate, moved. -/
theorem exists_chart_torusCoord_symm (u₀ : ℂ) :
    ∃ k : ℂ, ∀ᶠ u in 𝓝 u₀, chartAt ℂ ((torusCoordinates.coord 0).symm u₀)
      ((torusCoordinates.coord 0).symm u) = 4⁻¹ * u + k := by
  set q := (torusCoordinates.coord 0).symm u₀ with hq
  set a : ℂ := ((torusCenter.1 : ℂ).arg : ℂ) + ((torusCenter.2 : ℂ).arg : ℂ) * Complex.I with ha
  have hform : ∀ u, (torusCoordinates.coord 0).symm u = AngleTorus.proj (4⁻¹ * u + a) := by
    intro u
    show (AngleTorus.chart torusCenter).symm ((4 : ℂ)⁻¹ * u + 0) = _
    rw [add_zero, AngleTorus.chart_symm_eq_proj]
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj q (4⁻¹ * u₀ + a)
    (by rw [← hform]; exact mem_chart_source ℂ q)
  refine ⟨a + k, ?_⟩
  filter_upwards [((continuous_const.mul continuous_id).add
    continuous_const).continuousAt.eventually hk] with u hu
  rw [hform u]
  simpa [← add_assoc, ha] using hu

/-- **The old piece.**  In the charts the derivative of the pinch at a point of the old piece is a
quarter of that of the function read at the puncture. -/
theorem torusDeriv_pinchMap_oldMap {g : S → ℂ} (hg : IsPinchFunction c g) {x : S}
    (hx : x ∈ (oldMap c).source) (ξ : ℂ) :
    torusDeriv (pinchMap c g) (oldMap c x) ξ =
      4⁻¹ * fderiv ℝ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ξ := by
  obtain ⟨k, hk⟩ := exists_chart_torusCoord_symm (g x)
  set e := chartAt ℂ x with he
  have hsrc : e.source ∩ (oldMap c).source ∈ 𝓝 x :=
    (e.open_source.inter (oldMap c).open_source).mem_nhds ⟨mem_chart_source ℂ x, hx⟩
  have hsymm : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))
  have hex : e.symm (e x) = x := e.left_inv (mem_chart_source ℂ x)
  have hgd : DifferentiableAt ℝ (g ∘ e.symm) (e x) := by
    have h1 := ((hg.contMDiffOn x hx).contMDiffAt ((oldMap c).open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
    have h2 := ((mdifferentiableAt_iff _ _).1 h1).2
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      Function.comp_id, Function.id_comp, Set.range_id] at h2
    exact differentiableWithinAt_univ.1 h2
  have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pinchMap c g) (oldMap c x) :=
    (hg.contMDiff _).mdifferentiableAt (by simp)
  have hw := hm.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Set.range_id] at hw
  have hev : (chartAt ℂ (pinchMap c g (oldMap c x)) ∘ pinchMap c g ∘
      (chartAt ℂ (oldMap c x)).symm) =ᶠ[𝓝 (chartAt ℂ (oldMap c x) (oldMap c x))]
        fun v => 4⁻¹ * g (e.symm v) + k := by
    rw [show chartAt ℂ (oldMap c x) (oldMap c x) = e x by
      rw [chartAt_oldMap c hx]
      show e ((oldMap c).symm (oldMap c x)) = e x
      rw [(oldMap c).left_inv hx]]
    filter_upwards [(hsymm.eventually (show e.source ∩ (oldMap c).source ∈ 𝓝 (e.symm (e x)) by rwa [hex]) :
        ∀ᶠ v in 𝓝 (e x), e.symm v ∈ e.source ∩ (oldMap c).source),
      (hgd.continuousAt.eventually (by rw [Function.comp_apply, hex]; exact hk) :
        ∀ᶠ v in 𝓝 (e x), chartAt ℂ ((torusCoordinates.coord 0).symm (g x))
          ((torusCoordinates.coord 0).symm ((g ∘ e.symm) v)) = 4⁻¹ * (g ∘ e.symm) v + k)]
      with v hv hv'
    have hs : (chartAt ℂ (oldMap c x)).symm v = oldMap c (e.symm v) := by
      rw [chartAt_oldMap c hx]
      rfl
    rw [Function.comp_apply, Function.comp_apply, hs, hg.pinchMap_oldMap hv.2,
      hg.pinchMap_oldMap hx]
    exact hv'
  have hw' : HasFDerivAt (chartAt ℂ (pinchMap c g (oldMap c x)) ∘ pinchMap c g ∘
      (chartAt ℂ (oldMap c x)).symm) (torusDeriv (pinchMap c g) (oldMap c x))
        (chartAt ℂ (oldMap c x) (oldMap c x)) := hasFDerivWithinAt_univ.1 hw
  have hfd := (hw'.congr_of_eventuallyEq hev.symm).fderiv
  have heq : chartAt ℂ (oldMap c x) (oldMap c x) = e x := by
    rw [chartAt_oldMap c hx]
    show e ((oldMap c).symm (oldMap c x)) = e x
    rw [(oldMap c).left_inv hx]
  have h4 : HasFDerivAt (fun v : ℂ => 4⁻¹ * (g ∘ e.symm) v + k)
      ((4⁻¹ : ℂ) • fderiv ℝ (g ∘ e.symm) (e x)) (e x) :=
    HasFDerivAt.add_const (F := ℂ) k (HasFDerivAt.const_mul hgd.hasFDerivAt _)
  rw [heq] at hfd
  have := hfd.symm.trans h4.fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L ξ) this

variable {c₀ : BoundaryCoordinates S 1} {l B r : ℝ} {β : ℂ → ℝ}

/-- **The neck.**  In the domain of the coordinate the derivative of the pinch by the function of
the neck is at most `(B + 1) l / |ζ|²` times the length of the image in the coordinate. -/
theorem norm_torusDeriv_pinchMap_le (hc : IsShrunkCoordinate c c₀ l) (hβ : IsNeckCutoff β B r)
    (hlr : 4 * l ≤ r) {x : S} (hx : x ∈ (oldMap c).source) (hx₀ : x ∈ (c₀.coord 0).source)
    (hne : c₀.coord 0 x ≠ 0) (ξ : ℂ) :
    ‖torusDeriv (pinchMap c (neckFunction c₀ β l)) (oldMap c x) ξ‖ ≤
      (B + 1) * (l / ‖c₀.coord 0 x‖ ^ 2) *
        ‖fderiv ℝ (c₀.coord 0 ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ξ‖ := by
  rw [torusDeriv_pinchMap_oldMap (hc.isPinchFunction hβ hlr) hx]
  set e := chartAt ℂ x with he
  have hex : e.symm (e x) = x := e.left_inv (mem_chart_source ℂ x)
  have hco : DifferentiableAt ℝ (c₀.coord 0 ∘ e.symm) (e x) :=
    (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (c₀.coord_mem 0) (mem_chart_source ℂ x)
      hx₀).1.restrictScalars ℝ
  have hev : neckFunction c₀ β l ∘ e.symm =ᶠ[𝓝 (e x)]
      (fun w : ℂ => (β w : ℂ) * (l / w)) ∘ (c₀.coord 0 ∘ e.symm) := by
    filter_upwards [(e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))).eventually
      ((c₀.coord 0).open_source.mem_nhds (hex.symm ▸ hx₀))] with v hv
    simp only [Function.comp_apply, neckFunction]
    exact if_pos hv
  have hG : DifferentiableAt ℝ (fun w : ℂ => (β w : ℂ) * (l / w))
      ((c₀.coord 0 ∘ e.symm) (e x)) :=
    (hβ.contDiffAt_mul_inv l (by simpa [hex] using hne)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp (e x) hG hco, norm_mul, norm_inv, RCLike.norm_ofNat]
  have h1 := ((fderiv ℝ (fun w : ℂ => (β w : ℂ) * (l / w))
    ((c₀.coord 0 ∘ e.symm) (e x))).le_opNorm (fderiv ℝ (c₀.coord 0 ∘ e.symm) (e x) ξ)).trans
      (mul_le_mul_of_nonneg_right (hβ.norm_fderiv_mul_inv_le hc.pos.le
        (by simpa [hex] using hne)) (norm_nonneg _))
  simp only [Function.comp_apply, hex, ContinuousLinearMap.comp_apply] at h1 ⊢
  have h0 : 0 ≤ (B + 1) * (l / ‖c₀.coord 0 x‖ ^ 2) *
      ‖fderiv ℝ (c₀.coord 0 ∘ e.symm) (e x) ξ‖ :=
    mul_nonneg (mul_nonneg (by linarith [hβ.nonneg]) (div_nonneg hc.pos.le (sq_nonneg _)))
      (norm_nonneg _)
  linarith [inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 4) |>.2
    (h1.trans (by linarith : _ ≤ 4 * ((B + 1) * (l / ‖c₀.coord 0 x‖ ^ 2) *
      ‖fderiv ℝ (c₀.coord 0 ∘ e.symm) (e x) ξ‖)))]

end FloerAnalysis.Stab
