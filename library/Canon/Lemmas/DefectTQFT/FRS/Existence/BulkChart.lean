/-
The chart of a surface at a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkCoordinates
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# The chart at a bulk insertion

The coordinates at a bulk insertion, read in the surface, are a positive drawing map, for one
choice of the side; its derivative along the second axis at the origin points along the germ, and
it carries open squares to open sets.

## Main results

* `DefectTQFT.FRS.BulkPiece.exists_positive_coords`, `DefectTQFT.FRS.BulkPiece.mfderiv_chart_up`,
  `DefectTQFT.FRS.BulkPiece.isOpen_chart_image`.
-/

open Set Metric Filter
open scoped ContDiff Manifold Topology Real

noncomputable section

namespace DefectTQFT.FRS.BulkPiece

open Net (Plane dir Disc)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {E : Disc X} {r τ : ℝ}

/-- The point of the surface with the coordinates `z`. -/
def chartMap (E : Disc X) (r τ s : ℝ) (z : Plane) : X :=
  E.coord.symm (coordMap E.centre r τ s z)

/-- **A positive chart.** -/
theorem exists_positive_coords (o : Manifold.Orientation (𝓡∂ 2) X) (hr : 0 < r)
    (hlt : 3 * r < E.radius) (hoff : E.radius < E.centre 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ IsDrawingMap (chartMap E r τ s) box ∧
      ∀ z ∈ box, ∀ u v : Plane, 0 < area u v →
        IsPositivePair o (chartMap E r τ s z) (drawDeriv (chartMap E r τ s) box z u)
          (drawDeriv (chartMap E r τ s) box z v) := by
  have hball : MapsTo (fun z : Plane => z) (closedBall E.centre (3 * r))
      (E.chart.extend (𝓡∂ 2)).target := fun z hz => by
    have hd : dist z E.centre ≤ E.radius := (mem_closedBall.1 hz).trans hlt.le
    refine E.subset_target ⟨mem_closedBall.2 hd, ?_⟩
    have h := (PiLp.dist_apply_le (p := 2) z E.centre 0).trans hd
    rw [Real.dist_eq] at h
    show 0 ≤ z 0
    linarith [(abs_le.1 h).1]
  have hne : (interior (closedBall E.centre (3 * r))).Nonempty :=
    ⟨E.centre, mem_interior.2 ⟨ball E.centre (3 * r), ball_subset_closedBall, isOpen_ball,
      mem_ball_self (by positivity)⟩⟩
  have hD₀ : IsDrawingMap (id ∘ E.coord.symm ∘ fun z : Plane => z)
      (closedBall E.centre (3 * r)) :=
    isDrawingMap_chart E.chart_mem (convex_closedBall _ _) hne contDiff_id
      Function.injective_id.injOn
      (fun z _ => by rw [fderiv_id]; exact Function.injective_id) hball contMDiff_id
      Function.injective_id
      fun z _ => by rw [mfderiv_id]; exact Function.injective_id
  obtain ⟨s, hs, hsign⟩ := hD₀.exists_sign o
  have hmaps : MapsTo (coordMap E.centre r τ s) box (closedBall E.centre (3 * r)) := fun z hz =>
    mem_closedBall.2 (dist_coordMap_lt hr hs hz).le
  have hD : IsDrawingMap (chartMap E r τ s) box :=
    isDrawingMap_chart E.chart_mem convex_box nonempty_interior_box contDiff_coordMap
      (injOn_coordMap hr hs) (fun z hz => injective_fderiv_coordMap hr hs hz)
      (fun z hz => hball (hmaps hz)) contMDiff_id Function.injective_id
      fun z _ => by rw [mfderiv_id]; exact Function.injective_id
  refine ⟨s, hs, hD, fun z hz u v huv => ?_⟩
  have hd : drawDeriv (chartMap E r τ s) box z =
      (drawDeriv (id ∘ E.coord.symm ∘ fun z : Plane => z) (closedBall E.centre (3 * r))
        (coordMap E.centre r τ s z)).comp (fderiv ℝ (coordMap E.centre r τ s) z) :=
    (((hD₀.hasMFDerivWithinAt (hmaps hz)).comp z
      (((contDiff_coordMap).differentiable (by simp) z).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        (s := box)) hmaps).mfderivWithin
      (hD.uniqueDiffOn z hz).uniqueMDiffWithinAt)
  obtain ⟨J, hJ, hA⟩ := exists_area_fderiv (c := E.centre) (τ := τ) (s := s) hr hz
  rw [hd]
  refine (hsign _ (hmaps hz) _ _).2 ?_
  erw [hA u v]
  rw [← mul_assoc, ← mul_assoc, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num,
    one_mul]
  exact mul_pos hJ huv

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **The second axis at the origin points along the germ.** -/
theorem mfderiv_chart_up {s : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hlt : 3 * r < E.radius)
    (hoff : E.radius < E.centre 0)
    (hchart : E.chart.extend (𝓡∂ 2) =ᶠ[𝓝 E.centrePt]
      (chartAt (EuclideanHalfSpace 2) E.centrePt).extend (𝓡∂ 2))
    (hD : IsDrawingMap (chartMap E r τ s) box) :
    drawDeriv (chartMap E r τ s) box 0 !₂[0, 1] = (r / 4) • dir τ := by
  have h0 : (0 : Plane) ∈ openBox := by norm_num [openBox]
  have hn := box_mem_nhds h0
  have hpt : chartMap E r τ s 0 = E.centrePt := by rw [chartMap, coordMap_origin]; rfl
  have hd : MDifferentiableAt 𝓘(ℝ, Plane) (𝓡∂ 2) (chartMap E r τ s) 0 :=
    ((hD.smooth 0 (openBox_subset h0)).contMDiffAt hn).mdifferentiableAt (by simp)
  have hev : (writtenInExtChartAt 𝓘(ℝ, Plane) (𝓡∂ 2) 0 (chartMap E r τ s)) =ᶠ[𝓝 0]
      coordMap E.centre r τ s := by
    filter_upwards [hn, (hpt ▸ hd.continuousAt.tendsto).eventually hchart] with z hz hze
    rw [writtenInExtChartAt]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, hpt]
    show (chartAt (EuclideanHalfSpace 2) E.centrePt).extend (𝓡∂ 2) _ = _
    rw [← hze]
    exact (coord_symm_mem (τ := τ) hs hr hlt hoff hz).2
  unfold drawDeriv
  rw [mfderivWithin_of_mem_nhds hn, hd.mfderiv]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ]
  erw [hev.fderiv_eq]
  have hP : HasDerivAt (fun t : ℝ => coordMap E.centre r τ s (t • !₂[0, 1]))
      ((r / 4) • dir τ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r * Real.sin (t / 4)) (r / 4) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).div_const 4).sin.const_mul r).congr_deriv (by simp; ring)
    have h2 := ((h1.smul_const (dir τ)).const_add E.centre)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [coordMap]
  have hl : HasDerivAt (fun t : ℝ => t • (!₂[0, 1] : Plane)) !₂[0, 1] 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, 1] : Plane)
  have hc := ((contDiff_coordMap (c := E.centre) (r := r) (τ := τ) (s := s)).differentiable
    (by simp) ((0 : ℝ) • (!₂[0, 1] : Plane))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  rw [zero_smul] at hc
  exact hc.unique hP

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **Images of open squares are open.** -/
theorem isOpen_chart_image {s : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hlt : 3 * r < E.radius)
    (hoff : E.radius < E.centre 0) {o u v : Plane} (huv : area u v ≠ 0)
    (hmaps : MapsTo (affineSquare o u v) RibbonGraphB.unitSquare box) :
    IsOpen ((chartMap E r τ s ∘ affineSquare o u v) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  set g := coordMap E.centre r τ s ∘ affineSquare o u v with hg
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ RibbonGraphB.unitSquare :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hgd : ContDiff ℝ ∞ g := contDiff_coordMap.comp (contDiff_affineSquare o u v)
  have hgo : IsOpen (g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    have hstrict := (hgd.contDiffAt (x := q)).hasStrictFDerivAt (by simp)
    have hinj : Function.Injective (fderiv ℝ g q) := by
      rw [hg, fderiv_comp q ((contDiff_coordMap).differentiable (by simp) _)
        ((contDiff_affineSquare o u v).differentiable (by simp) _)]
      refine (injective_fderiv_coordMap hr hs (hmaps (hsub hq))).comp ?_
      intro w w' e
      erw [fderiv_affineSquare, fderiv_affineSquare] at e
      exact affineSquare_injective (o := o) huv (by simp only [affineSquare, add_assoc, e])
    have hsurj : Function.Surjective (fderiv ℝ g q) := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ g q).toLinearMap) ?_).1 hinj
      simp
    rw [← hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)]
    exact image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
  rw [show chartMap E r τ s ∘ affineSquare o u v = E.coord.symm ∘ g from rfl, image_comp,
    E.coord.symm_image_eq_source_inter_preimage (fun z hz => ?_)]
  · exact E.chart.continuousOn_extend.isOpen_inter_preimage E.chart.isOpen_extend_source hgo
  · obtain ⟨q, hq, rfl⟩ := hz
    exact E.subset_target (coordMap_mem hs hr hlt hoff (hmaps (hsub hq)))

end DefectTQFT.FRS.BulkPiece

end
