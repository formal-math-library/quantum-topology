import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.Export.Skein.CurveInDisc
import Canon.Lemmas.Export.Skein.StateSumValue

/-!
# Space over the open half-plane

The map `(x, y, z) ↦ (exp x, y)` from space to the closed half-plane is fibred: the identity of
space is a fibre chart over the logarithmic chart of the open half-plane, onto the whole plane.
Every circle of a diagram without crossings on the half-plane bounds a smooth disc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram

/-- The coordinates of space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of the plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The positive orientation of space. -/
abbrev spaceOrientation : Manifold.Orientation (𝓡 3) Space :=
  Manifold.Orientation.euclidean 3

/-- The closed half-plane is Hausdorff. -/
theorem t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The logarithm of the first coordinate, as a map of the open half-plane onto the plane. -/
def logPlane : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[Real.log (x 0), x 1]
  invFun v := !₂[Real.exp (v 0), v 1]
  source := {x | 0 < x 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := by simpa using Real.exp_pos (v 0)
  left_inv' x hx := by
    ext i
    fin_cases i
    · simpa using Real.exp_log hx
    · simp
  right_inv' v _ := by
    ext i
    fin_cases i <;> simp
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.comp (PiLp.continuous_toLp 2 _).continuousOn ?_ (mapsTo_univ _ _)
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact ContinuousOn.log (by fun_prop) fun x hx => ne_of_gt hx
    · exact (PiLp.continuous_apply 2 _ 1).continuousOn
  continuousOn_invFun := Continuous.continuousOn (by fun_prop)

/-- The chart `(x, y) ↦ (log x, y)` of the half-plane, onto the plane. -/
def logChart : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
  halfPlaneChart logPlane subset_rfl

/-- The vertical projection of space onto the open half-plane, `(x, y, z) ↦ (exp x, y)`. -/
def proj (q : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 :=
  ⟨!₂[Real.exp (q 0), q 1], by simpa using (Real.exp_pos (q 0)).le⟩

/-- The image of the logarithmic chart is the whole plane. -/
theorem logChart_target : logChart.target = univ := rfl

/-- The inverse of the logarithmic chart. -/
theorem logChart_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (logChart.symm v).1 = !₂[Real.exp (v 0), v 1] := by
  show (𝓡∂ 2) ((𝓡∂ 2).symm (logPlane.symm v)) = _
  rw [(𝓡∂ 2).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show 0 < logPlane.symm v 0 from logPlane.map_target (mem_univ v)))]
  rfl

/-- The shadow of a point read in the logarithmic chart. -/
theorem logChart_proj (q : EuclideanSpace ℝ (Fin 3)) : logChart (proj q) = !₂[q 0, q 1] := by
  show logPlane (proj q).1 = _
  ext i
  fin_cases i <;> simp [logPlane, proj]

/-- Every shadow lies in the domain of the logarithmic chart. -/
theorem proj_mem_source (q : EuclideanSpace ℝ (Fin 3)) : proj q ∈ logChart.source := by
  show 0 < (proj q).1 0
  simpa [proj] using Real.exp_pos (q 0)

/-- The logarithmic chart is smooth. -/
theorem isSmoothChart_logChart : IsSmoothChart (𝓡 2) logChart := by
  refine isSmoothChart_halfPlaneChart _ _ ?_ ?_
  · refine contDiffOn_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => Real.log (x 0)) _
      exact ContDiffOn.log (by fun_prop) fun x hx => ne_of_gt hx
    · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) _
      exact ContDiff.contDiffOn (by fun_prop)
  · refine contDiffOn_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (x 0)) _
      exact ContDiff.contDiffOn (by fun_prop)
    · show ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) _
      exact ContDiff.contDiffOn (by fun_prop)

/-- The identity of space is a fibre chart of the projection over the logarithmic chart. -/
theorem isFibreChart_id :
    IsFibreChart (Manifold.Orientation.euclidean 3) proj logChart id where
  target_eq := logChart_target
  contMDiff := contMDiff_id
  preserves := Manifold.Orientation.Preserves.id _
  injective := Function.injective_id
  isInteriorPoint q := BoundarylessManifold.isInteriorPoint
  proj q := by
    refine Subtype.ext ?_
    rw [logChart_symm_apply]
    simp [proj]
  mem_range x _ _ := ⟨x, rfl⟩

/-- The projection is fibred. -/
theorem isFibred_proj : IsFibred (Manifold.Orientation.euclidean 3) proj := fun x _ =>
  ⟨logChart, id, isFibreChart_id, proj_mem_source x⟩

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 3) (𝓡∂ 2) ∞ proj := by
  have h : ContMDiff (𝓡 3) (𝓡 2) ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) := contMDiff_iff_contDiff.2
        (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have h' := (contMDiffOn_univ.1 (logChart_target ▸ isSmoothChart_logChart.2)).comp h
  refine h'.congr fun q => ?_
  exact isFibreChart_id.proj q

/-- The projection is smoothly fibred. -/
theorem isSmoothlyFibred_proj : IsSmoothlyFibred (Manifold.Orientation.euclidean 3) proj := by
  refine ⟨isFibred_proj, fun e ψ h => ⟨?_, ?_⟩⟩
  · have hsrc : e.source ⊆ logChart.source := fun y hy => by
      rw [← e.left_inv hy, ← shadow_planeLift_add_heightLift (e y) 0, ← h.proj]
      exact proj_mem_source _
    let σ : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 3) :=
      fun y => !₂[logChart y 0, logChart y 1, 0]
    have hσ : ContMDiffOn (𝓡∂ 2) (𝓡 3) ∞ σ logChart.source := by
      have h3 : ContMDiff (𝓡 2) (𝓡 3) ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
          (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) := contMDiff_iff_contDiff.2
        (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop)
      exact h3.comp_contMDiffOn isSmoothChart_logChart.1
    have hpσ : ∀ y ∈ logChart.source, proj (σ y) = y := fun y hy => by
      refine logChart.injOn (proj_mem_source _) hy ?_
      rw [logChart_proj]
      ext i
      fin_cases i <;> simp [σ]
    have hr : ∀ y ∈ e.source, σ y ∈ range ψ := fun y hy =>
      h.mem_range _ BoundarylessManifold.isInteriorPoint (by rwa [hpσ y (hsrc hy)])
    intro y hy
    have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => fibreInv ψ (σ y)) y :=
      (h.contMDiffAt_fibreInv (hr y hy)).comp y
        (hσ.contMDiffAt (logChart.open_source.mem_nhds (hsrc hy)))
    refine ((Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y h2).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    show e z = Reidemeister.shadowL (fibreInv ψ (σ z))
    rw [← h.chart_proj_fibreInv (hr z hz), hpσ z (hsrc hz)]
  · exact (h.contMDiff_symm contMDiff_proj).contMDiffOn

/-- A smooth closed curve in the open half-plane bounds a smooth disc. -/
theorem boundsSmoothDisk_of_subset_source [T2Space (EuclideanHalfSpace 2)]
    {C : Set (EuclideanHalfSpace 2)} (hC : Surface.IsSmoothSimpleClosedCurve C) :
    Surface.BoundsSmoothDisk C := by
  obtain ⟨γ, hγ, hper, himm, hsimple, hint, rfl⟩ := hC
  have hsrc : ∀ t, γ t ∈ logChart.source := fun t => by
    have h0 := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint t)
    rw [isBoundaryPoint_halfSpace_iff] at h0
    exact lt_of_le_of_ne (γ t).2 fun h => h0 h.symm
  have hcont : Continuous fun t => logChart (γ t) :=
    logChart.continuousOn.comp_continuous hγ.continuous hsrc
  obtain ⟨K, hK⟩ := (isCompact_Icc.image hcont).isBounded.exists_norm_le (s := (fun t =>
    logChart (γ t)) '' Icc (0 : ℝ) 1)
  have hper' : Function.Periodic γ 1 := hper
  have hb : ∀ t, ‖logChart (γ t)‖ ≤ max K 1 := fun t => by
    obtain ⟨u, hu, hut⟩ := hper'.exists_mem_Ico₀ one_pos t
    rw [hut]
    exact (hK _ ⟨u, Ico_subset_Icc_self hu, rfl⟩).trans (le_max_left _ _)
  have hR : (0 : ℝ) < max K 1 := lt_max_of_lt_right one_pos
  have he := isSmoothChart_logChart.transLinear
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (max K 1)⁻¹ (inv_ne_zero hR.ne')) :
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  refine boundsSmoothDisk_range_of_subset_disc he ?_ hγ hper himm hsimple ?_
  · intro v _
    simp [logChart_target]
  · rintro _ ⟨t, rfl⟩
    refine ⟨(max K 1)⁻¹ • logChart (γ t), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR, mul_one]
      exact hb t
    · exact (OpenPartialHomeomorph.left_inv _ (by simpa using hsrc t))

/-- A component of a diagram without crossings on the half-plane bounds a smooth disc. -/
theorem boundsSmoothDisk_component [T2Space (EuclideanHalfSpace 2)]
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))} (hD : D.crossings = ∅)
    {y : EuclideanHalfSpace 2} (hy : y ∈ D.carrier) :
    Surface.BoundsSmoothDisk (connectedComponentIn D.carrier y) :=
  boundsSmoothDisk_of_subset_source (isSmoothSimpleClosedCurve_connectedComponentIn hD hy)

end Export.BracketWitness
