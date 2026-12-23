/-
Charts at the holes of two bordered surfaces, and room for one more hole.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Presents
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Holes of a disjoint union

The charts at the holes of two bordered surfaces are charts of the disjoint union.  Next to each
hole there is room for a second one.

## Main results

* `holeChart`: the chart of the disjoint union at a hole of one of the two surfaces.
* `disjoint_holeChart`: the holes are disjoint.
* `exists_second_hole`: a further hole next to a given one.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

/-- A holomorphic chart is a chart of the Riemann surface. -/
theorem mem_maximalAtlas_of_mdifferentiableOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {χ : OpenPartialHomeomorph X ℂ}
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) χ χ.source) : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
  χ.mem_maximalAtlas_of_contMDiffOn
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn χ.open_source h)
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn χ.open_target
      (StableMappingClass.Moduli.mdifferentiableOn_symm_of_holomorphic h))

/-- The inclusion of a closed disc in a chart, from the centre of the disc: it stays in one
component. -/
theorem symm_mem_connectedComponent {X : Type*} [TopologicalSpace X] {χ : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r : ℝ} (h : Metric.closedBall c r ⊆ χ.target) {z : ℂ} (hz : z ∈ Metric.closedBall c r)
    {w : ℂ} (hw : w ∈ Metric.closedBall c r) :
    χ.symm z ∈ connectedComponent (χ.symm w) :=
  (((convex_closedBall c r).isPreconnected.image _
    (χ.continuousOn_symm.mono h)).subset_connectedComponent (mem_image_of_mem _ hw))
      (mem_image_of_mem _ hz)

variable (S T) in
/-- The chart of the disjoint union at a hole of `S` or of `T`. -/
def holeChart (i : Fin S.holes ⊕ Fin T.holes) : OpenPartialHomeomorph (S.carrier ⊕ T.carrier) ℂ :=
  Sum.elim (fun i => (S.coords.coord i).lift_openEmbedding .inl)
    (fun i => (T.coords.coord i).lift_openEmbedding .inr) i

/-- The centre of a hole lies in the domain of its chart. -/
theorem centre_mem_source (i : Fin S.holes ⊕ Fin T.holes) :
    centre S T i ∈ (holeChart S T i).source := by
  rcases i with i | i
  · exact mem_image_of_mem _ (S.coords.point_mem i)
  · exact mem_image_of_mem _ (T.coords.point_mem i)

/-- The chart at a hole vanishes at its centre. -/
theorem holeChart_centre (i : Fin S.holes ⊕ Fin T.holes) : holeChart S T i (centre S T i) = 0 := by
  rcases i with i | i
  · exact (OpenPartialHomeomorph.lift_openEmbedding_apply _ .inl).trans (S.coords.coord_point i)
  · exact (OpenPartialHomeomorph.lift_openEmbedding_apply _ .inr).trans (T.coords.coord_point i)

/-- The closed unit disc lies in the image of the chart at a hole. -/
theorem closedBall_subset_target (i : Fin S.holes ⊕ Fin T.holes) :
    Metric.closedBall 0 1 ⊆ (holeChart S T i).target := by
  rcases i with i | i
  · exact S.coords.closedBall_subset i
  · exact T.coords.closedBall_subset i

/-- The inverse of the chart at a hole parametrises the boundary circle. -/
theorem holeChart_symm_inv (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) :
    (holeChart S T i).symm (ζ : ℂ)⁻¹ =
      Sum.map (S.coords.boundaryParam · ζ) (T.coords.boundaryParam · ζ) i := by
  rcases i with i | i <;> rfl

/-- A holomorphic chart of an open piece is one of the whole surface. -/
theorem mdifferentiableOn_lift_openEmbedding {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (he : IsOpenEmbedding f) {χ : OpenPartialHomeomorph X ℂ}
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) χ χ.source) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (χ.lift_openEmbedding he) (χ.lift_openEmbedding he).source := by
  rintro _ ⟨x, hx, rfl⟩
  have : Nonempty X := ⟨x⟩
  have hn : range f ∈ 𝓝 (f x) := he.isOpen_range.mem_nhds (mem_range_self x)
  have h1 := (StableMappingClass.Moduli.mdifferentiableOn_invFun hf he).mdifferentiableAt hn
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) χ (invFun f (f x)) :=
    (leftInverse_invFun he.injective x).symm ▸ h.mdifferentiableAt (χ.open_source.mem_nhds hx)
  refine ((h2.comp _ h1).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [hn]
  rintro _ ⟨y, rfl⟩
  exact (χ.lift_openEmbedding_apply he).trans
    (congrArg χ (leftInverse_invFun he.injective y).symm)

/-- The chart at a hole is holomorphic. -/
theorem mdifferentiableOn_holeChart (i : Fin S.holes ⊕ Fin T.holes) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (holeChart S T i) (holeChart S T i).source := by
  rcases i with i | i
  · exact mdifferentiableOn_lift_openEmbedding (ContMDiff.inl.mdifferentiable one_ne_zero) .inl
      ((contMDiffOn_of_mem_maximalAtlas (S.coords.coord_mem i)).mdifferentiableOn (by simp))
  · exact mdifferentiableOn_lift_openEmbedding (ContMDiff.inr.mdifferentiable one_ne_zero) .inr
      ((contMDiffOn_of_mem_maximalAtlas (T.coords.coord_mem i)).mdifferentiableOn (by simp))

/-- The holes are disjoint. -/
theorem disjoint_holeChart : Pairwise fun i j =>
    Disjoint ((holeChart S T i).symm '' Metric.closedBall 0 1)
      ((holeChart S T j).symm '' Metric.closedBall 0 1) := by
  rintro (i | i) (j | j) hij <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
  · exact disjoint_left.1 (S.coords.pairwise_disjoint fun h => hij (congrArg _ h))
      (mem_image_of_mem _ hz) ⟨w, hw, Sum.inl_injective h⟩
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr h
  · exact disjoint_left.1 (T.coords.pairwise_disjoint fun h => hij (congrArg _ h))
      (mem_image_of_mem _ hz) ⟨w, hw, Sum.inr_injective h⟩

/-- **Next to a hole there is room for a second one.** -/
theorem exists_second_hole {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {χ : OpenPartialHomeomorph X ℂ} (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) χ χ.source)
    (hb : Metric.closedBall 0 1 ⊆ χ.target) :
    ∃ ψ : OpenPartialHomeomorph X ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source ∧
      Metric.closedBall 0 1 ⊆ ψ.target ∧
      Disjoint (χ.symm '' Metric.closedBall 0 1) (ψ.symm '' Metric.closedBall 0 1) ∧
      ∀ z ∈ Metric.closedBall 0 1, ψ.symm z ∈ connectedComponent (χ.symm 0) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    χ.open_target hb
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  have hρ : ((δ / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let L : ℂ ≃ₜ ℂ :=
    ((Homeomorph.mulLeft₀ _ hρ).trans (Homeomorph.addLeft ((1 + δ / 2 : ℝ) : ℂ))).symm
  have hL : ∀ z, L.symm z = ((1 + δ / 2 : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * z := fun _ => rfl
  have hn : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖((δ / 4 : ℝ) : ℂ) * z‖ ≤ δ / 4 := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hz)
  have hc : ‖((1 + δ / 2 : ℝ) : ℂ)‖ = 1 + δ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, L.symm z ∈ Metric.closedBall (0 : ℂ) (δ + 1) :=
    fun z hz => mem_closedBall_zero_iff.2 (by
      rw [hL]
      linarith [norm_add_le ((1 + δ / 2 : ℝ) : ℂ) (((δ / 4 : ℝ) : ℂ) * z), hn z hz])
  have hout : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 < ‖L.symm z‖ := fun z hz => by
    have := norm_sub_le (L.symm z) (((δ / 4 : ℝ) : ℂ) * z)
    rw [hL, add_sub_cancel_right, hc, ← hL] at this
    linarith [hn z hz]
  refine ⟨χ.transHomeomorph L, ?_, fun z hz => hsub (hmem z hz), disjoint_left.2 ?_, fun z hz =>
    symm_mem_connectedComponent hsub (hmem z hz) (Metric.mem_closedBall_self (by positivity))⟩
  · have hd : Differentiable ℂ L := (differentiable_id.const_add _).const_mul _
    exact hd.mdifferentiable.comp_mdifferentiableOn h
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have : L.symm w = z := χ.symm.injOn (hsub (hmem w hw)) (hb hz) h
    exact (hout w hw).not_ge (this ▸ mem_closedBall_zero_iff.1 hz)

end ComplementaryLemmas.GluingStage
