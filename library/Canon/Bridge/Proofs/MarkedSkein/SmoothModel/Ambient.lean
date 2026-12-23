/-
A surface with boundary inside a surface without boundary, for the smooth models of marked
surfaces.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A surface with an open collar attached, in plane charts

A space charted on a real model with corners of dimension two is a topological surface with
boundary.  With an open collar attached it is a space with plane charts, in which the surface is
a closed subset: in the plane charts made from half-planar charts it is the closed upper half
plane.

## Main results

* `Canon.isTopologicalManifoldWithBoundary_two_of_modelWithCorners`: the surface is a topological
  manifold with boundary.
* `Canon.collarHalfChart`, `Canon.collarInteriorChart`: the plane charts of the extension made
  from the two kinds of charts of the surface.
* `Canon.IsTopologicalManifoldWithBoundary.subset_or_disjoint_of_isPreconnected`: a connected
  set of the extension off the boundary of the surface lies inside or outside the surface.
-/

noncomputable section

open Set Metric Filter
open scoped Topology Manifold

namespace Canon

/-- The plane with the imaginary part as first coordinate. -/
def imFirstCoord : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => !₂[z.im, z.re]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp
      invFun := fun v => ⟨v 1, v 0⟩
      left_inv := fun z => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

@[simp]
theorem imFirstCoord_apply_zero (z : ℂ) : imFirstCoord z 0 = z.im := rfl

@[simp]
theorem imFirstCoord_apply_one (z : ℂ) : imFirstCoord z 1 = z.re := rfl

@[simp]
theorem imFirstCoord_symm_re (v : EuclideanSpace ℝ (Fin 2)) : (imFirstCoord.symm v).re = v 1 := rfl

@[simp]
theorem imFirstCoord_symm_im (v : EuclideanSpace ℝ (Fin 2)) : (imFirstCoord.symm v).im = v 0 := rfl

/-- The closed upper half plane as the model half-space. -/
def halfPlaneHomeoHalfSpace : _root_.MarkedSurface.halfPlane ≃ₜ EuclideanHalfSpace 2 where
  toFun z := ⟨imFirstCoord z.1, z.2⟩
  invFun v := ⟨imFirstCoord.symm v.1, v.2⟩
  left_inv z := Subtype.ext (imFirstCoord.symm_apply_apply z.1)
  right_inv v := Subtype.ext (imFirstCoord.apply_symm_apply v.1)
  continuous_toFun := (imFirstCoord.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (imFirstCoord.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem halfPlaneHomeoHalfSpace_val (z : _root_.MarkedSurface.halfPlane) :
    (halfPlaneHomeoHalfSpace z).1 = imFirstCoord z.1 := rfl

/-- A point of a closed convex subset of a plane with interior points has a half-space chart. -/
theorem exists_halfSpace_chart_of_convex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 2) {C : Set F} (hC : Convex ℝ C)
    (hCc : IsClosed C) (hCi : (interior C).Nonempty) (x : C) :
    ∃ e : OpenPartialHomeomorph C (EuclideanHalfSpace 2), x ∈ e.source := by
  let A : F ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans Complex.finrank_real_complex.symm)
  set K : Set ℂ := A '' C ∩ closedBall (A x) 1 with hK
  have hcl : IsClosed (A '' C) := A.toHomeomorph.isClosedMap C hCc
  have hconv : Convex ℝ (A '' C) := hC.linear_image A.toLinearEquiv.toLinearMap
  have hint : (interior (A '' C)).Nonempty := by
    have h := hCi.image A.toHomeomorph
    rw [A.toHomeomorph.image_interior] at h
    exact h
  have hball : (interior (A '' C) ∩ ball (A x) 1).Nonempty := by
    have h : A x ∈ closure (interior (A '' C)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (mem_image_of_mem A x.2)
    rw [inter_comm]
    exact mem_closure_iff.1 h (ball (A x) 1) isOpen_ball (mem_ball_self one_pos)
  have hKi : (interior K).Nonempty := by
    rw [hK, interior_inter]
    exact hball.mono (inter_subset_inter_right _ ball_subset_interior_closedBall)
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hconv.inter (convex_closedBall _ _)) hKi (isBounded_closedBall.subset inter_subset_right)
  have hKc : IsClosed K := hcl.inter isClosed_closedBall
  rw [hKc.closure_eq] at hg
  let gK : K ≃ₜ closedBall (0 : ℂ) 1 := (g.image K).trans (Homeomorph.setCongr hg)
  let xK : K := ⟨A x, mem_image_of_mem A x.2, mem_closedBall_self zero_le_one⟩
  obtain ⟨d, hd⟩ := TopManifold.isTopologicalManifold_complexClosedBall.exists_halfSpace_chart
    (gK xK)
  -- the part of `C` over the open ball, inside `K`
  let U : Set C := {y | A y ∈ ball (A x) 1}
  have hU : IsOpen U := isOpen_ball.preimage (A.continuous.comp continuous_subtype_val)
  let toK : U → K := fun y => ⟨A y.1, mem_image_of_mem A y.1.2, ball_subset_closedBall y.2⟩
  have htoK : Topology.IsOpenEmbedding toK := by
    have he : Topology.IsEmbedding toK := Topology.IsEmbedding.of_comp
      (by fun_prop) continuous_subtype_val
      (A.toHomeomorph.isEmbedding.comp
        (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal))
    refine ⟨he, ?_⟩
    have hr : range toK = Subtype.val ⁻¹' ball (A x) 1 := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hz
        obtain ⟨c, hc, hcz⟩ := z.2.1
        exact ⟨⟨⟨c, hc⟩, show A c ∈ ball (A x) 1 by rw [hcz]; exact hz⟩, Subtype.ext hcz⟩
    rw [hr]
    exact isOpen_ball.preimage continuous_subtype_val
  have : Nonempty U := ⟨⟨x, mem_ball_self one_pos⟩⟩
  let eU : OpenPartialHomeomorph U C := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  refine ⟨eU.symm.trans ((htoK.toOpenPartialHomeomorph _).trans
    (gK.toOpenPartialHomeomorph.trans d)), ?_⟩
  have hx : eU.symm x = ⟨x, mem_ball_self one_pos⟩ :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
      (x := (⟨x, mem_ball_self one_pos⟩ : U))
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
  refine ⟨⟨⟨x, mem_ball_self one_pos⟩, mem_univ _, rfl⟩, mem_univ _, mem_univ _, ?_⟩
  rw [hx]
  exact hd

/-- A Hausdorff second countable space charted on a real model with corners of dimension two is a
topological surface with boundary. -/
theorem isTopologicalManifoldWithBoundary_two_of_modelWithCorners {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (hE : Module.finrank ℝ E = 2) (S : Type*) [TopologicalSpace S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace H S] :
    IsTopologicalManifoldWithBoundary 2 S := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  let φ : H ≃ₜ range I := I.isClosedEmbedding.isEmbedding.toHomeomorph
  obtain ⟨d, hd⟩ := exists_halfSpace_chart_of_convex hE I.convex_range I.isClosed_range
    I.nonempty_interior (φ (chartAt H x x))
  exact ⟨(chartAt H x).trans (φ.toOpenPartialHomeomorph.trans d),
    mem_chart_source H x, mem_univ _, hd⟩

section Extension

variable {S : Type*} [TopologicalSpace S]

/-- The points of a chart with values in the plane are interior points. -/
theorem mem_manifoldInterior_two_of_chart (e : OpenPartialHomeomorph S ℂ) {x : S}
    (hx : x ∈ e.source) : x ∈ manifoldInterior 2 S :=
  ⟨e.transHomeomorph imFirstCoord.toHomeomorph, hx⟩

/-- In a half-planar chart the boundary is the real axis. -/
theorem mem_manifoldBoundary_two_iff_im_eq_zero
    (f : OpenPartialHomeomorph S _root_.MarkedSurface.halfPlane) {x : S} (hx : x ∈ f.source) :
    x ∈ manifoldBoundary 2 S ↔ ((f x : ℂ)).im = 0 := by
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (f.transHomeomorph halfPlaneHomeoHalfSpace) hx,
    mem_manifoldBoundary_halfSpace_iff]
  rfl

/-- Every boundary point of a surface has a half-planar chart centred at it. -/
theorem IsTopologicalManifoldWithBoundary.exists_centred_halfPlane_chart
    (h : IsTopologicalManifoldWithBoundary 2 S) {x : S} (hx : x ∈ manifoldBoundary 2 S) :
    ∃ f : OpenPartialHomeomorph S _root_.MarkedSurface.halfPlane,
      x ∈ f.source ∧ (f x : ℂ) = 0 := by
  obtain ⟨e, he⟩ := h.exists_chart x
  set f₀ := e.transHomeomorph halfPlaneHomeoHalfSpace.symm
  have him : ((f₀ x : ℂ)).im = 0 := (mem_manifoldBoundary_two_iff_im_eq_zero f₀ he).1 hx
  let τ : _root_.MarkedSurface.halfPlane ≃ₜ _root_.MarkedSurface.halfPlane :=
    { toFun := fun z => ⟨z.1 - (f₀ x : ℂ), by
        show 0 ≤ (z.1 - (f₀ x : ℂ)).im
        rw [Complex.sub_im, him, sub_zero]
        exact z.2⟩
      invFun := fun z => ⟨z.1 + (f₀ x : ℂ), by
        show 0 ≤ (z.1 + (f₀ x : ℂ)).im
        rw [Complex.add_im, him, add_zero]
        exact z.2⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const)
        fun z => by
          show 0 ≤ (z.1 - (f₀ x : ℂ)).im
          rw [Complex.sub_im, him, sub_zero]
          exact z.2
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.add continuous_const)
        fun z => by
          show 0 ≤ (z.1 + (f₀ x : ℂ)).im
          rw [Complex.add_im, him, add_zero]
          exact z.2 }
  exact ⟨f₀.transHomeomorph τ, he, sub_self _⟩

/-- The extension by a collar is a space with plane charts. -/
theorem IsTopologicalManifoldWithBoundary.hasPlaneCharts_collarExtension
    (h : IsTopologicalManifoldWithBoundary 2 S) :
    HasPlaneCharts (OpenCollarExtension 2 S) := fun p =>
  ⟨(OpenCollarExtension.chart h (h.exists_chart p.1.1).choose p).transHomeomorph
    imFirstCoord.symm.toHomeomorph, (h.exists_chart p.1.1).choose_spec⟩

/-- The extension by a collar is locally compact. -/
theorem IsTopologicalManifoldWithBoundary.locallyCompactSpace_collarExtension
    (h : IsTopologicalManifoldWithBoundary 2 S) :
    LocallyCompactSpace (OpenCollarExtension 2 S) :=
  letI := OpenCollarExtension.chartedSpace h
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) (OpenCollarExtension 2 S)

/-- The surface is the part of height zero of its extension. -/
theorem mem_range_collarIncl_iff {p : OpenCollarExtension 2 S} :
    p ∈ range (OpenCollarExtension.incl 2 S) ↔ p.1.2 = 0 :=
  ⟨by rintro ⟨x, rfl⟩; rfl, fun hp => ⟨p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩⟩

/-- The surface is a closed subspace of its extension. -/
theorem isClosedEmbedding_collarIncl :
    Topology.IsClosedEmbedding (OpenCollarExtension.incl 2 S) := by
  refine ⟨Topology.IsEmbedding.of_leftInverse (f := fun p : OpenCollarExtension 2 S => p.1.1)
    (fun _ => rfl) (continuous_fst.comp continuous_subtype_val)
    (OpenCollarExtension.incl 2 S).continuous, ?_⟩
  have hr : range (OpenCollarExtension.incl 2 S) = {p | p.1.2 = 0} :=
    Set.ext fun p => mem_range_collarIncl_iff
  rw [hr]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- A chart with values in the plane, as a chart of the extension. -/
def collarInteriorChart (e : OpenPartialHomeomorph S ℂ) :
    OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ where
  toFun p := e p.1.1
  invFun z := OpenCollarExtension.incl 2 S (e.symm z)
  source := {p | p.1.1 ∈ e.source}
  target := e.target
  map_source' _ hp := e.map_source hp
  map_target' _ hz := e.map_target hz
  left_inv' p hp := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact e.left_inv hp
    · exact (p.2.resolve_right fun h =>
        h.1 (mem_manifoldInterior_two_of_chart e hp)).symm
  right_inv' _ hz := e.right_inv hz
  open_source := e.open_source.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := e.open_target
  continuousOn_toFun :=
    e.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn fun _ hp => hp
  continuousOn_invFun :=
    (OpenCollarExtension.incl 2 S).continuous.comp_continuousOn e.continuousOn_symm

/-- The value of an interior chart of the extension. -/
theorem collarInteriorChart_apply (e : OpenPartialHomeomorph S ℂ)
    (p : OpenCollarExtension 2 S) : collarInteriorChart e p = e p.1.1 := rfl

/-- The domain of an interior chart of the extension lies in the surface. -/
theorem collarInteriorChart_source_subset (e : OpenPartialHomeomorph S ℂ) :
    (collarInteriorChart e).source ⊆
      OpenCollarExtension.incl 2 S '' manifoldInterior 2 S := fun p hp =>
  ⟨p.1.1, mem_manifoldInterior_two_of_chart e hp, Subtype.ext (Prod.ext rfl
    (p.2.resolve_right fun h => h.1 (mem_manifoldInterior_two_of_chart e hp)).symm)⟩

/-- A half-planar chart, as a chart of the extension: the collar goes below the real axis. -/
def collarHalfChart (h : IsTopologicalManifoldWithBoundary 2 S)
    (f : OpenPartialHomeomorph S _root_.MarkedSurface.halfPlane)
    (p₀ : OpenCollarExtension 2 S) : OpenPartialHomeomorph (OpenCollarExtension 2 S) ℂ :=
  (OpenCollarExtension.chart h (f.transHomeomorph halfPlaneHomeoHalfSpace) p₀).transHomeomorph
    imFirstCoord.symm.toHomeomorph

variable {h : IsTopologicalManifoldWithBoundary 2 S}
  {f : OpenPartialHomeomorph S _root_.MarkedSurface.halfPlane}
  {p₀ p : OpenCollarExtension 2 S}

/-- The value of a half chart of the extension. -/
theorem collarHalfChart_apply (p : OpenCollarExtension 2 S) :
    collarHalfChart h f p₀ p = (f p.1.1 : ℂ) - (p.1.2 : ℂ) * Complex.I := by
  show imFirstCoord.symm (imFirstCoord (f p.1.1 : ℂ) - p.1.2 • EuclideanSpace.single 0 (1 : ℝ)) = _
  rw [map_sub, imFirstCoord.symm_apply_apply, map_smul]
  apply Complex.ext <;> simp

/-- On the surface a half chart of the extension is the half-planar chart. -/
theorem collarHalfChart_incl (x : S) :
    collarHalfChart h f p₀ (OpenCollarExtension.incl 2 S x) = (f x : ℂ) := by
  rw [collarHalfChart_apply]
  simp [OpenCollarExtension.incl]

/-- In a half chart of the extension the surface is the closed upper half plane. -/
theorem mem_range_collarIncl_iff_im_nonneg (hp : p ∈ (collarHalfChart h f p₀).source) :
    p ∈ range (OpenCollarExtension.incl 2 S) ↔ 0 ≤ (collarHalfChart h f p₀ p).im := by
  rw [mem_range_collarIncl_iff, collarHalfChart_apply]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  rcases p.2 with h0 | ⟨hb, ht⟩
  · simp [h0, (f p.1.1).2.out]
  · have h0 := (mem_manifoldBoundary_two_iff_im_eq_zero f hp).1 hb
    rw [h0]
    exact ⟨fun h => by simp [h], fun h => by linarith⟩

/-- In a half chart of the extension the boundary of the surface is the real axis. -/
theorem mem_image_boundary_iff_im_eq_zero (hp : p ∈ (collarHalfChart h f p₀).source) :
    p ∈ OpenCollarExtension.incl 2 S '' manifoldBoundary 2 S ↔
      (collarHalfChart h f p₀ p).im = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [collarHalfChart_incl]
    exact (mem_manifoldBoundary_two_iff_im_eq_zero f hp).1 hx
  · intro h0
    obtain ⟨x, rfl⟩ := (mem_range_collarIncl_iff_im_nonneg hp).2 h0.ge
    rw [collarHalfChart_incl] at h0
    exact mem_image_of_mem _ ((mem_manifoldBoundary_two_iff_im_eq_zero f hp).2 h0)

/-- The interior of the surface is open in the extension. -/
theorem isOpen_image_collarIncl_interior :
    IsOpen (OpenCollarExtension.incl 2 S '' manifoldInterior 2 S) := by
  have he : OpenCollarExtension.incl 2 S '' manifoldInterior 2 S =
      {p | p.1.1 ∈ manifoldInterior 2 S} := by
    refine Set.ext fun p => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hp => ⟨p.1.1, hp, ?_⟩⟩
    exact Subtype.ext (Prod.ext rfl (p.2.resolve_right fun h => h.1 hp).symm)
  rw [he]
  exact isOpen_manifoldInterior.preimage (continuous_fst.comp continuous_subtype_val)

/-- A connected set of the extension without boundary points of the surface lies inside the
surface or outside it. -/
theorem IsTopologicalManifoldWithBoundary.subset_or_disjoint_of_isPreconnected
    {T : Set (OpenCollarExtension 2 S)} (hT : IsPreconnected T)
    (hTB : Disjoint T (OpenCollarExtension.incl 2 S '' manifoldBoundary 2 S)) :
    T ⊆ OpenCollarExtension.incl 2 S '' manifoldInterior 2 S ∨
      Disjoint T (range (OpenCollarExtension.incl 2 S)) := by
  have hcov : T ⊆ OpenCollarExtension.incl 2 S '' manifoldInterior 2 S ∪
      (range (OpenCollarExtension.incl 2 S))ᶜ := fun p hp => by
    by_cases hr : p ∈ range (OpenCollarExtension.incl 2 S)
    · obtain ⟨x, rfl⟩ := hr
      exact Or.inl ⟨x, not_not.1 fun hx =>
        disjoint_left.1 hTB hp (mem_image_of_mem _ hx), rfl⟩
    · exact Or.inr hr
  have hdisj : T ∩ (OpenCollarExtension.incl 2 S '' manifoldInterior 2 S ∩
      (range (OpenCollarExtension.incl 2 S))ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨-, ⟨x, -, rfl⟩, hr⟩
    exact hr (mem_range_self x)
  exact (isPreconnected_iff_subset_of_disjoint.1 hT _ _ isOpen_image_collarIncl_interior
    isClosedEmbedding_collarIncl.isClosed_range.isOpen_compl hcov hdisj).imp id
      fun h => disjoint_left.2 h

end Extension

end Canon

end
