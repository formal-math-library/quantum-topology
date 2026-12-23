/-
The cylinder over a compact curve as an oriented surface with quadrant charts and two faces.
-/
import Canon.Geometry.Manifold.QuadrantBoundaryOrientation
import Canon.Lemmas.Bordism.UnitSquare
import Canon.Lemmas.Checks.OpenClosed.TwoFaces
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.ModelChange
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Prod

/-!
# The cylinder over a curve

The 1-dimensional cobordisms are curves charted over `ℝ⁰ × [0, ∞)`.  For such a curve `W` the
cylinder `W × [0, 1]` is a surface with corners, charted here over the quadrant of the plane.  Its
boundary is the union of two faces, the ends `W × {0, 1}` and the sides `∂W × [0, 1]`.

## Main definitions

* `CurveCylinder.Cyl W`, `CurveCylinder.toCyl W`: the cylinder, and the identity map to it.
* `CurveCylinder.isTwoFaces`: its two faces.

## Main results

* `CurveCylinder.isSmoothEmbedding_toCyl_comp`: smooth embeddings into `W × [0, 1]` are smooth
  embeddings into the cylinder.
* `CurveCylinder.exists_boundary_orientation`: for an oriented curve the cylinder has an orientation
  whose boundary orientation is that of `W` at the end `1` and the opposite one at the end `0`.
* `CurveCylinder.eq_neg_of_boundary_orientation`: the boundary orientations at the two ends are
  always opposite.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism Checks Module
open scoped ContDiff

noncomputable section

namespace CurveCylinder

universe u

/-! ### The change of models -/

/-- The model space of the cylinder over a curve that is charted over `ℝ⁰ × [0, ∞)`. -/
abbrev Model : Type :=
  ModelProd (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)

/-- The model vector space of a curve that is charted over `ℝ⁰ × [0, ∞)`. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)

/-- The product model of the cylinder. -/
abbrev model : ModelWithCorners ℝ (Line × EuclideanSpace ℝ (Fin 1)) Model :=
  ((𝓡 0).prod (𝓡∂ 1)).prod (𝓡∂ 1)

/-- The model space of the cylinder is the quadrant of the plane. -/
def toQuad : Model ≃ₜ EuclideanQuadrant 2 where
  toFun z := quadEquiv (z.1.2, z.2)
  invFun q := ((0, (quadEquiv.symm q).1), (quadEquiv.symm q).2)
  left_inv z := by
    obtain ⟨⟨a, b⟩, c⟩ := z
    simp [Subsingleton.elim a 0]
  right_inv q := by simp
  continuous_toFun := quadEquiv.continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := (continuous_const.prodMk
    (continuous_fst.comp quadEquiv.symm.continuous)).prodMk
      (continuous_snd.comp quadEquiv.symm.continuous)

/-- The linear map between the model vector spaces that restricts to `toQuad`. -/
def toPlane : (Line × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((LinearEquiv.uniqueProd (R := ℝ) (M := EuclideanSpace ℝ (Fin 1))
    (M₂ := EuclideanSpace ℝ (Fin 0))).toContinuousLinearEquiv.prodCongr (.refl ℝ _)).trans pairCLE

/-- The change of models is linear. -/
theorem toQuad_comp (z : Model) : 𝓠 2 (toQuad z) = toPlane (model z) :=
  quad_comp (z.1.2, z.2)

/-- The change of models is smooth. -/
theorem contMDiffOn_toQuad : ContMDiffOn model (𝓠 2) ∞ toQuad.toOpenPartialHomeomorph
    toQuad.toOpenPartialHomeomorph.source :=
  contMDiffOn_of_model_eq (Φ := toPlane) (U := univ) toQuad.continuous.continuousOn
    toPlane.contDiff.contDiffOn (subset_univ _) fun z _ => toQuad_comp z

/-- The inverse change of models is smooth. -/
theorem contMDiffOn_toQuad_symm : ContMDiffOn (𝓠 2) model ∞ toQuad.toOpenPartialHomeomorph.symm
    toQuad.toOpenPartialHomeomorph.target :=
  contMDiffOn_of_model_eq (Φ := toPlane.symm) (U := univ) toQuad.symm.continuous.continuousOn
    toPlane.symm.contDiff.contDiffOn (subset_univ _) fun z _ => by
      have h := toQuad_comp (toQuad.symm z)
      rw [Homeomorph.apply_symm_apply] at h
      rw [h, ContinuousLinearEquiv.symm_apply_apply]
      rfl

/-- All values of charts lie in the source of the change of models. -/
theorem chartAt_mem_source {X : Type*} [TopologicalSpace X] [ChartedSpace Model X] (x : X) :
    chartAt Model x x ∈ toQuad.toOpenPartialHomeomorph.source :=
  trivial

/-! ### The cylinder -/

section Space

variable (W : Type u) [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W]

/-- The cylinder `W × [0, 1]` over a curve, charted over the quadrant. -/
abbrev Cyl : Type u :=
  ModelChange toQuad.toOpenPartialHomeomorph (W × unitInterval) chartAt_mem_source

variable [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W]

instance : IsManifold (𝓠 2) ∞ (Cyl W) :=
  ModelChange.isManifold model _ contMDiffOn_toQuad contMDiffOn_toQuad_symm _ _

/-- The identity of the product, as a diffeomorphism to the cylinder. -/
def toCyl : (W × unitInterval) ≃ₘ^∞⟮model, 𝓠 2⟯ Cyl W :=
  ModelChange.diffeomorph model (𝓠 2) contMDiffOn_toQuad contMDiffOn_toQuad_symm _ _

variable {W}

/-- Every point of the cylinder comes from the product. -/
theorem exists_toCyl_eq (q : Cyl W) : ∃ p, toCyl W p = q :=
  ⟨(toCyl W).symm q, (toCyl W).apply_symm_apply q⟩

/-- The differential of the identity map to the cylinder. -/
theorem hasMFDerivAt_toCyl (p : W × unitInterval) :
    HasMFDerivAt model (𝓠 2) (toCyl W) p toPlane.toContinuousLinearMap := by
  refine ⟨(toCyl W).continuous.continuousAt, ?_⟩
  refine toPlane.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := model) p] with z hz
    exact (toQuad_comp _).trans (congrArg toPlane ((extChartAt model p).right_inv hz))
  · exact (toQuad_comp _).trans
      (congrArg toPlane ((extChartAt model p).right_inv (mem_extChartAt_target p)))

/-! ### The faces of the cylinder -/

omit [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W] in
/-- The boundary points of a curve are those whose coordinate along the half line vanishes. -/
theorem coord_eq_zero_iff (x : W) :
    (extChartAt ((𝓡 0).prod (𝓡∂ 1)) x x).2 0 = 0 ↔ x ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary W := by
  change _ ↔ extChartAt ((𝓡 0).prod (𝓡∂ 1)) x x ∈ frontier (range ((𝓡 0).prod (𝓡∂ 1)))
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 0),
    frontier_univ_prod_eq, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h => ⟨trivial, h.symm⟩, fun h => Eq.symm h.2⟩

/-- The boundary of `[0, 1]` consists of the two ends. -/
theorem mem_boundary_interval_iff (t : unitInterval) :
    t ∈ (𝓡∂ 1).boundary unitInterval ↔ t = 0 ∨ t = 1 := by
  rw [boundary_Icc]
  rfl

/-- The coordinate of a point of `[0, 1]` vanishes at the two ends. -/
theorem coord_interval_eq_zero_iff (t : unitInterval) :
    (extChartAt (𝓡∂ 1) t t) 0 = 0 ↔ t = 0 ∨ t = 1 := by
  rw [← mem_boundary_interval_iff]
  change _ ↔ extChartAt (𝓡∂ 1) t t ∈ frontier (range (𝓡∂ 1))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

variable (W) in
/-- The two faces of the cylinder: the ends `W × {0, 1}` and the sides `∂W × [0, 1]`. -/
def face : Fin 2 → Set (Cyl W) :=
  ![toCyl W '' {p | p.2 = 0 ∨ p.2 = 1}, toCyl W '' {p | p.1 ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary W}]

/-- The points of the ends. -/
theorem mem_face_zero_iff (p : W × unitInterval) : toCyl W p ∈ face W 0 ↔ p.2 = 0 ∨ p.2 = 1 :=
  (toCyl W).injective.mem_set_image

/-- The points of the sides. -/
theorem mem_face_one_iff (p : W × unitInterval) :
    toCyl W p ∈ face W 1 ↔ p.1 ∈ ((𝓡 0).prod (𝓡∂ 1)).boundary W :=
  (toCyl W).injective.mem_set_image

/-- The coordinate along `W` vanishes on the sides, the coordinate along `[0, 1]` on the ends. -/
theorem chartAt_eq_zero_iff (p : W × unitInterval) (i : Fin 2) :
    (chartAt (EuclideanQuadrant 2) (toCyl W p) (toCyl W p)).1 i = 0 ↔
      toCyl W p ∈ face W (1 - i) := by
  fin_cases i
  · exact (coord_eq_zero_iff p.1).trans (mem_face_one_iff p).symm
  · exact (coord_interval_eq_zero_iff p.2).trans (mem_face_zero_iff p).symm

/-- The boundary of the cylinder is the union of the two faces. -/
theorem mem_boundary_iff (p : W × unitInterval) :
    toCyl W p ∈ (𝓠 2).boundary (Cyl W) ↔ ∃ i, toCyl W p ∈ face W i := by
  refine isBoundaryPoint_quadrant_iff.trans ?_
  simp only [chartAt_eq_zero_iff, Fin.exists_fin_two]
  exact or_comm

/-- The ends and the sides split the boundary into two faces, which meet in the corners. -/
theorem isTwoFaces : IsTwoFaces (face W) where
  isClosed i := by
    fin_cases i
    · refine (toCyl W).toHomeomorph.isClosedMap _ ?_
      exact ((isClosed_singleton (x := (0 : unitInterval))).union
        (isClosed_singleton (x := 1))).preimage continuous_snd
    · refine (toCyl W).toHomeomorph.isClosedMap _ ?_
      exact (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).preimage continuous_fst
  iUnion_eq := by
    ext q
    obtain ⟨p, rfl⟩ := exists_toCyl_eq q
    rw [mem_iUnion, mem_boundary_iff]
  cornerIndex_eq q h0 h1 := by
    obtain ⟨p, rfl⟩ := exists_toCyl_eq q
    rw [cornerIndex_eq_two_iff_forall]
    intro i
    rw [chartAt_eq_zero_iff]
    fin_cases i
    exacts [h1, h0]
  mem_closure q hq i := by
    obtain ⟨⟨w, t⟩, rfl⟩ := exists_toCyl_eq q
    rw [cornerIndex_eq_two_iff_forall] at hq
    have h0 := (mem_face_zero_iff (w, t)).1 ((chartAt_eq_zero_iff _ 1).1 (hq 1))
    have h1 := (mem_face_one_iff (w, t)).1 ((chartAt_eq_zero_iff _ 0).1 (hq 0))
    fin_cases i
    · refine map_mem_closure (f := fun s => toCyl W (w, s))
        ((toCyl W).continuous.comp (Continuous.prodMk_right w))
        ((𝓡∂ 1).dense_interior (M := unitInterval) t) fun s hs => ?_
      refine ⟨(mem_boundary_iff (w, s)).2 ⟨1, (mem_face_one_iff (w, s)).2 h1⟩, fun h => ?_⟩
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hs ?_
      exact (mem_boundary_interval_iff s).2 ((mem_face_zero_iff (w, s)).1 h)
    · refine map_mem_closure (f := fun v => toCyl W (v, t))
        ((toCyl W).continuous.comp (Continuous.prodMk_left t))
        (((𝓡 0).prod (𝓡∂ 1)).dense_interior (M := W) w) fun v hv => ?_
      refine ⟨(mem_boundary_iff (v, t)).2 ⟨0, (mem_face_zero_iff (v, t)).2 h0⟩, fun h => ?_⟩
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hv
        ((mem_face_one_iff (v, t)).1 h)

/-- The sides over two disjoint pieces that make up the boundary of the curve are disjoint and make
up the second face. -/
theorem range_sides {Y Y' : Type*} {i : Y → W} {j : Y' → W}
    (h : range i ∪ range j = ((𝓡 0).prod (𝓡∂ 1)).boundary W) (hd : Disjoint (range i) (range j)) :
    range (fun p : Y × unitInterval => toCyl W (i p.1, p.2)) ∪
        range (fun p : Y' × unitInterval => toCyl W (j p.1, p.2)) = face W 1 ∧
      Disjoint (range fun p : Y × unitInterval => toCyl W (i p.1, p.2))
        (range fun p : Y' × unitInterval => toCyl W (j p.1, p.2)) := by
  refine ⟨?_, ?_⟩
  · ext q
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    refine Iff.trans ?_ (mem_face_one_iff (x, t)).symm
    rw [← h]
    constructor
    · rintro (⟨⟨y, s⟩, h⟩ | ⟨⟨y, s⟩, h⟩)
      · exact Or.inl ⟨y, congrArg Prod.fst ((toCyl W).injective h)⟩
      · exact Or.inr ⟨y, congrArg Prod.fst ((toCyl W).injective h)⟩
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      exacts [Or.inl ⟨(y, t), rfl⟩, Or.inr ⟨(y, t), rfl⟩]
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨y, s⟩, rfl⟩ ⟨⟨y', s'⟩, h⟩
    exact disjoint_left.1 hd ⟨y, rfl⟩ ⟨y', congrArg Prod.fst ((toCyl W).injective h)⟩

variable (W) in
/-- The two ends are disjoint and make up the first face. -/
theorem range_ends :
    range (fun x => toCyl W (x, 0)) ∪ range (fun x => toCyl W (x, 1)) = face W 0 ∧
      Disjoint (range fun x => toCyl W (x, 0)) (range fun x => toCyl W (x, 1)) := by
  refine ⟨?_, ?_⟩
  · ext q
    obtain ⟨⟨x, t⟩, rfl⟩ := exists_toCyl_eq q
    refine Iff.trans ?_ (mem_face_zero_iff (x, t)).symm
    constructor
    · rintro (⟨y, h⟩ | ⟨y, h⟩)
      · exact Or.inl (congrArg Prod.snd ((toCyl W).injective h)).symm
      · exact Or.inr (congrArg Prod.snd ((toCyl W).injective h)).symm
    · rintro (rfl | rfl)
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact one_ne_zero (congrArg Prod.snd ((toCyl W).injective h))

/-! ### Smooth embeddings -/

/-- A chart of the product, read over the quadrant, is a chart of the cylinder. -/
theorem trans_mem_maximalAtlas {c : OpenPartialHomeomorph (W × unitInterval) Model}
    (hc : c ∈ IsManifold.maximalAtlas model ∞ (W × unitInterval)) :
    ((toCyl W).symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c) ≫ₕ toQuad.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓠 2) ∞ (Cyl W) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine contMDiffOn_toQuad.comp ((contMDiffOn_of_mem_maximalAtlas hc).comp
      (toCyl W).symm.contMDiff.contMDiffOn (s := _) fun y hy => ?_) fun y hy => ?_
    · simpa using hy
    · simp
  · refine ((toCyl W).contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (contMDiffOn_toQuad_symm.mono fun y hy => ?_) fun y hy => ?_))
    · simp
    · simpa using hy

/-- A smooth embedding into the product is a smooth embedding into the cylinder. -/
theorem isSmoothEmbedding_toCyl_comp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → W × unitInterval} (hf : IsSmoothEmbedding I model ∞ f) :
    IsSmoothEmbedding I (𝓠 2) ∞ (toCyl W ∘ f) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩,
    (toCyl W).toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  have h := hF x
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((toCyl W).continuous.comp hf.isEmbedding.continuous).continuousAt (h.equiv.trans toPlane)
    h.domChart _ h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas
    (trans_mem_maximalAtlas h.codChart_mem_maximalAtlas) ?_
  · simpa using h.mem_codChart_source
  · intro z hz
    have h1 := h.writtenInCharts hz
    simp only [Function.comp_apply, ContinuousLinearEquiv.trans_apply] at h1 ⊢
    rw [← h1]
    exact toQuad_comp _

/-- The ends `x ↦ (x, 0)` and `x ↦ (x, 1)` of the product are smooth embeddings. -/
theorem isSmoothEmbedding_end {t : unitInterval} (ht : t = 0 ∨ t = 1) :
    IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) model ∞ fun x : W => (x, t) := by
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩,
    isEmbedding_prodMkLeft t⟩
  have ht0 : extChartAt (𝓡∂ 1) t t = 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    exact (coord_interval_eq_zero_iff t).2 ht
  refine IsImmersionAtOfComplement.mk_of_continuousAt (Continuous.prodMk_left t).continuousAt
    (.refl ℝ _) (chartAt _ x) (chartAt _ (x, t)) (mem_chart_source _ x) (mem_chart_source _ (x, t))
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (x, t)) fun z hz => ?_
  exact Prod.ext (((chartAt _ x).extend ((𝓡 0).prod (𝓡∂ 1))).right_inv hz) ht0

end Space

/-! ### Frames of the plane -/

/-- The frame `(b, ∂/∂t)` of the plane, for a frame `b` of the line. -/
def frame (b : Basis (Fin 1) ℝ Line) : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ((b.prod (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv).map
    toPlane.toLinearEquiv

/-- The first vector of the frame `(b, ∂/∂t)`. -/
theorem frame_zero (b : Basis (Fin 1) ℝ Line) : frame b 0 = toPlane (b 0, 0) := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
  simp [frame, h, Basis.prod_apply]

/-- The second vector of the frame `(b, ∂/∂t)`. -/
theorem frame_one (b : Basis (Fin 1) ℝ Line) :
    frame b 1 = toPlane (0, EuclideanSpace.single 0 1) := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
  simp [frame, h, Basis.prod_apply]

/-- A frame of the line is completed to a frame of the plane by `-∂/∂t`. -/
theorem exists_outward (b : Basis (Fin 1) ℝ Line) :
    ∃ c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      c 0 = toPlane (b 0, 0) ∧ c 1 = -EuclideanSpace.single 1 1 := by
  refine ⟨(frame b).unitsSMul (Function.update 1 1 (-1)), ?_, ?_⟩
  · rw [Basis.unitsSMul_apply, Function.update_of_ne zero_ne_one, Pi.one_apply, one_smul,
      frame_zero]
  · rw [Basis.unitsSMul_apply, Function.update_self, frame_one]
    ext i
    fin_cases i <;> simp [toPlane, pairCLE, pairLin, Units.smul_def]

/-- A frame of the plane which consists of a frame `b` of the line and of a vector that does not
point upwards has the orientation opposite to that of `(b, ∂/∂t)`. -/
theorem orientation_eq_neg_frame (b : Basis (Fin 1) ℝ Line)
    (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (hc0 : c 0 = toPlane (b 0, 0))
    (hc1 : c 1 1 ≤ 0) : c.orientation = -(frame b).orientation := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  have hℓ0 : ℓ (c 0) = 0 := congrArg ℓ hc0
  have hℓ1 : ℓ (c 1) < 0 := by
    refine lt_of_le_of_ne hc1 fun h => ?_
    have hℓ : ℓ = 0 := c.ext fun i => by
      fin_cases i
      exacts [hℓ0, h]
    have h1 : ℓ (EuclideanSpace.single 1 1) = 1 := by simp [ℓ]
    rw [hℓ] at h1
    exact zero_ne_one h1
  rw [← Basis.orientation_neg_single (frame b) 1]
  have h0 : ∀ i : Fin 2, i ≠ 1 → i = 0 := by omega
  refine Basis.orientation_eq_of_forall_ne c _ 1 (fun i hi => ?_) ℓ (fun i hi => ?_) hℓ1 ?_
  · rw [h0 i hi, Basis.unitsSMul_apply, Function.update_of_ne zero_ne_one, Pi.one_apply, one_smul,
      frame_zero]
    exact hc0
  · rw [h0 i hi, Basis.unitsSMul_apply, Function.update_of_ne zero_ne_one, Pi.one_apply, one_smul,
      frame_zero]
    exact (congrArg ℓ hc0).symm.trans hℓ0
  · rw [Basis.unitsSMul_apply, Function.update_self, frame_one, Units.smul_def, map_smul]
    have h1 : ℓ (toPlane (0, EuclideanSpace.single 0 1)) = 1 := by
      simp [ℓ, toPlane, pairCLE, pairLin]
    rw [h1]
    simp

/-- The comparison of `orientation_eq_neg_frame` for an orientation of the plane that makes
`(b, ∂/∂t)` positive when `b` is positive, or else the opposite one when `t = 1`. -/
theorem orientation_eq_iff_of_outward {t : unitInterval} (b : Basis (Fin 1) ℝ Line)
    (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (hc0 : c 0 = toPlane (b 0, 0))
    (hc1 : c 1 1 ≤ 0) {σ τ : _root_.Orientation ℝ Line (Fin 1)}
    {P : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)}
    (hP : (frame b).orientation = P ↔ (b.orientation = σ ↔ t ≠ 1))
    (hτ : τ = if t = 1 then σ else -σ) : c.orientation = P ↔ b.orientation = τ := by
  rw [orientation_eq_neg_frame b c hc0 hc1, eq_comm, ← Basis.orientation_ne_iff_eq_neg, ne_comm,
    Ne, hP, hτ]
  split_ifs with h
  · simp [h]
  · have h2 : b.orientation = -σ ↔ b.orientation ≠ σ :=
      (_root_.Orientation.neg_eq_iff.symm.trans eq_comm).trans
        ((Basis.orientation_ne_iff_eq_neg b σ).symm.trans ne_comm)
    rw [h2]
    simp [h]

/-- The orientation of `(b, ∂/∂t)` is the product of that of `b` and of the standard one. -/
theorem orientation_frame_eq_iff (b : Basis (Fin 1) ℝ Line) (h : finrank ℝ Line = 1)
    (h' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)
    {A : (Line × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : ∀ v, A v = toPlane v) (σ : _root_.Orientation ℝ Line (Fin (finrank ℝ Line)))
    (τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    ((frame b).reindex (finCongr h'.symm)).orientation =
        _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
          (_root_.Orientation.map _ A (_root_.Orientation.prod σ τ)) ↔
      ((b.reindex (finCongr h.symm)).orientation = σ ↔ Manifold.Orientation.line = τ) := by
  have hB : ((frame b).reindex (finCongr h'.symm)).orientation =
      _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq) (_root_.Orientation.map _ A
        (_root_.Orientation.prod (b.reindex (finCongr h.symm)).orientation
          Manifold.Orientation.line)) := by
    rw [Manifold.Orientation.line, _root_.Orientation.prod_basis_orientation,
      ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨k, rfl⟩ := (finCongr h'.symm).surjective i
    have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    obtain ⟨l, rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective k
    have hi : (finCongr A.finrank_eq).symm (finCongr h'.symm (finSumFinEquiv l)) =
        _root_.Orientation.finSumFinrankEquiv ℝ Line (EuclideanSpace ℝ (Fin 1))
          (Equiv.sumCongr (finCongr h.symm) (finCongr h1.symm) l) := by
      apply Fin.ext
      rcases l with l | l <;> rw [Subsingleton.elim l 0]
      · simp [_root_.Orientation.finSumFinrankEquiv]
        rfl
      · simp [_root_.Orientation.finSumFinrankEquiv]
        rfl
    simp only [frame, Basis.reindex_apply, Basis.map_apply, hi, Equiv.symm_apply_apply, hA]
    refine congrArg toPlane ?_
    rcases l with l | l <;> simp [Basis.prod_apply]
  rw [hB, (_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective.eq_iff,
    (_root_.Orientation.map _ A).injective.eq_iff]
  rcases Basis.orientation_eq_or_eq_neg (b.reindex (finCongr h.symm)) σ with hσ | hσ <;>
  rcases Basis.orientation_eq_or_eq_neg ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)) τ with hτ | hτ
  · rw [hσ, hτ]
    exact iff_of_true rfl (iff_of_true rfl rfl)
  · rw [hσ, hτ, _root_.Orientation.prod_neg_right]
    exact iff_of_false (Module.Ray.ne_neg_self _) fun e => Module.Ray.ne_neg_self _ (e.1 rfl)
  · rw [hσ, hτ, _root_.Orientation.prod_neg_left]
    exact iff_of_false (Module.Ray.ne_neg_self _) fun e => Module.Ray.ne_neg_self _ (e.2 rfl)
  · rw [hσ, hτ, _root_.Orientation.prod_neg_neg]
    exact iff_of_true rfl (iff_of_false (Module.Ray.ne_neg_self _) (Module.Ray.ne_neg_self _))

/-- Two orientations agree exactly when a basis is positive for both or for neither. -/
theorem iff_iff_eq {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin k) ℝ V)
    (σ τ : _root_.Orientation ℝ V (Fin k)) :
    (b.orientation = σ ↔ b.orientation = τ) ↔ σ = τ := by
  have hn : b.orientation ≠ -b.orientation := Module.Ray.ne_neg_self _
  rcases b.orientation_eq_or_eq_neg σ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg τ with rfl | rfl <;> simp [hn, hn.symm]

/-- If `σ` is opposite to `r` exactly when `τ` is `r`, then `τ` is opposite to `σ`. -/
theorem eq_neg_of_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin k) ℝ V)
    {σ τ r : _root_.Orientation ℝ V (Fin k)} (h : σ = -r ↔ τ = r) : τ = -σ := by
  have hn : b.orientation ≠ -b.orientation := Module.Ray.ne_neg_self _
  rcases b.orientation_eq_or_eq_neg σ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg τ with rfl | rfl <;>
  rcases b.orientation_eq_or_eq_neg r with rfl | rfl <;>
  simp_all [hn.symm, _root_.Orientation.neg_neg_eq]

/-! ### Orientations of the cylinder -/

section Casts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-- An orientation given by frames, read in charts. -/
theorem exists_chartOrientation (hm : finrank ℝ E = m) (o : TangentOrientation I M m) :
    ∃ o' : Manifold.Orientation I M, ∀ x (b : Basis (Fin m) ℝ (TangentSpace I x)),
      b.orientation = o.toFun x ↔ (b.reindex (finCongr hm.symm)).orientation = o'.toFun x := by
  subst hm
  refine ⟨⟨o.toFun, fun x₀ => ?_⟩, fun x b => by simp⟩
  obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
  obtain ⟨b₀, hb₀, hs₀⟩ := h x₀ (mem_of_mem_nhds hU)
  let e := trivializationAt E (TangentSpace I) x₀
  have he : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let B₀ : Basis (Fin (finrank ℝ E)) ℝ E := b₀
  let u : M → Fin (finrank ℝ E) → E := fun y i => (e (v i y)).2
  have hA : ∀ y (hy : y ∈ e.baseSet) (w : TangentSpace I y),
      e.continuousLinearEquivAt ℝ y hy w = tangentCoordChange I y x₀ y w := fun y hy w =>
    (congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hy) w).trans
      (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy) w)
  have hAb : ∀ y (hy : y ∈ e.baseSet) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y)),
      (∀ i, (v i y).proj = y ∧ b i = (v i y).2) →
        ⇑(b.map (e.continuousLinearEquivAt ℝ y hy).toLinearEquiv) = u y := fun y hy b hb => by
    funext i
    obtain ⟨hp, hbi⟩ := hb i
    rw [Basis.map_apply, hbi]
    simp only [u]
    generalize v i y = p at hp ⊢
    obtain ⟨q, w⟩ := p
    cases hp
    rfl
  have hu₀ : u x₀ = B₀ := by
    rw [← hAb x₀ he b₀ hb₀]
    exact funext fun i => (hA x₀ he (b₀ i)).trans
      (tangentCoordChange_self (mem_extChartAt_source x₀))
  have hu : ContinuousAt u x₀ := continuousAt_pi.2 fun i => by
    have hp : (v i x₀).proj = x₀ := (hb₀ i).1
    have h3 : ContinuousAt e (v i x₀) := e.continuousAt (e.mem_source.2 (by rw [hp]; exact he))
    exact (h3.comp_of_eq ((hv i).continuousAt hU) rfl).snd
  have hdet : ∀ᶠ y in 𝓝 x₀, 0 < B₀.det (u y) :=
    ((Manifold.continuous_basis_det B₀).continuousAt.comp hu).eventually
      (lt_mem_nhds (one_pos.trans_eq (by rw [Function.comp_apply, hu₀, B₀.det_self])))
  filter_upwards [hU, e.open_baseSet.mem_nhds he, hdet] with y hy hys hd
  obtain ⟨b, hb, hs⟩ := h y hy
  let A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀ :=
    (e.continuousLinearEquivAt ℝ y hys).toLinearEquiv
  have h1 : _root_.Orientation.map _ A b.orientation = b₀.orientation :=
    (b.orientation_map A).symm.trans ((b₀.orientation_eq_iff_det_pos (b.map A)).2
      (hd.trans_eq (congrArg B₀.det (hAb y hys b hb).symm))).symm
  refine ⟨A, hA y hys, ?_⟩
  rcases b.orientation_eq_or_eq_neg (o.toFun y) with h2 | h2
  · exact (congrArg _ h2).trans (h1.trans (hs₀.2 (hs.1 h2.symm)))
  · refine (congrArg _ h2).trans ((_root_.Orientation.map_neg A _).trans
      ((congrArg Neg.neg h1).trans ((b₀.orientation_ne_iff_eq_neg _).1 fun h3 => ?_).symm))
    exact Module.Ray.ne_neg_self _ ((hs.2 (hs₀.1 h3.symm)).trans h2)

/-- An orientation read in charts, given by frames. -/
theorem exists_frameOrientation (hm : finrank ℝ E = m) (o' : Manifold.Orientation I M) :
    ∃ o : TangentOrientation I M m, ∀ x (b : Basis (Fin m) ℝ (TangentSpace I x)),
      b.orientation = o.toFun x ↔ (b.reindex (finCongr hm.symm)).orientation = o'.toFun x := by
  subst hm
  exact ⟨o'.toTangentOrientation, fun x b => by simp [Manifold.Orientation.toTangentOrientation]⟩

/-- Near a point two orientations given by frames agree everywhere or nowhere. -/
theorem eventually_eq_iff (hm : finrank ℝ E = m) (o o' : TangentOrientation I M m) (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, (o.toFun y = o'.toFun y ↔ o.toFun x₀ = o'.toFun x₀) := by
  obtain ⟨p, hp⟩ := exists_chartOrientation hm o
  obtain ⟨p', hp'⟩ := exists_chartOrientation hm o'
  have key : ∀ y, o.toFun y = o'.toFun y ↔ p.toFun y = p'.toFun y := fun y => by
    let b : Basis (Fin m) ℝ (TangentSpace I y) := finBasisOfFinrankEq ℝ E hm
    rw [← iff_iff_eq b, hp, hp', iff_iff_eq]
  simp only [key]
  rcases p.toFun_eq_or_eq_neg p' x₀ with h | h
  · filter_upwards [Manifold.Orientation.eventually_eq_of_eq h] with y hy
    exact iff_of_true hy h
  · filter_upwards [Manifold.Orientation.eventually_eq_neg_of_eq_neg h] with y hy
    rw [hy, h]
    exact iff_of_false (Module.Ray.ne_neg_self _).symm (Module.Ray.ne_neg_self _).symm

end Casts

variable {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 0).prod (𝓡∂ 1)) ∞ W]

/-- The product orientation of the cylinder over an oriented curve.  At `t = 1` the chart of
`[0, 1]` reverses the direction. -/
theorem exists_orientation (o : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) W 1) :
    ∃ o' : TangentOrientation (𝓠 2) (Cyl W) 2, ∀ (x : W) (t : unitInterval)
      (b : Basis (Fin 1) ℝ Line), (frame b).orientation = o'.toFun (toCyl W (x, t)) ↔
        (b.orientation = o.toFun x ↔ t ≠ 1) := by
  obtain ⟨oM, hoM⟩ := exists_chartOrientation (by simp) o
  obtain ⟨o', ho'⟩ := exists_frameOrientation (m := 2) finrank_euclideanSpace_fin
    (ModelChange.orientation (contMDiffOn_toQuad.of_le (by simp))
      (contMDiffOn_toQuad_symm.of_le (by simp)) (oM.prod (Manifold.Orientation.icc 0 1)) :
        Manifold.Orientation (𝓠 2) (Cyl W))
  refine ⟨o', fun x t b => ?_⟩
  obtain ⟨A, hA, hAo⟩ := ModelChange.preserves_equiv (h := chartAt_mem_source)
    (contMDiffOn_toQuad.of_le (by simp)) (contMDiffOn_toQuad_symm.of_le (by simp))
    (oM.prod (Manifold.Orientation.icc 0 1)) (x, t)
  have hA' : ∀ v, A v = toPlane v := fun v =>
    (hA v).trans (congrArg (fun L => L v) (hasMFDerivAt_toCyl (x, t)).mfderiv)
  refine (ho' _ _).trans (Iff.trans (Eq.congr_right hAo.symm) ?_)
  refine (orientation_frame_eq_iff b (by simp) finrank_euclideanSpace_fin (A := A) hA'
    (oM.toFun x) ((Manifold.Orientation.icc 0 1).toFun t)).trans (iff_congr (hoM x b).symm ?_)
  change Manifold.Orientation.line = (if (t : ℝ) < 1 then Manifold.Orientation.line else
    -Manifold.Orientation.line) ↔ t ≠ 1
  have ht : t ≠ 1 ↔ (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.symm
  rw [ht]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (Module.Ray.ne_neg_self _) h

/-- The differential of the map `x ↦ (x, t)`. -/
theorem mfderiv_end (t : unitInterval) (x : W) (v : Line) :
    mfderiv ((𝓡 0).prod (𝓡∂ 1)) (𝓠 2) (fun x => toCyl W (x, t)) x v = toPlane (v, 0) := by
  have h := (hasMFDerivAt_toCyl (x, t)).comp x
    ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (I' := 𝓡∂ 1) t x))
  exact congrArg (fun L => L v) h.mfderiv

instance : IsManifold (𝓠 (1 + 1)) ∞ (Cyl W) := inferInstanceAs (IsManifold (𝓠 2) ∞ (Cyl W))

/-- The boundary orientations of the product orientation. -/
theorem isQuadrantBoundaryOrientation_end {o : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) W 1}
    {o' : TangentOrientation (𝓠 2) (Cyl W) 2}
    (ho' : ∀ (x : W) (t : unitInterval) (b : Basis (Fin 1) ℝ Line),
      (frame b).orientation = o'.toFun (toCyl W (x, t)) ↔ (b.orientation = o.toFun x ↔ t ≠ 1))
    {t : unitInterval} (ht : t = 0 ∨ t = 1)
    {τ : ∀ x : W, _root_.Orientation ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) (Fin 1)}
    (hτ : ∀ x, τ x = if t = 1 then o.toFun x else -o.toFun x) :
    o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) (fun x => toCyl W (x, t)) τ := by
  intro x c e hc hle _
  exact orientation_eq_iff_of_outward e c ((hc 0).trans (mfderiv_end t x (e 0)))
    (hle 1 ((coord_interval_eq_zero_iff t).2 ht)) (ho' x t e) (hτ x)

/-- **The cylinder over an oriented curve.**  It has an orientation whose boundary orientation is
the opposite of that of the curve at the end `0`, and that of the curve at the end `1`. -/
theorem exists_boundary_orientation (o : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) W 1) :
    ∃ o' : TangentOrientation (𝓠 2) (Cyl W) 2,
      o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) (fun x => toCyl W (x, 0))
        (fun x => -o.toFun x) ∧
      o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) (fun x => toCyl W (x, 1))
        o.toFun := by
  obtain ⟨o', ho'⟩ := exists_orientation o
  exact ⟨o', isQuadrantBoundaryOrientation_end ho' (Or.inl rfl) fun x => by simp,
    isQuadrantBoundaryOrientation_end ho' (Or.inr rfl) fun x => by simp⟩

/-- A frame of the curve at `x` is completed to a frame at an end by an outward vector. -/
theorem exists_outward_frame {t : unitInterval} (x : W)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x)) (ht : t = 0 ∨ t = 1) :
    ∃ c : Basis (Fin 2) ℝ (TangentSpace (𝓠 2) (toCyl W (x, t))),
      ∀ (o' : TangentOrientation (𝓠 2) (Cyl W) 2)
        (τ : ∀ x : W, _root_.Orientation ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) (Fin 1)),
        o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) (fun x => toCyl W (x, t)) τ →
          (c.orientation = o'.toFun (toCyl W (x, t)) ↔ e.orientation = τ x) := by
  obtain ⟨c, hc0, hc1⟩ := exists_outward e
  refine ⟨c, fun o' τ h => h x c e (fun i => ?_) (fun i _ => ?_) ⟨1, ?_, ?_⟩⟩
  · rw [Subsingleton.elim i 0]
    exact hc0.trans (mfderiv_end t x (e 0)).symm
  · change c 1 i ≤ 0
    rw [hc1]
    fin_cases i <;> simp
  · exact (coord_interval_eq_zero_iff t).2 ht
  · change c 1 1 < 0
    rw [hc1]
    simp

/-- **The two ends of a cylinder.**  For every orientation of the cylinder over an orientable curve
the boundary orientations at the two ends are opposite. -/
theorem eq_neg_of_boundary_orientation {o' : TangentOrientation (𝓠 2) (Cyl W) 2}
    {τ₀ τ₁ : ∀ x : W, _root_.Orientation ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x) (Fin 1)}
    (h₀ : o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1))
      (fun x => toCyl W (x, 0)) τ₀)
    (h₁ : o'.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1))
      (fun x => toCyl W (x, 1)) τ₁)
    (o : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) W 1) (x : W) : τ₁ x = -τ₀ x := by
  obtain ⟨oC, hC₀, hC₁⟩ := exists_boundary_orientation o
  have hlc : IsLocallyConstant fun t : unitInterval =>
      o'.toFun (toCyl W (x, t)) = oC.toFun (toCyl W (x, t)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (((toCyl W).continuous.comp (Continuous.prodMk_right x)).continuousAt.eventually
        (eventually_eq_iff finrank_euclideanSpace_fin o' oC (toCyl W (x, t)))).mono
          fun s hs => propext hs
  have h := hlc.apply_eq_of_preconnectedSpace 0 1
  obtain ⟨U, hU, v, -, s, hv⟩ := o.exists_frame x
  obtain ⟨e, -, -⟩ := hv x (mem_of_mem_nhds hU)
  obtain ⟨c₀, hc₀⟩ := exists_outward_frame x e (Or.inl rfl)
  obtain ⟨c₁, hc₁⟩ := exists_outward_frame x e (Or.inr rfl)
  have e₀ := (iff_iff_eq c₀ _ _).symm.trans (iff_congr (hc₀ o' _ h₀) (hc₀ oC _ hC₀))
  have e₁ := (iff_iff_eq c₁ _ _).symm.trans (iff_congr (hc₁ o' _ h₁) (hc₁ oC _ hC₁))
  rw [iff_iff_eq] at e₀ e₁
  exact eq_neg_of_iff e (e₀.symm.trans ((iff_of_eq h).trans e₁))

end CurveCylinder
