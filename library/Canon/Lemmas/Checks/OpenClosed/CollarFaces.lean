/-
The faces of a surface with corners cut out by a collar.
-/
import Canon.Lemmas.Bordism.UnitSquare
import Canon.Lemmas.Checks.OpenClosed.TwoFaces
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Manifold.ModelChange

/-!
# The faces cut out by a collar

Open-closed cobordisms are modelled on the product of two half lines, manifolds with faces on the
quadrant of the plane; the two models are identified.  A collar of a compact curve in a surface
with corners, all of whose corners are end points of the curve, splits the boundary into two faces:
the curve, and the rest of the boundary together with the corners.

## Main definitions and results

* `Checks.overQuadrant W`, `Checks.overQuarterPlane V`: a surface over the other model.
* `Checks.isTwoFaces_of_collar`: the two faces.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold ChartedSpace SquareTwoBordism

noncomputable section

namespace Checks

/-- The identification of the product of two half lines with the quadrant, as a change of models. -/
abbrev toQuadrant : OpenPartialHomeomorph
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (EuclideanQuadrant 2) :=
  quadEquiv.toOpenPartialHomeomorph

/-- The change of models is smooth. -/
theorem contMDiffOn_toQuadrant :
    ContMDiffOn quarterPlane (𝓠 2) ∞ toQuadrant toQuadrant.source :=
  contMDiffOn_of_model_eq (Φ := pairCLE) (U := univ) quadEquiv.continuous.continuousOn
    pairCLE.contDiff.contDiffOn (subset_univ _) fun z _ => quad_comp z

/-- The inverse change of models is smooth. -/
theorem contMDiffOn_toQuadrant_symm :
    ContMDiffOn (𝓠 2) quarterPlane ∞ toQuadrant.symm toQuadrant.target :=
  contMDiffOn_of_model_eq (Φ := pairCLE.symm) (U := univ) quadEquiv.symm.continuous.continuousOn
    pairCLE.symm.contDiff.contDiffOn (subset_univ _) fun z _ => by
      have h := quad_comp (quadEquiv.symm z)
      rw [Homeomorph.apply_symm_apply] at h
      rw [h, ContinuousLinearEquiv.symm_apply_apply]
      rfl

/-- All values of charts lie in the source of the change of models. -/
theorem chartAt_mem_source {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W] (w : W) :
    chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) w w ∈ toQuadrant.source :=
  trivial

/-- All values of charts lie in the source of the inverse change of models. -/
theorem chartAt_mem_symm_source {V : Type*} [TopologicalSpace V]
    [ChartedSpace (EuclideanQuadrant 2) V] (v : V) :
    chartAt (EuclideanQuadrant 2) v v ∈ toQuadrant.symm.source :=
  trivial

/-- A surface over the product of two half lines, charted over the quadrant. -/
abbrev OverQuadrant (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W] : Type _ :=
  ModelChange toQuadrant W chartAt_mem_source

/-- A surface over the quadrant, charted over the product of two half lines. -/
abbrev OverQuarterPlane (V : Type*) [TopologicalSpace V]
    [ChartedSpace (EuclideanQuadrant 2) V] : Type _ :=
  ModelChange toQuadrant.symm V chartAt_mem_symm_source

section Models

variable (W : Type*) [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
  [IsManifold quarterPlane ∞ W]

instance : IsManifold (𝓠 2) ∞ (OverQuadrant W) :=
  ModelChange.isManifold quarterPlane _ contMDiffOn_toQuadrant contMDiffOn_toQuadrant_symm W _

/-- The identity of a surface, as a change of models. -/
def overQuadrant : W ≃ₘ^∞⟮quarterPlane, 𝓠 2⟯ OverQuadrant W :=
  ModelChange.diffeomorph quarterPlane (𝓠 2) contMDiffOn_toQuadrant contMDiffOn_toQuadrant_symm W _

variable (V : Type*) [TopologicalSpace V] [ChartedSpace (EuclideanQuadrant 2) V]
  [IsManifold (𝓠 2) ∞ V]

instance : IsManifold quarterPlane ∞ (OverQuarterPlane V) :=
  ModelChange.isManifold (𝓠 2) _ contMDiffOn_toQuadrant_symm contMDiffOn_toQuadrant V _

/-- The identity of a surface, as a change of models. -/
def overQuarterPlane : V ≃ₘ^∞⟮𝓠 2, quarterPlane⟯ OverQuarterPlane V :=
  ModelChange.diffeomorph (𝓠 2) quarterPlane contMDiffOn_toQuadrant_symm contMDiffOn_toQuadrant V _

variable {V}

/-- The corners are the same for both models. -/
theorem isCornerPoint_overQuarterPlane_iff (x : V) :
    IsCornerPoint (overQuarterPlane V x) ↔ cornerIndex (m := 2) x = 2 := by
  rw [cornerIndex_eq_two_iff_forall, Fin.forall_fin_two]
  set z := chartAt (EuclideanQuadrant 2) x x
  change (((quadEquiv.symm z).1.1, (quadEquiv.symm z).2.1) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 0 ↔ _
  rw [Prod.mk_eq_zero]
  exact and_congr ⟨fun h => congrFun (congrArg WithLp.ofLp h) 0, fun h => eq_zero_of_apply_zero h⟩
    ⟨fun h => congrFun (congrArg WithLp.ofLp h) 0, fun h => eq_zero_of_apply_zero h⟩

end Models

section Collar

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanQuadrant 2) V]
  [IsManifold (𝓠 2) ∞ V] {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 1) P]
  [IsManifold (𝓡∂ 1) ∞ P] {c : EuclideanHalfSpace 1 × P → V}

omit [IsManifold (𝓡∂ 1) ∞ P] in
/-- A boundary point of a curve has coordinate zero. -/
theorem extChartAt_eq_zero_iff (z : P) :
    extChartAt (𝓡∂ 1) z z = 0 ↔ z ∈ (𝓡∂ 1).boundary P := by
  change _ ↔ extChartAt (𝓡∂ 1) z z ∈ frontier (range (𝓡∂ 1))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h => by rw [h]; rfl, fun h => eq_zero_of_apply_zero (Eq.symm h)⟩

omit [IsManifold (𝓡∂ 1) ∞ P] in
/-- The corners of a half-open cylinder are the end points of its bottom. -/
theorem isCornerPoint_prod_iff (t : EuclideanHalfSpace 1) (z : P) :
    IsCornerPoint (t, z) ↔ t = halfLineMk 0 ∧ z ∈ (𝓡∂ 1).boundary P := by
  have h : extChartAt quarterPlane (t, z) (t, z) =
      (extChartAt (𝓡∂ 1) t t, extChartAt (𝓡∂ 1) z z) := by
    rw [extChartAt_prod]
    rfl
  rw [IsCornerPoint, h, Prod.mk_eq_zero, extChartAt_eq_zero_iff, extChartAt_eq_zero_iff,
    mem_boundary_euclideanHalfSpace_iff]
  refine and_congr_left fun _ => ⟨fun ht => halfLine_ext ?_, fun ht => ?_⟩
  · rw [halfLineCoord_mk, max_self]
    exact ht
  · rw [ht]
    exact halfLineCoord_mk_of_nonneg le_rfl

/-- The corners of a surface in the image of a collar. -/
theorem cornerIndex_collar_eq_two_iff (hc : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c)
    (t : EuclideanHalfSpace 1) (z : P) :
    cornerIndex (m := 2) (c (t, z)) = 2 ↔ t = halfLineMk 0 ∧ z ∈ (𝓡∂ 1).boundary P := by
  rw [← isCornerPoint_overQuarterPlane_iff, ← isCornerPoint_prod_iff]
  exact IsLocalDiffeomorphAt.isCornerPoint_iff (f := overQuarterPlane V ∘ c)
    ((hc (t, z)).comp quarterPlane _ ((overQuarterPlane V).isLocalDiffeomorph _))

omit [IsManifold (𝓠 2) ∞ V] [IsManifold (𝓡∂ 1) ∞ P] in
/-- The boundary points of a surface in the image of a collar. -/
theorem isBoundaryPoint_collar_iff (hc : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c)
    (t : EuclideanHalfSpace 1) (z : P) :
    c (t, z) ∈ (𝓠 2).boundary V ↔ t = halfLineMk 0 ∨ z ∈ (𝓡∂ 1).boundary P := by
  have h : (t, z) ∈ quarterPlane.boundary (EuclideanHalfSpace 1 × P) ↔
      c (t, z) ∈ (𝓠 2).boundary V := (hc (t, z)).isBoundaryPoint_iff (by simp)
  rw [← h, ModelWithCorners.boundary_prod]
  have ht : t ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ t = halfLineMk 0 := by
    rw [mem_boundary_euclideanHalfSpace_iff]
    refine ⟨fun ht => halfLine_ext ?_, fun ht => ?_⟩
    · rw [halfLineCoord_mk, max_self]
      exact ht
    · rw [ht]
      exact halfLineCoord_mk_of_nonneg le_rfl
  exact ⟨fun h => h.elim (fun h => Or.inr h.2) fun h => Or.inl (ht.1 h.1),
    fun h => h.elim (fun h => Or.inr ⟨ht.2 h, trivial⟩) fun h => Or.inl ⟨trivial, h⟩⟩

variable [CompactSpace P] [T2Space V]

/-- **The two faces cut out by a collar.**  Let `c` be a collar of a compact curve in a surface with
corners, whose corners are all end points of the curve.  The curve on one hand, and the boundary
without the interior of the curve on the other, are the faces of an ⟨2⟩-manifold. -/
theorem isTwoFaces_of_collar (hc : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c) (hci : Injective c)
    (hcorner : ∀ v : V, cornerIndex (m := 2) v = 2 → v ∈ range fun z => c (halfLineMk 0, z)) :
    IsTwoFaces ![range fun z => c (halfLineMk 0, z),
      (𝓠 2).boundary V \ (fun z => c (halfLineMk 0, z)) '' (𝓡∂ 1).interior P] := by
  have hcc : Continuous c := hc.contMDiff.continuous
  have hbc : Continuous fun z => c (halfLineMk 0, z) := hcc.comp (Continuous.prodMk_right _)
  have hbi : Injective fun z => c (halfLineMk 0, z) := fun z z' h => congrArg Prod.snd (hci h)
  have hint : ∀ z, z ∉ (𝓡∂ 1).interior P ↔ z ∈ (𝓡∂ 1).boundary P := fun z =>
    (not_congr ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z)).trans not_not
  have hopen : IsOpen (c '' (univ ×ˢ (𝓡∂ 1).interior P)) :=
    hc.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod ((𝓡∂ 1).isOpen_interior (n := ∞) (by simp)))
  have hdiff : (𝓠 2).boundary V \ (fun z => c (halfLineMk 0, z)) '' (𝓡∂ 1).interior P =
      (𝓠 2).boundary V \ c '' (univ ×ˢ (𝓡∂ 1).interior P) := by
    refine Set.ext fun v => and_congr_right fun hv => not_congr ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨mem_univ _, hz⟩, rfl⟩
    · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
      have ht := ((isBoundaryPoint_collar_iff hc t z).1 hv).resolve_right fun h =>
        (hint z).2 h hz
      exact ⟨z, hz, by rw [ht]⟩
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact (isCompact_range hbc).isClosed
    · change IsClosed (_ \ _)
      rw [hdiff]
      exact ((𝓠 2).isClosed_boundary (n := ∞) (by simp)).sdiff hopen
  · refine Subset.antisymm (iUnion_subset fun i => ?_) fun v hv => ?_
    · fin_cases i
      · rintro _ ⟨z, rfl⟩
        exact (isBoundaryPoint_collar_iff hc _ z).2 (Or.inl rfl)
      · exact sdiff_subset
    · by_cases h : v ∈ (fun z => c (halfLineMk 0, z)) '' (𝓡∂ 1).interior P
      · exact mem_iUnion.2 ⟨0, image_subset_range _ _ h⟩
      · exact mem_iUnion.2 ⟨1, hv, h⟩
  · rintro _ ⟨z, rfl⟩ h1
    exact (cornerIndex_collar_eq_two_iff hc _ z).2
      ⟨rfl, (hint z).1 fun hz => h1.2 (mem_image_of_mem _ hz)⟩
  · intro v hv i
    obtain ⟨z, rfl⟩ := hcorner v hv
    have hz := ((cornerIndex_collar_eq_two_iff hc _ z).1 hv).2
    fin_cases i
    · -- move away along the side of the collar
      have ht : Tendsto (fun t : ℝ => c (halfLineMk t, z)) (𝓝[>] 0) (𝓝 (c (halfLineMk 0, z))) :=
        ((hcc.comp (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with t ht0
      refine ⟨(isBoundaryPoint_collar_iff hc _ z).2 (Or.inr hz), ?_⟩
      rintro ⟨z', hz'⟩
      have h1 := congrArg (fun p : EuclideanHalfSpace 1 × P => halfLineCoord p.1) (hci hz')
      simp only [halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ)),
        halfLineCoord_mk_of_nonneg (le_of_lt (mem_Ioi.1 ht0))] at h1
      exact (mem_Ioi.1 ht0).ne h1
    · -- move away along the curve
      refine closure_mono ?_ (image_closure_subset_closure_image hbc
        (mem_image_of_mem _ ((𝓡∂ 1).dense_interior (M := P) z)))
      rintro _ ⟨z', hz', rfl⟩
      exact ⟨(isBoundaryPoint_collar_iff hc _ z').2 (Or.inl rfl),
        fun h => h.2 (mem_image_of_mem _ hz')⟩

end Collar

end Checks
