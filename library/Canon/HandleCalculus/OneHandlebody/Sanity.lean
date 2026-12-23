/-
Tests for 4-dimensional 1-handlebodies.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.HandleCalculus.OneHandlebody
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.HandleCalculus.OneHandlebody.Model
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.SublevelOfLevelSet
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Models.HandleCalculus.OneHandlebodyProduct
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tests for 1-handlebodies

* Examples: for every `k` the model with its smooth structure; the closed 4-ball for `k = 0`.
* The model is the source's manifold: with one handle every 1-handlebody is `S¹ × B³` up to
  diffeomorphism, and its interior points are those with negative height.
* The 1-handlebodies are the manifolds diffeomorphic to the model.
* Values: the fundamental group is free of rank `k`, so `k` is determined.
* Properties: a 1-handlebody is compact, Hausdorff and path connected, the notion is invariant
  under diffeomorphism, and the boundary of every one is a 3-manifold smoothly embedded in it.
* Property: the boundary is homeomorphic to the frontier of the model.
* A 1-handlebody is orientable and connected, so one 0-handle and orientable 1-handles only.
* Non-examples: the ball has no handle; two balls are not connected; a non-orientable manifold;
  the half-space is not compact.
-/

namespace HandleCalculus.OneHandlebodySanity

open Set Function
open scoped Manifold ContDiff

noncomputable section

open OneHandlebody

section

attribute [local instance] OneHandlebody.chartedSpace

/-- Example: the model with `k` handles, for every `k`. -/
theorem isOneHandlebody_model (k : ℕ) :
    haveI := OneHandlebody.isManifold k
    IsOneHandlebody k (Trisection.model k) :=
  ⟨_, isSmoothEmbedding_val k, Subtype.range_coe⟩

/-- The boundary points of the model are the points of height zero, the frontier in `ℝ⁴`. -/
theorem boundary_model (k : ℕ) :
    Subtype.val '' (𝓡∂ 4).boundary (Trisection.model k) = frontier (Trisection.model k) := by
  have hH : ContDiff ℝ ∞ fun q => -Model.height k q := (Model.contDiff_height k).neg
  have key : ∀ x : Trisection.model k,
      (𝓡∂ 4).IsInteriorPoint x ↔ Model.height k x < 0 := fun x => by
    obtain ⟨c, hc, hcx⟩ := Manifold.exists_domainChart_sublevel (m := 3)
      (F := EuclideanSpace ℝ (Fin 0)) (Φ := fun _ => 0) (H := fun q => -Model.height k q)
      (K := Trisection.model k) contDiff_const
      (fun _ _ y => ⟨0, Subsingleton.elim _ _⟩) hH
      (fun y => by simp [Model.mem_model_iff])
      (fun y _ h0 => by
        have hne := Model.fderiv_height_ne_zero (neg_eq_zero.1 h0)
        obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (Model.height k) y v ≠ 0 := by
          by_contra h
          push Not at h
          exact hne (ContinuousLinearMap.ext h)
        rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const _)
          (hH.differentiable (by simp) y)]
        rintro ⟨a, t⟩
        refine ⟨(t / -(fderiv ℝ (Model.height k) y v)) • v, Prod.ext (Subsingleton.elim _ _) ?_⟩
        simp [fderiv_fun_neg]
        field_simp)
      (by simp) x
    rw [Manifold.DomainChart.isInteriorPoint_iff (exists_domainChart k) c x hc,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact hcx.trans neg_pos
  rw [Model.frontier_model]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine (Model.mem_model_iff.1 x.2).antisymm ?_
    by_contra h
    exact (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint (x := x)).1 hx)
      ((key x).2 (not_le.1 h))
  · intro hq
    refine ⟨⟨q, Model.mem_model_iff.2 (le_of_eq hq)⟩, ?_, rfl⟩
    show (𝓡∂ 4).IsBoundaryPoint _
    rw [(𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint, key]
    exact not_lt.2 (ge_of_eq hq)

end

/-- Example: the closed ball is the 1-handlebody without handles. -/
theorem isOneHandlebody_closedBall : IsOneHandlebody 0 (Manifold.ClosedBall 4) := by
  refine ⟨Manifold.ClosedBall.val, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv
    (by simp) Manifold.ClosedBall.contMDiff_val (fun _ _ h => Manifold.ClosedBall.ext h)
    Manifold.ClosedBall.injective_mfderiv_val, ?_⟩
  ext q
  rw [Model.mem_model_iff, Model.height, Surface.StandardModel.profile]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hn : ‖q‖ ≤ 1 ↔ q 2 ^ 2 + q 3 ^ 2 - (1 - q 0 ^ 2 - q 1 ^ 2) ≤ 0 := by
    rw [← sq_le_one_iff₀ (norm_nonneg q), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, rfl⟩
    exact hn.1 x.norm_val_le
  · exact fun h => ⟨Manifold.ClosedBall.mk q (hn.2 h), rfl⟩

section

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {k l : ℕ}

/-- A 1-handlebody is homeomorphic to the model. -/
theorem nonempty_homeomorph_model (h : IsOneHandlebody k W) :
    Nonempty (W ≃ₜ Trisection.model k) := by
  obtain ⟨ι, hι, hr⟩ := h
  exact ⟨hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- Property: a 1-handlebody is compact, Hausdorff and path connected. -/
theorem compact_t2_pathConnected (h : IsOneHandlebody k W) :
    CompactSpace W ∧ T2Space W ∧ PathConnectedSpace W := by
  obtain ⟨e⟩ := nonempty_homeomorph_model h
  have : CompactSpace (Trisection.model k) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model k)
  have : PathConnectedSpace (Trisection.model k) :=
    isPathConnected_iff_pathConnectedSpace.1 (Model.isPathConnected_model k)
  exact ⟨e.symm.compactSpace, e.symm.t2Space, e.symm.surjective.pathConnectedSpace e.symm.continuous⟩

/-- Value: the fundamental group is free of rank `k`. -/
theorem nonempty_fundamentalGroup_mulEquiv (h : IsOneHandlebody k W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* FreeGroup (Fin k)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_model h
  have : PathConnectedSpace (Trisection.model k) :=
    isPathConnected_iff_pathConnectedSpace.1 (Model.isPathConnected_model k)
  obtain ⟨ψ⟩ := nonempty_mulEquiv_freeGroup k (e x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans ψ⟩

/-- Value: the number of handles is determined by the manifold. -/
theorem handles_unique (h : IsOneHandlebody k W) (h' : IsOneHandlebody l W) : k = l := by
  obtain ⟨-, -, hp⟩ := compact_t2_pathConnected h
  obtain ⟨a⟩ := nonempty_fundamentalGroup_mulEquiv h (Classical.arbitrary W)
  obtain ⟨b⟩ := nonempty_fundamentalGroup_mulEquiv h' (Classical.arbitrary W)
  exact rank_unique (a.symm.trans b)

/-- The source's manifold: with one handle it is `S¹ × B³` up to diffeomorphism. -/
theorem nonempty_diffeomorph_circle_prod_ball (h : IsOneHandlebody 1 W) :
    Nonempty (W ≃ₘ⟮𝓡∂ 4, (𝓡 1).prod (𝓡∂ 3)⟯ Circle × Manifold.ClosedBall 3) :=
  OneHandlebody.nonempty_diffeomorph_circle_prod_ball h

/-- Property: the notion is invariant under diffeomorphism. -/
theorem isOneHandlebody_of_diffeomorph {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    (φ : W' ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (h : IsOneHandlebody k W) : IsOneHandlebody k W' := by
  obtain ⟨hc, -, -⟩ := compact_t2_pathConnected h
  have : CompactSpace W' := φ.toHomeomorph.symm.compactSpace
  obtain ⟨ι, hι, hr⟩ := h
  refine ⟨ι ∘ φ, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (hι.contMDiff.comp φ.contMDiff) (hι.isEmbedding.injective.comp φ.injective) fun x => ?_,
    by rw [EquivLike.range_comp ι φ, hr]⟩
  rw [mfderiv_comp x (hι.contMDiff.mdifferentiableAt (by simp))
    (φ.contMDiff.mdifferentiableAt (by simp))]
  exact ((hι.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp)).comp
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The source's notion: the 1-handlebodies with `k` handles are the manifolds diffeomorphic to
the model. -/
theorem isOneHandlebody_iff_nonempty_diffeomorph :
    letI := OneHandlebody.chartedSpace k
    IsOneHandlebody k W ↔ Nonempty (W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Trisection.model k) := by
  let _ := OneHandlebody.chartedSpace k
  have := OneHandlebody.isManifold k
  refine ⟨fun h => ?_, fun ⟨φ⟩ => isOneHandlebody_of_diffeomorph φ (isOneHandlebody_model k)⟩
  obtain ⟨hc, -, -⟩ := compact_t2_pathConnected h
  obtain ⟨ι, hι, hr⟩ := h
  have hv := isSmoothEmbedding_val k
  let e : W ≃ₜ Trisection.model k := hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : ∀ y, ι (e.symm y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rfl
  refine ⟨⟨e.toEquiv, fun x => ?_, fun y => ?_⟩⟩
  · exact Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hv.contMDiff hι.contMDiff
      e.continuous (fun _ => rfl) ((hv.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp))
  · exact Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hι.contMDiff hv.contMDiff
      e.symm.continuous he ((hι.isImmersion.isImmersionAt _).mfderiv_injective (k := ∞) (by simp))

/-- The boundary of every 4-manifold with boundary, in particular of a 1-handlebody, is a
3-manifold that is smoothly embedded in it. -/
theorem exists_boundary_embedding :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W),
      IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) ∧
      Manifold.IsSmoothEmbedding (𝓡 3) (𝓡∂ 4) ∞
        (Subtype.val : (𝓡∂ 4).boundary W → W) :=
  ⟨Manifold.BoundaryChart.boundaryChartedSpace 4 W, Manifold.BoundaryChart.isManifold_boundary 4 W,
    Manifold.BoundaryChart.isSmoothEmbedding_subtypeVal _
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W)⟩

/-- Property: the boundary of a 1-handlebody is homeomorphic to the frontier of the model. -/
theorem nonempty_homeomorph_boundary (h : IsOneHandlebody k W) :
    Nonempty ((𝓡∂ 4).boundary W ≃ₜ frontier (Trisection.model k)) := by
  let _ := OneHandlebody.chartedSpace k
  have := OneHandlebody.isManifold k
  obtain ⟨φ⟩ := (isOneHandlebody_iff_nonempty_diffeomorph (W := W)).1 h
  exact ⟨(φ.toHomeomorph.image _).trans ((Homeomorph.setCongr
    (φ.image_boundary (by simp))).trans ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (boundary_model k))))⟩

end

/-- Property: a 1-handlebody is orientable. -/
theorem isOrientable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {k : ℕ} (h : IsOneHandlebody k W) :
    Manifold.IsOrientableB (𝓡∂ 4) W := by
  obtain ⟨ι, hι, -⟩ := h
  refine Manifold.IsOrientableB.of_bijective_mfderiv
    ⟨Manifold.Orientation.ofModel (I := 𝓡 4) (Module.finBasis ℝ _).orientation⟩
    (hι.contMDiff.of_le (by simp)) fun x => ?_
  have hi := (hι.isImmersion.isImmersionAt x).mfderiv_injective (k := ∞) (by simp)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡∂ 4) (𝓡 4) ι x
  have hL : Function.Surjective L.toLinearMap := LinearMap.surjective_of_injective hi
  exact ⟨hi, hL⟩

/-- Non-example: a non-orientable manifold, such as the twisted bundle of 3-balls over the
circle, is no 1-handlebody. -/
theorem not_isOneHandlebody_of_not_isOrientable {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (hW : ¬ Manifold.IsOrientableB (𝓡∂ 4) W) (k : ℕ) : ¬ IsOneHandlebody k W :=
  fun h => hW (isOrientable h)

/-- Non-example: two balls, with two 0-handles, are not connected. -/
theorem not_isOneHandlebody_two_balls (k : ℕ) :
    ¬ IsOneHandlebody k (Manifold.ClosedBall 4 ⊕ Manifold.ClosedBall 4) := by
  intro h
  obtain ⟨-, -, hp⟩ := compact_t2_pathConnected h
  let b : Manifold.ClosedBall 4 := Manifold.ClosedBall.mk 0 (by simp)
  have hl : IsClopen (Set.range (Sum.inl : Manifold.ClosedBall 4 → _ ⊕ Manifold.ClosedBall 4)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  obtain ⟨y, hy⟩ := (hl.eq_univ ⟨_, b, rfl⟩).ge (Set.mem_univ (Sum.inr b))
  cases hy

/-- Non-example: the ball is no 1-handlebody with a handle. -/
theorem not_isOneHandlebody_closedBall (k : ℕ) :
    ¬ IsOneHandlebody (k + 1) (Manifold.ClosedBall 4) := fun h =>
  Nat.succ_ne_zero k (handles_unique h isOneHandlebody_closedBall)

/-- Non-example: the model without handles is no 1-handlebody with a handle. -/
theorem not_isOneHandlebody_model_zero (k : ℕ) :
    letI := OneHandlebody.chartedSpace 0
    haveI := OneHandlebody.isManifold 0
    ¬ IsOneHandlebody (k + 1) (Trisection.model 0) :=
  let _ := OneHandlebody.chartedSpace 0
  have := OneHandlebody.isManifold 0
  fun h => Nat.succ_ne_zero k (handles_unique h (isOneHandlebody_model 0))

/-- Non-example: the half-space, which is not compact, is no 1-handlebody. -/
theorem not_isOneHandlebody_halfSpace (k : ℕ) : ¬ IsOneHandlebody k (EuclideanHalfSpace 4) := by
  intro h
  obtain ⟨hc, -, -⟩ := compact_t2_pathConnected h
  have hval : Continuous fun x : EuclideanHalfSpace 4 => x.val 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_range hval).bddAbove
  have h1 := hM ⟨⟨EuclideanSpace.single 0 (|M| + 1), by simp; positivity⟩, rfl⟩
  simp at h1
  linarith [le_abs_self M]

end

end HandleCalculus.OneHandlebodySanity
