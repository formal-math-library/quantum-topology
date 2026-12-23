/-
The boundary of a compact oriented curve has total sign zero.
-/
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# The boundary points of curves

A compact oriented curve has as many positive as negative boundary points. This is Stokes' theorem
for the constant function `1` (`ComplementaryLemmas.ChainBoundary.sum_sign_boundary_eq_zero`). So the
points of a boundary of a chain of dimension one, counted with signs and coefficients, add up to
zero (`ComplementaryLemmas.ChainBoundary.pointSum_one_of_isChainBoundary`). For this the charts of a curve
in the quadrant of dimension one are read in the half-space of dimension one.
-/

noncomputable section

universe u

namespace ComplementaryLemmas.ChainBoundary

open Set Function Filter Manifold Module
open scoped ContDiff Topology

section Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]

open Classical in
/-- The boundary points of a compact oriented curve have total sign zero: Stokes' theorem for the
constant function `1`. The sign of a boundary point is `-1` when the inward direction is
positive. -/
theorem sum_sign_boundary_eq_zero (o : Manifold.Orientation (𝓡∂ 1) M) {N : Type*} [Fintype N]
    {j : N → M} (hj : Injective j) (hr : range j = (𝓡∂ 1).boundary M) :
    ∑ q, (if o.toFun (j q) = Manifold.Orientation.line then (-1 : ℝ) else 1) = 0 := by
  let : TopologicalSpace N := ⊥
  have : DiscreteTopology N := ⟨rfl⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) N := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ N := IsManifold.of_discreteTopology _
  have hjs : ContMDiff (𝓡 0) (𝓡∂ 1) ∞ j := contMDiff_of_discreteTopology
  let e₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := (Orientation.euclidean 0).toFun 0
  let oN : Manifold.Orientation (𝓡 0) N := {
    toFun := fun q ↦ if o.toFun (j q) = Manifold.Orientation.line then -e₀ else e₀
    locally_const := fun q ↦ by
      filter_upwards [(isOpen_discrete {q}).mem_nhds rfl] with q' hq'
      obtain rfl : q' = q := hq'
      refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), fun v ↦
        (tangentCoordChange_self (I := 𝓡 0) (mem_extChartAt_source q')).symm, ?_⟩
      exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 0)) _) _ }
  have hN : ∀ (q : N) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 0))), b.orientation = oN.toFun q ↔
        o.toFun (j q) ≠ Manifold.Orientation.line := fun q b ↦ by
    rw [Orientation.orientation_eq_euclidean_zero b 0]
    show e₀ = (if _ then -e₀ else e₀) ↔ _
    split_ifs with h
    · exact iff_of_false (Module.Ray.ne_neg_self _) (not_not.2 h)
    · exact iff_of_true rfl h
  have hb : oN.IsBoundary j o := by
    refine ⟨hjs.of_le (by simp), (hjs.continuous.isClosedEmbedding hj).isEmbedding, hr,
      fun q ↦ injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _,
      Orientation.finrank_point_add_one, fun q b c hc0 _ ↦ ?_⟩
    have hneg := ((isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2
    refine (hN q b).trans ?_
    have hc : c.orientation ≠ Manifold.Orientation.line := fun h ↦
      hneg.not_gt ((Bordism.Corners.orientation_eq_line_iff c).1 h)
    rcases c.orientation_eq_or_eq_neg Manifold.Orientation.line with h | h
    · exact absurd h.symm hc
    · rw [h]
      rcases c.orientation_eq_or_eq_neg (o.toFun (j q)) with h' | h' <;> rw [h']
      · exact iff_of_true (Module.Ray.ne_neg_self _) rfl
      · exact iff_of_false (fun h ↦ h rfl) (Module.Ray.ne_neg_self _)
  have h := hb.integral_extDeriv_eq hjs (isSmoothForm_constOfIsEmpty_const (1 : ℝ))
  rw [extDeriv_constOfIsEmpty_const] at h
  rw [integral_eq_sum_of_zero_dim] at h
  have h0 : integral (𝓡∂ 1) o (0 : (x : M) → TangentSpace (𝓡∂ 1) x [⋀^Fin 1]→L[ℝ] ℝ) = 0 := by
    rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm]
    exact finsum_eq_zero_of_forall_eq_zero fun c ↦
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ smul_zero _
  refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) (h.symm.trans h0)
  refine Eq.trans ?_ (mul_one _).symm
  show _ = frameSign (if _ then -e₀ else e₀) _
  split_ifs
  exacts [(frameSign_euclidean_zero 0 _).2.symm, (frameSign_euclidean_zero 0 _).1.symm]

end Curve

section Quadrant

open Bordism.Corners

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 1) M]

variable (M) in
/-- A manifold with charts in the half line `[0, ∞)`, read as a manifold with boundary. -/
abbrev halfLineCharts : ChartedSpace (EuclideanHalfSpace 1) M where
  atlas := (fun e ↦ e.trans halfSpaceEquivQuadrant.symm.toOpenPartialHomeomorph) ''
    atlas (EuclideanQuadrant 1) M
  chartAt p := (chartAt (EuclideanQuadrant 1) p).trans
    halfSpaceEquivQuadrant.symm.toOpenPartialHomeomorph
  mem_chart_source p := ⟨mem_chart_source _ p, mem_univ _⟩
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas _ p)

attribute [local instance] halfLineCharts

/-- On the half line the inverses of the two models agree. -/
theorem halfLine_symm_eq {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ range (𝓡∂ 1)) :
    halfSpaceEquivQuadrant ((𝓡∂ 1).symm y) = (modelWithCornersEuclideanQuadrant 1).symm y := by
  rw [← quadrant_symm_eq y (range_quadrant_one ▸ hy), Homeomorph.apply_symm_apply]

/-- The charts in the half line are smooth for the model with boundary. -/
theorem isManifold_halfLineCharts [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M] :
    IsManifold (𝓡∂ 1) ∞ M := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := ((contDiffGroupoid ∞ (modelWithCornersEuclideanQuadrant 1)).compatible he he').1
  refine h.congr_mono ?_ ?_
  · rintro y ⟨-, hr⟩
    show (𝓡∂ 1) (halfSpaceEquivQuadrant.symm (e' (e.symm (halfSpaceEquivQuadrant
      ((𝓡∂ 1).symm y))))) = _
    rw [halfLine_symm_eq hr]
    rfl
  · rintro y ⟨hy, hr⟩
    have hy' : halfSpaceEquivQuadrant ((𝓡∂ 1).symm y) ∈ (e.symm.trans e').source :=
      ⟨hy.1.2, hy.2.1⟩
    rw [halfLine_symm_eq hr] at hy'
    exact ⟨hy', range_quadrant_one ▸ hr⟩

variable [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M]

attribute [local instance] isManifold_halfLineCharts

/-- The changes of coordinates are the same for the two models. -/
theorem tangentCoordChange_halfLineCharts (x y z : M) :
    tangentCoordChange (𝓡∂ 1) x y z =
      tangentCoordChange (modelWithCornersEuclideanQuadrant 1) x y z := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hpt : extChartAt (𝓡∂ 1) x z = extChartAt (modelWithCornersEuclideanQuadrant 1) x z := rfl
  have h : EqOn (extChartAt (𝓡∂ 1) y ∘ (extChartAt (𝓡∂ 1) x).symm)
      (extChartAt (modelWithCornersEuclideanQuadrant 1) y ∘
        (extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm) (range (𝓡∂ 1)) := fun u hu ↦ by
    show (𝓡∂ 1) (halfSpaceEquivQuadrant.symm (chartAt (EuclideanQuadrant 1) y
      ((chartAt (EuclideanQuadrant 1) x).symm (halfSpaceEquivQuadrant ((𝓡∂ 1).symm u))))) = _
    rw [halfLine_symm_eq hu]
    rfl
  rw [hpt, range_quadrant_one]
  exact fderivWithin_congr h (h (range_quadrant_one ▸ mem_range_self _))

/-- An orientation of a curve with charts in the half line, read for the model with boundary. -/
def halfLineOrientation (o : M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1))
    (ho : ∀ p : M, ∀ᶠ y in 𝓝 p, ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
        _root_.Orientation.map (Fin 1) e (o y) = o p) : Manifold.Orientation (𝓡∂ 1) M where
  toFun p := _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 1))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm) (o p)
  locally_const p := by
    filter_upwards [ho p, chart_source_mem_nhds (EuclideanHalfSpace 1) p] with y hy hs
    refine ⟨tangentCoordChangeEquiv (I := 𝓡∂ 1) hs, fun v ↦ rfl, ?_⟩
    rw [← hy (tangentCoordChangeEquiv (I := 𝓡∂ 1) hs)
      (funext fun v ↦ DFunLike.congr_fun (tangentCoordChange_halfLineCharts y p y) v)]
    generalize o y = r
    induction r using Module.Ray.ind with | h x hx => rfl

/-- The sign of an orientation is the same for the two models. -/
theorem halfLineOrientation_eq_line_iff
    (o : M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1)) (ho) (p : M) :
    (halfLineOrientation o ho).toFun p = Manifold.Orientation.line ↔ o p = lineOrientation := by
  have : Manifold.Orientation.line = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 1))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm) lineOrientation :=
    Basis.orientation_reindex _ _
  rw [this]
  exact (_root_.Orientation.reindex ℝ _ _).injective.eq_iff

omit [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M] in
/-- The boundary points are the same for the two models. -/
theorem boundary_halfLineCharts :
    (𝓡∂ 1).boundary M = (modelWithCornersEuclideanQuadrant 1).boundary M := by
  ext p
  show extChartAt (𝓡∂ 1) p p ∈ frontier (range (𝓡∂ 1)) ↔ _
  rw [← range_quadrant_one]
  rfl

end Quadrant

section Pieces

attribute [local instance] halfLineCharts isManifold_halfLineCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

open Classical in
/-- The boundary of a compact oriented curve has total sign zero. -/
theorem pointSum_one_of_isPieceBoundary {σ : OrientedCornerMap.{u} I X 1}
    {b : GeometricChain.{u} I X 0} (hb : IsPieceBoundary σ b) : pointSum (fun _ ↦ 1) b = 0 := by
  obtain ⟨m, τ, s, ι, rfl, -, hcover, hinj', ho'⟩ := hb
  have hfin : ∀ j, Finite (τ j).carrier := fun j ↦ finite_carrier _
  have : ∀ j, Fintype (τ j).carrier := fun j ↦ Fintype.ofFinite _
  let incl : (Σ j, (τ j).carrier) → σ.carrier := fun q ↦ ι q.1 q.2
  have hint : ∀ j (p : (τ j).carrier),
      p ∈ (modelWithCornersEuclideanQuadrant 0).interior (τ j).carrier := fun j p ↦ by
    by_contra h
    obtain ⟨i, -⟩ := (Bordism.Corners.isBoundaryPoint_iff_exists_eq_zero p).1
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).2 h)
    exact i.elim0
  have hinj : Injective incl := fun q q' h ↦ hinj' (hint _ _) (hint _ _) h
  have hrange : range incl = (modelWithCornersEuclideanQuadrant 1).boundary σ.carrier := by
    rw [range_sigma_eq_iUnion_range]
    exact hcover
  have h1 : pointSum (fun _ : X ↦ 1) (∑ j, Finsupp.single (τ j) ((s j : ℤ) : ℚ)) =
      ∑ q : Σ j, (τ j).carrier, ((s q.1 : ℤ) : ℚ) *
        (if (τ q.1).orientation q.2 = positiveOrientation then 1 else -1) := by
    rw [pointSum, ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _)
      (fun τ r r' ↦ add_mul _ _ _), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _), finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_one]
  have h2 : ∀ q : Σ j, (τ j).carrier, ((s q.1 : ℤ) : ℚ) *
      (if (τ q.1).orientation q.2 = positiveOrientation then 1 else -1) =
        if σ.orientation (incl q) = lineOrientation then -1 else 1 := by
    intro q
    obtain ⟨i, hi⟩ := (Bordism.Corners.isBoundaryPoint_iff_exists_eq_zero (incl q)).1
      (show incl q ∈ (modelWithCornersEuclideanQuadrant 1).boundary σ.carrier from
        hrange ▸ mem_range_self q)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have ho := ho' q.1 q.2 (hint _ _) 0 hi finZeroElim
    have hp := positiveOrientation_pos finZeroElim
    have hn := neg_positiveOrientation_neg finZeroElim
    have hne : -positiveOrientation ≠
        (positiveOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :=
      (Module.Ray.ne_neg_self _).symm
    have hσ : σ.orientation (incl q) = lineOrientation ∨
        σ.orientation (incl q) = -lineOrientation := Basis.orientation_eq_or_eq_neg _ _
    rcases hσ with hσ | hσ
    · rw [if_pos hσ]
      rw [show σ.orientation (ι q.1 q.2) = _ from hσ, lineOrientation_pos_iff] at ho
      have ho' := ho.not.1 (by simp)
      rcases Int.units_eq_one_or (s q.1) with hs | hs <;>
        rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty ((τ q.1).orientation q.2) with h | h <;>
        rw [hs, h] at ho' ⊢
      · exact absurd hp (by simpa using ho')
      · simp [hne]
      · simp
      · exact absurd hn (by simpa using ho')
    · have hσ' : σ.orientation (incl q) ≠ lineOrientation := hσ ▸ (Module.Ray.ne_neg_self _).symm
      rw [if_neg hσ']
      rw [show σ.orientation (ι q.1 q.2) = _ from hσ, neg_lineOrientation_pos_iff] at ho
      have ho' := ho.1 (by simp)
      rcases Int.units_eq_one_or (s q.1) with hs | hs <;>
        rcases _root_.Orientation.eq_or_eq_neg_of_isEmpty ((τ q.1).orientation q.2) with h | h <;>
        rw [hs, h] at ho' ⊢
      · simp
      · exact absurd (by simpa using ho') hn.not_gt
      · exact absurd (by simpa using ho') hp.not_gt
      · simp [hne]
  rw [h1, Finset.sum_congr rfl fun q _ ↦ h2 q]
  have h3 := sum_sign_boundary_eq_zero
    (halfLineOrientation σ.orientation σ.orientation_coordChange) hinj
    (hrange.trans boundary_halfLineCharts.symm)
  simp only [halfLineOrientation_eq_line_iff] at h3
  exact_mod_cast h3

/-- The boundary of a chain of dimension one has total sign zero. -/
theorem pointSum_one_of_isChainBoundary {b : GeometricChain.{u} I X 0}
    {c : GeometricChain.{u} I X 1} (hb : IsChainBoundary b c) : pointSum (fun _ ↦ 1) b = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := hb
  rw [Finsupp.linearCombination_apply, Finsupp.sum, pointSum,
    ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  rw [Finsupp.sum_smul_index fun _ ↦ zero_mul _]
  simp only [mul_assoc]
  rw [← Finsupp.mul_sum]
  exact mul_eq_zero_of_right _ (pointSum_one_of_isPieceBoundary (hφ σ hσ))

end Pieces

end ComplementaryLemmas.ChainBoundary

end
