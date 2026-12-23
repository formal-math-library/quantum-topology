/-
Positive bases of the tangent planes of a surface with boundary.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Determinant

/-!
# Positive bases of the tangent planes of a surface

Whether two tangent vectors are, in this order, a positive basis is a sign of their signed area in
coordinates.  Near a boundary point there are boundary points on both sides of it.

## Main results

* `DefectTQFT.FRS.exists_basis_iff_det`: the criterion in any positive basis.
* `DefectTQFT.FRS.exists_sign_exists_basis_iff`: the criterion in the preferred chart.
* `DefectTQFT.FRS.exists_boundary_side`: boundary points on a given side.
-/

open Module
open scoped Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X}

/-- The signed area of two vectors of the plane. -/
def area (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * y 1 - x 1 * y 0

@[simp]
theorem area_self (x : EuclideanSpace ℝ (Fin 2)) : area x x = 0 := by
  simp [area, mul_comm]

theorem area_swap (x y : EuclideanSpace ℝ (Fin 2)) : area y x = -area x y := by
  simp only [area]; ring

/-- A pair is positive exactly when its determinant in a positive basis is positive. -/
theorem exists_basis_iff_det
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p))
    (hc : c.orientation = o.toFun p) (u v : TangentSpace (𝓡∂ 2) p) :
    (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p),
        (∀ i, b i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧
          b.orientation = o.toFun p) ↔
      0 < c.det (fun i => ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) := by
  constructor
  · rintro ⟨b, hb, hbo⟩
    have he : (⇑b) = fun i => ![u, v] (Fin.cast finrank_euclideanSpace_fin i) := funext hb
    rw [← he]
    exact (Basis.orientation_eq_iff_det_pos c b).1 (hc.trans hbo.symm)
  · intro h
    obtain ⟨hli, hsp⟩ := c.is_basis_iff_det.2 (Ne.isUnit h.ne')
    refine ⟨Basis.mk hli hsp.ge, fun i => by simp, ?_⟩
    rw [← hc]
    refine ((Basis.orientation_eq_iff_det_pos c _).2 ?_).symm
    rwa [Basis.coe_mk]

/-- The standard basis of the coordinate plane, indexed as orientations are. -/
def chartBasis (p : X) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)

omit [IsManifold (𝓡∂ 2) 1 X] in
/-- The determinant in the coordinate plane is the area of the coordinates. -/
theorem chartBasis_det (u v : TangentSpace (𝓡∂ 2) p) :
    (chartBasis p).det (fun i => ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) =
      area (show EuclideanSpace ℝ (Fin 2) from u) (show EuclideanSpace ℝ (Fin 2) from v) := by
  have key : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).det
        (fun i => ![x, y] (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) =
      area x y := fun x y => by
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, area, EuclideanSpace.basisFun_repr]
    ring
  exact key u v

/-- In the preferred chart a pair is positive exactly when its area has a given sign. -/
theorem exists_sign_exists_basis_iff (o : Manifold.Orientation (𝓡∂ 2) X) (p : X) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ u v : TangentSpace (𝓡∂ 2) p,
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p),
        (∀ i, b i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧
          b.orientation = o.toFun p) ↔
        0 < σ * area (show EuclideanSpace ℝ (Fin 2) from u) (show EuclideanSpace ℝ (Fin 2) from v) := by
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      finrank ℝ (TangentSpace (𝓡∂ 2) p) := Fintype.card_fin _
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  rcases Basis.orientation_eq_or_eq_neg (chartBasis p) (o.toFun p) with h | h
  · refine ⟨1, one_ne_zero, fun u v => ?_⟩
    rw [exists_basis_iff_det _ h.symm, chartBasis_det, one_mul]
  · refine ⟨-1, by norm_num, fun u v => ?_⟩
    rw [exists_basis_iff_det ((o.toFun p).someBasis hcard) (Orientation.someBasis_orientation _ _),
      ← chartBasis_det]
    have hd := (chartBasis p).det.eq_smul_basis_det ((o.toFun p).someBasis hcard)
    have hneg : (chartBasis p).det ⇑((o.toFun p).someBasis hcard) < 0 := by
      rcases lt_trichotomy ((chartBasis p).det ⇑((o.toFun p).someBasis hcard)) 0 with h' | h' | h'
      · exact h'
      · exact absurd h' ((chartBasis p).isUnit_det _).ne_zero
      · exfalso
        have e := (Basis.orientation_eq_iff_det_pos (chartBasis p) _).2 h'
        rw [Orientation.someBasis_orientation] at e
        exact Module.Ray.ne_neg_self _ (h.trans (congrArg Neg.neg e))
    rw [hd, AlternatingMap.smul_apply, smul_eq_mul]
    constructor
    · intro h'
      nlinarith
    · intro h'
      nlinarith

/-- Near a boundary point there are boundary points, other than those of a given finite set, on
either side of it in the preferred chart. -/
theorem exists_boundary_side [T1Space X] (hp : p ∈ (𝓡∂ 2).boundary X) {O : Set X} (hO : O ∈ 𝓝 p)
    {F : Set X} (hF : F.Finite) {c : ℝ} (hc : c ≠ 0) :
    ∃ x ∈ (𝓡∂ 2).boundary X, x ∈ O ∧ x ∉ F ∧
      0 < (extChartAt (𝓡∂ 2) p x 1 - extChartAt (𝓡∂ 2) p p 1) * c := by
  set e := extChartAt (𝓡∂ 2) p with he
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e p + (t * c) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = e p := by simp [g]
  have hp0 : e p 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ 2)).1 hp
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hrange : ∀ t, g t ∈ Set.range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [g, hp0]
  have htg : Filter.Tendsto g (𝓝 0) (𝓝[Set.range (𝓡∂ 2)] e p) :=
    tendsto_nhdsWithin_iff.2 ⟨hg0 ▸ hg.continuousAt.tendsto, Filter.Eventually.of_forall hrange⟩
  have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ e.target :=
    htg.eventually (extChartAt_target_mem_nhdsWithin p)
  have hcont : Filter.Tendsto (fun t => e.symm (g t)) (𝓝 0) (𝓝 p) := by
    have h := (continuousOn_extChartAt_symm p) (e p) (mem_extChartAt_target p)
    have h' : Filter.Tendsto e.symm (𝓝[e.target] e p) (𝓝 p) := by
      have := h.tendsto
      rwa [extChartAt_to_inv] at this
    exact h'.comp (tendsto_nhdsWithin_iff.2 ⟨hg0 ▸ hg.continuousAt.tendsto, htarget⟩)
  have hF' : ∀ᶠ t in 𝓝 (0 : ℝ), e.symm (g t) ∉ F \ {p} :=
    hcont.eventually ((hF.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ e.target ∧ e.symm (g t) ∈ O ∧ e.symm (g t) ∉ F \ {p} :=
    (htarget.and ((hcont.eventually hO).and hF')).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨htT, htO, htF⟩, ht⟩ := (h1.and self_mem_nhdsWithin).exists
  have hval : e (e.symm (g t)) = g t := e.right_inv htT
  have hne : e.symm (g t) ≠ p := fun h => by
    rw [h] at hval
    have := congrArg (fun y => y 1) hval
    simp [g, hc] at this
    exact ht.ne' this
  refine ⟨e.symm (g t), ?_, htO, fun h => htF ⟨h, hne⟩, ?_⟩
  · have hsrc : e.symm (g t) ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rw [← extChartAt_source (𝓡∂ 2)]
      exact e.map_target htT
    have : (𝓡∂ 2).IsBoundaryPoint (e.symm (g t)) := by
      rw [ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas _ p) hsrc]
      change e (e.symm (g t)) ∈ frontier e.target
      rw [hval, frontier_eq_closure_inter_closure]
      refine ⟨subset_closure htT, closure_mono (Set.compl_subset_compl.2
        (extChartAt_target_subset_range p)) ?_⟩
      have h0 : g t ∈ frontier (Set.range (𝓡∂ 2)) := by
        rw [frontier_range_modelWithCornersEuclideanHalfSpace]
        simp [g, hp0]
      rw [frontier_eq_closure_inter_closure] at h0
      exact h0.2
    exact this
  · rw [hval]
    simp [g]
    nlinarith [mul_pos ht (mul_self_pos.2 hc)]

end DefectTQFT.FRS

end
