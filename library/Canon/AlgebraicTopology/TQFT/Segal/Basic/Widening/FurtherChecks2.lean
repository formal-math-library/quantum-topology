import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section

universe u

namespace ClosedOrientedManifold

open Set Manifold Module
open scoped Manifold ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {d : ℕ}

/-- The cylinder `Y × [0, 1]` over a closed oriented `d`-manifold `Y` is a smooth manifold with
boundary on the model of the total spaces of `StarCobordism` in
`Canon.AlgebraicTopology.TQFT.Segal.Basic` (and of `Cobordism`): `ℝ^d` times the half line.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_isManifold (Y : ClosedOrientedManifold.{u} d) :
    IsManifold (𝓑 d) ∞ (Y.carrier × Icc (0 : ℝ) 1) :=
  inferInstance

/-- An end `y ↦ (y, t)` of the cylinder `Y × [0, 1]`, at a point `t` where the chart of `[0, 1]`
sends `t` to `0`, is a smooth embedding `Y → Y × [0, 1]`, as the ends of a `StarCobordism` in
`Canon.AlgebraicTopology.TQFT.Segal.Basic` must be.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_isSmoothEmbedding_end (Y : ClosedOrientedManifold.{u} d) (t : Icc (0 : ℝ) 1)
    (ht : OpenPartialHomeomorph.extend (chartAt (EuclideanHalfSpace 1) t) (𝓡∂ 1) t = 0) :
    IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ (fun y : Y.carrier => (y, t)) := by
  have hcont : Continuous (fun z : Y.carrier => (z, t)) := continuous_id.prodMk continuous_const
  refine ⟨?_, isEmbedding_prodMkLeft t⟩
  refine IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) ?_
  intro y
  refine IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt
    (ContinuousLinearEquiv.refl ℝ _) (chartAt _ y) (chartAt _ (y, t)) (mem_chart_source _ _)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u hu
  change ((chartAt _ y).prod (chartAt _ t)).extend (𝓑 d)
      (((chartAt _ y).extend (𝓡 d)).symm u, t) = (u, 0)
  rw [OpenPartialHomeomorph.extend_prod]
  exact Prod.ext (((chartAt _ y).extend (𝓡 d)).right_inv hu) ht

/-- The incoming end `y ↦ (y, 0)` of the cylinder `Y × [0, 1]` is a smooth embedding.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_isSmoothEmbedding_inclIn (Y : ClosedOrientedManifold.{u} d) :
    IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ (fun y : Y.carrier => (y, (0 : Icc (0 : ℝ) 1))) := by
  refine Y.cylinder_isSmoothEmbedding_end 0 ?_
  rw [Icc_chartedSpaceChartAt_of_le_top (show ((0 : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
  exact IccLeftChart_extend_bot

/-- The outgoing end `y ↦ (y, 1)` of the cylinder `Y × [0, 1]` is a smooth embedding.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_isSmoothEmbedding_inclOut (Y : ClosedOrientedManifold.{u} d) :
    IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ (fun y : Y.carrier => (y, (1 : Icc (0 : ℝ) 1))) := by
  refine Y.cylinder_isSmoothEmbedding_end 1 ?_
  rw [Icc_chartedSpaceChartAt_of_top_le (show (1 : ℝ) ≤ ((1 : Icc (0 : ℝ) 1) : ℝ) from le_rfl)]
  exact IccRightChart_extend_top

/-- The two ends `Y × {0}` and `Y × {1}` of the cylinder `Y × [0, 1]` are disjoint.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_disjoint_range (Y : ClosedOrientedManifold.{u} d) :
    Disjoint (range fun y : Y.carrier => (y, (0 : Icc (0 : ℝ) 1)))
      (range fun y : Y.carrier => (y, (1 : Icc (0 : ℝ) 1))) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨y', h⟩
  have := congrArg (fun p : Y.carrier × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
  exact one_ne_zero this

/-- The boundary of the cylinder `Y × [0, 1]` is the union of its two ends `Y × {0}` and
`Y × {1}`, as the boundary of a `StarCobordism` must be.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinder_range_union (Y : ClosedOrientedManifold.{u} d) :
    (range fun y : Y.carrier => (y, (0 : Icc (0 : ℝ) 1))) ∪
        (range fun y : Y.carrier => (y, (1 : Icc (0 : ℝ) 1))) =
      (𝓑 d).boundary (Y.carrier × Icc (0 : ℝ) 1) := by
  rw [boundary_product]
  ext ⟨y, t⟩
  constructor
  · rintro (⟨y', h⟩ | ⟨y', h⟩)
    · have h0 : (0 : Icc (0 : ℝ) 1) = t := congrArg Prod.snd h
      exact ⟨mem_univ _, Or.inl h0.symm⟩
    · have h1 : (1 : Icc (0 : ℝ) 1) = t := congrArg Prod.snd h
      exact ⟨mem_univ _, Or.inr h1.symm⟩
  · rintro ⟨-, ht | ht⟩
    · exact Or.inl ⟨y, Prod.ext rfl (show (0 : Icc (0 : ℝ) 1) = t from ht.symm)⟩
    · exact Or.inr ⟨y, Prod.ext rfl (show (1 : Icc (0 : ℝ) 1) = t from
        (show t = ⊤ from ht).symm)⟩

/-- The standard basis of the model `ℝ^d × ℝ¹` of the tangent spaces of the cylinder
`Y × [0, 1]`: the `ℝ^d` vectors first, the time vector last.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
def cylinderBasis (d : ℕ) :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv

/-- The last coordinate of a vector of `ℝ^d × ℝ¹` in `cylinderBasis d` is its time coordinate.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinderBasis_repr_last (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    (cylinderBasis d).repr v (Fin.last d) = v.2 0 := by
  rw [cylinderBasis, Basis.repr_reindex_apply, show finSumFinEquiv.symm (Fin.last d) = Sum.inr 0
    from by rw [Equiv.symm_apply_eq]; rfl, Basis.prod_repr_inr]
  simp

/-- The first `d` coordinates of a vector of `ℝ^d × ℝ¹` in `cylinderBasis d` are those of its
`ℝ^d` part.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinderBasis_repr_castSucc (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))
    (k : Fin d) : (cylinderBasis d).repr v k.castSucc = v.1 k := by
  rw [cylinderBasis, Basis.repr_reindex_apply, show finSumFinEquiv.symm k.castSucc = Sum.inl k
    from by rw [Equiv.symm_apply_eq]; rfl, Basis.prod_repr_inl]
  simp

/-- A basis `c` of `ℝ^d × ℝ¹` whose first `d` vectors are `(e i, 0)` has determinant
`det e · s` against `cylinderBasis d`, where `s` is the time coordinate of its last vector: the
determinant behind the boundary orientation of the ends of the cylinder `Y × [0, 1]`.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinderBasis_det_extend (e : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)))
    (hc : ∀ i, c i.castSucc = (e i, 0)) :
    (cylinderBasis d).det c =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det e * (c (Fin.last d)).2 0 := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row _ (Fin.last d), Fin.sum_univ_castSucc]
  have h0 : ∀ i : Fin d, Basis.toMatrix (cylinderBasis d) c (Fin.last d) i.castSucc = 0 :=
    fun i => by rw [Basis.toMatrix_apply, hc, cylinderBasis_repr_last]; rfl
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last]
  rw [Basis.toMatrix_apply, cylinderBasis_repr_last, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  rw [mul_comm]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Basis.toMatrix_apply, hc, cylinderBasis_repr_castSucc]
  simp

/-- The sign rule of the boundary orientation on the cylinder `Y × [0, 1]`, outward normal last:
a basis `c` of `ℝ^d × ℝ¹` made of `(e i, 0)` followed by a vector of negative time coordinate has
the orientation of `cylinderBasis d` iff `e` has the opposite of the standard orientation of `ℝ^d`.
Catalogue: qt-def-segal-s-transition-amplitude-topology-changing-amplitude. -/
theorem cylinderBasis_orientation_eq_iff (e : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)))
    (hc : ∀ i, c i.castSucc = (e i, 0)) (hs : (c (Fin.last d)).2 0 < 0) :
    c.orientation = (cylinderBasis d).orientation ↔
      e.orientation = -(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation := by
  have key : ∀ a : ℝ, 0 < a * (c (Fin.last d)).2 0 ↔ a < 0 := fun a =>
    ⟨fun h => ((pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_left
      fun h' => absurd h'.2 (not_lt.2 hs.le)).1, fun h => mul_pos_of_neg_of_neg h hs⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, cylinderBasis_det_extend e c hc, key,
    ← Orientation.ne_iff_eq_neg _ _ (Module.finrank_eq_card_basis e).symm, Ne, eq_comm,
    Basis.orientation_eq_iff_det_pos, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.isUnit_det e).ne_zero⟩

end ClosedOrientedManifold
