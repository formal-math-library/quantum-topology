/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.LocalCyclePush
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The positively oriented simplex of a chart represents the orientation

Let `ψ : ℝⁿ → M` be a chart of an oriented `n`-manifold which preserves orientation for `ε = 1` and
reverses it for `ε = -1`.  The image of the standard positively oriented affine simplex around the
origin, with the sign `ε`, represents the orientation at `ψ 0`.

## Main results

* `ComplementaryLemmas.isLocalCycleAt_orientedSimplex`.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology HQFT
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The matrix with the entries `2` on the diagonal and `1` elsewhere has determinant `n + 1`. -/
theorem det_one_add_ones (n : ℕ) :
    (1 + Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ).det = n + 1 := by
  have h : (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.replicateCol Unit (fun _ => (1 : ℝ)) * Matrix.replicateRow Unit fun _ => (1 : ℝ) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

/-- The vertices of the standard positively oriented simplex around the origin of `ℝⁿ`. -/
def simplexVertex (n : ℕ) : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cons (-∑ j, EuclideanSpace.single j 1) fun i => EuclideanSpace.single i 1

/-- The standard positively oriented simplex is the affine simplex on its vertices. -/
theorem affineSimplex_eq_affine (n : ℕ) :
    affineSimplex n = SingularSimplex.affine (simplexVertex n) := by
  ext t i
  simp [affineSimplex, SingularSimplex.affine_apply, simplexVertex, Fin.sum_univ_succ,
    Finset.sum_apply, Pi.single_apply]
  exact sub_eq_neg_add _ _

/-- The edge map of the standard simplex: it takes the basis vector `eᵢ` to the edge vector
`eᵢ + ∑ⱼ eⱼ`. -/
def edgeMap (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (1 + Matrix.of fun _ _ => 1)

/-- The determinant of the edge map is `n + 1`. -/
theorem det_edgeMap (n : ℕ) : LinearMap.det (edgeMap n) = n + 1 := by
  rw [edgeMap, LinearMap.det_toLin, det_one_add_ones]

/-- The values of the edge map are the edge vectors of the standard simplex. -/
theorem edgeMap_single (i : Fin n) : edgeMap n (EuclideanSpace.single i 1) =
    simplexVertex n i.succ - simplexVertex n 0 := by
  have h : (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i := by simp
  rw [h, edgeMap, Matrix.toLin_self]
  ext k
  simp [simplexVertex, Matrix.one_apply, Pi.single_apply]

/-- The barycentre of the standard simplex is the origin. -/
theorem affine_simplexVertex_barycenter (t : stdSimplex ℝ (Fin (n + 1)))
    (ht : ∀ i, t i = t 0) : SingularSimplex.affine (simplexVertex n) t = 0 := by
  rw [← affineSimplex_eq_affine]
  ext i
  exact sub_eq_zero.2 (ht i.succ)

section Chart

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- An oriented chart is differentiable. -/
theorem mdifferentiableAt_of_isOrientedChart {o : ManifoldOrientation I M} {ε : ℤˣ}
    {ψ : C(EuclideanSpace ℝ (Fin n), M)} (hψ : IsOrientedChart I o ε ψ)
    (v : EuclideanSpace ℝ (Fin n)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψ v := by
  by_contra h
  have h0 := hψ.2 v
  rw [mfderiv_zero_of_not_mdifferentiableAt h] at h0
  cases n with
  | zero =>
    refine h ⟨ψ.continuous.continuousAt.continuousWithinAt, ?_⟩
    exact (hasFDerivAt_of_subsingleton _ _).differentiableAt.differentiableWithinAt
  | succ n =>
    have : LinearMap.det (0 : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) = 0 :=
      LinearMap.det_zero' (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    rw [show (ContinuousLinearMap.toLinearMap _ : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) = 0 from rfl, this, mul_zero] at h0
    exact h0.false

/-- An oriented chart has its values in the interior of the manifold. -/
theorem isInteriorPoint_of_isOrientedChart {o : ManifoldOrientation I M} {ε : ℤˣ}
    {ψ : C(EuclideanSpace ℝ (Fin n), M)} (hψ : IsOrientedChart I o ε ψ)
    (v : EuclideanSpace ℝ (Fin n)) : I.IsInteriorPoint (ψ v) := by
  have hpos := hψ.2 v
  exact (mdifferentiableAt_of_isOrientedChart hψ v).isInteriorPoint_of_surjective_mfderiv
    (LinearMap.equivOfDetNeZero (ContinuousLinearMap.toLinearMap (show EuclideanSpace ℝ (Fin n)
      →L[ℝ] EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψ v))
      fun h => by simp [h] at hpos).surjective BoundarylessManifold.isInteriorPoint

/-- **The positively oriented simplex of an oriented chart represents the orientation**, with the
sign of the chart. -/
theorem isLocalCycleAt_orientedSimplex {o : ManifoldOrientation I M} {ε : ℤˣ}
    {ψ : C(EuclideanSpace ℝ (Fin n), M)} (hψ : IsOrientedChart I o ε ψ) :
    Manifold.IsLocalCycleAt o.toOrientation ((ε : ℤ) • orientedSimplex ψ) (ψ 0) := by
  have hx := isInteriorPoint_of_isOrientedChart hψ 0
  have hd := mdifferentiableAt_of_isOrientedChart hψ 0
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψ 0 with hA
  have hpos : 0 < (((ε * o.sign (ψ 0) : ℤˣ) : ℤ) : ℝ) * LinearMap.det A.toLinearMap := hψ.2 0
  have hne : LinearMap.det A.toLinearMap ≠ 0 := fun h => by simp [h] at hpos
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.equivOfDetNeZero A.toLinearMap hne).toContinuousLinearEquiv
  have hLA : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = A :=
    ContinuousLinearMap.ext fun v => rfl
  have hL : HasFDerivAt (fun q => extChartAt I (ψ 0) (ψ q))
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 := by
    rw [hLA]
    have h : HasFDerivWithinAt (fun q => extChartAt I (ψ 0) (ψ q)) A
        (Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 0 := hd.hasMFDerivAt.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  -- the frame of the edge vectors
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  have hdet : LinearMap.det (A.toLinearMap ∘ₗ edgeMap n) =
      LinearMap.det A.toLinearMap * (n + 1) := by
    rw [LinearMap.det_comp, det_edgeMap]
  have hn : (0 : ℝ) < n + 1 := by positivity
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.equivOfDetNeZero (A.toLinearMap ∘ₗ edgeMap n)
      (by rw [hdet]; exact mul_ne_zero hne hn.ne')
  have hT : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      A.toLinearMap ∘ₗ edgeMap n := LinearMap.ext fun v => rfl
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace I (ψ 0)) := B.map T
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (k : Fin (n + 1)),
      (k : ℕ) = i + 1 → b i = L (simplexVertex n k - simplexVertex n 0) := by
    intro i k hk
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm).surjective i
    obtain rfl : k = j.succ := Fin.ext (by simpa using hk)
    rw [← edgeMap_single]
    show A (edgeMap n (B _)) = A (edgeMap n _)
    simp [B]
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) := Fintype.card_fin _
  have hor : b.orientation = o.toOrientation.toFun (ψ 0) ∧ (ε : ℤ) = 1 ∨
      b.orientation = -o.toOrientation.toFun (ψ 0) ∧ (ε : ℤ) = -1 := by
    have hT' : 0 < (((ε * o.sign (ψ 0) : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      rw [hT, hdet, ← mul_assoc]
      exact mul_pos hpos hn
    have hbo : b.orientation = _root_.Orientation.map _ T B.orientation := Basis.orientation_map B T
    have hdef : o.toOrientation.toFun (ψ 0) =
      if o.sign (ψ 0) = 1 then B.orientation else -B.orientation := rfl
    rcases Int.units_eq_one_or ε with h1 | h1 <;>
      rcases Int.units_eq_one_or (o.sign (ψ 0)) with h2 | h2
    · refine Or.inl ⟨hbo.trans ?_, by rw [h1]; rfl⟩
      rw [hdef, if_pos h2]
      exact (_root_.Orientation.map_eq_iff_det_pos _ T hcard).2 (by simpa [h1, h2] using hT')
    · refine Or.inl ⟨hbo.trans ?_, by rw [h1]; rfl⟩
      rw [hdef, h2, if_neg (by decide)]
      exact (_root_.Orientation.map_eq_neg_iff_det_neg _ T hcard).2 (by simpa [h1, h2] using hT')
    · refine Or.inr ⟨hbo.trans ?_, by rw [h1]; rfl⟩
      rw [hdef, if_pos h2]
      exact (_root_.Orientation.map_eq_neg_iff_det_neg _ T hcard).2 (by simpa [h1, h2] using hT')
    · refine Or.inr ⟨hbo.trans ?_, by rw [h1]; rfl⟩
      rw [hdef, h2, if_neg (by decide)]
      exact ((_root_.Orientation.map_eq_iff_det_pos _ T hcard).2
        (by simpa [h1, h2] using hT')).trans (_root_.Orientation.neg_neg_eq _).symm
  have key := Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (o := o.toOrientation)
    finrank_euclideanSpace_fin (ψ.continuous.continuousOn (s := Set.univ)) Filter.univ_mem rfl hx
    (fun q _ h => hψ.1.injective h) L hL (simplexVertex n) (fun _ => Set.mem_univ _)
    ⟨fun _ => (n + 1 : ℝ)⁻¹, fun _ => (inv_pos.2 hn).le, by simp [hn.ne']⟩
    (fun _ => inv_pos.2 hn) (affine_simplexVertex_barycenter _ fun _ => rfl) b hb ε hor
  have he : (ε : ℤ) • orientedSimplex ψ = Finsupp.single (affineSimplexOn
      (ψ.continuous.continuousOn (s := Set.univ)) (simplexVertex n) fun _ => Set.mem_univ _)
      (ε : ℤ) := by
    rw [orientedSimplex, affineSimplex_eq_affine, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [he]
  exact key

end Chart

end ComplementaryLemmas

end
