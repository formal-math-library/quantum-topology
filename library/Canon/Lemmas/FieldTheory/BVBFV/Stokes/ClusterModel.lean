/-
Linear coordinates adapted to a cluster of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Chart

/-!
# Coordinates adapted to a cluster

Near a configuration where a cluster of points meets, in coordinates in which the points of the
cluster share a chart, configurations are given by the outer configuration, the point of collapse
among it, and the positions of the cluster relative to that point.  At the boundary the point of
collapse is the foot of the first bulk point, in the interior it is the first point.  Scaling the
relative positions contracts the cluster; the slices at height one, and at first coordinate
`± 1` of the second point, are the relative positions of the faces.

* `BVBFV.boundaryModelMap`, `BVBFV.interiorModelMap`: these coordinates at a scale.
* `BVBFV.boundarySlice`, `BVBFV.interiorSlice`: the slices.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

section Boundary

variable {k' kOut m' mOut : ℕ}

/-- An outer configuration, the point of collapse its first boundary point, and the relative
positions of a cluster at the boundary: the height of its first point and the other points. -/
abbrev BoundaryModel (n k' kOut m' mOut : ℕ) : Type :=
  ConfigurationVector n kOut (mOut + 1) × (ℝ × ConfigurationVector n k' m')

/-- The point of collapse. -/
def boundaryModelFoot :
    BoundaryModel n k' kOut m' mOut →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The relative position of a bulk point of the cluster. -/
def boundaryModelBulk (i : Fin (k' + 1)) :
    BoundaryModel n k' kOut m' mOut →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (Fin.cases (motive := fun _ => ℝ × ConfigurationVector n k' m' →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)))
    ((ContinuousLinearMap.fst ℝ ℝ (ConfigurationVector n k' m')).smulRight
      (EuclideanSpace.single 0 1))
    (fun v => ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ ℝ _)) i).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The relative position of a boundary point of the cluster. -/
def boundaryModelSide (i : Fin m') :
    BoundaryModel n k' kOut m' mOut →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ConfigurationVector n k' m'))).comp
      (ContinuousLinearMap.snd ℝ _ _)

variable (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k) (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The coordinates adapted to a cluster at the boundary, at scale `t`. -/
def boundaryModelMap (t : ℝ) :
    BoundaryModel n k' kOut m' mOut →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v => Sum.elim
      (fun i => (horizontalLift n).comp boundaryModelFoot + t • boundaryModelBulk i)
      (fun i => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (σ.symm v)).prod
    (ContinuousLinearMap.pi fun b => Sum.elim
      (fun i => boundaryModelFoot + t • boundaryModelSide i)
      (fun i => ((ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (π.symm b))

theorem boundaryModelMap_fst_inl (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) (i : Fin (k' + 1)) :
    (boundaryModelMap σ π t z).1 (σ (Sum.inl i)) =
      horizontalLift n (z.1.2 0) + t • boundaryModelBulk i z := by
  simp [boundaryModelMap, boundaryModelFoot]

theorem boundaryModelMap_fst_inr (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) (i : Fin kOut) :
    (boundaryModelMap σ π t z).1 (σ (Sum.inr i)) = z.1.1 i := by
  simp [boundaryModelMap]

theorem boundaryModelMap_snd_inl (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) (i : Fin m') :
    (boundaryModelMap σ π t z).2 (π (Sum.inl i)) = z.1.2 0 + t • z.2.2.2 i := by
  simp [boundaryModelMap, boundaryModelFoot, boundaryModelSide]

theorem boundaryModelMap_snd_inr (t : ℝ) (z : BoundaryModel n k' kOut m' mOut) (i : Fin mOut) :
    (boundaryModelMap σ π t z).2 (π (Sum.inr i)) = z.1.2 i.succ := by
  simp [boundaryModelMap]

/-- A scaling of the relative positions is a change of the scale. -/
theorem boundaryModelMap_smul (t r : ℝ) (b : ConfigurationVector n kOut (mOut + 1))
    (s : ℝ × ConfigurationVector n k' m') :
    boundaryModelMap σ π t (b, r • s) = boundaryModelMap σ π (t * r) (b, s) := by
  refine Prod.ext (funext fun v => ?_) (funext fun c => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · simp only [boundaryModelMap_fst_inl]
      congr 1
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
        simp [boundaryModelBulk, smul_smul, mul_assoc]
    · simp only [boundaryModelMap_fst_inr]
  · obtain ⟨i | i, rfl⟩ := π.surjective c
    · simp [boundaryModelMap_snd_inl, smul_smul]
    · simp [boundaryModelMap_snd_inr]

/-- The relative positions at height one of the first point. -/
def boundarySlice (u : ConfigurationVector n k' m') : ℝ × ConfigurationVector n k' m' :=
  (1, u)

theorem boundaryModelBulk_boundarySlice (b : ConfigurationVector n kOut (mOut + 1))
    (u : ConfigurationVector n k' m') (i : Fin (k' + 1)) :
    boundaryModelBulk i (b, boundarySlice u) = boundaryRelative u i := by
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
    simp [boundaryModelBulk, boundarySlice, boundaryRelative]

end Boundary

section Interior

variable {j kOut : ℕ}

/-- An outer configuration, the point of collapse its first bulk point, and the positions of the
other points of a cluster in the interior relative to it. -/
abbrev InteriorModel (n j kOut m : ℕ) : Type :=
  ConfigurationVector n (kOut + 1) m × (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))

/-- The relative position of a point of the cluster. -/
def interiorModelBulk (i : Fin (j + 2)) :
    InteriorModel n j kOut m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (Fin.cases (motive := fun _ => (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) 0
    (fun v => ContinuousLinearMap.proj v) i).comp (ContinuousLinearMap.snd ℝ _ _)

variable (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The coordinates adapted to a cluster in the interior, at scale `t`. -/
def interiorModelMap (t : ℝ) : InteriorModel n j kOut m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v => Sum.elim
      (fun i => ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _) + t • interiorModelBulk i)
      (fun i => ((ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (σ.symm v)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

theorem interiorModelMap_fst_inl (t : ℝ) (z : InteriorModel n j kOut m) (i : Fin (j + 2)) :
    (interiorModelMap σ t z).1 (σ (Sum.inl i)) = z.1.1 0 + t • interiorModelBulk i z := by
  simp [interiorModelMap]

theorem interiorModelMap_fst_inr (t : ℝ) (z : InteriorModel n j kOut m) (i : Fin kOut) :
    (interiorModelMap σ t z).1 (σ (Sum.inr i)) = z.1.1 i.succ := by
  simp [interiorModelMap]

theorem interiorModelMap_snd (t : ℝ) (z : InteriorModel n j kOut m) :
    (interiorModelMap σ t z).2 = z.1.2 :=
  rfl

/-- A scaling of the relative positions is a change of the scale. -/
theorem interiorModelMap_smul (t r : ℝ) (b : ConfigurationVector n (kOut + 1) m)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorModelMap σ t (b, r • s) = interiorModelMap σ (t * r) (b, s) := by
  refine Prod.ext (funext fun v => ?_) rfl
  obtain ⟨i | i, rfl⟩ := σ.surjective v
  · simp only [interiorModelMap_fst_inl]
    congr 1
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorModelBulk, smul_smul]
  · simp only [interiorModelMap_fst_inr]

/-- The relative positions at first coordinate `ε` of the second point. -/
def interiorSlice (ε : ℝ) (u : ConfigurationVector n j 1) :
    Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.tail (interiorRelative ε u)

theorem interiorModelBulk_interiorSlice (b : ConfigurationVector n (kOut + 1) m) (ε : ℝ)
    (u : ConfigurationVector n j 1) (i : Fin (j + 2)) :
    interiorModelBulk i (b, interiorSlice ε u) = interiorRelative ε u i := by
  obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;>
    simp [interiorModelBulk, interiorSlice, interiorRelative]

end Interior

end BVBFV
