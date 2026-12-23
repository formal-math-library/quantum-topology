/-
The configurations near a face in straight coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceChart
import Canon.Lemmas.Supplements.BVBFV.RelativePositions
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.GraphFace

/-!
# The configurations near a face in straight coordinates

Near a face in the bulk some points come together, with given relative positions, at a point of the
chart in which they are read.  So in the coordinates of the proof of Stokes' formula these
configurations are linear in the relative positions and in the scale, and so are their velocities.

## Main definitions

* `FieldTheoryResults.BVBFV.relativeTail`: the relative positions of the points but the first.

## Main results

* `FieldTheoryResults.BVBFV.facePoints_eq`, `FieldTheoryResults.BVBFV.faceVelocity_eq`: the coordinates of the points
  and of their velocities.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n k m j r : ℕ} {P : PolarisedManifold n} {σ : Fin (j + 2) ⊕ Fin r ≃ Fin k}

/-- The relative positions of the points but the first. -/
def relativeTail : RelativePositions n j →L[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i => relativePoint i.succ

/-- The relative positions with the first one, the origin. -/
theorem cons_relativeTail (u : RelativePositions n j) :
    (Fin.cons 0 (relativeTail u) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) =
      relativePoints u := funext fun a => by
  obtain rfl | ⟨a, rfl⟩ := a.eq_zero_or_eq_succ
  · rfl
  · exact relativePoint_apply a.succ u

/-- A relative position in the coordinates of a cluster. -/
theorem interiorModelBulk_relativeTail (b : ConfigurationVector n (r + 1) m)
    (u : RelativePositions n j) (a : Fin (j + 2)) :
    interiorModelBulk a (b, relativeTail u) = relativePoints u a := by
  rw [interiorModelBulk_apply, cons_relativeTail]

/-- The velocity of a point near an interior point. -/
theorem mfderiv_collapsingPoints {x : P.M} {t : ℝ} {u : RelativePositions n j} {a : Fin (j + 2)}
    (h : extChartAt (𝓡∂ (n + 1)) x x + t • relativePoints u a ∈ (extChartAt (𝓡∂ (n + 1)) x).target)
    (h0 : 0 < (extChartAt (𝓡∂ (n + 1)) x x + t • relativePoints u a) 0)
    (w : EuclideanSpace ℝ (Fin (n + 1))) (v : RelativePositions n j) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) (𝓡∂ (n + 1))
        (fun z => collapsingPoints x t z a) (0, u) (w, v) =
      tangentCoordChange (𝓡∂ (n + 1)) x (collapsingPoints x t (0, u) a)
        (collapsingPoints x t (0, u) a) (w + t • relativePoints v a) := by
  let A : EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j →L[ℝ] ConfigurationVector n 1 0 :=
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ _ _ +
      t • (relativePoint a).comp (ContinuousLinearMap.snd ℝ _ _)).prod 0
  let c : ConfigurationVector n 1 0 := (fun _ => extChartAt (𝓡∂ (n + 1)) x x, 0)
  let e : Fin 0 → EuclideanSpace ℝ (Fin n) := Fin.elim0
  have hval : ∀ z, (c + A z).1 0 =
      extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • relativePoints z.2 a := fun z => by
    simp [c, A, add_assoc]
  have hu : IsInteriorCoordinate (fun _ : Fin 1 => x) e (c + A (0, u)) :=
    ⟨fun i => by
      rw [Fin.fin_one_eq_zero i, hval, add_zero]
      exact ⟨h, h0⟩, fun b => b.elim0⟩
  have hA : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
      𝓘(ℝ, ConfigurationVector n 1 0) (fun z => c + A z) (0, u) A :=
    ((A.hasFDerivAt (x := ((0 : EuclideanSpace ℝ (Fin (n + 1))), u))).const_add c).hasMFDerivAt
  have hd := ((hasMFDerivAt_configurationBulkPoint hu 0).comp
    ((0 : EuclideanSpace ℝ (Fin (n + 1))), u) hA).mfderiv
  have hfun : (fun z => collapsingPoints x t z a) =
      fun z => configurationBulkPoint (fun _ => x) (c + A z) 0 := funext fun z => by
    rw [configurationBulkPoint, hval]; rfl
  have hp : collapsingPoints x t (0, u) a = configurationBulkPoint (fun _ => x) (c + A (0, u)) 0 :=
    congrFun hfun (0, u)
  rw [hp, hfun, ← relativePoint_apply]
  exact DFunLike.congr_fun hd (w, v)

section Points

variable (σ) (x : Fin (r + 1) → P.M) (y : Fin m → P.N) (t : ℝ) (u : RelativePositions n j)

/-- A point that comes together with others. -/
theorem facePoints_inl (a : Fin (j + 2)) :
    facePoints σ x t u (σ (Sum.inl a)) = collapsingPoints (x 0) t (0, u) a := by
  rw [facePoints, Equiv.symm_apply_apply]
  rfl

/-- A point that does not come together with others. -/
theorem facePoints_inr (i : Fin r) : facePoints σ x t u (σ (Sum.inr i)) = x i.succ := by
  rw [facePoints, Equiv.symm_apply_apply]
  rfl

/-- The point where points come together. -/
theorem interiorCollapse_inl (a : Fin (j + 2)) :
    (interiorCollapse P σ x y).1 (σ (Sum.inl a)) = x 0 := by
  simp [interiorCollapse]

/-- The other points. -/
theorem interiorCollapse_inr (i : Fin r) :
    (interiorCollapse P σ x y).1 (σ (Sum.inr i)) = x i.succ := by
  simp [interiorCollapse, Fin.tail]

/-- The coordinates of the points that come together. -/
theorem interiorBlowup_relativeTail (a : Fin (j + 2)) :
    (interiorBlowup σ (t, straightBase P x y, relativeTail u)).1 (σ (Sum.inl a)) =
      extChartAt (𝓡∂ (n + 1)) (x 0) (x 0) + t • relativePoints u a := by
  rw [interiorBlowup, interiorModelMap_fst_inl, interiorModelBulk_relativeTail]
  rfl

/-- **The configurations near a face in straight coordinates.** -/
theorem facePoints_eq : facePoints σ x t u = straightBulk P (interiorCollapse P σ x y).1
    (interiorBlowup σ (t, straightBase P x y, relativeTail u)) := by
  funext v
  change _ = (extChartAt (𝓡∂ (n + 1)) ((interiorCollapse P σ x y).1 v)).symm
    ((interiorBlowup σ (t, straightBase P x y, relativeTail u)).1 v)
  obtain ⟨a | i, rfl⟩ := σ.surjective v
  · rw [facePoints_inl, interiorBlowup_relativeTail, interiorCollapse_inl, collapsingPoints,
      add_zero]
  · rw [facePoints_inr, interiorBlowup, interiorModelMap_fst_inr, interiorCollapse_inr]
    exact (congrFun (straightBulk_straightBase P x y) i.succ).symm

end Points

variable {x : Fin (r + 1) → P.M} {y : Fin m → P.N}

/-- The velocity of a bulk point. -/
private theorem straightTangent_fst {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
    {v : ConfigurationVector n k m} {i : Fin k} {c p : P.M} (hc : x₀ i = c)
    (hp : straightBulk P x₀ v i = p) (w : ConfigurationVector n k m) :
    (straightTangent P x₀ y₀ v w).1 i = tangentCoordChange (𝓡∂ (n + 1)) c p p (w.1 i) := by
  subst hc hp
  rfl

/-- **The velocities near a face in straight coordinates.** -/
theorem faceVelocity_eq {t : ℝ} {u : RelativePositions n j}
    (h : interiorBlowup σ (t, straightBase P x y, relativeTail u) ∈
      straightInterior P (interiorCollapse P σ x y).1 y)
    (v : RelativePositions n j) (w : ConfigurationVector n (r + 1) m) :
    faceVelocity σ (x 0) t u v (straightTangent P x y (straightBase P x y) w) =
      straightTangent P (interiorCollapse P σ x y).1 y
        (interiorBlowup σ (t, straightBase P x y, relativeTail u))
        (interiorModelMap σ 1 (w, t • relativeTail v)) := by
  have hself : ∀ (p : P.M) (v : EuclideanSpace ℝ (Fin (n + 1))),
      tangentCoordChange (𝓡∂ (n + 1)) p p p v = v := fun p v =>
    tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source p)
  have hT : ∀ i, (straightTangent P x y (straightBase P x y) w).1 i = w.1 i := fun i =>
    (straightTangent_fst rfl (congrFun (straightBulk_straightBase P x y) i) w).trans (hself _ _)
  refine Prod.ext (funext fun i => ?_) rfl
  have hp := (congrFun (facePoints_eq σ x y t u) i).symm
  obtain ⟨a | i, rfl⟩ := σ.surjective i
  · have hx := interiorCollapse_inl σ x y a
    have h1 := h.1.1.1 (σ (Sum.inl a))
    have h2 := h.2 (σ (Sum.inl a))
    rw [interiorBlowup_relativeTail] at h1 h2
    rw [hx] at h1
    have hm : (interiorModelMap σ 1 (w, t • relativeTail v)).1 (σ (Sum.inl a)) =
        w.1 0 + t • relativePoints v a := by
      rw [interiorModelMap_fst_inl, ← map_smul, interiorModelBulk_relativeTail, one_smul]
      exact congrArg (w.1 0 + ·) (by simp only [← relativePoint_apply, map_smul])
    rw [straightTangent_fst hx (hp.trans (facePoints_inl σ x t u a)), hm,
      ← mfderiv_collapsingPoints h1 h2]
    simp only [faceVelocity, Equiv.symm_apply_apply, hT]
    rfl
  · rw [straightTangent_fst (interiorCollapse_inr σ x y i) (hp.trans (facePoints_inr σ x t u i)),
      interiorModelMap_fst_inr]
    refine Eq.trans ?_ (hself _ _).symm
    simp only [faceVelocity, Equiv.symm_apply_apply]
    exact hT i.succ

end FieldTheoryResults.BVBFV
