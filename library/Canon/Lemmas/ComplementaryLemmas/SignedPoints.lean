import Canon.Lemmas.ComplementaryLemmas.OneManifoldBoundary
import Canon.Lemmas.ComplementaryLemmas.QuadrantSphere

/-!
# Points with signs

An orientation of a manifold of dimension zero is a sign at each of its points. The quadrant of
dimension zero is a closed manifold with one point, and the sphere of dimension zero has two points
of opposite sign.

## Main results

* `ComplementaryLemmas.SignedPoints.ncard_eq_one_or_eq_zero`: on the quadrant of dimension zero one of two
  opposite properties holds once, the other one never.
* `ComplementaryLemmas.SignedPoints.ncard_isPositive_sphere`: the sphere of dimension zero has as many
  positive as negative points.
-/

open Manifold Set Module ComplementaryLemmas.OneManifoldBoundary
open scoped ContDiff Manifold

namespace ComplementaryLemmas.SignedPoints

/-- The quadrant of dimension zero is a point. -/
theorem eq (x y : EuclideanQuadrant 0) : x = y :=
  EuclideanQuadrant.ext _ _ (PiLp.ext fun i ↦ i.elim0)

/-- The quadrant of dimension zero is compact. -/
theorem compactSpace : CompactSpace (EuclideanQuadrant 0) :=
  have : Subsingleton (EuclideanQuadrant 0) := ⟨eq⟩
  inferInstance

/-- The quadrant of dimension zero is a Hausdorff space. -/
theorem t2Space : T2Space (EuclideanQuadrant 0) :=
  have : Subsingleton (EuclideanQuadrant 0) := ⟨eq⟩
  inferInstance

/-- The quadrant of dimension zero has no boundary. -/
theorem boundarylessManifold :
    BoundarylessManifold (modelWithCornersEuclideanQuadrant 0) (EuclideanQuadrant 0) where
  isInteriorPoint' x := by
    have h : interior (range (modelWithCornersEuclideanQuadrant 0)) = univ := by
      rw [range_eq_univ.2 fun y ↦ ⟨0, PiLp.ext fun i ↦ i.elim0⟩, interior_univ]
    exact h.ge (mem_univ _)

/-- A property of points of the quadrant of dimension zero holds once, or its negation does. -/
theorem ncard_eq_one_or_eq_zero (P : EuclideanQuadrant 0 → Prop) :
    {x | P x}.ncard = 1 ∧ {x | ¬ P x}.ncard = 0 ∨ {x | P x}.ncard = 0 ∧ {x | ¬ P x}.ncard = 1 := by
  have hu {Q : EuclideanQuadrant 0 → Prop} (h : Q 0) : {x | Q x}.ncard = 1 :=
    ncard_eq_one.2 ⟨0, eq_singleton_iff_unique_mem.2 ⟨h, fun x _ ↦ eq x 0⟩⟩
  have he {Q : EuclideanQuadrant 0 → Prop} (h : ¬ Q 0) : {x | Q x}.ncard = 0 := by
    rw [show {x | Q x} = ∅ from eq_empty_of_forall_notMem fun x hx ↦ h (eq x 0 ▸ hx), ncard_empty]
  by_cases h : P 0
  · exact Or.inl ⟨hu h, he (not_not.2 h)⟩
  · exact Or.inr ⟨he h, hu h⟩

/-- The sphere of dimension zero has as many positive as negative points. -/
theorem ncard_isPositive_sphere :
    {x | IsPositive (sphereOrientation 0).toFun x}.ncard =
      {x | ¬ IsPositive (sphereOrientation 0).toFun x}.ncard := by
  obtain ⟨r, hr⟩ := exists_reverses_sphere 0
  have key (x) : IsPositive (sphereOrientation 0).toFun (r x) ↔
      ¬ IsPositive (sphereOrientation 0).toFun x := by
    have h := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero (by simp) (hr x)
    have h' : (sphereOrientation 0).toFun (r x) = -(sphereOrientation 0).toFun x := by
      rw [show (sphereOrientation 0).toFun x = -(sphereOrientation 0).toFun (r x) from h]
      exact (neg_neg ((sphereOrientation 0).toFun (r x))).symm
    let b₀ := finBasis ℝ (EuclideanSpace ℝ (Fin 0))
    refine ⟨fun h1 h2 ↦ ?_, fun h1 b ↦ ?_⟩
    · exact (OrientedFace.orientation_eq_neg_iff b₀ _).1 ((h1 b₀).trans h') (h2 b₀)
    · obtain ⟨b', hb'⟩ := not_forall.1 h1
      obtain rfl : b = b' :=
        Basis.eq_of_apply_eq fun i ↦ (Fin.cast finrank_euclideanSpace_fin i).elim0
      exact ((OrientedFace.orientation_eq_neg_iff b _).2 hb').trans h'.symm
  refine ncard_congr (fun x _ ↦ r.symm x) (fun x hx ↦ ?_) (fun x y _ _ h ↦ r.symm.injective h)
    fun x hx ↦ ⟨r x, (key x).2 hx, r.symm_apply_apply x⟩
  have h := key (r.symm x)
  rw [r.apply_symm_apply] at h
  exact h.1 hx

end ComplementaryLemmas.SignedPoints
