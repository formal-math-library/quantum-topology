/-
Bounded convex polyhedra are the convex hulls of finite sets.
-/
import Canon.Analysis.Convex.Polyhedron
import Canon.Lemmas.StatementNotions.PLPolytope.Polyhedron

/-!
# Polytopes

The two descriptions of a polytope agree: it is a bounded intersection of finitely many closed
half-spaces, and it is the convex hull of a finite set.

## Main results

* `isConvexPolyhedron_isBounded_iff_exists_convexHull`: the two descriptions agree.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- Half-spaces may be written with linear functionals and bounds, or with affine functions. -/
theorem isConvexPolyhedron_iff_isPolyhedron : IsConvexPolyhedron s ↔ PLBlob.IsPolyhedron s := by
  classical
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.image fun q => .const ℝ E q.2 - q.1.toAffineMap, ?_⟩
    ext
    simp [forall_comm (α := E →ᵃ[ℝ] ℝ)]
  · rintro ⟨S, rfl⟩
    refine ⟨S.image fun l => (-l.linear, l 0), ?_⟩
    ext x
    simp [AffineMap.decomp']

/-- **A bounded intersection of finitely many closed half-spaces is the convex hull of a finite
set**, and conversely. -/
theorem isConvexPolyhedron_isBounded_iff_exists_convexHull [FiniteDimensional ℝ E] :
    IsConvexPolyhedron s ∧ Bornology.IsBounded s ↔ ∃ t : Finset E, s = convexHull ℝ t := by
  rw [isConvexPolyhedron_iff_isPolyhedron]
  exact ⟨fun h => h.1.isPolytope (Metric.isCompact_of_isClosed_isBounded h.1.isClosed h.2),
    fun h => ⟨PLBlob.IsPolytope.isPolyhedron h, (PLBlob.IsPolytope.isCompact h).isBounded⟩⟩
