import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.DefectTQFT.Orbifold.Sum
import Canon.Bordism.Cylinder
import Canon.Lemmas.Triangulation.SimplexBoundaryChain

/-!
# Triangulations of the empty manifold

The empty manifold, and the cylinder over it, have ordered triangulations without vertices, and
the one of the disjoint union of two empty manifolds is the sum of theirs.

## Main definitions

* `DefectTQFT.EmptyModel.triangulation`: the ordered triangulation without vertices.
* `DefectTQFT.EmptyModel.cylinder`: the triangulation without vertices of a bordism without
  points.
-/

noncomputable section

namespace DefectTQFT.EmptyModel

open scoped Manifold ContDiff
open AbstractSimplicialComplex CategoryTheory MonoidalCategory

/-- The ordered triangulation without vertices of a manifold without points. -/
def triangulation {m : ℕ} (X : BordismB.ClosedOrientedManifold m) [IsEmpty X.carrier] :
    OrderedTriangulation X where
  toTriangulation := TriangulationB.ofIsEmpty X.carrier
  isOfClass := ⟨le_rfl, fun s hs => hs.elim⟩
  sign _ := 1
  isFundamentalCycle := by
    have : IsEmpty ((TriangulationB.ofIsEmpty X.carrier).Simplex m) := ⟨fun s => s.2.1.elim⟩
    refine ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩
    simp [TriangulationB.signedChain, zero_mem]

/-- The triangulation without vertices of a bordism without points between manifolds without
points. -/
def cylinder {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} [IsEmpty X.carrier]
    [IsEmpty Y.carrier] (W : BordismB X Y) [IsEmpty W.carrier] :
    BordismTriangulation W (triangulation X) (triangulation Y) where
  toTriangulation := TriangulationB.ofIsEmpty W.carrier
  isOfClass := ⟨le_rfl, fun s hs => hs.elim⟩
  sign _ := 1
  isFundamentalCycle := by
    have : IsEmpty ((TriangulationB.ofIsEmpty W.carrier).Simplex (m + 1)) := ⟨fun s => s.2.1.elim⟩
    refine ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩
    simp [TriangulationB.signedChain, zero_mem]
  inVertex v := v.elim0
  outVertex v := v.elim0
  strictMono_inVertex v := v.elim0
  strictMono_outVertex v := v.elim0
  inVertex_mem s hs := hs.elim
  outVertex_mem s hs := hs.elim
  inVertex_apply _ y' := isEmptyElim ((TriangulationB.ofIsEmpty W.carrier).toHomeomorph y')
  outVertex_apply _ y' := isEmptyElim ((TriangulationB.ofIsEmpty W.carrier).toHomeomorph y')

/-- The empty manifolds of dimension `2` add up to a manifold without points. -/
instance isEmpty_sum :
    IsEmpty ((BordismB.ClosedOrientedManifold.empty 2) ⊗
      (BordismB.ClosedOrientedManifold.empty 2) : BordismB.ClosedOrientedManifold 2).carrier :=
  inferInstanceAs (IsEmpty (Empty ⊕ Empty))

/-- The triangulation without vertices of the sum of two empty manifolds is the sum of theirs. -/
theorem isSum :
    (triangulation ((BordismB.ClosedOrientedManifold.empty 2) ⊗
      (BordismB.ClosedOrientedManifold.empty 2) : BordismB.ClosedOrientedManifold 2)).IsSum
        (triangulation (BordismB.ClosedOrientedManifold.empty 2))
        (triangulation (BordismB.ClosedOrientedManifold.empty 2)) id id :=
  ⟨strictMono_id, strictMono_id, fun y => isEmptyElim (TriangulationB.toHomeomorph _ y),
    fun y => isEmptyElim (TriangulationB.toHomeomorph _ y)⟩

/-- The cylinder over the empty manifold has no points. -/
instance isEmpty_cylinder (m : ℕ) :
    IsEmpty (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)).carrier :=
  (BordismB.cylinderDiffeomorph (BordismB.ClosedOrientedManifold.empty m)).toEquiv.isEmpty

end DefectTQFT.EmptyModel

end
