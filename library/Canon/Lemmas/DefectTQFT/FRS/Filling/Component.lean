/-
The components of a connecting manifold.
-/
import Canon.DefectTQFT.FRS.Double

/-!
# The components of a connecting manifold

A connecting manifold of a double is swept by the segments over the points of the world sheet,
so each of its components meets the double.

## Main results

* `DefectTQFT.FRS.Double.IsConnectingManifold.exists_outEnd_mem_connectedComponent`.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- Every component of a connecting manifold meets the double. -/
theorem Double.IsConnectingManifold.exists_outEnd_mem_connectedComponent
    (he : D.IsConnectingManifold W e) (z : W.carrier) :
    ∃ y, W.outEnd y ∈ connectedComponent z := by
  have hz : (e z).2 ^ 2 ≤ D.height (e z).1 :=
    (he.range_eq ▸ mem_range_self z : e z ∈ {a : X.carrier × ℝ | a.2 ^ 2 ≤ D.height a.1})
  have habs := Real.abs_le_sqrt hz
  set I : Set (X.carrier × ℝ) :=
    (fun t => ((e z).1, t)) '' Icc (e z).2 √(D.height (e z).1) with hI
  have hsub : I ⊆ range e := by
    rw [he.range_eq]
    rintro _ ⟨t, ht, rfl⟩
    show t ^ 2 ≤ D.height (e z).1
    rw [← Real.sq_sqrt (D.isBoundaryDefining.nonneg (e z).1)]
    exact sq_le_sq.2 ((abs_le.2 ⟨by linarith [neg_le_of_abs_le habs, ht.1], ht.2⟩).trans
      (le_abs_self _))
  have hconn : IsPreconnected (e ⁻¹' I) :=
    (isPreconnected_Icc.image _ (by fun_prop)).preimage_of_isClosedMap (f := e) he.injective
      (he.contMDiff.continuous.isClosedEmbedding he.injective).isClosedMap hsub
  obtain ⟨y, hy⟩ : ((e z).1, √(D.height (e z).1)) ∈ range D.incl := by
    rw [D.range_incl]
    exact Real.sq_sqrt (D.isBoundaryDefining.nonneg _)
  have hle : (e z).2 ≤ √(D.height (e z).1) := (le_abs_self _).trans habs
  exact ⟨y, hconn.subset_connectedComponent (x := z) ⟨(e z).2, left_mem_Icc.2 hle, rfl⟩
    ⟨√(D.height (e z).1), right_mem_Icc.2 hle, by rw [he.outEnd, hy]⟩⟩

end DefectTQFT.FRS

end
