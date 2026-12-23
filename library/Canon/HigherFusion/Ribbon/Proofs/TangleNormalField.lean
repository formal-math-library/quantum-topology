/-
The trivialisations of oriented framed tangles as normal fields.
-/
import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.HigherFusion.Ribbon.Proofs.NormalField

/-!
# Oriented framed tangles as normal fields

A family of oriented framed tangles in the boxes of a cell, read in the points of space over the
simplex, is a family of curves in the strand region with a normal field.

## Main definitions

* `HigherFusion.Ribbon.curvePoints σ`: the points of space of the curves of a family.
* `HigherFusion.Ribbon.curveNormal σ`: its trivialisations, read there.

## Main results

* `HigherFusion.Ribbon.isNormalField_curveNormal`
-/

open HigherBord Set Filter

open scoped Topology

noncomputable section

namespace HigherFusion.Ribbon

variable {J : Cell} (σ : OrientedTangSimplex J.len J.dim)

/-- The points of space over the simplex that lie on the curves of a family. -/
def curvePoints : Set (SpacePoint J.dim) :=
  {y | ((0, y) : Total 0 3 J.dim) ∈ σ.M}

/-- The trivialisation of a family at a point of space over the simplex. -/
def curveNormal (y : SpacePoint J.dim) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  σ.normal (0, y)

/-- The families with no other coordinates are their points of space. -/
theorem preimage_curvePoints : {t : Total 0 3 J.dim | t.2 ∈ curvePoints σ} = σ.M := by
  ext t
  rw [show t = (0, t.2) from Prod.ext (Subsingleton.elim _ _) rfl]
  exact Iff.rfl

/-- The points of the curves form a family of curves in the boxes of the cell. -/
theorem isFamily_curvePoints (hI : σ.I = J.I) :
    IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ curvePoints σ} := by
  rw [preimage_curvePoints, ← hI]
  exact σ.toPBordSimplex.isFamily

/-- The curves run in the strand region. -/
theorem curvePoints_subset (hI : σ.I = J.I) : curvePoints σ ⊆ J.tubeSpace := fun y hy =>
  ⟨hI ▸ σ.subset_box _ hy,
    fun ⟨j, hj⟩ => not_mem_slab_of_ne_two σ.toPBordSimplex (show (0 : Fin 3) ≠ 2 by decide) hy j
      (by rw [hI]; exact hj),
    fun ⟨j, hj⟩ => not_mem_slab_of_ne_two σ.toPBordSimplex (show (1 : Fin 3) ≠ 2 by decide) hy j
      (by rw [hI]; exact hj)⟩

/-- The trivialisations of a family are a normal field of its curves. -/
theorem isNormalField_curveNormal : IsNormalField (curvePoints σ) (curveNormal σ) where
  continuousOn := σ.continuousOn_normal.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hy => hy
  surjective _ hy := σ.surjective_normal _ hy
  velocity y hy γ v hγ h0 hM := (σ.normal_eq_zero_iff _ hy v).2 <|
    mem_tangentSpace_of_hasDerivAt (γ := fun t => ((0, γ t, y.2.1) : Ambient 0 3 J.dim))
      ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
        (hγ.prodMk (hasDerivAt_const (0 : ℝ) y.2.1)))
      (by rw [h0]; rfl) (hM.mono fun t ht => ⟨(0, γ t, y.2), ht, rfl⟩)

end HigherFusion.Ribbon

end
