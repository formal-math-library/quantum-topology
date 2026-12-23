import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# The projection of a cone on a cospan

A cone over a cospan `x ⟶ z ⟵ y` has a projection to `x`.

## Main definitions

* `ComplementaryLemmas.cospanProjection`: the projection.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {X : SSet.{u}} {x y z : X _⦋0⦌} {f : Edge x z} {g : Edge y z}

/-- The first vertex of a cospan. -/
theorem hornCospan_app_zero :
    (hornCospan f g).app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) = x := by
  have h : horn₂₂.ι₀₂ ≫ hornCospan f g = SSet.yonedaEquiv.symm f.edge :=
    horn₂₂.isPushout.inl_desc _ _ _
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h).trans ?_
  rw [SSet.yonedaEquiv_symm_app_vertex_zero]
  exact f.src_eq

/-- The projection of a cone over `x ⟶ z ⟵ y` to `x`. -/
def cospanProjection (c : (coneSpace (hornCospan f g)) _⦋0⦌) : Edge (coneApex c) x :=
  (MapEdge.component (coneCylinder c) (ι₀_coneCylinder c) (ι₁_coneCylinder c)
    (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))).ofEq (SSet.const_app_vertex _ _)
    hornCospan_app_zero

end ComplementaryLemmas
