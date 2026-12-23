/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.Pants.SlidingCuts

/-!
# Planar surfaces without critical points are identities up to a path

Along a planar surface without critical points the cuts in the direction `t₁` can slide to the last
one. This path joins the surface, as a framed bordism, to an identity.

## Main definitions

* `HigherFusion.PlanarFamily.slideEdge`: the path.
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion.PlanarFamily

variable {m : ℕ} {K : Fin 3 → SimplexCategory} {P : PlanarFamily m (fun i => (K i).len) 0}

/-- **Sliding the cuts of a surface without critical points** to other ones of them is a path of
framed bordisms. -/
def slideEdge (hP : P.IsRegular) (g : K ⟶ K) (hg : g 0 = 𝟙 (K 0)) :
    SSet.Edge (X := ((PBordFrGamma 3 3).obj m).obj (op K)) P.toTuple
      ((((PBordFrGamma 3 3).obj m).map g.op).app (op ⦋0⦌) P.toTuple) :=
  have hg' : (fun i => (g i).toOrderHom) 0 = OrderHom.id := by
    change (g 0).toOrderHom = _
    rw [hg]
    rfl
  let f : Fin 2 → Fin 1 := fun _ => 0
  have h (j : Fin 2) : ((P.spatial f).spatial (SimplexCategory.δ j)).toTuple = P.toTuple := by
    rw [← toTuple_spatial, ← toTuple_spatial]
    let X := ((PBordFrGamma 3 3).obj m).obj (op K)
    let p : X _⦋0⦌ := P.toTuple
    have e : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ j).op = 𝟙 (op ⦋0⦌) :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    exact (Functor.map_comp_apply X _ _ p).symm.trans
      ((congrArg (fun t => X.map t p) e).trans (Functor.map_id_apply X _ p))
  SSet.Edge.mk (X := ((PBordFrGamma 3 3).obj m).obj (op K))
    (slide ![0, 1] (hP.spatial f) hg').toTuple
    ((toTuple_slide_spatial _ _ hg' _).trans ((toTuple_slide_zero _ _ hg' fun j => by
      fin_cases j; rfl).trans (h 1)))
    ((toTuple_slide_spatial _ _ hg' _).trans ((toTuple_slide_one _ _ hg' fun j => by
      fin_cases j; rfl).trans (congrArg (fun p => p.reindex fun i => (g i).toOrderHom) (h 0))))

end HigherFusion.PlanarFamily

end
