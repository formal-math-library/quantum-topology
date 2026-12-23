import Canon.CobordismSingularities.Proofs.Looping.SourceAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.OrthogonalSimplices
import Canon.CobordismSingularities.Structured.Proofs.Looping.SourceTower

/-!
# The maps into the source commute with rotations

Forgetting the stratum of the end of the half-interval and the maps out of the iterated
suspensions into the source commute with the orthogonal group of the rank of the boundary.

## Main results

* `CobordismSingularities.Looping.isModHom_halfEndSource`: forgetting the stratum is equivariant.
* `CobordismSingularities.Looping.isModHom_sourceTower`: the tower into the source is equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (sourceSub rotateFrGraph)
open CobordismSingularities.Test (forgetTuple isPointLink_halfIntervalEnd)

noncomputable section

namespace CobordismSingularities.Looping

/-! ### The end of the half-interval -/

/-- The action of `O(m)` on a value of the bordisms of the end of the half-interval. -/
instance halfEndModObj (m : ℕ) (U : Index (m + 1)) :
    ModObj (orthSimplices m) ((Functor.uncurry.obj (halfEndDatum m).bord).obj U) :=
  (((halfIntervalEndMod m).obj U.1).obj U.2).mod

/-- The structure maps are equivariant. -/
instance isModHom_halfEnd_map (m : ℕ) (U U' : Index (m + 1)) (f : U ⟶ U') :
    IsModHom (orthSimplices m) ((Functor.uncurry.obj (halfEndDatum m).bord).map f) :=
  ((Functor.uncurry.obj (halfIntervalEndMod m)).map f).isModHom

/-- Forgetting the stratum commutes with rotations. -/
theorem forgetTuple_rotateTuple {m q l : ℕ} {K : Fin (m + 1) → ℕ}
    (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin m) ℝ))
    (p : (halfEndDatum m).toShape.Tuple q K l) :
    forgetTuple (X := (halfEndDatum m).toShape) (isPointLink_halfIntervalEnd m)
        (rotateTuple γ p) =
      rotateBdry γ (forgetTuple (X := (halfEndDatum m).toShape) (isPointLink_halfIntervalEnd m)
        p) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β ↦ by
    show Test.unlabel '' (rotateStratumGraph (fun s ↦ strataMatrix m 0 (γ s)) '' p.1.2 0 β) =
      rotateFrGraph γ '' (Test.unlabel '' p.1.2 0 β)
    rw [Set.image_image, Set.image_image]
    rfl)))

/-- **Forgetting the stratum into the source is equivariant.** -/
theorem isModHom_halfEndSource (m : ℕ) (U : Index (m + 1)) :
    IsModHom (orthSimplices m) ((halfEndSource m).app U) :=
  (isModHom_iff_smulApp (orthSimplices m) _ _ _).2 fun _ g p ↦ Subtype.ext
      (forgetTuple_rotateTuple g p)

/-- **The maps out of the iterated suspensions into the source are equivariant.** -/
theorem isModHom_sourceTower (m i : ℕ) (X : Index (m + 1 + i)) :
    letI := iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (halfEndDatum m).bord) i X
    IsModHom (orthSimplices m) ((sourceTower m i).app X) := by
  induction i with
  | zero => exact isModHom_halfEndSource m X
  | succ i ih =>
    let A := (iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord)
    let _ : ∀ Y, ModObj (orthSimplices m) (A.obj Y) :=
      iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (halfEndDatum m).bord) i
    have _ : ∀ (Y Y' : Index (m + 1 + i)) (f : Y ⟶ Y'), IsModHom (orthSimplices m) (A.map f) :=
      fun _ _ f ↦ isModHom_iterSusp_obj_map _ i f
    have _ : ∀ Y, IsModHom (orthSimplices m) ((sourceTower m i).app Y) := ih
    let _ : ModObj (orthSimplices m)
        (((iterSusp (i + 1)).obj (Functor.uncurry.obj (halfEndDatum m).bord)).obj X) :=
      suspModObj (orthSimplices m) A X
    let _ : ModObj (orthSimplices m) (((arrowSusp (m + 1 + i)).obj
        ((iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord))).obj X) :=
      suspModObj (orthSimplices m) A X
    let _ := suspModObj (orthSimplices m) (sourceSub m (m + 1 + i)).toDiagram X
    refine (isModHom_iff_smulApp (orthSimplices m) _ _ _).2 fun l g p ↦ ?_
    refine Eq.trans (congrArg (((suspSource m (m + 1 + i)).app X).app l)
      ((isModHom_iff_smulApp (orthSimplices m) _ _ _).1
        (isModHom_arrowSusp_map_app (orthSimplices m) (sourceTower m i) X) l g p)) ?_
    exact (isModHom_iff_smulApp (orthSimplices m) _ _ _).1 (isModHom_suspSource m
        (m + 1 + i) X) l g _

end CobordismSingularities.Looping
