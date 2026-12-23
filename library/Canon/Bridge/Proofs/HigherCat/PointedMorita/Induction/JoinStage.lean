import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.BoundaryLevels
import Canon.Other.Proofs.HigherCategory.SegalSpace.OuterInner

/-!
# Stages given by a multi-simplex in leading directions

A multi-simplex in the first `r` directions with maps into it gives a boundary stage in the other
directions.  The cube is the stage of the unit multi-simplex and its `2 r` ends.

## Main definitions

* `HigherCat.Bridge.joinStage`
* `HigherCat.Bridge.cubeFacet`, `HigherCat.Bridge.cubeFacetMap`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex)

namespace HigherCat.Bridge

variable {r : ℕ}

/-- A multi-simplex in leading directions with maps into it, as a stage in `m` further
directions. -/
def joinStage (m : ℕ) (a : MultiSimplex r) {ι : Type} (c : ι → MultiSimplex r)
    (f : ∀ i, c i ⟶ a) : BoundaryStage (r + m) m where
  index := Prod.sectR a (MultiSimplex (m + 1)) ⋙ MultiSimplex.joinIndex r (m + 1)
  Facet := ι
  facetIndex i := Prod.sectR (c i) (MultiSimplex (m + 1)) ⋙ MultiSimplex.joinIndex r (m + 1)
  facet i := Functor.whiskerRight
    { app := fun v => ((f i, 𝟙 v) : (c i, v) ⟶ (a, v))
      naturality := fun v w g => Prod.ext ((Category.id_comp (f i)).trans (Category.comp_id _).symm)
        ((Category.comp_id g).trans (Category.id_comp g).symm) } _
  separates {w v v'} b g g' h i := by
    have key : ∀ (G H : MultiSimplex (m + 1) ⥤ SimplexCategory), G = H →
        ∀ {z : SimplexCategory} (b : z ⟶ G.obj v), b ≫ G.map g = b ≫ G.map g' →
          ∃ x, (H.map g).toOrderHom x = (H.map g').toOrderHom x := by
      rintro G H rfl z b h
      exact ⟨b.toOrderHom 0, congrArg (fun t => t.toOrderHom 0) h⟩
    refine key ((Prod.sectR a _ ⋙ MultiSimplex.joinIndex r (m + 1)) ⋙
        Pi.eval (fun _ => SimplexCategory) (Fin.natAdd r i.castSucc))
      (Pi.eval (fun _ => SimplexCategory) i.castSucc) ?_ (b (Fin.natAdd r i))
      (congrFun h (Fin.natAdd r i))
    rw [Functor.assoc, MultiSimplex.joinIndex_eval_natAdd]
    rfl

/-- The end `t` of the cube: the unit multi-simplex with one entry `[0]`. -/
abbrev cubeFacet (t : Fin r × Fin 2) : MultiSimplex r :=
  fun j => if j = t.1 then ⦋0⦌ else ⦋1⦌

/-- The inclusion of an end of the cube. -/
def cubeFacetMap (t : Fin r × Fin 2) : cubeFacet t ⟶ MultiSimplex.one r := fun j =>
  SimplexCategory.Hom.mk
    { toFun := fun x => if j = t.1 then t.2 else
        ⟨min (x : ℕ) 1, Nat.lt_succ_of_le (min_le_right _ _)⟩
      monotone' := fun x y h => by
        split
        · exact le_rfl
        · exact Fin.mk_le_mk.2 (min_le_min_right 1 (Fin.le_def.1 h)) }

end HigherCat.Bridge
