import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# The full sub-(∞,2)-category on two objects and the levels it is cut out of

Forgetting the labels maps the full sub-(∞,2)-category on two objects to the bisimplicial space
of the levels of the 2-uple simplicial space.  When the two objects are all the objects and the
levels with first index `0` have only constant paths, this map is an isomorphism.

## Main definitions

* `CobordismProgram.pairLevels X`: the level `(a, b)` of `X`, as a bisimplicial space.
* `CobordismProgram.twoObjectsFst X x`: the map that forgets the labels.

## Main results

* `CobordismProgram.twoObjectsFst_labelledArrow`: it sends a labelled arrow to the arrow.
* `CobordismProgram.isIso_twoObjectsFst`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

variable (X : NUpleSimplicialSpace.{0} 2)

/-- The bisimplicial space whose level at `(a, b)` is the level `(a, b)` of `X`. -/
abbrev pairLevels : SimplicialObject (SimplicialObject SSet.{0}) :=
  (splitFirst 1).obj X ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- The map that forgets the labels of the vertices and the paths to them. -/
noncomputable def twoObjectsFst (x : Fin 2 → X.Obj) : twoObjects X x ⟶ pairLevels X :=
  Functor.whiskerRight
    (Functor.curry.map (hoPullbackFunctor.fst _ _) ≫ (Functor.currying.unitIso.app _).inv) _

/-- At every bidegree the map that forgets the labels is the projection of a homotopy fibre
product. -/
theorem twoObjectsFst_app_app (x : Fin 2 → X.Obj) (a b : SimplexCategoryᵒᵖ) :
    ((twoObjectsFst X x).app a).app b =
      hoPullback.fst
        ((((vertexMaps 1).app ((splitFirst 1).obj X)).app a).app
          (op fun _ : Fin 1 => b.unop))
        ((((vertexPowers 1).map (labelPoints X x)).app a).app (op fun _ : Fin 1 => b.unop)) := by
  refine Eq.trans ?_ (Category.comp_id _)
  rfl

/-- Forgetting the labels takes an arrow with labelled ends to the arrow. -/
theorem twoObjectsFst_labelledArrow (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((twoObjectsFst X fun p => ofTruncObj X (x p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (labelledArrow X x i j f) =
      (X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) f) := by
  rw [twoObjectsFst_app_app, labelledArrow]
  refine (NatTrans.comp_app_apply ..).symm.trans ?_
  erw [hoPullback.map_fst]
  rfl

/-- When the labels are all the objects and the levels with first index `0` have only constant
paths, the full sub-(∞,2)-category on the labels is everything. -/
theorem isIso_twoObjectsFst (x : Fin 2 → X.Obj)
    (h₀ : ∀ k, HasConstantPaths ((((splitFirst 1).obj X).obj (op ⦋0⦌)).obj k))
    (hb : ∀ k, IsIso ((labelPoints X x).app k)) : IsIso (twoObjectsFst X x) := by
  have : ∀ a b, IsIso (((twoObjectsFst X x).app a).app b) := fun a b => by
    rw [twoObjectsFst_app_app]
    have := hb (op fun _ : Fin 1 => b.unop)
    exact @HasConstantPaths.isIso_hoPullback_fst _ _ _
      (hasConstantPaths_vertexPower_obj (h₀ _) a) _ _
      (inferInstanceAs (IsIso ((vertexPower.obj a).map
        ((labelPoints X x).app (op fun _ : Fin 1 => b.unop)))))
  have : ∀ a, IsIso ((twoObjectsFst X x).app a) := fun a => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismProgram
