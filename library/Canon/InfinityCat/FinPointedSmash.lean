import Canon.HigherCat.Gamma
import Canon.InfinityCat.FinPointed
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The smash product of pointed finite sets and the two models of Segal's category

The smash product functor on the skeletal category `FinPtd` of pointed finite sets, and the
functor from Segal's category `Γ`, whose objects are the pointed sets `⟨m⟩ = {0, …, m}`, to
`FinPtd`, which identifies the two descriptions of the category of pointed finite sets.
-/

universe u

open CategoryTheory

namespace InfinityCat

namespace FinPtd

/-- The **smash product** of pointed finite sets, as a functor: it sends the pair
`({*, 1, …, a}, {*, 1, …, b})` to `{*, 1, …, a b}`, whose points other than the base point
are the pairs `(x, y)` in lexicographic order, the pair `(x, y)`, counted from `0`, having
the number `x b + y`; and a pair of pointed maps `(f, g)` to the pointed map that sends
`(x, y)` to `(f x, g y)` if neither `f x` nor `g y` is the base point, and to the base point
otherwise. -/
def smash : FinPtd.{u} × FinPtd.{u} ⥤ FinPtd.{u} where
  obj a := of (a.1.card * a.2.card)
  map {a b} f := fun i =>
    (f.1 (finProdFinEquiv.symm i).1).bind fun x =>
      (f.2 (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)
  map_id a := by
    funext i
    change (some (finProdFinEquiv.symm i).1).bind (fun x =>
      (some (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) = some i
    rw [Option.bind_some, Option.map_some, Prod.mk.eta, Equiv.apply_symm_apply]
  map_comp {a b c} f g := by
    funext i
    change ((f.1 (finProdFinEquiv.symm i).1).bind g.1).bind (fun x =>
        ((f.2 (finProdFinEquiv.symm i).2).bind g.2).map fun y => finProdFinEquiv (x, y)) =
      ((f.1 (finProdFinEquiv.symm i).1).bind fun x =>
        (f.2 (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind fun j =>
          (g.1 (finProdFinEquiv.symm j).1).bind fun x =>
            (g.2 (finProdFinEquiv.symm j).2).map fun y => finProdFinEquiv (x, y)
    cases f.1 (finProdFinEquiv.symm i).1 with
    | none => rfl
    | some x =>
      cases f.2 (finProdFinEquiv.symm i).2 with
      | none =>
        simp only [Option.bind_some, Option.bind_none, Option.map_none]
        cases g.1 x <;> rfl
      | some y =>
        simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply]

/-- The smash product with `{*, 1}` on the right is isomorphic to the identity functor of the
category of pointed finite sets: the point `(x, 0)` corresponds to `x`. -/
def smashOneIso : Prod.sectL FinPtd.{u} (FinPtd.of 1) ⋙ smash ≅ 𝟭 FinPtd.{u} :=
  NatIso.ofComponents
    (fun a =>
      { hom := fun (i : Fin (a.card * 1)) => some (finProdFinEquiv.symm i).1
        inv := fun (x : Fin a.card) =>
          (some (finProdFinEquiv (x, (0 : Fin 1))) : Option (Fin (a.card * 1)))
        hom_inv_id := by
          funext (i : Fin (a.card * 1))
          change some (finProdFinEquiv ((finProdFinEquiv.symm i).1, (0 : Fin 1))) = some i
          rw [Subsingleton.elim (0 : Fin 1) (finProdFinEquiv.symm i).2, Prod.mk.eta,
            Equiv.apply_symm_apply]
        inv_hom_id := by
          funext (x : Fin a.card)
          change some (finProdFinEquiv.symm (finProdFinEquiv (x, (0 : Fin 1)))).1 = some x
          rw [Equiv.symm_apply_apply] })
    (by
      intro a b f
      funext (i : Fin (a.card * 1))
      change ((f (finProdFinEquiv.symm i).1).bind fun x =>
          (some (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind
          (fun j => some (finProdFinEquiv.symm j).1) =
        (some (finProdFinEquiv.symm i).1).bind f
      rw [Option.bind_some]
      cases f (finProdFinEquiv.symm i).1 with
      | none => rfl
      | some x => simp only [Option.bind_some, Option.map_some, Equiv.symm_apply_apply])

/-- The functor from Segal's category `Γ` to the skeletal category of pointed finite sets
that identifies the two: it sends `⟨m⟩ = {0, …, m}` to `{*, 1, …, m}`, the element `i + 1`
of `⟨m⟩` being the point with number `i`, counted from `0`, and the base point `0` the base
point. -/
def ofGamma : HigherCat.SegalGamma ⥤ FinPtd.{u} where
  obj m := of (show ℕ from m)
  map {m k} f := fun i =>
    if h : f.hom.toFun (Fin.succ i) = 0 then none else some ((f.hom.toFun (Fin.succ i)).pred h)
  map_id m := by
    funext i
    exact dif_neg (Fin.succ_ne_zero i)
  map_comp {m k l} f g := by
    funext i
    change (if h : g.hom.toFun (f.hom.toFun (Fin.succ i)) = 0 then none
      else some ((g.hom.toFun (f.hom.toFun (Fin.succ i))).pred h)) =
      (if h : f.hom.toFun (Fin.succ i) = 0 then none
        else some ((f.hom.toFun (Fin.succ i)).pred h)).bind fun j =>
          if h : g.hom.toFun (Fin.succ j) = 0 then none
          else some ((g.hom.toFun (Fin.succ j)).pred h)
    by_cases h : f.hom.toFun (Fin.succ i) = 0
    · rw [dif_pos h, Option.bind_none, dif_pos]
      rw [h]
      exact g.hom.map_point
    · rw [dif_neg h, Option.bind_some]
      simp only [Fin.succ_pred]

end FinPtd

end InfinityCat
