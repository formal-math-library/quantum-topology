import Canon.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.List.Monad

universe u

open CategoryTheory

namespace HT.Witnesses.CategoryTheory.Monad.Algebra

/-- The list monad on `Type u`: the free-monoid monad. -/
abbrev listMonad : Monad (Type u) := ofTypeMonad List

/-- The list monad acting on itself by flattening, `(List, join)`, a right module over itself.
See more: May, The Geometry of Iterated Loop Spaces, §9, Examples 9.5(i). -/
def listRightModule : Monad.RightModule listMonad.{u} (Type u) :=
  Monad.toRightModule listMonad

/-- The right module `(T T, T μ)` over the list monad: `List ∘ List` with the action flattening
the inner lists. -/
def listSquareRightModule : Monad.RightModule listMonad.{u} (Type u) where
  F := (listMonad : Type u ⥤ Type u) ⋙ listMonad
  act := by exact Functor.whiskerRight listMonad.μ (listMonad : Type u ⥤ Type u)
  unit X := by
    change listMonad.map (listMonad.map (listMonad.η.app X)) ≫ listMonad.map (listMonad.μ.app X)
      = 𝟙 _
    rw [← listMonad.map_comp, listMonad.right_unit, listMonad.map_id]
  assoc X := by
    change listMonad.map (listMonad.map (listMonad.μ.app X)) ≫ listMonad.map (listMonad.μ.app X)
      = listMonad.map (listMonad.μ.app _) ≫ listMonad.map (listMonad.μ.app X)
    rw [← listMonad.map_comp, ← listMonad.map_comp, listMonad.assoc]

/-- Flattening `μ : List ∘ List ⟶ List` is a morphism of right modules over the list monad from
`(T T, T μ)` to `(T, μ)`; its compatibility with the actions is the associativity of `μ`.
See more: May, The Geometry of Iterated Loop Spaces, §9, Definition 9.4 and Examples 9.5(i). -/
def listJoinHom : Monad.RightModule.Hom listSquareRightModule.{u} listRightModule.{u} where
  τ := by exact listMonad.μ
  comm X := listMonad.assoc X

/-- The forgetful functor from algebras over the list monad, with action the structure maps
`ξ_A : List A → A`, is a left module over the list monad.
See more: May, The Geometry of Iterated Loop Spaces, §9, Remark 9.12. -/
def forgetLeftModule :
    Monad.LeftModule listMonad.{u} (Monad.Algebra listMonad.{u}) where
  E := listMonad.forget
  act := { app := fun A => A.a, naturality := fun _ _ f => f.h }
  unit A := A.unit
  assoc A := A.assoc

/-- Sanity of the model: the action of `listRightModule` flattens a list of lists. -/
theorem listRightModule_act (X : Type u) (l : List (List X)) :
    listRightModule.act.app X l = l.flatten := by
  change l >>= id = l.flatten
  induction l <;> simp_all [bind, List.flatMap]

end HT.Witnesses.CategoryTheory.Monad.Algebra

