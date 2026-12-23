/-
Hopf monads on autonomous categories, defined by antipodes.
-/
import Canon.CategoryTheory.Monad.HopfMonad

/-!
# Hopf monads on autonomous categories

Bruguières and Virelizier define Hopf monads on autonomous categories, those in which every object
has duals on both sides, by antipodes on both sides.

## Main definitions

* `FurtherNotions.IsAutonomousHopfMonad T`: the monad `T` on an autonomous category is a Hopf monad.
-/

namespace FurtherNotions

universe v u

open CategoryTheory

/-- A **Hopf monad** on an autonomous category: a bimonad that has a left antipode and a right
antipode.

By `FurtherNotions.HopfMonad.isHopfMonad_iff` these are the monads on the category that satisfy
`CategoryTheory.Monad.IsHopfMonad`, which asks that the fusion operators of a bimonad be invertible
and needs no duals.

See more: bruguieres-virelizier-quantum-double-hopf p.11 -/
structure IsAutonomousHopfMonad {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (T : Monad C) [T.toFunctor.OplaxMonoidal] : Prop where
  /-- The monad is a bimonad. -/
  isBimonad : T.IsBimonad
  /-- There is a left antipode. -/
  nonempty_leftAntipode : Nonempty T.LeftAntipode
  /-- There is a right antipode. -/
  nonempty_rightAntipode : Nonempty T.RightAntipode

end FurtherNotions
