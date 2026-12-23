/-
Cyclic multimodules over algebras in a ribbon category.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.TensorCat.LinearRibbonCat
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic multimodules

A multimodule over a list of signed algebras of a ribbon category is a module over the tensor
product of the algebras, in which the opposite algebra stands for a negative sign.  It is cyclic
if it is equivariant for the rotations that leave the list as it is.

## Main definitions

* `FurtherTheory.RTDefect.CyclicMultimodule`: cyclic multimodules over a list of signed algebras.
-/

open CategoryTheory MonoidalCategory

universe u v w t

namespace FurtherTheory.RTDefect

variable {k : Type u} [CommRing k] (B : TensorCat.LinearRibbonCat.{v, w} k)

/-- An algebra with a sign: the algebra itself if the sign is positive, its opposite if the sign is
negative. -/
def signedAlgebra {L : Type t} (alg : L → Mon B.Obj) (a : L × ℤˣ) : Mon B.Obj :=
  if a.2 = 1 then alg a.1 else Mon.braidedOpposite (alg a.1)

/-- An action on `M` after the acting object has gone once around `M`, with its twist. -/
def turnedAction {A M : B.Obj} (a : A ⊗ M ⟶ M) : A ⊗ M ⟶ M :=
  (β_ A M).hom ≫ (β_ M A).hom ≫ B.twist.hom.app A ▷ M ≫ a

/-- A **cyclic multimodule** over a list of `n` signed algebras of a ribbon category.

All the signed algebras act on one object, and the actions of two places commute up to the
braiding, so that together they are an action of the tensor product in the order of the list.
For every `p` such that the list rotated by `p` places is the same list there is an automorphism
that carries the action of each place to the action of the place `p` further on.  These
automorphisms compose, and the full turn is the twist of the object.  Over the empty list the full
turn is the trivial rotation, so a cyclic multimodule is an object with trivial twist.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: cmrss-reshetikhin-turaev-tqfts p.15
Convention: for any algebras, the list being compared by their labels and signs; opposite algebras and commuting actions use the braiding itself; the source leaves the equivariance to another paper: the action of a place that passes the end of the list is taken once around the object, by the double braiding and the twist of the algebra. -/
structure CyclicMultimodule {L : Type t} (alg : L → Mon B.Obj) {n : ℕ}
    (list : Fin n → L × ℤˣ) where
  /-- The object. -/
  obj : B.Obj
  /-- The action of the signed algebra in every place of the list. -/
  act : ∀ i {a}, list i = a → ModObj (signedAlgebra B alg a).X obj
  /-- The actions of two places commute up to the braiding. -/
  act_comm : ∀ i j, i < j →
    (signedAlgebra B alg (list j)).X ◁ (act i rfl).smul ≫ (act j rfl).smul =
      (α_ _ _ obj).inv ≫ (β_ _ (signedAlgebra B alg (list i)).X).hom ▷ obj ≫ (α_ _ _ obj).hom ≫
        _ ◁ (act j rfl).smul ≫ (act i rfl).smul
  /-- The equivariance for the rotations that leave the list as it is. -/
  rotation : ∀ p ≤ n, (∀ i, list ((finRotate n ^ p) i) = list i) → (obj ≅ obj)
  rotation_zero : ∀ hp h, rotation 0 hp h = Iso.refl obj
  rotation_add : ∀ p q hp hq hpq h h' h'',
    rotation (p + q) hpq h'' = rotation p hp h ≪≫ rotation q hq h'
  rotation_full : ∀ hp h, rotation n hp h = B.twist.app obj
  rotation_act : ∀ p hp h i,
    (act i rfl).smul ≫ (rotation p hp h).hom =
      _ ◁ (rotation p hp h).hom ≫
        (turnedAction B)^[(i + p) / n] (act ((finRotate n ^ p) i) (h i)).smul

end FurtherTheory.RTDefect
