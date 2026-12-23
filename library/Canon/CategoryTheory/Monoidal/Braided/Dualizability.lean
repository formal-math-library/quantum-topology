import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure

/-!
# Cp-rigidity in the bicategory of presentable categories
-/

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pr

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]

def IsCPRigid : Prop :=
  (∃ P : ObjectProperty A, ObjectProperty.Small.{v} P ∧ (∀ X, P X → Linear.IsCompactProjective k X) ∧
    P.colimitsClosure (fun J : Cat.{v, v} => J) = ⊤) ∧
  ∀ X : A, Linear.IsCompactProjective k X → Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X)

end CategoryTheory.Pr
