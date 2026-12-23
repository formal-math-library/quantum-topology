/-
Equivariant sheaves on functors to sets.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.BaseChange
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Homomorphism
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Equivariant sheaves on functors to sets

Let `π : A ⟶ B` be a homomorphism of functors of groups.  The direct image along `π` of a constant
sheaf is equivariant for the action of `A` on `B` by `π`.

## Main results

* `ComplementaryLemmas.FunctorSheaves.nonempty_equivariant_push`
-/

universe w v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J] {V : Type u} [Category.{v} V] [HasCoproducts.{w} V]
  {A B : J ⥤ Type w} [GrpObj A] [GrpObj B]

/-- The direct image of a constant sheaf along a homomorphism `π : A ⟶ B` of groups is equivariant
for the action of `A` on `B` by `π`. -/
theorem nonempty_equivariant_push (π : A ⟶ B) [IsMonHom π] (W : V) :
    Nonempty ((pull V (π ▷ B ≫ μ[B])).obj ((push V π).obj ((Functor.const _).obj W)) ≅
      (pull V (snd A B)).obj ((push V π).obj ((Functor.const _).obj W))) := by
  have := isIso_baseChange (V := V) (isPullback_mul π)
  have := isIso_baseChange (V := V) (isPullback_snd A π)
  let N : A.Elements ⥤ V := (Functor.const _).obj W
  have e : (pull V μ[A]).obj N ≅ (pull V (snd A A)).obj N := Iso.refl ((Functor.const _).obj W)
  exact ⟨((asIso (baseChange V (isPullback_mul π).w)).app N).symm ≪≫ (push V (A ◁ π)).mapIso e ≪≫
    (asIso (baseChange V (isPullback_snd A π).w)).app N⟩

end ComplementaryLemmas.FunctorSheaves
