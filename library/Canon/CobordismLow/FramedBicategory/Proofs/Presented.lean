/-
Evaluation at an object of a presented symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.ObjectChange
import Canon.CobordismLow.FramedBicategory.Proofs.Core
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.HomomorphismDual

/-!
# Evaluation at a generator of a presented bicategory

If evaluation in a model of a presentation in `B` is a biequivalence and the value of a generating
object `g` is equivalent to `x`, then what holds for evaluation at `g` of the free bicategory on
the presentation holds for evaluation at `x`.

## Main results

* `CobordismLow.ClassifiesFullyDualizable.of_model_obj`: the three conditions at `x`.
* `CobordismLow.isFullyDualizableObject_of_model_obj`: `x` is fully dualizable.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CobordismLow

attribute [local instance] Canon.Bridge.symMon

open Canon Canon.SymmetricMonoidalPresentation.Free

variable {B : SymMonBicat.{w₁, v₁, u₁}} {P : Canon.SymmetricMonoidalPresentation.{u}}
  {I : P.Model B.carrier} {g : P.Obj} {x : B.carrier}

/-- A model whose evaluation is a biequivalence can be chosen with any object equivalent to the
value of a generator as the value of that generator. -/
theorem exists_model_eq (hI : IsBiequivalence (evalPseudofunctor I))
    (hx : Nonempty (I.obj g ≌ x)) :
    ∃ J : P.Model B.carrier, J.obj g = x ∧ IsBiequivalence (evalPseudofunctor J) := by
  classical
  obtain ⟨J, hJ, hJ'⟩ := Bridge.exists_model_obj_eq_of_isBiequivalence hI
    (o := Function.update I.obj g x) fun y => by
      by_cases hy : y = g
      · subst hy
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne hy]
        exact ⟨Bicategory.Equivalence.id _⟩
  exact ⟨J, by rw [hJ, Function.update_self], hJ'⟩

/-- The conditions at a generator of a presentation pass to an equivalent object of a bicategory
presented by it. -/
theorem ClassifiesFullyDualizable.of_model_obj {C : Type u₂} [Bicategory.{w₂, v₂} C]
    [Canon.SymmetricMonoidalBicategory C]
    (h : ClassifiesFullyDualizable (Canon.SymmetricMonoidalPresentation.Free.mk
      (P := P) (.of g)) C)
    (hI : IsBiequivalence (evalPseudofunctor I)) (hx : Nonempty (I.obj g ≌ x)) :
    ClassifiesFullyDualizable x C := by
  obtain ⟨J, rfl, hJ⟩ := exists_model_eq hI hx
  exact h.of_model hJ

/-- An object equivalent to the value of a fully dualizable generator is fully dualizable. -/
theorem isFullyDualizableObject_of_model_obj
    (h : Canon.IsFullyDualizableObject (Canon.SymmetricMonoidalPresentation.Free.mk
      (P := P) (.of g)))
    (hI : IsBiequivalence (evalPseudofunctor I)) (hx : Nonempty (I.obj g ≌ x)) :
    B.monoidal.IsFullyDualizableObject x := by
  obtain ⟨J, rfl, -⟩ := exists_model_eq hI hx
  exact (Bridge.isFullyDualizableObject_iff B _).2
    (h.map (evalHomomorphism J).toSymmetricMonoidalHomomorphismData)

end CobordismLow
