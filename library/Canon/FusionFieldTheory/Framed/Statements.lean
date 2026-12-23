/-
Framed three-dimensional field theories with values in finite tensor categories: statement.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.Duals
import Canon.HigherCat.MonoidalFun
import Canon.TensorCat.Separable
import Canon.TensorCat.TC.Presentation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Framed theories in dimension three with values in finite tensor categories

The framed cobordism hypothesis in dimension three, read in the 3-category of finite tensor
categories over an algebraically closed field: the values at the point are the separable tensor
categories.

* `FusionFieldTheory.framed_fieldTheory_iff_isSeparable`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat TensorCat

/-- **Framed three-dimensional theories in finite tensor categories** (Douglas, Schommer-Pries
and Snyder, Corollary 3.4.6 and Theorem 3.4.10). Let `k` be an algebraically closed field. There
is a small symmetric monoidal complete 3-fold Segal space with a presentation as the 3-category
of finite tensor categories over `k`, and for every such space `A` with presentation `P`:

* for a finite tensor category `B`, some symmetric monoidal functor from the 3-framed bordisms
  to `A` has, at the standard framed point, a value equivalent to the object of `B` if and only
  if `B` is separable, and this is also equivalent to the object of `B` being fully dualizable
  in `A`;
* two such functors with values equivalent to the object of `B` are equivalent: they lie in one
  path component of the space of symmetric monoidal functors;
* the category of finite-dimensional vector spaces is such a value;
* a finite tensor category that is not semisimple is not.

Catalogue: qt-thm-w-framed-3d-theories-in-finite-tensor-categories

See more: dsps-dualizable-tensor-categories p.81
See more: dsps-dualizable-tensor-categories p.80

Convention: the objects of the general framed statement at n = 3: small complete Segal spaces, so k and the categories lie in the lowest universe; bordisms not completed (same functors into a complete target); equal values: equivalent objects; equivalent theories: one path component; dualizability as there. -/
theorem framed_fieldTheory_iff_isSeparable (k : Type) [Field k] [IsAlgClosed k] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidalComplete A ∧ Nonempty (TCPresentation k A)) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete A →
        ∀ P : TCPresentation k A,
        (∀ B : FinTensorCat.{0, 0, 1} k,
          ((∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
              IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B)) ↔
            IsSeparable k B.carrier) ∧
          (IsFullyDualizable A (P.obj B) ↔ IsSeparable k B.carrier) ∧
          ∀ Z Z' : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) →
              IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z') (P.obj B) →
                SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z =
                  SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) Z') ∧
        (∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
              (P.obj (FinTensorCat.vect k))) ∧
        ∀ B : FinTensorCat.{0, 0, 1} k, ¬ IsSemisimple B.carrier →
          ¬ ∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) :=
  sorry

end FusionFieldTheory
