/-
Framed theories in finite tensor categories: what follows from the criterion of dualizability.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.Lemmas.FusionFieldTheory.Separable.GlobalDim
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.TensorCat.TC.Presentation

/-!
# Framed theories from the criterion of dualizability

Over the cobordism hypothesis for framed manifolds, the statements about framed
three-dimensional field theories with values in a presented 3-category of finite tensor
categories follow from one fact about the presentation: which objects are fully dualizable.

* `FusionFieldTheory.exists_framedTheory_iff_isFullyDualizable`: the values at the point of
  framed theories are the fully dualizable objects;
* `FusionFieldTheory.exists_framedTheory_of_globalDim_ne_zero`: if separable categories give
  fully dualizable objects, so fusion categories of non-zero global dimension give theories;
* `FusionFieldTheory.framedTheory_clauses`: if the fully dualizable objects are the separable
  categories, then also the clauses on uniqueness, on vector spaces and on categories that are
  not semisimple.
-/

noncomputable section

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat HigherBord TensorCat

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- In positive dimension the values at the point of framed field theories are, up to
equivalence, the fully dualizable objects. -/
theorem exists_framedTheory_iff_isFullyDualizable {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hn : 1 ≤ n)
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    (∃ Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj,
        IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z) x) ↔
      IsFullyDualizable A x :=
  ⟨fun ⟨Z, hZ⟩ => isFullyDualizable_of_isEquivalentObj_evalPoint hn hA Z hZ,
    exists_framedTheory_of_isFullyDualizable hn hA⟩

variable {k : Type} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- If separable categories give fully dualizable objects of a presented 3-category, a fusion
category of non-zero global dimension over an algebraically closed field is the value at the
point of a framed field theory. -/
theorem exists_framedTheory_of_globalDim_ne_zero [IsAlgClosed k]
    (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A)
    (hfd : ∀ B : FinTensorCat.{0, 0, 1} k, IsSeparable k B.carrier →
      IsFullyDualizable A (P.obj B))
    (C : FinTensorCat.{0, 0, 1} k) [RightRigidCategory C.carrier] [IsFusion k C.carrier]
    (hC : globalDim k C.carrier ≠ 0) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj C) :=
  exists_framedTheory_of_isFullyDualizable (by norm_num) hA
    (hfd C (isSeparable_of_globalDim_ne_zero k C.carrier hC))

/-- If the fully dualizable objects of a presented 3-category are the separable categories, then
framed theories have exactly these values and are determined by them, vector spaces are one,
and categories that are not semisimple are none. -/
theorem framedTheory_clauses [PerfectField k]
    (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A)
    (hiff : ∀ B : FinTensorCat.{0, 0, 1} k,
      IsFullyDualizable A (P.obj B) ↔ IsSeparable k B.carrier) :
    (∀ B : FinTensorCat.{0, 0, 1} k,
      ((∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
          IsEquivalentObj (A.obj (1 : ℕ))
            ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B)) ↔
        IsSeparable k B.carrier) ∧
      (IsFullyDualizable A (P.obj B) ↔ IsSeparable k B.carrier) ∧
      ∀ Z Z' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
        IsEquivalentObj (A.obj (1 : ℕ))
            ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) →
          IsEquivalentObj (A.obj (1 : ℕ))
              ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z') (P.obj B) →
            SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) A).core) Z = SSet.π₀.mk Z') ∧
    (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
        IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj (FinTensorCat.vect k))) ∧
    ∀ B : FinTensorCat.{0, 0, 1} k, ¬ IsSemisimple B.carrier →
      ¬ ∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
        IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B) := by
  have hZ : ∀ B : FinTensorCat.{0, 0, 1} k,
      (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
          IsEquivalentObj (A.obj (1 : ℕ))
            ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) (P.obj B)) ↔
        IsSeparable k B.carrier := fun B =>
    (exists_framedTheory_iff_isFullyDualizable (by norm_num) hA (P.obj B)).trans (hiff B)
  exact ⟨fun B => ⟨hZ B, hiff B, fun Z Z' h h' =>
      π₀_mk_framedTheory_eq_of_isEquivalentObj (by norm_num) hA Z Z'
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
          (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h).trans
            ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 h').symm))⟩,
    (hZ _).2 FinTensorCat.isSeparable_vect,
    fun B hB h => hB (((hZ B).1 h).2.1.toIsSemisimple)⟩

end FusionFieldTheory
