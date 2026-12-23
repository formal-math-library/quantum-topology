/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Dicategory
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.DualDefects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Proofs.IrreducibleValue
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.Duals
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.HomotopyTwoCategory
import Canon.StandardForms.AnySize.ConformalNets.Proofs.NetDualizable
import Canon.StandardForms.AnySize.ConformalNets.Proofs.Theories

/-!
# Framed field theories of irreducible conformal nets

The defects with all maps injective, also those of white and of black intervals, form a symmetric
monoidal 3-category. A nonzero irreducible finite net is the value at the point of a framed field
theory there, since its evaluation and its coevaluation are such defects. Other nets are not.

## Main results

* `FieldTheoryResults.ConformalNets.Defect.exists_framedFieldTheory_iff_isIrreducible`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie StatementNotions
open StatementNotions.ConformalNets StandardForms.AnySize

noncomputable section

namespace FieldTheoryResults.ConformalNets

open Dicategory FullPart

/-- **Framed field theories by defects with all maps injective are nonzero irreducible nets.** Let
`P` be the 3-category of finite conformal nets with the defects that are injective also on white and
on black intervals and all sectors between them, and let a symmetric monoidal complete 3-fold Segal
space `T` give it. Then a finite net is the value at the point of a framed field theory with values
in `T`, up to equivalence, exactly if it is irreducible and not zero. With the defects of the source
all finite nets are such values (`StandardForms.AnySize.conformal_net_theories_proved`). -/
theorem Defect.exists_framedFieldTheory_iff_isIrreducible {S : SpatialTensor} {O : Operations}
    {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations) {P : FullPart C.toOperations}
    (hP : ∀ {A B : FiniteNet} (D : Defect A B) x, HEq x (⟨A, B, D⟩ : DefectObj) →
      (P.one.prop x ↔ D.net.IsFullyIsotonic))
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) P.dicategory.tricategory}
    (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1)
      (HomotopyTwoCategory.delooping P.dicategory) E.homotopyPseudofunctor)
    (A : FiniteNet) (a : P.dicategory.tricategory.Obj) (ha : HEq a A) :
    (∃ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
      AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a) ↔
        A.net.IsIrreducible ∧ ∀ I, Nontrivial (A.net.alg I).space := by
  refine ⟨fun ⟨Z, h⟩ => isIrreducible_of_areEquivalent_value hS hO hP hT hM A a ha Z h,
    fun ⟨hA, hA'⟩ => ?_⟩
  obtain rfl := eq_of_heq (ha.trans (functorOfEq_obj_heq hO.operations.cells.eq.1.1 A).symm)
  obtain ⟨B, τ, r, s, ⟨hr, hs⟩, hrs, hsr⟩ := exists_adjoint_defects hO A
  obtain ⟨ir, is⟩ := isFullyIsotonic_of_isEvaluation hA hA' hr hs
  obtain ⟨p, e, m, m', h, h'⟩ := exists_exactPairing_companion hO hS A hr hs
  let lift {X Y : FiniteNet} (D : Defect X Y) (hD : D.net.IsFullyIsotonic) :
      HomBicategory P.dicategory (netObject hO X).cell (netObject hO Y).cell :=
    ⟨⟨(defectMor hO D).1, (hP D _ (functorOfEq_obj_heq _ _)).2 hD⟩, (defectMor hO D).2⟩
  let F := HoCat.companionFunctor P.dicategory
  obtain ⟨q, hq, hq'⟩ := exists_exactPairing_of_incl (P := P)
    (X := ⟨(netObject hO (oppositeNet A)).cell⟩) (Y := ⟨(netObject hO A).cell⟩) p
    (F.mapIso e) (F.mapIso m) (F.mapIso m') (s := HoCat.oneClass (lift s is))
    (r := HoCat.oneClass (lift r ir))
    ((congrArg (· ≫ defectArrow hO s) (oneClass_inclOne_companionOne e.hom)).trans <| h.trans
      (congrArg (p.coevaluation' ≫ ·) (oneClass_inclOne_companionOne m.hom).symm))
    ((congrArg (· ≫ defectArrow hO r) (oneClass_inclOne_companionOne m'.hom)).trans <| h'.trans
      (congrArg (p.evaluation' ≫ ·) (oneClass_inclOne_companionOne e.hom).symm))
  obtain ⟨x, hx⟩ := hE.exists_areEquivalent ((netObject hO A).cell : P.dicategory.tricategory.Obj)
  obtain ⟨i⟩ := areEquivalent_iff.1 hx
  exact exists_framedTheory_of_isFullyDualizable hT hx (isFullyDualizable_of_areAdjoint hT
    (E.isBiequivalence_homotopyPseudofunctor (hT.2 (1 : ℕ)) hE)
    (Trifunctor.isAmbidextrousCell_of_map₂ (hT.2 (1 : ℕ)) hE) hM q
    (r := ⟨lift r ir⟩) (s := ⟨lift s is⟩) hq' hq
    (areAdjoint_of_incl hrs) (areAdjoint_of_incl hsr) i)

end FieldTheoryResults.ConformalNets
