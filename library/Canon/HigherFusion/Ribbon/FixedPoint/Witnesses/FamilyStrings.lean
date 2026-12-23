import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ArrowFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ConstantFamilies
import Canon.Lemmas.Supplements.HigherCat.SimplicialStrings

/-!
# Strings of equivalences of families of calculi

The families of calculi over simplices and their strings of equivalences form a bisimplicial set.
Up to weak equivalence its diagonal is the nerve of the category of equivalences of calculi, its
first column, and the ∞-groupoid `Brd`, its first row.

## Main definitions

* `Supplements.verticesToDiag`, `Supplements.brdToDiag`: the inclusions in the diagonal.

## Main results

* `Supplements.isWeakEquivalence_verticesToDiag`, `Supplements.isWeakEquivalence_brdToDiag`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
open AdditionalLemmas.SegalCompletion (toDiag isWeakEquivalence_toDiag)
open FurtherTheory.AnimatedEquivalence (diagFlip)

noncomputable section

namespace Supplements

/-- The families of calculi over simplices are the strings without arrows. -/
def brdIso : Brd ≅ calculusNerves.flip.obj (op ⦋0⦌) :=
  NatIso.ofComponents fun p =>
    (show {F // IsCalculusFamily F} ≃ (nerve (CalculusFamilies p.unop)) _⦋0⦌ from
      { toFun F := nerveEquiv.symm ⟨F.1, F.2⟩
        invFun s := ⟨(nerveEquiv s).diagram, (nerveEquiv s).property⟩
        left_inv _ := rfl
        right_inv s := nerveEquiv.symm_apply_apply s }).toIso

/-- The equivalences of calculi, as constant families of strings. -/
def verticesToDiag : nerve (CalculusFamilies ⦋0⦌) ⟶ diag.obj calculusNerves :=
  toDiag.app calculusNerves

/-- The families of calculi, as constant strings. -/
def brdToDiag : Brd ⟶ diag.obj calculusNerves :=
  brdIso.hom ≫ toDiag.app calculusNerves.flip ≫ (diagFlip _).hom

/-- The constant families of strings are all families of strings up to weak equivalence. -/
theorem isWeakEquivalence_verticesToDiag : IsWeakEquivalence verticesToDiag :=
  isWeakEquivalence_toDiag fun _ => isWeakEquivalence_calculusNerves_map _

/-- The constant strings are all families of strings up to weak equivalence. -/
theorem isWeakEquivalence_brdToDiag : IsWeakEquivalence brdToDiag :=
  (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_toDiag (isWeakEquivalence_flip_map
    (fun _ => nerveConcat _) rlp_monomorphisms_target)).comp (isWeakEquivalence_of_isIso _))

/-- A calculus gives the same vertex in both ways. -/
theorem verticesToDiag_app_mk₀ (F : CalculusFamilies ⦋0⦌) :
    verticesToDiag.app (op ⦋0⦌) (nerveEquiv.symm F) =
      brdToDiag.app (op ⦋0⦌) ⟨F.diagram, F.property⟩ :=
  (toDiag_app_zero _).trans (toDiag_app_zero (V := calculusNerves.flip) _).symm

end Supplements
