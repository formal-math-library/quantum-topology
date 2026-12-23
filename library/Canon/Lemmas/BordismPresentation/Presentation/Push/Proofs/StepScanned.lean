/-
The steps are stable under scanning.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.IdNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ScanNatural

/-!
# Steps under scans

The maps of colours of all moves carry exchanges as soon as those of a transposition, of a joining
and of a new colour do, and then the steps are stable under scanning.

## Main results

* `Push.isBraidNatural_map`, `Push.isScanStable_step_of_generators`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)

include ht hj ha

/-- The maps of colours of moves carry exchanges. -/
theorem isBraidNatural_map {q r : ℕ} {T : TailMove D q r} (hT : IsTailMove D T) :
    T.map.IsBraidNatural D.unit D.braid D.assoc D.leftUnit := by
  induction hT with
  | transpose q ps =>
    refine (ht q).isBraidNatural (Function.LeftInverse.injective (g := Forest.transposeFun q) ?_)
    intro c
    induction c using Fin.cases with
    | zero => rfl
    | succ c =>
      induction c using Fin.cases with
      | zero => rfl
      | succ c => rfl
  | join q ps => exact hj q
  | birth q ps => exact (ha q).isBraidNatural (Fin.succ_injective q)
  | loop c ps => exact Forest.ColourMap.isBraidNatural_id _ _ _ _
  | reorder a b c d ps => exact Forest.ColourMap.isBraidNatural_id _ _ _ _
  | behind _ ih => exact ih.behind
  | cons a b _ ih => exact ih

/-- The steps are stable under scanning. -/
theorem isScanStable_step_of_generators
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist) :
    IsScanStable (Step.{w, v, u₁, u} D) :=
  isScanStable_step_of_natural fun {_ _ _} hT =>
    isScanNatural_of_isBraidNatural _ _ hb (isBraidNatural_map ht hj ha hT)

end BordismPresentation.Push
