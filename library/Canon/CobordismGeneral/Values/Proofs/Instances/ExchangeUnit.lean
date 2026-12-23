import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleCounit
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Adjoints
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MiddleCutsPrimed
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardPath
import Canon.CobordismGeneral.Values.Proofs.Instances.BirthUnits
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeCornerHandle
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeEnds
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeStandard
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeTriples

/-!
# The exchange step

In a theory with duals the corner of the exchange carries a unit.  The members of the exchange at
`1` and `-1` are split at the three letters of the exchange, their wholes are joined by the path of
the parameter, their rows before the handles are units of dualities, and the handle at `1` is a
counit; so the handle at `-1` puts a unit in the corner.  Hence every map over the old pairs of the
exchange step is in the classes of units.

## Main results

* `CobordismGeneral.Values.isUnitCorner_exchangeCorner`: **the unit in the corner.**
* `CobordismGeneral.Values.classesOver_pairOldMap_eq_univ_exchange`: **the exchange step.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation
open CobordismGeneral.Exchange
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- **The corner of the exchange carries a unit** in a theory with adjoints. -/
theorem isUnitCorner_exchangeCorner {j c : ℕ} (hk : c + 2 ≤ j + 3) (hc : c ≤ j + 1)
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (f : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶
      (Local.model C : Local.Diagram (j + 3))) :
    IsUnitCorner
      ((mapSpace.precomp (toEdge j (cubeAll Local.pairCorner (j + 1) ≫ exchangeCorner hk hc))
        _).app (op ⦋0⦌) (mapSpace.ofHom (Functor.whiskerLeft (fixIndex (.mk 1) 2)
          (Functor.whiskerLeft (lastThree j) f))))
      (isSymmetricMonoidalComplete_edge_model hC) := by
  let B₀ : FramingSpace (c + 2) (j + 3) := ⟨coordinateTuple hk, coordinateTuple_mem hk⟩
  have hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0 :=
    fun i l ↦ pathFraming_dotProduct hk (P := PUnit.{1}) PUnit.unit i l
  have hF : Canon.IsInjectivelyFibrant (lastThree j ⋙ Local.model C) :=
    isInjectivelyFibrant_lastThree j
      (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  have hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Local.model C)) :=
    isSymmetricMonoidalComplete_curry_lastThree (Local.isSymmetricMonoidalComplete_curry_model hC)
  obtain ⟨T, hT⟩ := exists_hasExchangeLetters (hc := hc) hB f hZ hF
  have hW := isTripleSegal_diagramTriple hZ
  let R' := primedRows hB f hW (o := exchangeMark hc B₀ f) (fun _ ↦ rfl)
    ((exchangeWords hZ T).pair isAlternating_true_false
      (isAlternating_false_true.add isAlternating_true_false rfl) (rfl : 1 + 2 = 3))
  -- the idle parts of the two members and of their middle cuts
  obtain ⟨a₀, hbefore⟩ := standardSplitBefore_fst_idle (hB := hB) T (hT := hT)
    (h₀₁ := isLetterLeft_first) (h₂₃ := isLetterLeft_last)
  obtain ⟨o, ho⟩ := standardRows_snd_idle (hB := hB) (hZ := hZ) T
  obtain ⟨a₀', hbefore'⟩ := π₀_mk_primedBefore_fst hB f hW
    (fun _ ↦ rfl) ((exchangeWords hZ T).pair isAlternating_true_false
      (isAlternating_false_true.add isAlternating_true_false rfl) (rfl : 1 + 2 = 3))
    ((exchangeWords hZ T).pair (IsAlternating.zero true) isAlternating_true_false rfl)
    (π₀_mk_primedEnd hT) (π₀_mk_primedStart hT)
  obtain ⟨o', ho'⟩ := π₀_mk_primedRows_fst hB f hW (fun _ ↦ rfl)
    ((exchangeWords hZ T).pair isAlternating_true_false
      (isAlternating_false_true.add isAlternating_true_false rfl) (rfl : 1 + 2 = 3))
  obtain ⟨Γ, Γ₃, hΓ⟩ := exists_edges_standard hT
  refine isUnitCorner_of_splitTriples hF hZ (isSymmetricMonoidalComplete_edge_model hC)
    (fun e ↦ isAdjointable_diagramTriple_edge hC hA e) (exchangeWords hZ T)
    isAlternating_false_true isAlternating_true_false (R := standardRows hB T) (R' := R')
    (a₀ := a₀) (a₀' := a₀') (o := o) (o' := o')
    (standardSplitBefore hB T (hT := hT) (h₀₁ := isLetterLeft_first)
      (h₂₃ := isLetterLeft_last))
    (primedBefore hB f hW (fun _ ↦ rfl) _ _ (π₀_mk_primedEnd hT) (π₀_mk_primedStart hT))
    Γ Γ₃ ?hΓ ?hb ?hu ?hb' ?hu' ?ho ?ho'
    { triangle := cutTriangle hB f hZ
      long_eq := cutTriangle_outer hB f hZ T
      middle := π₀_mk_cutTriangle_middle hB f hZ T hT
      idle := exists_cutTriangle_snd_idle hB f hZ
      curve := cutCurve hB f
      curve_first := cutCurve_first hB f hZ T
      curve_last := cutCurve_last hB f hZ
      curve_idle := exists_cutCurve_idle (hc := hc) hB f }
    ?hcounit
    { triangle := primedCutTriangle hB f hW fun _ ↦ rfl
      long_eq := edgeOf_primedCutTriangle hB f _ _ _
      middle := π₀_mk_primedCutTriangle_column hB f hT
      idle := π₀_mk_primedCutTriangle_fst hB f hW (o := exchangeMark hc B₀ f) fun _ ↦ rfl
      curve := primedCutCurve hB f fun _ ↦ rfl
      curve_first := edgeOf_primedCutCurve_start hB f _ _ _
      curve_last := edgeOf_primedCutCurve_finish hB f _ _
      curve_idle := π₀_mk_primedCutCurve_long hB f (o := exchangeMark hc B₀ f) fun _ ↦ rfl }
    ?hbox ?htop
  case hΓ => exact hΓ
  case hb => exact hbefore
  case hb' => exact hbefore'
  case ho => exact ho
  case ho' => exact ho'
  case hu =>
    -- the row before the handle at `1` is a unit of a duality
    exact exists_zigzags_of_birthRows f (ε := 1) (θ := 𝟙 _) (Or.inl ⟨rfl, rfl⟩) hC hA hZ T
      isAlternating_false_true isAlternating_true_false (isPiece_member_before_left hB abs_one_le)
      (isPiece_member_column hB (Or.inl rfl) (Or.inl rfl)) PUnit.unit rfl _ _ _ _
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (by decide) rfl
  case hu' =>
    -- and so is the one at `-1`
    exact exists_zigzags_of_birthRows f (ε := -1) (θ := shiftVertices) (Or.inr ⟨rfl, rfl⟩) hC hA hZ
      T isAlternating_true_false isAlternating_false_true (isPiece_primedBefore hB)
      (isPiece_member_column hB (Or.inr rfl) (Or.inl rfl)) PUnit.unit rfl _ _ _ _
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl) (by decide) rfl
  case hcounit =>
    exact isCounitSquare_imageAt_exchangeSheet
      (fun i ↦ by fin_cases i <;> exact ⟨rfl, rfl⟩) (fun i ↦ ⟨rfl, rfl⟩) hB rfl rfl hC hA f
      (isPiece_member_middle_left hB abs_one_le).1 (isPiece_cutTriangle hB) _ _
      (markPair hZ (exchangeMark hc B₀ f) true true false).fstMap ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  case hbox =>
    exact imageAt_forgetEdge_handle_eq_cornerBox hk hc f PUnit.unit rfl hW
      (isPiece_primedHandle hB) (object_primedHandle f fun _ ↦ rfl)
  case htop =>
    exact mapPoint_forgetEdge_cut_eq_cornerTop hk hc f PUnit.unit rfl hW
      (isPiece_primedCutTriangle hB) (object_primedHandle f fun _ ↦ rfl)

/-- **The exchange step of the induction.** -/
theorem classesOver_pairOldMap_eq_univ_exchange (j : ℕ)
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk : k + 1 ≤ j + 3) :
    Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) (j + 1) ≫
      Local.insertParam _ (coordinateFraming hk) ≫ pairOldMap (j + 1) k) (unitClasses hC) =
        Set.univ :=
  classesOver_pairOldMap_eq_univ_of_exchangeCorners hC
    (fun _ hk hc f ↦ isUnitCorner_exchangeCorner hk hc hC hd.2 f) k hk₁ hk

end CobordismGeneral.Values

end
