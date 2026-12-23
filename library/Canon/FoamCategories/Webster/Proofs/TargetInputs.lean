/-
The hypotheses of Webster's theorem from base cases of the moves.
-/
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Slices
import Canon.FoamCategories.Webster.Proofs.CupFirst.CupProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.FirstExchanges
import Canon.FoamCategories.Webster.Proofs.CupSlide.EndAcyclicity
import Canon.FoamCategories.Webster.Proofs.CupSlide.SlideSteps
import Canon.FoamCategories.Webster.Proofs.CupStack.CupCupExchange
import Canon.FoamCategories.Webster.Proofs.MinusculeBound
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwistEquivalence
import Canon.FoamCategories.Webster.Proofs.StratumSplit
import Canon.FoamCategories.Webster.Proofs.UpperResolutions
import Canon.Lemmas.FloerLinks.Webster.Moves.CapCapExchange
import Canon.Lemmas.FloerLinks.Webster.Moves.DiagramMoves
import Canon.Lemmas.FloerLinks.Webster.Proofs.AppendedBox
import Canon.Lemmas.FloerLinks.Webster.Proofs.CircleTop
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassPairing
import Canon.Lemmas.FloerLinks.Webster.Proofs.ReversedFirstCups

/-!
# The hypotheses of Webster's theorem

`webster_categorification_of_moves` asks for resolutions, equivalences, moves and three facts
about classes.  In finite type the first and the last follow from the moves; equivalences hold,
and the moves follow from the base cases of the moves at the left end of a row.

## Main results

* `FloerLinks.Webster.hasCrossingEquivalences_and_diagramMoves`
* `FloerLinks.Webster.hasClassProperties_of_moves`
-/

universe u v

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **Crossings are equivalences and all moves hold** in finite type, given the base cases of
the moves. -/
theorem hasCrossingEquivalences_and_diagramMoves (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hD : (D : ℤ) = C.index) (hcupcap : HasFirstCupCap C k Q w D)
    (hzig : HasStraightZigzags C Q w D) :
    HasCrossingEquivalences C k Q w D ∧ HasDiagramMoves C Q w D :=
  have hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν :=
    hasUpperResolutions_of_isFiniteType hC
  have hprod : HasReducedProducts k Q :=
    hasReducedProducts (Fact.out (p := IsParameterPolynomials C Q))
  have hequiv : HasCrossingEquivalences C k Q w D := hasCrossingEquivalences hC
  have hslides : HasSlidingArcs C Q w D :=
    hasSlidingArcs_of_steps hprod (hasSlideSteps hD hw) (hasEndAcyclicity hw)
  have hproj : HasCupProjective C Q D w := hasCupProjective_of_slides hw hslides
  have hcups : HasCupCupExchange C Q D w := hasCupCupExchange_of_isLongestWord hw hproj
  have hcaps : HasCapCapExchange C Q D w := hasCapCapExchange_of_hasCupCupExchange hproj hcups
  have hrev : ∃ A T : (I → ℕ) × Bool → ℤ, HasOrientedReversedFirstCups C k Q w D A T :=
    exists_hasOrientedReversedFirstCups hC hw hequiv hres fun _ _ h =>
      hasCrossedCupBlocks_of_isCrossedBox hw hres h
  ⟨hequiv, hasDiagramMoves_of_inputs hres hw hequiv hprod hslides (hasFirstCrossingCup hw hres)
    (hasFirstCrossingCap hw hres) hcupcap hcups hcaps hzig hrev (hasRigidCircles hC hw hres)⟩

/-- **The classes of the objects and of the functors of slices, and the bound for minuscule
colours**, given equivalences and moves. -/
theorem hasClassProperties_of_moves {hC : C.IsFiniteType} {hN : C.IsNormalized}
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index)
    (hequiv : HasCrossingEquivalences C k Q w D) (hmoves : HasDiagramMoves C Q w D)
    (S : STData C hC hN w) (col : Colouring C hC hN S.q w) :
    HasClasses k Q D col ∧ HasSliceClasses k Q D col ∧ HasMinusculeBound k Q D col :=
  have hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν :=
    hasUpperResolutions_of_isFiniteType hC
  have hfun : HasDiagramFunctors C k Q w D := hasDiagramFunctors_of_equivalences
    (hasExactDerivedTensors_of_upperResolutions C Q D hres) hres hequiv
  ⟨hasClasses Q col hD, hasSliceClasses_of_moves k Q D col hD hfun hmoves,
    hasMinusculeBound_of_hasStratumSplittings hw
      (hasStratumSplittings (Fact.out (p := IsParameterPolynomials C Q)))⟩

end FloerLinks.Webster

end
