import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Assembly
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Induction
import Canon.FoamCategories.Webster.Proofs.UpperResolutions

/-!
# All slices map classes

Webster, Proposition 7.20: the functors of the slices act on classes as the maps of
Reshetikhin–Turaev, given the functors of diagrams and their moves.

## Main results

* `FloerLinks.Webster.hasSliceClasses_of_moves`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

variable (k Q D col) in
/-- **The functors of slices map classes** by the maps of the slices. -/
theorem hasSliceClasses_of_moves (hD : (D : ℤ) = C.index)
    (hfun : HasDiagramFunctors C k Q w D) (hmoves : HasDiagramMoves C Q w D) :
    HasSliceClasses k Q D col :=
  hasSliceClasses_of_values k Q D col hD hfun hmoves (hasUpperResolutions_of_isFiniteType hC)
    (fun r j hj h ν _ t => (isCupValue_and_isCapValue hD r j hj h ν t).1)
    (fun r j hj h ν _ t => (isCupValue_and_isCapValue hD r j hj h ν t).2)

end FloerLinks.Webster

end
