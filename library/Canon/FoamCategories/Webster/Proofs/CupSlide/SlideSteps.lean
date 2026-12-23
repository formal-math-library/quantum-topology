/-
The single steps of a cup past a red strand.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepAssembly
import Canon.FoamCategories.Webster.Proofs.CupSlide.StepAssemblyBack

/-!
# The steps of a cup past a red strand

For the longest word and the index as the scale, the product of a cup and the two crossings that
take a red strand across its box is the cup at the place next to it, on either side.

## Main statements

* `FloerLinks.Webster.hasSlideSteps`: the products of the single steps.
-/

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- **The products of the cups and the single steps are the moved cups.** -/
theorem hasSlideSteps (hD : (D : ℤ) = C.index) (hw : C.IsLongestWord w) :
    HasSlideSteps C Q w D := by
  intro l lam j j' i₁ i₂ hi hlab e hμ ν
  rcases hi with hi | ⟨hi₁, hi₂, hj⟩
  · exact CupMiddle.nonempty_slideStep_right hD hw lam j j' i₁ i₂ hi hlab e hμ ν
  · exact CupMiddle.nonempty_slideStep_left hD hw lam hi₁ hi₂ hj hlab e hμ ν

end FloerLinks.Webster
