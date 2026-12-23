/-
Cups at any place are projective at the top.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontProjective
import Canon.FoamCategories.Webster.Proofs.RedStrip.ReducedProducts
import Canon.Lemmas.FloerLinks.Webster.Moves.CupProjectiveSlides

/-!
# Cups are projective at the top

The bimodule of a cup at the first place is projective over the algebra at the top. Where cups
slide past neighbouring strands every cup is the cup at the first place times crossed red strands,
so it is projective too.

## Main results

* `FloerLinks.Webster.hasCupProjective_of_slides`: every cup is projective at the top.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **Cups are projective at the top** along a reduced word of the longest element, given the
slides. -/
theorem hasCupProjective_of_slides (hw : C.IsLongestWord w)
    (hslides : HasSlidingArcs C Q w D) : HasCupProjective C Q D w :=
  hasCupProjective_of_front (hasReducedProducts (Fact.out (p := IsParameterPolynomials C Q)))
    (fun lam j j' i₁ i₂ h hlab e hμ ν => ((hslides lam j j' i₁ i₂ h hlab).1 e hμ ν).2)
    (CupFirst.hasFrontProjective C Q D hw)
    fun lam ν hlab =>
      CupFirst.projective_cupBimodule_of_isLongestWord C Q D w lam ν hw rfl hlab

end FloerLinks.Webster

end
