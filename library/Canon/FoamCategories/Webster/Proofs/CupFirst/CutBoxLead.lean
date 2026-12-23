import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontBox
import Canon.FoamCategories.Webster.Proofs.CupFirst.LeadRest

/-!
# The box in front cut to the arrangements that begin with a red strand

The box in front of the arrangements that begin with a red strand is the box in front of all
arrangements times the sum of these.

## Main results

* `FloerLinks.Webster.CupFirst.toSecond_leadRest_mul_boxBelow`.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I}
  {l : ℕ} {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)
  (hc : capContent C w lam (0 : Fin (l + 2)) = capContent C w lam (0 : Fin (l + 1)).succ)

include hν hg in
omit [Fintype I] in
/-- Its unit is the arrangements in front. -/
theorem cutBox_one :
    cutBox C Q w lam hν hc 1 = frontSecond C Q w lam hν hg hQ := by
  rw [← frontBoxHom_one hν hg hQ, ← cutBox_ofStendhal hν hg hQ hc]
  exact congrArg (cutBox C Q w lam hν hc)
    ((congrArg (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc.symm)).symm
      (map_one (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
        (capPair lam (0 : Fin (l + 2))) g))).trans (map_one _)).symm

omit [Fintype I] in
/-- Cutting the box in front of all arrangements leaves it. -/
theorem toSecond_leadRest_mul_boxBelow
    (a : Block C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 2)).succ)) :
    toSecond Q w hc (leadRest C Q w lam hν (hg.trans hc.symm) hQ *
        boxBelow C Q w lam ν a) = cutBox C Q w lam hν hc a := by
  rw [map_mul (toSecond Q w hc), toSecond_leadRest hν hg hQ hc, ← cutBox_one hν hg hQ hc,
    cutBox_apply, cutBox_apply, ← map_mul (toSecond Q w hc)]
  refine congrArg _ ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun W _ => ?_))
  rw [boxBelow_apply]
  refine (Finset.mul_sum _ _ _).trans ?_
  rw [Finset.sum_eq_single (redFirst lam hν W)]
  · rw [← map_mul, one_mul]
  · intro t _ hne
    rw [← one_mul a, map_mul, ← mul_assoc, placedBox_one_mul_placedBox_one hne.symm, zero_mul]
  · simp

end FloerLinks.Webster.CupFirst

end
