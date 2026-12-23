import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondPair

/-!
# The arrangements beside the box in front that begin with a red strand

Above a cup at the first place only these arrangements are nonzero, and below the cap at the next
place they are the arrangements in front that the box behind reaches.

## Main definitions

* `FloerLinks.Webster.CupFirst.leadRest`: their sum, as an element below.

## Main results

* `FloerLinks.Webster.CupFirst.toSecond_leadRest`: below the box behind it is `frontSecond`.
* `FloerLinks.Webster.CupFirst.topValue_leadSum`: above it is the unit.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple RedAlgebra redUnit extParams)
open FloerLinks.Webster.Stendhal (frame)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}

variable (lam μ) in
/-- The arrangements above that begin with a red strand, in coloured strands. -/
def leadSum (hQ : IsParameterPolynomials C Q) :
    RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ :=
  ∑ W : Triple μ l,
    Canon.KLR.e (extParams hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2)))) (redCons W).toSeq

variable (C Q w lam) in
/-- Their sum beside the box in front, below. -/
def leadRest (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 2)))
    (hQ : IsParameterPolynomials C Q) :
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 2))) :=
  restBelow C Q w lam hν hg hQ (leadSum lam μ hQ)

variable (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)
  (hc : capContent C w lam (0 : Fin (l + 2)) = capContent C w lam (0 : Fin (l + 1)).succ)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Below the box behind it is the arrangements in front that begin with a red strand. -/
theorem toSecond_leadRest :
    toSecond Q w hc (leadRest C Q w lam hν (hg.trans hc.symm) hQ) =
      frontSecond C Q w lam hν hg hQ := by
  rw [leadRest, toSecond_restBelow hν hg hQ hc, frontSecond, leadSum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun W _ => ?_)
  exact restValue_e (redCons W)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
include hν in
/-- Above it is the unit. -/
theorem topValue_leadSum : topValue Q lam hν hQ (leadSum lam μ hQ) = 1 := by
  refine (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 2))) hν).injective ?_
  rw [map_one, topValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  refine ((TensorProductAlgebra.otherEquiv hQ _ hν).apply_symm_apply _).trans ?_
  rw [leadSum, map_sum, map_sum, ← map_one (Canon.TensorProductAlgebra.ofStendhal hQ.toOther
      (lam ∘ gapSkip (0 : Fin (l + 2))) μ), ← Canon.StendhalAlgebra.sum_e hQ.toOther, map_sum]
  refine Fintype.sum_of_injective redCons (fun a b e => Canon.Stendhal.Triple.ext
    (List.cons.inj (congrArg (fun x : Triple μ (l + 1) => x.1) e)).2) _ _ (fun s hs => ?_)
    fun W => congrArg (Canon.TensorProductAlgebra.ofStendhal _ _ _) (cornerValue_e (redCons W))
  rcases exists_redCons_or s with ⟨s', rfl⟩ | ⟨i, L, hL⟩
  · exact absurd ⟨s', rfl⟩ hs
  · exact Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _ ⟨i, L, hL⟩

end FloerLinks.Webster.CupFirst

end
