/-
The simple objects of category O.
-/
import Canon.GarsideBaxter.CategoryO.Statements
import Canon.Lemmas.GarsideBaxter.Borel.Classification
import Canon.Lemmas.GarsideBaxter.Borel.Existence
import Canon.Lemmas.GarsideBaxter.Borel.Finiteness

/-!
# The classification of the simple objects of category `O`

## Main results

* `GarsideBaxter.Borel.simples_of_categoryO_proved`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

/-- **Simple objects of category `O` (Hernandez–Jimbo).** For every rational `Ψ` there is a
simple module of highest ℓ-weight `Ψ` in `O`; two simple modules of highest ℓ-weight `Ψ` are
isomorphic; every simple object of `O` is `L(Ψ)` for exactly one rational `Ψ`.

Route: existence by `exists_isSimpleOfLWeight` (a maximal left ideal above that of `Ψ`, proper
because the top component of an element on the lowering words is polynomial in the parameters);
finite-dimensional weight spaces by `IsSimpleOfLWeight.isCategoryO`, an induction on the depth
with linear recurrences in the modes, in place of Hernandez–Jimbo's tensor products of
prefundamental modules; uniqueness by `IsSimpleOfLWeight.nonempty_equiv` and
`IsHighestLWeight.unique`, from the spanning triangular decomposition; simple objects by
`existsUnique_isSimpleOfLWeight` (maximal weight, common eigenvector, finite Hankel rank). -/
theorem simples_of_categoryO_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (_hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    (∀ Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ) ∧
    (∀ (Ψ : I → PowerSeries ℂ) (L L' : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q L Ψ → IsSimpleOfLWeight C q L' Ψ →
        Nonempty (L ≃ₗ[borel C q] L')) ∧
    ∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L → IsSimpleModule (borel C q) L →
      ∃! Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ ∧ IsSimpleOfLWeight C q L Ψ := by
  refine ⟨fun Ψ hΨ => ?_,
    fun Ψ L L' hL hL' => IsSimpleOfLWeight.nonempty_equiv hfin hsimple hq hL hL',
    fun L hL hs => existsUnique_isSimpleOfLWeight hfin hsimple hq hL hs⟩
  obtain ⟨L, hL⟩ := exists_isSimpleOfLWeight (not_isOfFinOrder_qPow hq)
    (fun i m => phi_mem_borel hfin hsimple hq i m) Ψ fun i => (hΨ i).1
  exact ⟨L, IsSimpleOfLWeight.isCategoryO hfin hsimple hq hΨ hL, hL⟩

end Borel

end GarsideBaxter
