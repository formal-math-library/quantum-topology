/-
Exponentials of Chern characters solve the local loop equations.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.AnyInsertion
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.PsiIntegral

/-!
# Hodge integrals as a solution of the loop equations

The integrals of `exp (∑ w p / (2 p + 1) u^(2 p + 1) ch_{2p+1})` against the psi classes are Mumford
numbers, so they solve the local loop equations of `exp (∑ a l z^l)`.

## Main results

* `GromovWitten.isMumfordNumbers_hodgeExp`, `GromovWitten.isLoopSolution_hodgeExp`.
-/

noncomputable section

open TopologicalRecursion.Local SplitProduct

namespace GromovWitten

/-- **Exponentials of Chern characters give Mumford numbers.** -/
theorem isMumfordNumbers_hodgeExp (w : ℕ → ℂ) :
    IsMumfordNumbers (flowCoeff w bernoulliFactor)
      fun g M m => taylorPart w M fun c => chNumber g c m :=
  isMumfordNumbers_hodgeChar w fun g _ K j => virasoroValue_psiNumber g K j

/-- **Exponentials of Chern characters solve the local loop equations.** -/
theorem isLoopSolution_hodgeExp (w : ℕ → ℂ) {r : ℕ → ℂ}
    (hr : IsExpSeries (flowCoeff w bernoulliFactor) r) :
    IsLoopSolution r fun g m => taylorPart w (3 * g + Multiset.card m - m.sum - 3)
      fun c => chNumber g c m :=
  (isMumfordNumbers_hodgeExp w).isLoopSolution hr

end GromovWitten
