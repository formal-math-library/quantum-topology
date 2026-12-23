/-
Functorial link homology is a lasagna algebra, for every positive number of colours.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaIntegral.Proofs.Exists
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Foam

/-!
# Existence of the lasagna algebra of foam homology

Over a principal ideal domain, the integers among them, functorial `gl_N` link homology built from
foams is a lasagna algebra for every `N ≥ 1`.  One colour and two or more colours are constructed
separately.

## Main results

* `StatementNotions.exists_isFoamKhRAlgebra_of_one_le`
-/

noncomputable section

namespace StatementNotions

/-- **Functorial `gl_N` link homology is a lasagna algebra** over every principal ideal domain, for
every `N ≥ 1`. -/
theorem exists_isFoamKhRAlgebra_of_one_le {N : ℕ} (hN : 1 ≤ N) (k : Type) [CommRing k]
    [IsDomain k] [IsPrincipalIdealRing k] :
    ∃ A : Lasagna.Theory.{0} k N, FoamCat.IsFoamKhRAlgebra A := by
  rcases Nat.lt_or_ge N 2 with h | h
  · obtain rfl : N = 1 := by omega
    exact KhovanovStudies.LasagnaOne.exists_isFoamKhRAlgebra_one k
  · exact KhovanovStudies.LasagnaIntegral.exists_isFoamKhRAlgebra h

end StatementNotions

end
