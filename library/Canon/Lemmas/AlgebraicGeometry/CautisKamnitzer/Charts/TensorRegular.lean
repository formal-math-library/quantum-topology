/-
Bounded projective dimension over the rings of products of charts.
-/
import Canon.Lemmas.RingTheory.PolynomialLocalization

/-!
# Projective dimensions over products of intersections of stack charts

The ring of a product of two intersections of stack charts is a localisation of a polynomial
ring in `n + n'` variables, so all its modules have projective dimension at most `n + n'`.  For
the two-sided bar complex this is the bound that keeps a derived tensor product of coherent
kernels bounded.

## Main results

* `CautisKamnitzer.isPolynomialLocalization_of_isUniversalFor`
* `CautisKamnitzer.hasProjectiveDimensionLE_tensor`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n N' n' : ℕ} {hn : n ≤ N} {hn' : n' ≤ N'} {R P : Type} [CommRing R] [Algebra ℂ R]
  [CommRing P] [Algebra ℂ P] {S : Finset (Frame N n)} {T : Finset (Frame N' n')}
  {U : Chain R N n} {V : Chain P N' n'}

/-- An intersection of stack charts is a principal open of affine space. -/
theorem isPolynomialLocalization_of_isUniversalFor {w : ℕ → Fin 2} (hs : stackFrame w hn ∈ S)
    (hU : U.IsUniversalFor S) : Algebra.IsPolynomialLocalization ℂ R n := by
  obtain ⟨e₀⟩ := Chain.nonempty_chartRing_equiv (N := N) w hn
  obtain ⟨e, -⟩ := (isUniversalFor_overlapChain hs).exists_algEquiv hU
  exact (Algebra.IsPolynomialLocalization.of_away e₀
    (∏ t ∈ S, frameMinor (stackFrame w hn) t)).of_algEquiv e

/-- Every module over the ring of a product of intersections of stack charts has projective
dimension at most `n + n'`. -/
theorem hasProjectiveDimensionLE_tensor {w w' : ℕ → Fin 2} (hs : stackFrame w hn ∈ S)
    (hU : U.IsUniversalFor S) (ht : stackFrame w' hn' ∈ T) (hV : V.IsUniversalFor T)
    (M : ModuleCat.{0} (R ⊗[ℂ] P)) : HasProjectiveDimensionLE M (n + n') :=
  ((isPolynomialLocalization_of_isUniversalFor hs hU).tensor
    (isPolynomialLocalization_of_isUniversalFor ht hV)).hasProjectiveDimensionLE M

end CautisKamnitzer
