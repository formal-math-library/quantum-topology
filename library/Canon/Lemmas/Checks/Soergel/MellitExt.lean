/-
Mellit's triply graded homology from `Ext` groups.
-/
import Canon.Lemmas.Checks.Soergel.TripleExt
import Canon.Lemmas.Soergel.MellitHomology

/-!
# Mellit's homology from `Ext`

Mellit's paper names `Ext` of `R` over `R ⊗ R` over the symmetric polynomials and evaluates it with
a complex on a space with one dimension less than there are variables.  That complex does not
resolve `R` over this ring, but it does over the ring of one variable less on each side: the
homology that the paper computes is obtained by applying `Ext_{S ⊗ S}(S, -)` to every term of the
complex of bimodules, where `S` is the polynomial ring in all the variables but one, whichever one
leaves out.

## Main results

* `Checks.MellitHomology.nonempty_linearEquiv_ext`.
-/

open DirectSum Soergel BimoduleComplex

namespace Checks.MellitHomology

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Mellit's homology from `Ext`.**  Let `M` be a complex of bimodules over the polynomial ring in
`n + 1` variables on which the symmetric polynomials act in the same way from both sides.  In
Hochschild degree `j` its homology is that of the complex `Ext_{S ⊗ S}(S, M)` of degree `j`, for the
polynomial ring `S` in the variables other than the one of index `p`. -/
theorem nonempty_linearEquiv_ext (M : BimoduleComplex k (n + 1))
    (hM : ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsSymmetric → lact M f = ract M f)
    (p : Fin (n + 1)) (j : ℕ) (b : ℤ) :
    Nonempty ((⨁ a : ℤ, mellitHHH M a j b) ≃ₗ[k]
      (Checks.Hochschild.extComplex (M.restrictVariables p.succAbove) j).homology b) := by
  have e (a : ℤ) := (nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove M hM p a j b).some
  exact ⟨(DFinsupp.mapRange.linearEquiv e).trans (Checks.Hochschild.tripleEquivExt _ j b)⟩

end Checks.MellitHomology
