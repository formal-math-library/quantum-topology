/-
Maps of marked link diagrams that are the identity outside a disc are linear over the boundary.
-/
import Canon.KhovanovRozansky.CobordismMap

/-!
# Linearity over the boundary of a disc

A map between the complexes of two marked link diagrams that commutes with the variables outside a
disc is linear over the polynomials in the matched marks, in particular over those in the marks on
the boundary of the disc.

## Main result

* `Checks.KhovanovRozansky.map_rename_smul`.
-/

open KhovanovRozansky

namespace Checks.KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {n : ℕ} {p : ZMod 2}
  {h : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- A map of the form `1 ⊗ F` takes the multiplication by a polynomial in some matched marks of the
first diagram to that by the same polynomial in the marks of the second. -/
theorem map_rename_smul (hf : L.IsOutsideLinear n p h f) {ι : Type*} (x : ι → L.marking.MarkVar)
    (x' : ι → L.marking'.MarkVar) (hx : ∀ i, x' i ∈ L.marks (x i)) (q : MvPolynomial ι ℚ)
    (v : L.marking.Chain n) :
    f (MvPolynomial.rename x q • v) = MvPolynomial.rename x' q • f v := by
  induction q using MvPolynomial.induction_on generalizing v with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add q r hq hr => simp only [map_add, add_smul, hq, hr]
  | mul_X q i hq =>
    rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, mul_smul, mul_smul, hq,
      hf.1 _ _ (hx i)]

end Checks.KhovanovRozansky
