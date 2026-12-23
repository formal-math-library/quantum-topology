/-
The complex of a marked sliced diagram is its product closed up by the terminal module.
-/
import Canon.Lemmas.BorderedKnot.Assembly.Defined
import Canon.Lemmas.BorderedKnot.CrossingBimodule

/-!
# The closed up product of a diagram

The product of the rows above the last one is a type D structure on a line of two points with one
occupied interval, so no diagram reaches the default of `BorderedKnot.PartialProduct.close`.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.exists_vComplex_eq_closeUp`: the complex over `F[v]`.
* `BorderedKnot.MarkedSlicedDiagram.expand_coefficient_complex`: the complex over `F[v ^ 2]`.
-/

namespace BorderedKnot.MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- **The complex over `F[v]` is the product of the rows closed up by the terminal module**: the
product is defined, on a line of two points with one occupied interval. -/
theorem exists_vComplex_eq_closeUp :
    D.partialProduct.defined ∧ ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2})
      (X : DAOperations 2 1 S 0 0 ∅) (c : X.Gen → List Corner) (d : Prop) (l t : _),
      D.partialProduct = ⟨2, 1, S, X, c, d, l, t⟩ ∧ D.vComplex = closeUp hS X := by
  refine ⟨D.defined_partialProduct fun _ _ _ _ _ _ => positiveCrossing_isDABimodule, ?_⟩
  have hS := D.upward_productUpTo_last
  obtain ⟨hm, hk⟩ := D.productUpTo_last
  rw [← D.partialProduct_eq_productUpTo] at hS hm hk
  unfold vComplex
  generalize D.partialProduct = A at hS hm hk
  obtain ⟨m, k, S, X, c, d, l, t⟩ := A
  dsimp only at hS hm hk
  subst hm hk
  exact ⟨S, hS, X, c, d, l, t, rfl, by rw [PartialProduct.close_eq hS]⟩

/-- **The complex over `F[v]` has even powers of `v` alone**, so the one over `F[v ^ 2]` is the same
complex with `v ^ 2` as the variable. -/
theorem expand_coefficient_complex (g h : D.vComplex.Gen) :
    Polynomial.expand (ZMod 2) 2 (D.complex.coefficient g h) = D.vComplex.coefficient g h :=
  (D.vComplex_isComplex_and_expand fun _ _ _ _ _ _ => positiveCrossing_isDABimodule).2 g h

end BorderedKnot.MarkedSlicedDiagram
