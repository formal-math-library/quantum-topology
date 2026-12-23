/-
Lusztig's form is nondegenerate on the algebra presented by the quantum Serre relations.
-/
import Canon.Export.QuantumGroup.SerreHalf
import Canon.QuantumGroup.LusztigBilinearForm

/-!
# Nondegeneracy of Lusztig's form
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum `C`, let `f` be the `ℚ(v)`-algebra on generators `θ_i` with the quantum
Serre relations, a quotient of the free algebra, and let `( , )` be Lusztig's form on the free
algebra.  The form is symmetric; it descends to `f`, since what vanishes in `f` is orthogonal to
everything; and it is nondegenerate there: an element orthogonal to everything is zero in `f`.

Catalogue: qt-thm-w-export-eq-zero-of-form-eq-zero
Convention: the rational functions are in `q = v⁻¹`, Lusztig's parameter being `v`, so `(θ_i, θ_i) = (1 - q_i ^ 2)⁻¹`; the quantum Serre relations are unchanged by `q ↦ q⁻¹`; any Cartan datum, with a possibly infinite index set. -/
theorem lusztigBilinearForm_nondegenerate {I : Type*} (C : CartanDatum I) :
    (∀ x y, lusztigBilinearForm C x y = lusztigBilinearForm C y x) ∧
      ∀ x, SerreHalf.mk C x = 0 ↔ ∀ y, lusztigBilinearForm C x y = 0 :=
  sorry

end Export
