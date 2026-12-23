/-
Proof that Lusztig's form is nondegenerate on the algebra presented by the quantum Serre
relations.
-/
import Canon.Export.QuantumGroup.LusztigFormNondegenerate.Statements
import Canon.Lemmas.Export.QuantumGroup.LusztigFormRadical

/-!
# Proof of the nondegeneracy of Lusztig's form
-/

namespace Export

open QuantumGroup

/-- Lusztig's form is symmetric and its radical is the kernel of the map onto the algebra
presented by the quantum Serre relations.

Route: the form is the recursive form `LusztigFree.form` (`Export.lusztigBilinearForm_eq`),
symmetric by `LusztigFree.form_symm`; its radical is identified by the quantum Gabber–Kac theorem
`LusztigAlgebraB.mk_eq_zero_iff_mkAlgHom_serreRel_eq_zero`, through
`Export.forall_lusztigBilinearForm_eq_zero_iff`.  Departure from Lusztig: the library's proof of
Gabber–Kac uses the quantum Casimir element and no reduction to the classical case. -/
theorem lusztigBilinearForm_nondegenerate_proved {I : Type*} (C : CartanDatum I) :
    (∀ x y, lusztigBilinearForm C x y = lusztigBilinearForm C y x) ∧
      ∀ x, SerreHalf.mk C x = 0 ↔ ∀ y, lusztigBilinearForm C x y = 0 := by
  refine ⟨fun x y => ?_, fun x => (forall_lusztigBilinearForm_eq_zero_iff C x).symm⟩
  rw [lusztigBilinearForm_eq]
  exact LusztigFree.form_symm C x y

end Export
