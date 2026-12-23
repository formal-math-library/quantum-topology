/-
The labels of lines are modules over a tensor product of algebras.
-/
import Canon.DefectTQFT.TrivialRT.Labels
import Canon.Lemmas.DefectTQFT.TrivialRT.TensorModules

/-!
# The labels of lines as modules over a tensor product

## Main result

* `DefectTQFT.LineMultimodule.existsUnique_algHom`: the space of a label of a line is a module over
  the tensor product of the algebras of its sheets, those of the negative sheets with the opposite
  multiplication.
-/

open scoped TensorProduct

namespace DefectTQFT.LineMultimodule

universe u

variable {k : Type u} [Field k]

/-- **The label of a line is a module over the tensor product of the algebras of its sheets**, the
algebra of a negative sheet being replaced by its opposite.  Let `e i` identify the algebra `B i`
with that of the sheet `i`, or with its opposite if the sheet is negative.  Then exactly one action
of the tensor product of the `B i` on the space gives the actions of the sheets. -/
theorem existsUnique_algHom (x : LineMultimodule k) {B : Fin x.size → Type*} [∀ i, Ring (B i)]
    [∀ i, Algebra k (B i)]
    (e : ∀ i, (x.sheet i).surface.carrier ≃ₗ[k] B i) (hone : ∀ i, e i 1 = 1)
    (hmul : ∀ i a b, e i (a * b) = if (x.sheet i).sign = 1 then e i a * e i b else e i b * e i a) :
    ∃! f : (⨂[k] i, B i) →ₐ[k] Module.End k x.carrier,
      ∀ i a, f (PiTensorProduct.singleAlgHom i (e i a)) = x.act i a :=
  (commuting_actions_iff_existsUnique_algHom e hone hmul x.act).1
    ⟨x.act_one, x.act_mul, x.act_comm⟩

end DefectTQFT.LineMultimodule
