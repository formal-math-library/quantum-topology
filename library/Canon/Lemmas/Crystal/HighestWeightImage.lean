/-
The image of the crystal `B(λ)` in the quotient of the whole module `V(λ)` by `q L(λ)`.
-/
import Canon.Lemmas.Crystal.RootFormCrystal

/-!
# The image of `B(λ)` modulo `q L(λ)` in the whole module

The crystal `B(λ) = QuantumGroup.IntegrableModule.RootForm.crystal C n` is a set of classes in
`L(λ) / q L(λ)`.  The inclusion of `L(λ)` in `V(λ)` embeds this quotient into `V(λ) / q L(λ)`,
and many lemmas on Kashiwara's operators are proved for classes there, where every vector of
`V(λ)` has a class.  This file names the image of `B(λ)` in that quotient; the file
`Canon.Lemmas.Crystal.CrystalImage` links it with `B(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The image of the crystal `B(λ)` in the quotient of the whole module `V(λ)` by `q L(λ)`: the
set of the nonzero classes there of the vectors `f̃_{i₁} ⋯ f̃_{iᵣ} v_λ`, `r ≥ 0`. -/
def crystalImage : Set (IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :=
  {b | b ≠ 0 ∧ ∃ l : List I, b = Submodule.Quotient.mk ((l.map (kashiwaraF C n)).prod (vector C n))}

end IntegrableModule.RootForm

end QuantumGroup
