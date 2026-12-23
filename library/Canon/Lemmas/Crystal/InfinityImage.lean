/-
The image of the crystal `B(∞)` in the quotient of the whole negative part by `q L(∞)`.
-/
import Canon.Crystal.Infinity

/-!
# The image of `B(∞)` modulo `q L(∞)` in the whole negative part

The crystal `B(∞) = QuantumGroup.LusztigAlgebraB.crystal C` is a set of classes in
`L(∞) / q L(∞)`.  The inclusion of `L(∞)` in the negative part `f` embeds this quotient into
`f / q L(∞)`, and many lemmas on Kashiwara's operators are proved for classes there, where every
element of `f` has a class.  This file names the image of `B(∞)` in that quotient; the file
`Canon.Lemmas.Crystal.CrystalImage` links it with `B(∞)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The image of the crystal `B(∞)` in the quotient of the whole negative part by `q L(∞)`: the
set of the nonzero classes there of the elements `f̃_{i₁} ⋯ f̃_{iᵣ} 1`, `r ≥ 0`. -/
def crystalImage : Set (LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :=
  {b | b ≠ 0 ∧ ∃ l : List I, b = Submodule.Quotient.mk ((l.map (kashiwaraF C)).prod 1)}

end LusztigAlgebraB

end QuantumGroup
