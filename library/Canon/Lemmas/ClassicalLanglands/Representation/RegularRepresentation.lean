/-
The functions on a connected reductive group as a sum of matrix coefficients.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl

/-!
# The regular representation of a connected reductive group

In characteristic zero every comodule over a connected reductive group is semisimple, and every
function is a matrix coefficient. So the functions are the direct sum of `V^* ⊗ V` over the
irreducible representations `V`.

## Main results

* `HopfAlgebra.IsReductive.isSemisimple_comod`: the category of comodules is semisimple.
* `HopfAlgebra.IsReductive.bijective_coeffTensor_directSum`: the decomposition of the functions.
-/

noncomputable section

open CategoryTheory

universe u v

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The finite-dimensional comodules over a connected reductive group form a semisimple
category. -/
theorem IsReductive.isSemisimple_comod (hH : IsReductive k H) :
    TensorCat.IsSemisimple (FDComod k H) :=
  have : Algebra.Smooth k H := hH.1
  ⟨fun M ↦ (hH.isActSemisimple M).isSemisimpleObject⟩

/-- The matrix coefficient maps of a list of the irreducible representations without repetition
give an isomorphism from the sum of the `V^* ⊗ V` to the functions. -/
theorem IsReductive.bijective_coeffTensor_directSum (hH : IsReductive k H) {ι : Type*}
    [DecidableEq ι] (W : ι → FDComod k H) [∀ j, Simple (W j)]
    (hW : ∀ i j, Nonempty (W i ≅ W j) → i = j)
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ j, Nonempty (Z ≅ W j)) :
    Function.Bijective (DirectSum.toModule k ι H fun j ↦ FDComod.coeffTensor (W j)) :=
  have : Algebra.Smooth k H := hH.1
  FDComod.bijective_coeffTensor_directSum W hW hall hH.isActSemisimple
    FDComod.exists_mem_coeffSpan

end HopfAlgebra
