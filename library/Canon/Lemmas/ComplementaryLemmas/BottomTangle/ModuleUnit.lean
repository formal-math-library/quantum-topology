/-
The endomorphisms of the unit of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The unit of modules

The endomorphisms of a commutative ring, as a module over itself, are the multiplications by its
elements.

## Main results

* `ComplementaryLemmas.bijective_smul_id_moduleCat`
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas

/-- The endomorphisms of the unit of modules are the elements of the ring. -/
theorem bijective_smul_id_moduleCat (R : Type) [CommRing R] :
    Function.Bijective fun r : R => r • 𝟙 (𝟙_ (ModuleCat.{0} R)) := by
  refine ⟨fun r s h => ?_, fun φ => ⟨φ (1 : R), ?_⟩⟩
  · have e : r • (1 : R) = s • (1 : R) :=
      congrArg (fun φ : 𝟙_ (ModuleCat.{0} R) ⟶ 𝟙_ _ => φ (1 : R)) h
    simpa using e
  · ext
    simp

end ComplementaryLemmas
