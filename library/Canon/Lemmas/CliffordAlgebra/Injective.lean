import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Scalars and vectors embed into a Clifford algebra

Over a ring in which `2` is invertible the Clifford algebra of a quadratic form is linearly
isomorphic to the exterior algebra, by an isomorphism that fixes scalars and vectors. Hence the
unit map and the vector map of the Clifford algebra are injective, and a non-zero vector is not
an even element.
-/

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (Q : QuadraticForm R M)
  [Invertible (2 : R)]

/-- The unit map `R → Cl(Q)` is injective when `2` is invertible. -/
theorem algebraMap_injective_of_invertible_two :
    Function.Injective (algebraMap R (CliffordAlgebra Q)) := fun a b h =>
  (ExteriorAlgebra.algebraMap_inj M a b).1 (by
    simpa only [equivExterior, changeFormEquiv_apply, changeForm_algebraMap] using
      congrArg (equivExterior Q) h)

/-- The vector map `M → Cl(Q)` is injective when `2` is invertible. -/
theorem ι_injective_of_invertible_two : Function.Injective (ι Q) := fun a b h =>
  (ExteriorAlgebra.ι_inj R a b).1 (by
    simpa only [equivExterior, changeFormEquiv_apply, changeForm_ι] using
      congrArg (equivExterior Q) h)

/-- When `2` is invertible, the unit of `Cl(Q)` over a non-trivial ring is not odd. -/
theorem one_notMem_evenOdd_one [Nontrivial R] : (1 : CliffordAlgebra Q) ∉ evenOdd Q 1 := fun h =>
  one_ne_zero ((evenOdd_isCompl Q).disjoint.le_bot
    ⟨SetLike.GradedOne.one_mem (A := evenOdd Q), h⟩)

/-- When `2` is invertible, a non-zero vector of `Cl(Q)` is not even. -/
theorem ι_notMem_evenOdd_zero {m : M} (hm : m ≠ 0) : ι Q m ∉ evenOdd Q 0 := fun h =>
  hm (ι_injective_of_invertible_two Q (((evenOdd_isCompl Q).disjoint.le_bot
    ⟨h, ι_mem_evenOdd_one Q m⟩ : ι Q m = 0).trans (map_zero _).symm))

end CliffordAlgebra
