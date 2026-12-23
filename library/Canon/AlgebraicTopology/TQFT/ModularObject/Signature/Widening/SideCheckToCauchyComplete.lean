import Canon.AlgebraicTopology.TQFT.ModularObject.Signature.Widening.CauchyTarget

universe w v u

namespace Bordism.SignatureSanity

open CategoryTheory

/-- A finite semisimple `k`-linear category, taken into `2Vect_k`, is the same category.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§1.1, unnumbered.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
theorem toCauchyComplete_carrier {k : Type w} [Field k] (C : FinSemisimpleLinCat.{w, v, u} k) :
    C.toCauchyComplete.carrier = C.carrier :=
  rfl

/-- A finite semisimple `k`-linear category has finite biproducts and split idempotents, the two
clauses of Cauchy completeness, through its object of `2Vect_k`.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§1.1, unnumbered.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
theorem isCauchyComplete_toCauchyComplete {k : Type w} [Field k]
    (C : FinSemisimpleLinCat.{w, v, u} k) :
    Limits.HasFiniteBiproducts C.toCauchyComplete.carrier ∧
      IsIdempotentComplete C.toCauchyComplete.carrier :=
  ⟨inferInstance, inferInstance⟩

end Bordism.SignatureSanity
