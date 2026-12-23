import Canon.Lemmas.AffineGroup.Torsor.Isom

/-!
# Isomorphisms of torsors under étale groups

Over a torsor the isomorphisms from it to another torsor become the latter.  So they form an affine
scheme that covers the base, and this scheme is étale over the base when the group is étale.

## Main results

* `RightComodule.IsAlgebraCoaction.IsTorsor.comap_isomAlgebra_surjective`: it covers the base.
* `RightComodule.IsAlgebraCoaction.IsTorsor.etale_isomAlgebra`: it is étale.
-/

open TensorProduct

namespace RightComodule.IsAlgebraCoaction.IsTorsor

variable {k H R A A' : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] [CommRing A']
  [Algebra k A'] [Algebra R A'] [IsScalarTower k R A'] {P : RightComodule k H A}
  {P' : RightComodule k H A'} {hP : P.IsAlgebraCoaction} {hP' : P'.IsAlgebraCoaction}
  (h : hP.IsTorsor R) (h' : hP'.IsTorsor R)

/-- The isomorphisms of two torsors cover the base. -/
theorem comap_isomAlgebra_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (h.isomAlgebra h'))) := by
  have := h.faithfullyFlat
  have := h'.faithfullyFlat
  have : Module.FaithfullyFlat R (A ⊗[R] A') := .trans R A _
  exact .of_comp (g := PrimeSpectrum.comap (h.isomAlgebra h').val.toRingHom)
    PrimeSpectrum.comap_surjective_of_faithfullyFlat

variable [Algebra.Etale k H]

include h in
/-- A torsor under an étale group is étale. -/
theorem etale : Algebra.Etale R A :=
  have := h.faithfullyFlat
  have : Algebra.Etale A (A ⊗[R] A) := .of_equiv h.relShearEquiv.symm
  .of_etale_tensorProduct_of_faithfullyFlat A

/-- The isomorphisms of two torsors under an étale group are étale over the base. -/
theorem etale_isomAlgebra : Algebra.Etale R (h.isomAlgebra h') :=
  have := h.faithfullyFlat
  have := h'.etale
  have : Algebra.Etale A (A ⊗[R] h.isomAlgebra h') := .of_equiv (h.isomTrivialization h').symm
  .of_etale_tensorProduct_of_faithfullyFlat A

end RightComodule.IsAlgebraCoaction.IsTorsor
