/-
Statement: duals of tilting modules are tilting.
-/
import Canon.Export.QuantumGroup.RestrictedTilting
import Canon.Hopf.QuantumTrace

/-!
# The dual of a tilting module
-/

namespace Export

open QuantumGroup

/-- Let `U` be the restricted quantum group at `ζ` over a field `k`, and assume that it has a
pivotal element.  If the finite-dimensional `U`-module `X` is tilting, so is its dual, with `U`
acting through the antipode.  Finite type is also what gives the Hopf structure over every field.

Catalogue: qt-thm-w-export-istilting-rightdual
Convention: finite type, which the text's finite-dimensional Weyl modules force; that assumption then holds by itself and is not made, so the statement is stronger; the torus is the root lattice; `ζ` is any unit, generalising a root of unity; the source's `X*` is the dual through the antipode. -/
theorem isTilting_dualRep_of_isPivotalElem {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) {k : Type*} [Field k] (ζ : kˣ)
    {g : RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hg : letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
      Hopf.IsPivotalElem k g)
    (X : Type*) [AddCommGroup X] [Module k X]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [FiniteDimensional k X]
    (h : IsTiltingOfIsFiniteType C hC k ζ X) :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k X) :=
      Module.compHom _ (Hopf.dualRep (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)).toRingHom
    IsTiltingOfIsFiniteType C hC k ζ (Module.Dual k X) :=
  sorry

end Export
