/-
The matrices of a chain map between two Khovanov brackets.
-/
import Canon.Lemmas.BarNatan.BracketHom

/-!
# The matrices of a chain map between two brackets

* `BarNatan.bracketMap_hom_f`: the chain map `BarNatan.bracketMap` between the Khovanov brackets
  of two oriented tangle diagrams is, in every degree, the matrix of its entries, between the
  identifications of the chain objects with the formal direct sums of the smoothings.

This file does not depend on the chain maps of movies.
-/

open CategoryTheory

namespace BarNatan

section

variable {s : List Bool} (X Y : OrientedTangleDiagram s) (so : LinearOrder X.State)
  (so' : LinearOrder Y.State)
  (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
  (hm : IsChainMap X Y m)

/-- **The chain map with given entries, degree by degree.**  In the degree `j` the chain map
`bracketMap` is the matrix whose entry from a state of `X` to a state of `Y`, both of that
degree, is the entry of `m`, between the identifications of the chain objects of the two
brackets with the formal direct sums of the smoothings of degree `j`. -/
theorem bracketMap_hom_f (j : ℤ) :
    (bracketMap X Y so so' m hm).hom.f j =
      eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l s.length)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj X inferInstance so)) ≫
        cubeMatrix m so X.numNegative j so' Y.numNegative j ≫
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l s.length)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj Y inferInstance so').symm) := by
  change (eqToHom _ ≫ cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so'
    Y.numNegative m hm ≫ eqToHom _ : _ ⟶ _).f j = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.eqToHom_f]
  rfl

end

end BarNatan
