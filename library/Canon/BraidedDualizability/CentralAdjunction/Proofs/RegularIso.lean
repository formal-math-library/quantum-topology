import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.PrTensor.RegularAlgebra

/-!
# The regular algebra as an identity central algebra

The identity `Canon.CentralAlgebra.id`, translated to a `PrTensor.CentralAlg`, is by definition the
regular central algebra, so the translation of the regular algebra back to a `Canon.CentralAlgebra`
has a central structure isomorphic to that of the identity.

* `BraidedDualizability.regularIso`: the isomorphism of central structures.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

open Canon.Bridge.PrTensorCells

universe u

variable {k : Type u} [Field k]

attribute [local instance] brBraided

/-- The central structure of `Canon.CentralAlgebra.id` and that of the translated regular
`PrTensor.CentralAlg` are isomorphic. -/
noncomputable def regularIso (A : PrTensor.BrTensCat k) :
    CentralStructureIso (A := br A) (B := br A) (T := tens A.toTensCat)
      (Canon.CentralAlgebra.id (br A)).central (alg (PrTensor.CentralAlg.regular A)).central :=
  (algBackIso (Canon.CentralAlgebra.id (br A))).symm

end BraidedDualizability
