/-
Restrictions of once-extended theories with values in the finite-dimensional algebras.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Dualizable
import Canon.Lemmas.Morita.FiniteAlgebras

/-!
# Once-extended theories with values in finite-dimensional algebras

A once-extended theory whose values are finite-dimensional algebras, with all bimodules between them
or with the finite-dimensional ones, is one with values in all algebras.  So its restriction is
semisimple.

## Main results

* `BordismB.TQFT.isSemisimple_of_finiteAlgebras`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace BordismB.TQFT

variable {k : Type u} [Field k] {Z : TQFT 3 (ModuleCat.{u} k)}

/-- Once-extendable theories with values in a sub-bicategory of the Morita bicategory are
semisimple. -/
theorem isSemisimple_of_subBicategory {R : (Morita.Alg2.symMonBicat.{u} k).SubBicategory}
    (hZ : HandleCalculus.IsOnceExtendable Z R.symMonBicat) : Z.IsSemisimple :=
  isSemisimple_of_isOnceExtendable hZ fun T b F X =>
    have ⟨S, hS⟩ := (HandleCalculus.dualIf_obj_closedManifold
      (SymMonBicat.SubBicategory.extend T) b).exists_genInverse_alg2 F.1 X.cell
    ⟨⟨S⟩, SymMonBicat.SubBicategory.Cell.ext hS⟩

/-- **Once-extended theories with values in finite-dimensional algebras**, their bimodules and the
maps of bimodules restrict to semisimple theories, whether all bimodules are taken or the
finite-dimensional ones. -/
theorem isSemisimple_of_finiteAlgebras
    (hZ : HandleCalculus.IsOnceExtendable Z (Morita.Alg2.finiteAlgebras k).symMonBicat ∨
      HandleCalculus.IsOnceExtendable Z (Morita.Alg2.finiteBimodules k).symMonBicat) :
    Z.IsSemisimple :=
  hZ.elim isSemisimple_of_subBicategory isSemisimple_of_subBicategory

end BordismB.TQFT
