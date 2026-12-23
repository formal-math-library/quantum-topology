/-
The unbundled symmetric monoidal bicategory of a bundled one.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.UnitPrisms
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.ShuffleTwoTwo
import Canon.Bridge.Proofs.SymmetricMonoidal.Modification

/-!
# The unbundled structure of a bundle

`Canon.Bridge.symMon M` is the structure of `Canon.SymmetricMonoidalBicategory` on the carrier of a
bundled symmetric monoidal bicategory `M`: its data are `Canon.Bridge.symMonData M`, and its laws
are those of the bundle.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

/-- The structure of a symmetric monoidal bicategory on the carrier of a bundle. -/
@[reducible]
def symMon (M : SymMonBicat.{w, v, u}) : SymmetricMonoidalBicategory M.carrier :=
  @SymmetricMonoidalBicategory.mk M.carrier _ (symMonData M) (symMonData_isTransformation M)
    (symMonData_isModification M) (symMonData_sm1 M) (symMonData_sm2i M) (symMonData_sm2ii M)
    (symMonData_sm3i M) (symMonData_sm3ii M) (symMonData_sm4 M) (symMonData_sm5 M)
    (symMonData_sm6i M) (symMonData_sm6ii M) (symMonData_sm7 M)

end Canon.Bridge
