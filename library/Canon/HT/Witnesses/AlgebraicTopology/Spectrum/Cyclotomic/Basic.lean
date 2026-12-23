import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Basic
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.Algebra.Category.Grp.Preadditive

open CategoryTheory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Cyclotomic.Basic

/-- The Dold–Kan simplicial set `Γ₀(ℤ[2])`, the candidate carrier `BT ≃ K(ℤ, 2)` of a
`SSet.CircleDatum`. It is not a witness: its Kan property and `π₂` are not available (see the
module doc). -/
def kZTwoDoldKan : SSet.{0} :=
  ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{0})).obj
    (AlgebraicTopology.DoldKan.Γ₀.obj
      ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) 2).obj
        (AddCommGrpCat.of ℤ)))

end HT.Witnesses.AlgebraicTopology.Spectrum.Cyclotomic.Basic
