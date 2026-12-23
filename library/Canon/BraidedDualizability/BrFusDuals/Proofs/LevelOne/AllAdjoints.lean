/-
Adjoints of all 1-morphisms from those of labels at the vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.VectEnds
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Fixing
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels

/-!
# All 1-morphisms from labelled ones at the vector spaces

In a space presented by `BrFus` all 1-morphisms have adjoints as soon as the labelled ones out of
and into the vector spaces have them among the labels, as objects have duals.

* `BraidedDualizability.LevelOne.admitsAdjointCells_one_of_labelEnds`
-/

universe v u

open CategoryTheory

namespace BraidedDualizability.LevelOne

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor Reading
open scoped Bicategory

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

variable (hS : S.IsBrFus)
  (hOut : ∀ {Y : S.Obj} (f : (⟨⟨BrTensCat.vect k, S.obj_vect⟩⟩ :
      (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨Y⟩),
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))
  (hIn : ∀ {X : S.Obj} (f : (⟨X⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶
      ⟨⟨BrTensCat.vect k, S.obj_vect⟩⟩),
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))

include hS hOut hIn

/-- The space has adjoints for 1-morphisms when the labels at the vector spaces have. -/
theorem admitsAdjointCells_one_of_labelEnds : AdmitsAdjointCells ((A.obj (1 : ℕ)).cells 1) :=
  admitsAdjointCells_one_of_vectEnds P (Objects.exists_exactPairing P hS)
    (exists_adjunctions_oneBicat P hOut) (exists_adjunctions_oneBicat P hIn)

end BraidedDualizability.LevelOne
