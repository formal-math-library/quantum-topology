/-
Duals in the endomorphisms of a 1-morphism of a category with duals.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedReading
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.BarDuals
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Composites
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.HomAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairAdjointCells
import Canon.Lemmas.HigherFusion.GappedBoundary.EndRigid
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.TensorCat.Dual.SeparableMop

/-!
# The endomorphisms of a 1-morphism have duals

In a fully dualizable symmetric monoidal 3-category the 2-morphisms have adjoints, among the
2-morphisms with free ends and so among those with given ends. Hence the monoidal category of
endomorphisms of a 1-morphism is rigid.

* `HigherFusion.admitsAdjointCells_homSpace`: adjoints among the 2-morphisms with given ends.
* `HigherFusion.exists_rigid_endComparisons_homSpace`: a rigid category of endomorphisms exists.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The 2-morphisms between given objects of a fully dualizable category have adjoints. -/
theorem admitsAdjointCells_homSpace (hD : IsFullyDualizableCategory D)
    (a b : (D.obj (1 : ℕ)).Obj) :
    AdmitsAdjointCells (((D.obj (1 : ℕ)).homSpace a b).cells 1) := fun g => by
  have hd := ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).1 hD).2
  have h2 : AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 2) :=
    CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by decide : 2 < 3)
        ((hD.1.2 (1 : ℕ)).2.2 _) _)
      (𝟙 _) (fun x => ⟨x, SSet.mapπ₀_id_apply x⟩) (hd.2 2 (by decide) (by decide))
  exact DualizablePart.hasAdjointCells_homSpace (hD.1.2 (1 : ℕ))
    (DualizablePart.hasAdjointCells_levelOne Nat.one_pos (h2 _))

section Marked

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- When all arrows have adjoints up to paths, so have all 1-morphisms of the homotopy
bicategory. -/
theorem adjoints_of_admitsAdjointCells (h : AdmitsAdjointCells (X.cells 1))
    {m m' : MarkedBicat (isMarked_cells hX)} (f : m ⟶ m') :
    (∃ g, Nonempty (g ⊣ f)) ∧ ∃ g, Nonempty (f ⊣ g) :=
  (BraidedDualizability.Reading.exists_adjunctions_of_hasAdjointCells
    (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (BraidedDualizability.Reading.isCompleteSegalSpace_oneCells_two hX)
    (F := f) (c := mapPoint (pinnedι (X.cells 1)) f.edge) rfl (h _)).symm

include hX in
/-- The category of endomorphisms of an object is rigid when all arrows have adjoints. -/
theorem exists_rigid_endComparisons (h : AdmitsAdjointCells (X.cells 1)) (y : X.Obj) :
    ∃ (B : Type) (_ : Category.{0} B) (_ : MonoidalCategory B),
      Nonempty (RigidCategory B) ∧ Nonempty (EndComparisons X y B) := by
  let m : MarkedBicat (isMarked_cells hX) := ⟨objMark X y⟩
  refine ⟨(EndMonoidal m)ᴹᵒᵖ, inferInstance, inferInstance,
    TensorCat.nonempty_rigidCategory_mop (nonempty_rigidCategory_endMonoidal_of_adjunctions
      fun f => adjoints_of_admitsAdjointCells hX h f),
    ⟨{ markedReading hX y m rfl with
        isEquivalence := markedReading_realize_isEquivalence hX y m rfl }⟩⟩

end Marked

/-- The endomorphisms of a 1-morphism of a fully dualizable category form a rigid monoidal
category. -/
theorem exists_rigid_endComparisons_homSpace (hD : IsFullyDualizableCategory D)
    {a b : (D.obj (1 : ℕ)).Obj} (f : ((D.obj (1 : ℕ)).homSpace a b).Obj) :
    ∃ (B : Type) (_ : Category.{0} B) (_ : MonoidalCategory B),
      Nonempty (RigidCategory B) ∧
        Nonempty (EndComparisons ((D.obj (1 : ℕ)).homSpace a b) f B) :=
  exists_rigid_endComparisons (isCompleteNFoldSegal_homSpace (hD.1.2 (1 : ℕ)) a b)
    (admitsAdjointCells_homSpace hD a b) f

end HigherFusion

end
