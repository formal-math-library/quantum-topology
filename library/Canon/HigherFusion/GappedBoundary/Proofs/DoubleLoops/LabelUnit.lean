/-
The double loops labelled by the unit of the centre are the identity.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelledLoops

/-!
# The label of the identity loop

The endofunctor `- ⊙ᵣ 𝟙` of the regular bimodule category is the identity, so among the double
loops at a finite tensor category the unit of the centre labels the identity. An equivalence
from the double loops to the centre therefore takes the identity to the unit.

* `HigherFusion.exists_loops_equivalence_centre`: the equivalence.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat
open FusionFieldTheory (isCompleteNFoldSegal_oneHom)
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {C : FinTensorCat.{0, 0, 1} ℂ}

/-- A conjugate of an identity is an identity. -/
theorem nonempty_conj_iso_id {B : Type*} [Bicategory B] {x y : B} (e : x ≌ y) {g : x ⟶ x}
    (i : g ≅ 𝟙 x) : Nonempty (e.inv ≫ g ≫ e.hom ≅ 𝟙 y) :=
  ⟨Bicategory.whiskerLeftIso e.inv (Bicategory.whiskerRightIso i e.hom ≪≫ λ_ _) ≪≫ e.counit⟩

/-- The unit of the centre acts on a bimodule category as the identity. -/
theorem nonempty_centralArr_unit {B : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ B C) :
    Nonempty (centralArr P C N (𝟙_ (DrinfeldCenter C.carrier)) ≅ 𝟙 (twoPt P N)) :=
  ⟨(twoLabelFunctor P N N).mapIso N.actCenterRightUnitIso.symm ≪≫
    ((twoTransfer P fun _ : Unit => N).idIso ()).symm⟩

/-- The loop labelled by the unit of the centre is the identity. -/
theorem nonempty_labelledLoop_unit (b₀ : twoPt P (regular C) ≌ idPt (P.obj C) P.complete) :
    Nonempty (labelledLoop P b₀ (𝟙_ (DrinfeldCenter C.carrier)) ≅ 𝟙 _) :=
  (nonempty_centralArr_unit P (regular C)).elim (nonempty_conj_iso_id b₀)

/-- A class of loops read as an identity is the identity. -/
theorem nonempty_iso_idHom_of_arrFunctor {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {y : Y.Obj} {l : hoCat (Y.homSpace y y)}
    {g : pt (n := 0) hY y ⟶ pt (n := 0) hY y} (i : (arrFunctor (n := 0) hY y y).obj l ≅ g)
    (j : g ≅ 𝟙 _) : Nonempty (l ≅ hoCat.mk (Y.idHom y)) :=
  ⟨(arrFunctor (n := 0) hY y y).preimageIso (i ≪≫ j ≪≫ (arrIdIso (n := 0) hY y).symm)⟩

variable (C) in
/-- The double loops at a finite tensor category are equivalent to its centre, the identity
loop going to the unit. -/
theorem exists_loops_equivalence_centre :
    ∃ R : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj C)).homSpace
        ((A.obj (1 : ℕ)).idHom (P.obj C)) ((A.obj (1 : ℕ)).idHom (P.obj C))) ⥤
          DrinfeldCenter C.carrier,
      R.IsEquivalence ∧ Nonempty (R.obj (hoCat.mk (((A.obj (1 : ℕ)).homSpace (P.obj C)
        (P.obj C)).idHom ((A.obj (1 : ℕ)).idHom (P.obj C)))) ≅ 𝟙_ _) := by
  obtain ⟨b₀, J, hJ, -, hJl⟩ := exists_labelledLoops P (C := C)
  obtain ⟨i⟩ := hJl (𝟙_ _)
  obtain ⟨j⟩ := nonempty_labelledLoop_unit P b₀
  obtain ⟨k⟩ := nonempty_iso_idHom_of_arrFunctor (isCompleteNFoldSegal_oneHom P C C) i j
  exact ⟨J.inv, inferInstance, ⟨J.inv.mapIso k.symm ≪≫ (J.asEquivalence.unitIso.app _).symm⟩⟩

end HigherFusion

end
