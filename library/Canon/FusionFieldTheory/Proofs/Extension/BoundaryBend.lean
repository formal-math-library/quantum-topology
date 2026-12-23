/-
Cells beside a boundary, bent by an elbow.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport

/-!
# Cells beside a boundary, bent by an elbow

Let `e` be the unit, `fP : e ⟶ P` and `fz : e ⟶ z` boundaries, and `R : T ⟶ o` an elbow beside a
strand on the tensor product `T` of `P` and `z`. A cell between 1-morphisms `e ⟶ P` put beside
`fz` and followed by `R` is the cell bent by the elbow, a cell `z ⟶ o`, preceded by `fz`,
naturally. If the bending is fully faithful and the value of the elbow on the boundaries is
universal among the cells out of composites with `fz`, as a counit is, putting a cell beside the
boundary and closing it with this value is bijective.

## Main definitions and results

* `FusionFieldTheory.Extension.sideBend`: putting beside a boundary, then the elbow.
* `FusionFieldTheory.Extension.sideBendIso`, `precompSideBendIso`: its two readings.
* `FusionFieldTheory.Extension.bendValue`: the value on a bent 1-morphism from its value alone.
* `FusionFieldTheory.Extension.bendValue_whiskerLeft`: it is natural in cells.
* `FusionFieldTheory.Extension.bijective_sideBend_comp`: closing is bijective.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (uz : TensorObj hC e z z)
  (wP : TensorObj hC P z T) (R : T ⟶ o) (fz : e ⟶ z)

/-- A 1-morphism out of the unit put beside the boundary of the last object, then the elbow. -/
def sideBend : (e ⟶ P) ⥤ (e ⟶ o) :=
  Bicategory.compose (TensorObj.tensorAt ue wP (𝟭 _) ((Functor.const _).obj fz))
    ((Functor.const _).obj R)

variable {uz fz}

/-- Beside a boundary and then the elbow is the boundary followed by the bending. -/
def sideBendIso (split : (TensorObj.tensor ue uz).obj (𝟙 e, fz) ≅ fz) :
    sideBend ue wP R fz ≅
      Bicategory.compose ((Functor.const _).obj fz) (TensorObj.bendBefore uz wP R) :=
  Bicategory.composeCongr
      ((TensorObj.tensorCongr (Bicategory.composeIdLeft (𝟭 (e ⟶ P))).symm
          (Bicategory.composeIdRight ((Functor.const (e ⟶ P)).obj fz)).symm) ≪≫
        (TensorObj.tensorCompose (w' := uz) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (TensorObj.tensorConst _ _ ≪≫ (Functor.const _).mapIso split)
          (Iso.refl _))
      (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _

/-- Endomorphisms of the first object following a boundary and put beside the last one are those
endomorphisms bent, following both boundaries. -/
def precompSideBendIso (fP : e ⟶ P) :
    (Bicategory.precomposing e P P).obj fP ⋙ sideBend ue wP R fz ≅
      Bicategory.compose ((Functor.const _).obj ((TensorObj.tensor ue wP).obj (fP, fz)))
        (TensorObj.bendBefore wP wP R) :=
  NatIso.ofComponents (F := (Bicategory.precomposing e P P).obj fP ⋙ sideBend ue wP R fz)
      (G := Bicategory.compose (TensorObj.tensorAt ue wP
        ((Bicategory.precomposing e P P).obj fP) ((Functor.const _).obj fz))
        ((Functor.const _).obj R))
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Bicategory.composeCongr
      (TensorObj.tensorCongr
          ((Functor.leftUnitor _).symm ≪≫ (Bicategory.composeConstLeft fP (𝟭 _)).symm)
          (Bicategory.composeIdRight _).symm ≪≫
        (TensorObj.tensorCompose (w' := wP) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (TensorObj.tensorConst _ _) (Iso.refl _))
      (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _

/-- **Closing is bijective.** When the bending is fully faithful and the value `α` of the elbow on
the boundaries `V` and `fz` is universal, cells into `V` correspond to their images beside `fz`
followed by `α`. -/
theorem bijective_sideBend_comp (split : (TensorObj.tensor ue uz).obj (𝟙 e, fz) ≅ fz)
    [(TensorObj.bendBefore uz wP R).Full] [(TensorObj.bendBefore uz wP R).Faithful]
    {fo : e ⟶ o} {U V : e ⟶ P} (α : (sideBend ue wP R fz).obj V ⟶ fo)
    (huniv : Function.Bijective fun η : (TensorObj.bendBefore uz wP R).obj U ⟶
        (TensorObj.bendBefore uz wP R).obj V =>
      fz ◁ η ≫ ((sideBendIso ue wP R split).app V).inv ≫ α) :
    Function.Bijective fun Y : U ⟶ V => (sideBend ue wP R fz).map Y ≫ α := by
  let ν := sideBendIso ue wP R split
  let B := TensorObj.bendBefore uz wP R
  have key : (fun Y : U ⟶ V => (sideBend ue wP R fz).map Y ≫ α) = (ν.app U).symm.homFromEquiv ∘
      (fun η : B.obj U ⟶ B.obj V => fz ◁ η ≫ ν.inv.app V ≫ α) ∘ B.map := by
    funext Y
    have hY : (sideBend ue wP R fz).map Y = ν.hom.app U ≫ fz ◁ B.map Y ≫ ν.inv.app V := by
      refine (NatIso.naturality_2 ν Y).symm.trans (congrArg (ν.hom.app U ≫ ·) ?_)
      refine congrArg (· ≫ ν.inv.app V) ?_
      simp [Bicategory.compose, B]
    refine (congrArg (· ≫ α) hY).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (ν.hom.app U ≫ ·) (Category.assoc _ _ _))
  rw [key]
  exact (Equiv.bijective _).comp (huniv.comp ((Functor.FullyFaithful.ofFullyFaithful
      B).map_bijective U V))

variable (fP : e ⟶ P) {fo : e ⟶ o} (α : (sideBend ue wP R fz).obj fP ⟶ fo) {θ θ' : P ⟶ P}

/-- The value of a boundary on an endomorphism bent by the elbow, from its value `Y` on the
endomorphism alone and the value `α` of the elbow. -/
def bendValue (Y : fP ≫ θ ⟶ fP) :
    (TensorObj.tensor ue wP).obj (fP, fz) ≫ (TensorObj.bendBefore wP wP R).obj θ ⟶ fo :=
  (precompSideBendIso ue wP R fP).inv.app θ ≫ (sideBend ue wP R fz).map Y ≫ α

/-- The value on a bent cell: bending commutes with cells beside the boundary. -/
theorem bendValue_whiskerLeft (u : θ ⟶ θ') (Y : fP ≫ θ' ⟶ fP) :
    bendValue ue wP R fP α (fP ◁ u ≫ Y) =
      (TensorObj.tensor ue wP).obj (fP, fz) ◁ (TensorObj.bendBefore wP wP R).map u ≫
        bendValue ue wP R fP α Y := by
  have h := (precompSideBendIso (fz := fz) ue wP R fP).inv.naturality u
  have h' : (Bicategory.compose ((Functor.const (P ⟶ P)).obj
      ((TensorObj.tensor ue wP).obj (fP, fz)))
      (TensorObj.bendBefore wP wP R)).map u =
        (TensorObj.tensor ue wP).obj (fP, fz) ◁ (TensorObj.bendBefore wP wP R).map u := by
    simp [Bicategory.compose]
  refine Eq.trans (congrArg ((precompSideBendIso ue wP R fP).inv.app θ ≫ ·)
    ((congrArg (· ≫ α) ((sideBend ue wP R fz).map_comp (fP ◁ u) Y)).trans (Category.assoc _ _ _)))
    ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h.symm.trans
    (congrArg (· ≫ _) h'))).trans (Category.assoc _ _ _))

end FusionFieldTheory.Extension
