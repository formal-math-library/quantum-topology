import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Classes.ScaleLabels
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Forgetting the labels of bordisms without critical points, in any dimension

A label is a point of a vector space over a frame, and scaling it down to zero leaves the family
and the frame as they are.  So forgetting the labels of the bordisms without critical points of the
last time is a weak equivalence at every index, with the labels zero as inverse.

## Main definitions

* `CobordismGeneral.Slices.forgetRegular n`, `zeroRegular n`.

## Main results

* `CobordismGeneral.Slices.isWeakEquivalence_forgetRegular_app`, `isLocal_zeroRegular`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismLow.Slices (IsRegular regularSub)
open CobordismGeneral.Assembly (framesIso)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Slices

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- The labels zero. -/
abbrev zeroLabels (n : ℕ) : fieldBord (frameType n n) ⟶ fieldBord (labelType n) :=
  constLabel 0

/-- Labelling by zero and forgetting gives back the bordism. -/
theorem zeroLabels_forgetLabels :
    zeroLabels n ≫ forgetLabels n = 𝟙 (fieldBord (frameType n n)) :=
  constLabel_forgetLabels 0

/-- The framing of a bordism with a frame as field has the same underlying family. -/
theorem fst_framesIso_inv {d : CobordismLow.Local.Index n} {L : SimplexCategoryᵒᵖ}
    (y : ((fieldBord (frameType n n)).obj d).obj L) :
    (((framesIso n).inv.app d).app L y).1 = y.1 :=
  congrArg (fun t : fieldBord (frameType n n) ⟶ fieldBord (frameType n n) ↦
    ((t.app d).app L y).1) (framesIso n).inv_hom_id

/-- Forgetting the labels, on bordisms without critical points of the last time. -/
def forgetRegular (n : ℕ) : (regularSub (fieldStructure (labelType (n + 1)))).toDiagram ⟶
    (regularSub (framingStructure (n + 1))).toDiagram :=
  CobordismLow.Local.Sub.lift ((regularSub _).ι ≫ forgetLabels (n + 1) ≫ (framesIso (n + 1)).inv)
    _ fun {d L} z ↦
      (congrArg IsRegular (fst_framesIso_inv (((forgetLabels (n + 1)).app d).app L z.1))).mpr z.2

/-- The labels zero, on bordisms without critical points of the last time. -/
def zeroRegular (n : ℕ) : (regularSub (framingStructure (n + 1))).toDiagram ⟶
    (regularSub (fieldStructure (labelType (n + 1)))).toDiagram :=
  CobordismLow.Local.Sub.lift
    ((regularSub _).ι ≫ (framesIso (n + 1)).hom ≫ zeroLabels (n + 1)) _ fun z ↦ z.2

/-- Forgetting the labels undoes the labels zero. -/
theorem zeroRegular_comp_forgetRegular : zeroRegular n ≫ forgetRegular n = 𝟙 _ :=
  (cancel_mono (regularSub (framingStructure (n + 1))).ι).1
    ((Category.assoc _ _ _).trans
      (show (regularSub (framingStructure (n + 1))).ι ≫ (framesIso (n + 1)).hom ≫
          (zeroLabels (n + 1) ≫ forgetLabels (n + 1)) ≫ (framesIso (n + 1)).inv =
        𝟙 _ ≫ (regularSub (framingStructure (n + 1))).ι by
        rw [zeroLabels_forgetLabels, Category.id_comp, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]))

/-- Forgetting the labels is a weak equivalence at every index. -/
theorem isWeakEquivalence_forgetRegular_app (d : CobordismLow.Local.Index (n + 1)) :
    IsWeakEquivalence ((forgetRegular n).app d) := by
  let H : (regularSub (fieldStructure (labelType (n + 1)))).toDiagram.obj d ⊗ Δ[1] ⟶
      (regularSub (fieldStructure (labelType (n + 1)))).toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦
        ⟨((regularSub _).ι.app d ▷ Δ[1] ≫ labelHomotopy _ d).app L z, z.1.2⟩
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
        (NatTrans.naturality_apply ((regularSub _).ι.app d ▷ Δ[1] ≫ labelHomotopy _ d) g z) }
  refine isWeakEquivalence_of_homotopyInverse ((forgetRegular n).app d) ((zeroRegular n).app d)
    ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact scaleLabels_of_zero z.1 _ fun s ↦ edgeParam_ι₀ z s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      refine (scaleLabels_of_one z.1 _ fun s ↦ edgeParam_ι₁ z s).trans ?_
      exact congrArg (((zeroLabels (n + 1)).app d).app L) (congrArg
        (fun t : fieldBord (frameType (n + 1) (n + 1)) ⟶ fieldBord (frameType (n + 1) (n + 1)) ↦
          (t.app d).app L (((forgetLabels (n + 1)).app d).app L z.1))
        (framesIso (n + 1)).inv_hom_id).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · exact congrArg HomotopyClass.mk (congrArg (fun t ↦ t.app d) zeroRegular_comp_forgetRegular)

/-- Forgetting the labels of bordisms without critical points of the last time is local. -/
theorem isLocal_forgetRegular : CobordismLow.Local.IsLocal (forgetRegular n) :=
  CobordismLow.Local.isLocal_of_levelwise isWeakEquivalence_forgetRegular_app

/-- The labels zero are local among bordisms without critical points. -/
theorem isLocal_zeroRegular : CobordismLow.Local.IsLocal (zeroRegular n) := by
  refine isLocal_forgetRegular.of_comp_right ?_
  rw [zeroRegular_comp_forgetRegular]
  exact CobordismLow.Local.isLocal_of_isIso _

end CobordismGeneral.Slices
