/-
The reading of a presentation in the homotopy bicategory of a truncation.
-/
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion
import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingMap

/-!
# The reading of a presentation in its truncation to two directions

The cells of degree one of a 3-fold space are those of its truncation to two directions, along an
isomorphism that is the identity on every level. So the reading of a presentation of `A` in the
homotopy bicategory of the cells of `A⟨1⟩` is one in the bicategory of the label `⟨1⟩` of the
truncation, with the images of the marks, edges and cells.

## Main definitions and results

* `FusionFieldTheory.Dualizable.truncationCells`: the cells of the truncation.
* `FusionFieldTheory.Dualizable.truncationMarkMap`: its map of marked spaces, with
  `full_faithful_truncationMarkMap`.
* `FusionFieldTheory.Dualizable.labelReading`: the reading.
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart TensorCat

namespace FusionFieldTheory.Dualizable

/-- The index of the cells of degree one in two directions, with a zero appended. -/
def truncationIndex : cellIndexFunctor 1 2 ⋙ appendZeroFunctor 2 1 ≅ cellIndexFunctor 1 3 :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => Iso.refl _
      | ⟨1, _⟩ => Iso.refl _
      | ⟨2, _⟩ => Iso.refl _)
    fun f => funext fun i => match i with
      | ⟨0, _⟩ => (Category.comp_id f.1).trans (Category.id_comp f.1).symm
      | ⟨1, _⟩ => (Category.comp_id f.2).trans (Category.id_comp f.2).symm
      | ⟨2, _⟩ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The cells of degree one are those of the truncation to two directions. -/
noncomputable def truncationCells (X : NUpleSimplicialSpace.{u} 3) :
    X.cells 1 ≅ ((truncation 2 1).obj X).cells 1 :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight (NatIso.op truncationIndex) X))

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) (hC : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))

/-- The map of marked spaces to the truncation. -/
noncomputable def truncationMarkMap :
    MarkMap (isMarked_cells P.complete) (isMarked_label hC oneLabel) :=
  pinnedMarkMap (truncationCells (A.obj (1 : ℕ))).hom
    (fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (isSegalSpace_cells_row hC oneLabel)
    (isSegalSpace_cells_column hC oneLabel)

/-- The map to the truncation is full and faithful on 2-morphisms. -/
theorem full_faithful_truncationMarkMap (a b : MarkedBicat (isMarked_cells P.complete)) :
    ((truncationMarkMap P hC).pseudofunctor.mapFunctor a b).Full ∧
      ((truncationMarkMap P hC).pseudofunctor.mapFunctor a b).Faithful :=
  full_faithful_homFunctor (ψ := (truncationCells (A.obj (1 : ℕ))).hom)
    (fun i j => .of_isIso (((truncationCells (A.obj (1 : ℕ))).app i).app j).hom)
    (fun i e _ _ => ((asIso ((((truncationCells (A.obj (1 : ℕ))).app i).app (op ⦋1⦌)).hom.app
      (op ⦋0⦌))).toEquiv.surjective e))
    _ _ _ _ a b

/-- **The reading of a presentation in the label `⟨1⟩` of its truncation to two directions.** -/
noncomputable def labelReading : TCReading k (LabelBicat hC oneLabel) :=
  haveI := fun a b => (full_faithful_truncationMarkMap P hC a b).1
  haveI := fun a b => (full_faithful_truncationMarkMap P hC a b).2
  (reading P).push (truncationMarkMap P hC).pseudofunctor

end FusionFieldTheory.Dualizable
