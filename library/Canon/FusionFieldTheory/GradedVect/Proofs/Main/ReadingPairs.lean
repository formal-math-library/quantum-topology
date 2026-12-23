/-
Labelled pairs of products for the reading of a presentation in the model.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.Proofs.Boundary.PairData

/-!
# Labelled pairs of products in the model

The reading of a presentation in the model of its truncation to two directions has labelled pairs
for the products of tensor categories, and reads vector spaces in the component of a unit.

## Main results

* `FusionFieldTheory.nonempty_productPairs_toModelReading`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The reading of a presentation in the model of its truncation has labelled pairs of products,
and vector spaces are read in the component of a unit. -/
theorem nonempty_productPairs_toModelReading (P : TCPresentation k A)
    (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))) :
    Nonempty (Boundary.ProductPairs (toModelReading hM (labelReading P hA₂))) ∧
      ∃ o : LabelBicat hM noLabel,
        SSet.π₀.mk ((labelMap hM (SegalGamma.unitHom oneLabel)).obj o).mark =
          SSet.π₀.mk ((toModelReading hM (labelReading P hA₂)).pt (FinTensorCat.vect k)).mark := by
  obtain ⟨p⟩ := Boundary.nonempty_productPairs P hA₂
  let F := toModel (A ⋙ truncation 2 1)
  have : ∀ a b, ((targetMap hA₂ hM F oneLabel).mapFunctor a b).Full :=
    fun a b => (isEquivalence_mapFunctor_toModel a b).full
  have : ∀ a b, ((targetMap hA₂ hM F oneLabel).mapFunctor a b).Faithful :=
    fun a b => (isEquivalence_mapFunctor_toModel a b).faithful
  let o₀ := (labelMap hA₂ (gammaToZero 1)).obj ((labelReading P hA₂).pt (FinTensorCat.vect k))
  refine ⟨⟨p.map F⟩, (targetMap hA₂ hM F noLabel).obj o₀, ?_⟩
  exact (congrArg (fun x => SSet.π₀.mk x.mark)
    (labelMap_obj_targetMap (hC := hA₂) (hC' := hM) F (SegalGamma.unitHom oneLabel) o₀)).trans
      (π₀_mk_app_eq (((Bridge.cellsMap 1 (F.app oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌))
        (π₀_unit_eq_pt_vect hA₂ P o₀))

end FusionFieldTheory
