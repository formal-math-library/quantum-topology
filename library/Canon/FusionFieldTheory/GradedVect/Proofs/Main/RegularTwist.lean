/-
The snake at an object with adjoint elbows in the source of a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTwist
import Canon.FusionFieldTheory.Proofs.Caps.ElbowTwist
import Canon.FusionFieldTheory.Proofs.Caps.SerreTarget

/-!
# The snake at an object with adjoint elbows in the source

An object with adjoint elbows has the identity as a Serre twist, and maps of targets carry Serre
twists to Serre twists. So at an object equivalent to the image of one with adjoint elbows the
snake of a left adjoint of an evaluation is the identity.

## Main results

* `FusionFieldTheory.Boundary.nonempty_iso_snakeArrow_of_hasAdjointElbows`: the snake is the
  identity.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open CobordismLow.Slices (HasAdjointElbows)
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₀))}
  {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hT : IsSymmetricMonoidalComplete T}
  {o : LabelBicat hT noLabel} {e x y m t : LabelBicat hT oneLabel}
  {uz : TensorObj hT e x x} {ux : TensorObj hT x e x} {wm : TensorObj hT x y m}
  {wt : TensorObj hT m x t} {wt' : TensorObj hT x m t} {zt : TripleObj hT x y x}
  (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
  (ho : (labelMap hT (SegalGamma.unitHom oneLabel)).obj o = e)
  (hx₀ : (labelMap hT (gammaToZero 1)).obj x = o)
  (hux : (labelMap hT inlLabel).obj x = ux.pair) (huz : (labelMap hT inrLabel).obj x = uz.pair)
  {c : e ⟶ m} {ev : m ⟶ e}

include ht ho hx₀ hux huz

/-- **The snake is the identity** at an object equivalent to the image of an object with adjoint
elbows in a model with duals. -/
theorem nonempty_iso_snakeArrow_of_hasAdjointElbows (hC₀ : IsSymmetricMonoidalComplete C₀)
    (hd : HasDuals C₀) {x₀ : levelPoint (labelCells (model C₀) 1) 0}
    (hel : HasAdjointElbows hM x₀) (G : Functor.curry.obj (model C₀) ⟶ T)
    {a : LabelBicat hT oneLabel}
    (ha : SSet.π₀.mk ((targetMap hM hT G oneLabel).obj ⟨x₀⟩).mark = SSet.π₀.mk a.mark)
    (E : Bicategory.Equivalence a x) (adj : c ⊣ ev) (hev : IsEvaluation wm.swap ev) :
    Nonempty (𝟙 x ≅ snakeArrow ux wt wt' uz c ev) := by
  obtain ⟨z, hz⟩ := exists_listTheory_value hC₀ hd.1 x₀
  have hS := isSerreTwist_targetHom (hC' := hT) (G := G)
    (a' := (targetMap hM hT G oneLabel).obj ⟨x₀⟩) rfl
    (isSerreTwist_id_of_hasAdjointElbows hM hel z hz)
  obtain ⟨F, hF⟩ := exists_invertible_of_π₀_eq ha.symm
  have hE : IsInvertible E.inv := ⟨E.hom, ⟨E.counit.symm⟩, ⟨E.unit.symm⟩⟩
  exact nonempty_iso_snakeArrow ht ho hx₀ hux huz adj hev hS ⟨targetHomId G rfl⟩ (hE.comp hF)

end FusionFieldTheory.Boundary
