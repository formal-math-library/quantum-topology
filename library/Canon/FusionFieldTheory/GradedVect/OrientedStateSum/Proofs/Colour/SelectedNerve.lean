/-
The nerve of the group into the lifts of a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ColourLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FibreModule
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Mathlib.CategoryTheory.SingleObj

/-!
# The colours of a selected point

At the trivial cocycle the category `Vec_G` has a fibre functor. So the loops of the member of the
family of lifts of a selected point, which compose as the group, come from a map of the nerve of
the group into the lifts.

## Main results

* `FusionFieldTheory.Colour.exists_map_nerve_selected`: **the map of the nerve.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Opens (fieldBord)
open TensorCat
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)

/-- **The map of the nerve into the lifts of a selected point**: the edge of an element has the
arrow of the loop of its inverse at the member. -/
theorem exists_map_nerve_selected (hω : ω = 1)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K)) :
    ∃ f : nerve (SingleObj G) ⟶
        Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u),
      f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) =
          S.lifting.base ∧
        ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
            pathArrow (circleProj ≫ S.lifting.loop γ⁻¹) := by
  subst hω
  obtain ⟨_, _, f, D₀, D₁, il, jl, hf, hD₀, hD₁, hD', hil, hjl, hfl⟩ := S.base_regular
  obtain ⟨N, ⟨cN⟩⟩ := exists_composite_fibre k G
  have : SSet.KanComplex (Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u)) :=
    Codiagonal.kanComplex_lifts (Codiagonal.isSymmetricMonoidalComplete_under hC)
      (Codiagonal.isSymmetricMonoidalComplete_base
        (Codiagonal.isSymmetricMonoidalComplete_rowCells hC))
  exact exists_map_nerve_lifts P hA₂ hC hF
    (Boundary.simple_unit_vecG (k := k) (1 : groupCohomology.mulCocycles₃ G kˣ))
    (VecG.exists_eq_smul_id_unit (k := k) (1 : groupCohomology.mulCocycles₃ G kˣ)) cN
    S.lifting.isComponentEquivalence_pinnedValue hf hD₀ hD₁ hD' hil hjl hfl
    (fun γ => circleProj ≫ S.lifting.loop γ)
    (fun γ i => by
      rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
        (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
        SSet.const_comp, S.lifting.loop_base])
    S.lifting.loop_mul

end FusionFieldTheory.Colour
