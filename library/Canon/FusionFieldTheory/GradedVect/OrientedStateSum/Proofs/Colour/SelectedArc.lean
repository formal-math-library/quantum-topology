/-
The value of the family at the member beside the selected square.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The arc of the selected point at the member

In a part an identity at vector spaces has no other automorphism, so the square of the selected
cap followed by the value of the family on the arc is, at the member, the idle comparison itself.

## Main results

* `FusionFieldTheory.SelectedPointData.map_arcBase`: **the value at the member.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (targetMap targetHom targetHomId targetMap_section_obj idleIso)
open FusionFieldTheory.Codiagonal (lifts proj)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

set_option backward.isDefEq.respectTransparency false in
include hι in
/-- **The value at the member.** At the member the square followed by the value of the family on
the arc is the idle comparison. -/
theorem SelectedPointData.map_arcBase
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
    let V := targetHom (hC := isSymmetricMonoidalComplete_modelPower _ hC)
      (hC' := Local.isSymmetricMonoidalComplete_curry_model hC)
      (Functor.curry.map (powerAt S.lifting.base (model (D ⋙ truncation 2 1))))
      (targetMap_section_obj (constPower_powerAt S.lifting.base) a)
      (targetMap_section_obj (constPower_powerAt S.lifting.base) a)
    V.map (Φ.map₂ S.squareCell ≫ S.arcBase) =
      V.map (Φ.map₂ (idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) := by
  intro Φ V
  let e := targetHomId (hC := isSymmetricMonoidalComplete_modelPower _ hC)
    (hC' := Local.isSymmetricMonoidalComplete_curry_model hC)
    (Functor.curry.map (powerAt S.lifting.base (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj (constPower_powerAt S.lifting.base) a)
  let x := V.map (Φ.map₂ S.squareCell ≫ S.arcBase) ≫ e.hom
  let y := V.mapIso (Φ.map₂Iso (idleIso S.bottom S.bottom_edge) ≪≫ Φ.mapId a) ≪≫ e
  have : IsIso x := by
    change IsIso (V.map (Φ.map₂ S.squareCell ≫ S.arcBase) ≫ e.hom)
    exact IsIso.comp_isIso' S.isIso_arcBase e.isIso_hom
  have h := Extension.eq_id_of_isIso_conjugate hι (R := S.cap.reading) S.e₀ (y.inv ≫ x)
  rw [Iso.inv_comp_eq, Category.comp_id] at h
  exact (@cancel_mono _ _ _ _ _ _ (e.isIso_hom.mono_of_iso _) _ _).1 h

end FusionFieldTheory
