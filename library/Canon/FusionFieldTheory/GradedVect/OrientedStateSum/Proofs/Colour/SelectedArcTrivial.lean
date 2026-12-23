/-
Parameters over which the selected square followed by the arc is the idle comparison.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ArcTrivial
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedArc

/-!
# The arc of the selected point over new parameters

Along every loop of the family of all lifts the square of the selected cap followed by the arc is
told apart from the idle comparison by two different arrows, and at the member it is the idle
comparison. So over parameters to which the member and the loops lift it is the idle comparison.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_arcParameters`: **the trivial arc.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow MonoidalClosed
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (HasTwoCells targetMap targetHom targetMap_section_obj idleIso
  hasTwoCells_conj_iff)
open FusionFieldTheory.Codiagonal (lifts proj)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

section Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (F : B ⥤ᵖ B') {a b : B} {f g h : a ⟶ b} (μ : f ≅ g) (p : h ≅ g) (q : h ⟶ g)

/-- The image of a cell conjugated by a parallel isomorphism is the conjugated image. -/
private theorem map₂_conj (t : h ⟶ g) :
    F.map₂ (μ.hom ≫ p.inv ≫ t ≫ μ.inv) =
      (F.map₂Iso (p ≪≫ μ.symm)).inv ≫ F.map₂ t ≫ (F.map₂Iso μ.symm).hom := by
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp]
  exact (Category.assoc _ _ _).symm

/-- Cells whose difference becomes the identity become equal. -/
private theorem map₂_eq_of_map₂_conj (hF : F.map₂ (μ.hom ≫ p.inv ≫ q ≫ μ.inv) = 𝟙 _) :
    F.map₂ p.hom = F.map₂ q := by
  have h' : F.map₂ (μ.hom ≫ p.inv ≫ p.hom ≫ μ.inv) = F.map₂ (μ.hom ≫ p.inv ≫ q ≫ μ.inv) := by
    rw [hF]
    simp
  rw [map₂_conj, map₂_conj, cancel_epi, cancel_mono] at h'
  exact h'

/-- A functor which gives two parallel cells one image gives their difference the identity. -/
private theorem map_conj_eq_id {C : Type*} [Category C] {D : Type*} [Category D] (V : C ⥤ D)
    {X Y Z : C} (μ : X ≅ Y) (p : Z ≅ Y) (q : Z ⟶ Y) (h : V.map q = V.map p.hom) :
    V.map (μ.hom ≫ p.inv ≫ q ≫ μ.inv) = 𝟙 _ := by
  simp only [V.map_comp, h]
  simp only [← V.map_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

end Cells

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} (hFc : Fc ⊆ Dualizable.separableEdges P) {ι : D ⟶ A}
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

include hFc hι in
/-- **The trivial arc.** Over parameters to which the member and all its loops lift, the square
followed by the arc is the idle comparison. -/
theorem SelectedPointData.exists_arcParameters
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) :
    let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
    ∃ (K : SSet.{0}) (τ : K ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) (t₀ : K _⦋0⦌),
      τ.app (op ⦋0⦌) t₀ = S.lifting.base ∧
      (∀ γ, ∃ r : circle ⟶ K, r.app (op ⦋0⦌) circleBase = t₀ ∧ r ≫ τ = S.lifting.loop γ) ∧
      let Tm := targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
        (isSymmetricMonoidalComplete_modelPower K hC) (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre τ))) oneLabel
      Tm.map₂ (Φ.map₂ (idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) =
        Tm.map₂ (Φ.map₂ S.squareCell ≫ S.arcBase) := by
  intro Φ
  let p := Φ.map₂Iso (idleIso S.bottom S.bottom_edge) ≪≫ Φ.mapId a
  let μ := Φ.mapId a
  have hE : DimensionTwo.DualPart.IsInvertible
      (S.e₀.hom ≫ (S.cap.e (FinTensorCat.vect k)).inv) :=
    DimensionTwo.DualPart.IsInvertible.comp (isInvertible_iff_exists_equivalence.2 ⟨S.e₀, rfl⟩)
      ⟨(S.cap.e _).hom, ⟨(S.cap.e _).counit.symm⟩, ⟨(S.cap.e _).unit.symm⟩⟩
  obtain ⟨K, τ, t₀, ht₀, hlift, hτ⟩ := exists_parameters_map₂_eq_id P hFc hι hD₃ hC hE
    S.lifting.base S.lifting.loop S.lifting.loop_base
    (hMK := isSymmetricMonoidalComplete_modelPower circle hC)
    (hMA := isSymmetricMonoidalComplete_modelPower circle
      (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌))
    (μ.hom ≫ p.inv ≫ (Φ.map₂ S.squareCell ≫ S.arcBase) ≫ μ.inv)
    (map_conj_eq_id _ μ p _ (S.map_arcBase hι)) fun γ ↦ by
      intro Tm
      have h := (hasTwoCells_conj_iff
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Tm.map₂Iso (p ≪≫ μ.symm)) (Tm.map₂Iso μ.symm) _ _).2 (S.selects_arcBase γ)
      have e : 𝟙 _ = μ.hom ≫ p.inv ≫ p.hom ≫ μ.inv := by simp
      exact (congrArg₂ (HasTwoCells _ _ _) ((congrArg Tm.map₂ e).trans (map₂_conj Tm μ p _))
        (map₂_conj Tm μ p _)).mpr h
  exact ⟨K, τ, t₀, ht₀, hlift, map₂_eq_of_map₂_conj _ μ p _ hτ⟩

end FusionFieldTheory
