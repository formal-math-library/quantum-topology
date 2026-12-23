/-
Detection of the loop of one turn in the model, from a label in the model of a presentation.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.TruncationDetection
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.WhiskerDetection
import Canon.FusionFieldTheory.Proofs.Components.ReplacementInclusion

/-!
# Transport of detection to the model

Detection of the loop of one turn is invariant along levelwise weak equivalences of targets and
under whiskering by invertible 1-morphisms, and pulls back along the map of models of a levelwise
inclusion of components. So two cells of the model of a part of a presented target detect the turn
when their composite is invertible and the image of the first is, between invertible
1-morphisms, a label whose endomorphisms are zero or invertible.

## Main results

* `FusionFieldTheory.RotationSphere.cellsDetectTurn_whisker_iff`: invertible 1-morphisms.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_targetMap_iff`: equivalences of targets.
* `FusionFieldTheory.RotationSphere.CellsDetectTurn.of_modelMap`: pulling back along models.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_toModelReading`: at labels in the model.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_of_modelMap_label`: **in the model of a part.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- In a bicategory, if the first of two cells with invertible composite is the whiskering of a
cell by invertible 1-morphisms, so is the second, by a cell with invertible composite. -/
theorem exists_whisker_of_isIso_comp {B : Type*} [Bicategory B] {x a b y : B} {i : x ⟶ a}
    {j : b ⟶ y} (hi : IsInvertible i) (hj : IsInvertible j) {f f' f'' : x ⟶ y} {φ : f ⟶ f'}
    {ψ : f' ⟶ f''} [IsIso (φ ≫ ψ)] {g g' : a ⟶ b} {θ : g ⟶ g'} {e : f ≅ i ≫ g ≫ j}
    {e' : f' ≅ i ≫ g' ≫ j} (hφ : φ ≫ e'.hom = e.hom ≫ i ◁ (θ ▷ j)) :
    ∃ (g'' : a ⟶ b) (τ : g' ⟶ g'') (e'' : f'' ≅ i ≫ g'' ≫ j),
      IsIso (θ ≫ τ) ∧ ψ ≫ e''.hom = e'.hom ≫ i ◁ (τ ▷ j) := by
  obtain ⟨i', ⟨ui⟩, ⟨vi⟩⟩ := hi
  obtain ⟨j', ⟨uj⟩, ⟨vj⟩⟩ := hj
  let W := (Bicategory.postcompEquivalenceOfIso uj vj a).functor ⋙
    (Bicategory.precompEquivalenceOfIso ui vi y).functor
  obtain ⟨g'', ⟨e''⟩⟩ : ∃ g'', Nonempty (i ≫ g'' ≫ j ≅ f'') := ⟨_, ⟨W.objObjPreimageIso f''⟩⟩
  obtain ⟨τ, hτ⟩ := W.map_surjective (X := g') (Y := g'') (e'.inv ≫ ψ ≫ e''.inv)
  change i ◁ (τ ▷ j) = e'.inv ≫ ψ ≫ e''.inv at hτ
  have : IsIso (i ◁ ((θ ≫ τ) ▷ j)) := by
    rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, hτ,
      ← (Iso.inv_comp_eq e).2 hφ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc φ ψ]
    infer_instance
  have : IsIso (W.map (θ ≫ τ)) := this
  refine ⟨_, τ, e''.symm, isIso_of_reflects_iso _ W, ?_⟩
  rw [hτ]
  simp

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} {m : SegalGamma}

/-- The rows of pinned cells over a set of labels are complete. -/
theorem isCompleteSegalSpace_pinned_label (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma) :
    IsCompleteSegalSpace ((pinned ((C.obj m).cells 1)) _⦋1⦌) :=
  isCompleteSegalSpace_pinned_cells (hC.2 m)

/-- **Detection is invariant under whiskering by invertible 1-morphisms**, at both ends. -/
theorem cellsDetectTurn_whisker_iff {a' a b b' : LabelBicat hC m} {i : a' ⟶ a} {j : b ⟶ b'}
    (hi : IsInvertible i) (hj : IsInvertible j) {f f' f'' : a ⟶ b} (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (i ◁ (φ ▷ j)) (i ◁ (ψ ▷ j)) ↔ CellsDetectTurn φ ψ :=
  ((preservesDetection_of_isInvertible (hC.2 m) hi).left _ _).trans
    ((preservesDetection_of_isInvertible (hC.2 m) hj).right φ ψ)

/-- **Detection is invariant along levelwise weak equivalences of targets.** -/
theorem cellsDetectTurn_targetMap_iff (F : C ⟶ C')
    (hF : ∀ K, IsWeakEquivalence ((F.app m).app K)) {x y : LabelBicat hC m}
    {f f' f'' : x ⟶ y} (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    CellsDetectTurn (((targetMap hC hC' F m).mapFunctor x y).map φ)
        (((targetMap hC hC' F m).mapFunctor x y).map ψ) ↔ CellsDetectTurn φ ψ :=
  cellsDetectTurn_map_iff (hC.2 m) (hC'.2 m) (F.app m) hF _ _ _ _ φ ψ

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}

/-- **Detection pulls back along maps of models of inclusions of components.** -/
theorem CellsDetectTurn.of_modelMap {F : C ⟶ C'}
    (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
    {x y : LabelBicat hM m} {f f' f'' : x ⟶ y} {φ : f ⟶ f'} {ψ : f' ⟶ f''}
    (h : CellsDetectTurn (((targetMap hM hM' (modelMap F) m).mapFunctor x y).map φ)
      (((targetMap hM hM' (modelMap F) m).mapFunctor x y).map ψ)) :
    CellsDetectTurn φ ψ :=
  CellsDetectTurn.of_componentInclusion (fun _ _ =>
    isComponentInclusion_replacementMap (fun d => hF d.1 d.2) (m, _)) _ _ _ _ h

section Label

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}

/-- **A cell conjugate to a label with endomorphisms zero or invertible detects the turn in the
model**, with every cell that composes with it to an isomorphism. -/
theorem cellsDetectTurn_toModelReading {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}
    {f f' f'' : (toModelReading hN (labelReading P hA₂)).pt C ⟶
      (toModelReading hN (labelReading P hA₂)).pt D}
    (φ : f ⟶ f') (ψ : f' ⟶ f'') [IsIso (φ ≫ ψ)] (s : M ⟶ N)
    (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hM : 𝟙 (𝟙 M) ≠ (0 : 𝟙 M ⟶ 𝟙 M))
    (i : f ≅ (toModelReading hN (labelReading P hA₂)).one M)
    (j : f' ≅ (toModelReading hN (labelReading P hA₂)).one N)
    (hφ : φ = i.hom ≫ (toModelReading hN (labelReading P hA₂)).two s ≫ j.inv) :
    CellsDetectTurn φ ψ := by
  obtain ⟨t, l, hst, rfl⟩ :=
    exists_two_of_isIso_comp (toModelReading hN (labelReading P hA₂)) (ψ := ψ) hM hφ
  subst hφ
  exact ((cellsDetectTurn_targetMap_iff (toModel (A ⋙ truncation 2 1))
    (fun K => isWeakEquivalence_toModel oneLabel K) _ _).2
      (cellsDetectTurn_labelReading_two P hA₂ s t hs hst)).conj
    (isCompleteSegalSpace_pinned_label hN oneLabel) i.symm j.symm l.symm

variable {C₂ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₂))} {F : C₂ ⟶ A ⋙ truncation 2 1}

/-- **Cells of the model of a part detect the turn** when their composite is invertible and the
image of the first is a label with endomorphisms zero or invertible between invertible
1-morphisms. -/
theorem cellsDetectTurn_of_modelMap_label (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
    {x y : LabelBicat hM oneLabel} {f f' f'' : x ⟶ y} (φ : f ⟶ f') (ψ : f' ⟶ f'')
    [IsIso (φ ≫ ψ)] {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}
    (s : M ⟶ N) (hs : ∀ a : s ⟶ s, a = 0 ∨ IsIso a) (hM₀ : 𝟙 (𝟙 M) ≠ (0 : 𝟙 M ⟶ 𝟙 M))
    {i : (targetMap hM hN (modelMap F) oneLabel).obj x ⟶
      (toModelReading hN (labelReading P hA₂)).pt C}
    {j : (toModelReading hN (labelReading P hA₂)).pt D ⟶
      (targetMap hM hN (modelMap F) oneLabel).obj y}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (e : (targetMap hM hN (modelMap F) oneLabel).map f ≅
      i ≫ (toModelReading hN (labelReading P hA₂)).one M ≫ j)
    (e' : (targetMap hM hN (modelMap F) oneLabel).map f' ≅
      i ≫ (toModelReading hN (labelReading P hA₂)).one N ≫ j)
    (hφ : (targetMap hM hN (modelMap F) oneLabel).map₂ φ ≫ e'.hom =
      e.hom ≫ i ◁ ((toModelReading hN (labelReading P hA₂)).two s ▷ j)) :
    CellsDetectTurn φ ψ := by
  have : IsIso ((targetMap hM hN (modelMap F) oneLabel).map₂ φ ≫
      (targetMap hM hN (modelMap F) oneLabel).map₂ ψ) := by
    rw [← (targetMap hM hN (modelMap F) oneLabel).map₂_comp]
    exact Functor.map_isIso ((targetMap hM hN (modelMap F) oneLabel).mapFunctor x y) (φ ≫ ψ)
  obtain ⟨g, τ, e'', hiso, hψ⟩ := exists_whisker_of_isIso_comp hi hj hφ
    (ψ := (targetMap hM hN (modelMap F) oneLabel).map₂ ψ)
  have h := cellsDetectTurn_toModelReading P hA₂ _ τ s hs hM₀ (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact CellsDetectTurn.of_modelMap hF
    ((cellsDetectTurn_iff_of_comm (isCompleteSegalSpace_pinned_label hN oneLabel) e e' e'' hφ hψ).2
      ((cellsDetectTurn_whisker_iff hi hj _ τ).2 h))

end Label

end FusionFieldTheory.RotationSphere
