/-
Detection of the loop of one turn by the unit of an adjunction in the model of a part.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.LabelTransport
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Detection by units of adjunctions

Between invertible 1-morphisms the unit of an adjunction is the unit of a conjugate adjunction,
whiskered. So the unit of an adjunction of the model of a part, the left adjoint of which is
conjugate to a label with a right adjoint, detects the loop of one turn as soon as the non-zero
endomorphisms of the label of the unit of that adjunction are invertible.

## Main results

* `FusionFieldTheory.RotationSphere.unit_comp_conjugateEquiv`: units and conjugates.
* `FusionFieldTheory.RotationSphere.exists_iso_unit_conj`: units between invertible 1-morphisms.
* `FusionFieldTheory.RotationSphere.cellsDetectTurn_adjunction_unit`: **the unit detects the turn.**
-/

open CategoryTheory HigherCat HigherCat.Bridge TensorCat TensorCat.FinBimodCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open FusionFieldTheory.Extension FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

section Bicategory

variable {B : Type*} [Bicategory B] {x y z w : B}

/-- The unit followed by the conjugate of a 2-morphism is the other unit followed by it. -/
theorem unit_comp_conjugateEquiv {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    adj₁.unit ≫ l₁ ◁ Bicategory.conjugateEquiv adj₁ adj₂ α = adj₂.unit ≫ α ▷ r₂ := by
  refine Eq.trans ?_ (adj₁.homEquiv₁.symm_apply_apply (adj₂.unit ≫ α ▷ r₂))
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply, Bicategory.Adjunction.homEquiv₁_apply,
    Bicategory.conjugateEquiv_apply']
  bicategory

/-- **The unit of an adjunction between invertible 1-morphisms**: when the left adjoint is `c`
whiskered by invertible 1-morphisms, the unit is that of any adjunction of `c`, whiskered. -/
theorem exists_iso_unit_conj {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) {c : z ⟶ w} {d : w ⟶ z}
    (adj₀ : c ⊣ d) {i : x ⟶ z} {j : w ⟶ y} (hi : IsInvertible i) (hj : IsInvertible j)
    (e : f ≅ i ≫ c ≫ j) :
    ∃ (i' : z ⟶ x) (_ : IsInvertible i') (η : 𝟙 x ≅ i ≫ i') (θ : f ≫ g ≅ i ≫ (c ≫ d) ≫ i'),
      adj.unit ≫ θ.hom = η.hom ≫ i ◁ ((λ_ i').inv ≫ adj₀.unit ▷ i') := by
  obtain ⟨i', ⟨ui⟩, ⟨vi⟩⟩ := hi
  obtain ⟨j', ⟨uj⟩, ⟨vj⟩⟩ := hj
  let Ei := Bicategory.Equivalence.mkOfAdjointifyCounit ui vi
  let Ej := Bicategory.Equivalence.mkOfAdjointifyCounit uj vj
  let Ai : i ⊣ i' := ⟨Ei.unit.hom, Ei.counit.hom, Ei.left_triangle_hom, Ei.right_triangle_hom⟩
  let Aj : j ⊣ j' := ⟨Ej.unit.hom, Ej.counit.hom, Ej.left_triangle_hom, Ej.right_triangle_hom⟩
  let adj' := Ai.comp (adj₀.comp Aj)
  let e₂ := Bicategory.conjugateIsoEquiv adj adj' e.symm
  have h : adj.unit ≫ e.hom ▷ g ≫ (i ≫ c ≫ j) ◁ e₂.hom = adj'.unit := by
    rw [← Bicategory.whisker_exchange,
      show e₂.hom = Bicategory.conjugateEquiv adj adj' e.inv from rfl,
      reassoc_of% (unit_comp_conjugateEquiv adj adj' e.inv),
      ← Bicategory.comp_whiskerRight, e.inv_hom_id]
    simp
  refine ⟨i', ⟨i, ⟨vi.symm⟩, ⟨ui.symm⟩⟩, ui, (Bicategory.whiskerRightIso e g ≪≫
    Bicategory.whiskerLeftIso _ e₂) ≪⊗≫ Bicategory.whiskerLeftIso i (Bicategory.whiskerRightIso
      (Bicategory.whiskerLeftIso c (Bicategory.whiskerRightIso uj.symm d)) i') ≪⊗≫ Iso.refl _, ?_⟩
  simp only [bicategoricalIsoComp, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% h]
  calc
    _ = ui.hom ⊗≫ i ◁ (adj₀.unit ⊗≫ c ◁ ((uj.hom ≫ uj.inv) ▷ d)) ▷ i' ⊗≫ 𝟙 _ := by
      simp only [adj', Ai, Aj, Ei, Ej, Bicategory.Equivalence.mkOfAdjointifyCounit,
        Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, Iso.symm_hom,
        bicategoricalComp]
      dsimp [BicategoricalCoherence.iso]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom]
      bicategory
    _ = _ := by
      rw [uj.hom_inv_id]
      bicategory
end Bicategory

/-- A pseudofunctor takes the unit of an adjunction whose left adjoint goes to the label of `c`,
up to invertible 1-morphisms, to the label of the unit of an adjunction of `c`, whiskered. -/
theorem exists_conj_map_unit {k : Type} [Field k] {B B' : Type*} [Bicategory B] [Bicategory B']
    (Φ : Pseudofunctor B B') (R : TCReading k B') {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    {C E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k C E} {d : FinBimodCat k E C}
    {Q : FinBimodCat k C C} (adj₀ : R.one c ⊣ R.one d) (cQ : Composite c d Q) (s : regular C ⟶ Q)
    (hs : R.two s = (R.unit C).hom ≫ adj₀.unit ≫ (R.comp cQ).hom)
    {i : Φ.obj a ⟶ R.pt C} {j : R.pt E ⟶ Φ.obj b}
    (hi : IsInvertible i) (hj : IsInvertible j) (e : Φ.map f ≅ i ≫ R.one c ≫ j) :
    ∃ (i' : R.pt C ⟶ Φ.obj a) (_ : IsInvertible i')
      (e₁ : Φ.map (𝟙 a) ≅ i ≫ R.one (regular C) ≫ i') (e₂ : Φ.map (f ≫ g) ≅ i ≫ R.one Q ≫ i'),
      Φ.map₂ adj.unit ≫ e₂.hom = e₁.hom ≫ i ◁ (R.two s ▷ i') := by
  obtain ⟨i', hi', η, θ, h⟩ := exists_iso_unit_conj (Φ.mapAdjunction adj) adj₀ hi hj e
  refine ⟨i', hi', Φ.mapId a ≪≫ η ≪≫ Bicategory.whiskerLeftIso i
      ((λ_ i').symm ≪≫ Bicategory.whiskerRightIso (R.unit C).symm i'),
    Φ.mapComp f g ≪≫ θ ≪≫ Bicategory.whiskerLeftIso i
      (Bicategory.whiskerRightIso (R.comp cQ) i'), ?_⟩
  rw [Pseudofunctor.mapAdjunction_unit, Category.assoc, Iso.inv_comp_eq, Category.assoc] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% h, hs]
  simp

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {C₂ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C₂))} {F : C₂ ⟶ A ⋙ truncation 2 1}

/-- **The unit detects the turn**: in the model of a part, the unit of an adjunction whose left
adjoint is conjugate to the label of `c`, with every cell that composes with it to an
isomorphism, when `d` is right adjoint to `c` and the non-zero endomorphisms of the label `s` of
the unit are invertible. -/
theorem cellsDetectTurn_adjunction_unit (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
    {a b : LabelBicat hM oneLabel} {f₁ : a ⟶ b} {f₂ : b ⟶ a} (adj : f₁ ⊣ f₂) {f'' : a ⟶ a}
    (ψ : f₁ ≫ f₂ ⟶ f'') [IsIso (adj.unit ≫ ψ)] {C E : FinTensorCat.{0, 0, 1} k}
    {c : FinBimodCat k C E} {d : FinBimodCat k E C} {Q : FinBimodCat k C C}
    (adj₀ : (toModelReading hN (labelReading P hA₂)).one c ⊣
      (toModelReading hN (labelReading P hA₂)).one d)
    (cQ : Composite c d Q) (s : regular C ⟶ Q)
    (hs : (toModelReading hN (labelReading P hA₂)).two s =
      ((toModelReading hN (labelReading P hA₂)).unit C).hom ≫ adj₀.unit ≫
        ((toModelReading hN (labelReading P hA₂)).comp cQ).hom)
    (hs' : ∀ x : s ⟶ s, x = 0 ∨ IsIso x)
    (hC : 𝟙 (𝟙 (regular C)) ≠ (0 : 𝟙 (regular C) ⟶ 𝟙 (regular C)))
    {i : (targetMap hM hN (modelMap F) oneLabel).obj a ⟶
      (toModelReading hN (labelReading P hA₂)).pt C}
    {j : (toModelReading hN (labelReading P hA₂)).pt E ⟶
      (targetMap hM hN (modelMap F) oneLabel).obj b}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (e : (targetMap hM hN (modelMap F) oneLabel).map f₁ ≅
      i ≫ (toModelReading hN (labelReading P hA₂)).one c ≫ j) :
    CellsDetectTurn adj.unit ψ := by
  obtain ⟨i', hi', e₁, e₂, h⟩ := exists_conj_map_unit (targetMap hM hN (modelMap F) oneLabel)
    (toModelReading hN (labelReading P hA₂)) adj adj₀ cQ s hs hi hj e
  exact cellsDetectTurn_of_modelMap_label P hA₂ hF _ ψ s hs' hC hi hi' e₁ e₂ h

end FusionFieldTheory.RotationSphere
