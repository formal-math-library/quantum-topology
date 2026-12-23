/-
Halves of a circle with a move of their middle, read through conjugations.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Moved halves

Let two halves be pasted at a middle, and let their images be conjugates of a cap and a cup.  A
move of the middle is then carried, injectively, to a move of the middle of the cap and the cup:
moves fixing the second half go to moves fixing the cup, and the pasting of the moved halves goes
to that of the cap, the move and the cup.

## Main results

* `FusionFieldTheory.exists_movedMiddle`: moves beside an invertible 1-morphism.
* `FusionFieldTheory.exists_movedReading`: **moves read through conjugations.**
-/

open CategoryTheory CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Beside an invertible 1-morphism moves are determined by, and exist for, the moves of the
composite; a move fixing a pasted half fixes the half. -/
theorem exists_movedMiddle {e a b : B} {Fa : e ⟶ a} (hFa : IsInvertible Fa) {R : a ⟶ b}
    {F₁ : e ⟶ b} (w : Fa ≫ R ≅ F₁) {f : a ⟶ b} {g : b ⟶ a} (cf : f ⟶ R) (cg : R ≫ g ⟶ 𝟙 a) :
    ∃ σ : (F₁ ⟶ F₁) → (R ⟶ R), Function.Injective σ ∧ (∀ M, IsIso M → IsIso (σ M)) ∧
      (∀ M, M ▷ g ≫ w.inv ▷ g ≫ (α_ Fa R g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom =
          w.inv ▷ g ≫ (α_ Fa R g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom →
        σ M ▷ g ≫ cg = cg) ∧
      ∀ M, (α_ Fa f g).inv ≫ (Fa ◁ cf ≫ w.hom ≫ M) ▷ g ≫
          w.inv ▷ g ≫ (α_ Fa R g).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom =
        Fa ◁ ((cf ≫ σ M) ▷ g ≫ cg) ≫ (ρ_ Fa).hom := by
  obtain ⟨Fi, ⟨η⟩, ⟨ε⟩⟩ := hFa
  have := (Bicategory.precompEquivalenceOfIso η ε b).isEquivalence_functor
  have := (Bicategory.precompEquivalenceOfIso η ε a).isEquivalence_functor
  choose σ hσ using fun M : F₁ ⟶ F₁ ↦
    (Bicategory.precompEquivalenceOfIso η ε b).functor.map_surjective
      (X := R) (Y := R) (w.hom ≫ M ≫ w.inv)
  replace hσ : ∀ M, Fa ◁ σ M = w.hom ≫ M ≫ w.inv := hσ
  have key : ∀ M, M ▷ g ≫ w.inv ▷ g ≫ (α_ Fa R g).hom =
      w.inv ▷ g ≫ (α_ Fa R g).hom ≫ Fa ◁ (σ M ▷ g) := fun M ↦ by
    rw [← Bicategory.associator_naturality_middle, hσ, ← Bicategory.comp_whiskerRight_assoc,
      ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  refine ⟨σ, fun M M' h ↦ ?_, fun M hM ↦ ?_, fun M hM ↦ ?_, fun M ↦ ?_⟩
  · have h' := congrArg (Fa ◁ ·) h
    simp only [hσ] at h'
    exact (cancel_mono w.inv).1 ((cancel_epi w.hom).1 h')
  · have : IsIso ((Bicategory.precompEquivalenceOfIso η ε b).functor.map (σ M)) := by
      change IsIso (Fa ◁ σ M)
      rw [hσ]
      infer_instance
    exact isIso_of_fully_faithful (Bicategory.precompEquivalenceOfIso η ε b).functor _
  · refine (Bicategory.precompEquivalenceOfIso η ε a).functor.map_injective ?_
    change Fa ◁ (σ M ▷ g ≫ cg) = Fa ◁ cg
    rw [← cancel_mono (ρ_ Fa).hom, ← cancel_epi (α_ Fa R g).hom, ← cancel_epi (w.inv ▷ g),
      Bicategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% key]
    exact hM
  · rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Category.assoc,
      Category.assoc, reassoc_of% key, Bicategory.hom_inv_whiskerRight_assoc,
      Bicategory.associator_naturality_middle_assoc, Iso.inv_hom_id_assoc,
      Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc, Category.assoc]

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {a b : B} {x y : C}
  (e₀ : Bicategory.Equivalence (F.obj a) x) (e₁ : Bicategory.Equivalence (F.obj b) y)

/-- Conjugates of composites are natural in the first 1-morphism. -/
theorem map₂_whiskerRight_conjugateMapCompIso {f f' : a ⟶ b} {g : b ⟶ a} {c c' : x ⟶ y}
    {d : y ⟶ x} (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv) (i' : F.map f' ≅ (e₀.hom ≫ c') ≫ e₁.inv)
    (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (σ : f ⟶ f') (τ : c ⟶ c')
    (h : F.map₂ σ ≫ i'.hom = i.hom ≫ (e₀.hom ◁ τ) ▷ e₁.inv) :
    F.map₂ (σ ▷ g) ≫ (conjugateMapCompIso F e₀ e₁ i' j).hom =
      (conjugateMapCompIso F e₀ e₁ i j).hom ≫ e₀.hom ◁ ((τ ▷ d) ▷ e₀.inv) := by
  simp only [conjugateMapCompIso, conjugateCompIso, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Pseudofunctor.map₂_whisker_right,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.comp_whiskerRight_assoc, h, Bicategory.comp_whiskerRight, Category.assoc,
    ← Bicategory.whisker_exchange_assoc]
  congr 3
  rw [Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
    Bicategory.associator_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp,
    Iso.symm_hom, Iso.symm_hom, Bicategory.associator_inv_naturality_left,
    Bicategory.whiskerLeft_comp]
  simp only [Iso.symm_hom, Bicategory.whiskerLeft_comp]

/-- **Moves read through conjugations.** When the images of a pair of halves are conjugates of a
cap `φ` and a cup `ε`, each move of their middle is carried injectively to one of the middle of
these, which fixes the cup if the move fixes the second half, and the composite with the move is
read as the cap, the move and the cup. -/
theorem exists_movedReading [(F.mapFunctor a b).Faithful] {f R : a ⟶ b} {g : b ⟶ a}
    {c X : x ⟶ y} {d : y ⟶ x} (j₁ : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j₂ : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (m : F.map R ≅ (e₀.hom ≫ X) ≫ e₁.inv) (φ : c ⟶ X)
    (ε : X ≫ d ⟶ 𝟙 x) (cf : f ⟶ R) (cg : R ≫ g ⟶ 𝟙 a)
    (hcf : F.map₂ cf ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ φ) ▷ e₁.inv)
    (hcg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (ε ▷ e₀.inv)) :
    ∃ τ : (R ⟶ R) → (X ⟶ X), Function.Injective τ ∧ (∀ M, IsIso M → IsIso (τ M)) ∧
      (∀ M, M ▷ g ≫ cg = cg → τ M ▷ d ≫ ε = ε) ∧
      ∀ M, F.map₂ ((cf ≫ M) ▷ g ≫ cg) ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫
          e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso F e₀ e₁ j₁ j₂).hom ≫
          e₀.hom ◁ (((φ ≫ τ M) ▷ d ≫ ε) ▷ e₀.inv) := by
  let A := (Bicategory.precompEquivalenceOfIso e₀.unit e₀.counit y).functor
  let P := (Bicategory.postcompEquivalenceOfIso e₁.counit.symm e₁.unit.symm (F.obj a)).functor
  have : A.IsEquivalence := (Bicategory.precompEquivalenceOfIso _ _ _).isEquivalence_functor
  have : P.IsEquivalence := (Bicategory.postcompEquivalenceOfIso _ _ _).isEquivalence_functor
  choose τ hτ using fun M : R ⟶ R ↦
    (A ⋙ P).map_surjective (X := X) (Y := X) (m.inv ≫ F.map₂ M ≫ m.hom)
  replace hτ : ∀ M, (e₀.hom ◁ τ M) ▷ e₁.inv = m.inv ≫ F.map₂ M ≫ m.hom := hτ
  have hnat : ∀ M, F.map₂ (M ▷ g) ≫ (conjugateMapCompIso F e₀ e₁ m j₂).hom =
      (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ ((τ M ▷ d) ▷ e₀.inv) := fun M ↦
    map₂_whiskerRight_conjugateMapCompIso F e₀ e₁ m m j₂ M (τ M)
      (by rw [hτ, Iso.hom_inv_id_assoc])
  have htail : ∀ M, F.map₂ (M ▷ g ≫ cg) ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫
      e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ ((τ M ▷ d ≫ ε) ▷ e₀.inv) := fun M ↦ by
    rw [PrelaxFunctor.map₂_comp, Category.assoc, hcg, reassoc_of% hnat,
      ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight]
  refine ⟨τ, fun M M' h ↦ ?_, fun M hM ↦ ?_, fun M hM ↦ ?_, fun M ↦ ?_⟩
  · have h' := congrArg (fun t ↦ (e₀.hom ◁ t) ▷ e₁.inv) h
    simp only [hτ] at h'
    exact (F.mapFunctor a b).map_injective ((cancel_mono m.hom).1 ((cancel_epi m.inv).1 h'))
  · have : IsIso ((A ⋙ P).map (τ M)) := by
      change IsIso ((e₀.hom ◁ τ M) ▷ e₁.inv)
      have : IsIso (F.map₂ M) := (F.mapFunctor a b).map_isIso M
      rw [hτ]
      infer_instance
    exact isIso_of_fully_faithful (A ⋙ P) _
  · have h := htail M
    rw [hM, hcg, cancel_epi] at h
    have : (Bicategory.precompEquivalenceOfIso e₀.unit e₀.counit
        (F.obj a)).functor.IsEquivalence :=
      (Bicategory.precompEquivalenceOfIso _ _ _).isEquivalence_functor
    have : (Bicategory.postcompEquivalenceOfIso e₀.counit.symm e₀.unit.symm
        x).functor.IsEquivalence :=
      (Bicategory.postcompEquivalenceOfIso _ _ _).isEquivalence_functor
    exact ((Bicategory.postcompEquivalenceOfIso e₀.counit.symm e₀.unit.symm x).functor.map_injective
      ((Bicategory.precompEquivalenceOfIso e₀.unit e₀.counit
        (F.obj a)).functor.map_injective h)).symm
  · rw [Bicategory.comp_whiskerRight cf M g, Category.assoc, PrelaxFunctor.map₂_comp,
      Category.assoc, htail, reassoc_of% (map₂_whiskerRight_conjugateMapCompIso F e₀ e₁ j₁ m j₂ cf φ
        hcf), ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
      Bicategory.comp_whiskerRight φ, Category.assoc]

end FusionFieldTheory

end
