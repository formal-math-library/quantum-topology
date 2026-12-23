/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.CrossedFunctor

/-!
# Functors that keep the crossed braidings

Let `F` be a monoidal functor between braided `G`-crossed categories with isomorphisms
`F T_g ≅ T'_g F` that carry the crossed braidings to each other.  The braidings determine these
isomorphisms, so they are monoidal and compatible with the actions.

## Main results

* `FieldTheoryResults.SurgeryHQFT.isMonoidal_of_tensor`: an isomorphism of monoidal functors that respects
  tensor products respects the unit.
* `FieldTheoryResults.SurgeryHQFT.IsCrossedFunctor.of_braiding`: such a functor is one of crossed categories.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- An isomorphism of monoidal functors that respects tensor products respects the unit. -/
theorem isMonoidal_of_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
    [Category.{v'} D] [MonoidalCategory D] {A B : C ⥤ D} [A.Monoidal] [B.Monoidal] (θ : A ≅ B)
    (h : ∀ X Y, μ A X Y ≫ θ.hom.app (X ⊗ Y) = (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ B X Y) :
    NatTrans.IsMonoidal θ.hom where
  unit := by
    have h₁ := Functor.LaxMonoidal.left_unitality A (𝟙_ C)
    have h₂ := Functor.LaxMonoidal.left_unitality B (𝟙_ C)
    have h₃ : (ε A ≫ θ.hom.app (𝟙_ C)) ▷ A.obj (𝟙_ C) ≫ B.obj (𝟙_ C) ◁ θ.hom.app (𝟙_ C) =
        ε B ▷ A.obj (𝟙_ C) ≫ B.obj (𝟙_ C) ◁ θ.hom.app (𝟙_ C) := by
      rw [← cancel_mono (μ B (𝟙_ C) (𝟙_ C) ≫ B.map (λ_ (𝟙_ C)).hom)]
      calc
        _ = ε A ▷ A.obj (𝟙_ C) ≫ ((θ.hom.app (𝟙_ C) ⊗ₘ θ.hom.app (𝟙_ C)) ≫ μ B _ _) ≫
            B.map (λ_ (𝟙_ C)).hom := by
          simp [MonoidalCategory.tensorHom_def]
        _ = (λ_ (A.obj (𝟙_ C))).hom ≫ θ.hom.app (𝟙_ C) := by
          rw [← h, h₁]
          simp
        _ = _ := by
          rw [← leftUnitor_naturality, h₂, whisker_exchange_assoc]
          simp
    have h₄ := (cancel_mono _).1 h₃
    have : IsIso (ε A) := inferInstance
    have h₅ : (ε A ≫ θ.hom.app (𝟙_ C)) ▷ 𝟙_ D = ε B ▷ 𝟙_ D := by
      rw [← cancel_mono (B.obj (𝟙_ C) ◁ ε A), ← whisker_exchange, h₄, ← whisker_exchange]
    exact (whiskerRight_iff _ _).1 h₅
  tensor := h

section Braiding

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} {F : C ⥤ D} [F.Monoidal]

variable (S F) in
/-- The image of the crossed braiding under a monoidal functor. -/
def mapBraiding (g : G) {X : C} (hX : S.grading.component g X) (Y : C) :
    F.obj X ⊗ F.obj Y ≅ F.obj ((S.action.F g).obj Y) ⊗ F.obj X :=
  Functor.Monoidal.μIso F X Y ≪≫ F.mapIso (S.braiding g X hX Y) ≪≫
    (Functor.Monoidal.μIso F _ X).symm

omit [Preadditive D] [Linear k D] in
/-- The image of the crossed braiding with a tensor product in the second argument. -/
theorem mapBraiding_forward (g : G) {X : C} (hX : S.grading.component g X) (Y Z : C) :
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫
        (mapBraiding S F g hX (Y ⊗ Z)).hom ≫ (F.map (δ (S.action.F g) Y Z) ≫ δ F _ _) ▷ F.obj X ≫
          (α_ _ _ _).hom =
      (mapBraiding S F g hX Y).hom ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj ((S.action.F g).obj Y) ◁ (mapBraiding S F g hX Z).hom := by
  have h := congrArg F.map (S.hexagon_forward g X hX Y Z)
  simp only [Functor.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
  have h' := congrArg (fun t => μ F X Y ▷ F.obj Z ≫ t ≫ δ F _ _ ≫ F.obj _ ◁ δ F _ _)
    ((cancel_epi (δ F (X ⊗ Y) Z)).1 h)
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] at h'
  simpa [mapBraiding] using h'

omit [Preadditive D] [Linear k D] in
/-- The image of the crossed braiding with a tensor product in the first argument. -/
theorem mapBraiding_reverse (g h : G) {X Y : C} (hX : S.grading.component g X)
    (hY : S.grading.component h Y) (Z : C) :
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z ≫
        (mapBraiding S F (g * h) (S.grading.tensor_mem hX hY) Z).hom ≫
          F.map ((S.action.γ g h).inv.app Z) ▷ F.obj (X ⊗ Y) ≫
            F.obj ((S.action.F g).obj ((S.action.F h).obj Z)) ◁ δ F X Y ≫ (α_ _ _ _).inv =
      F.obj X ◁ (mapBraiding S F h hY Z).hom ≫ (α_ _ _ _).inv ≫
        (mapBraiding S F g hX ((S.action.F h).obj Z)).hom ▷ F.obj Y := by
  have e := congrArg F.map (S.hexagon_reverse g h X Y hX hY Z)
  simp only [Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, Category.assoc,
    Functor.Monoidal.μ_δ_assoc] at e
  have e' := congrArg (fun t => F.obj X ◁ μ F Y Z ≫ t ≫ δ F _ _ ≫ δ F _ _ ▷ F.obj _)
    ((cancel_epi (δ F X (Y ⊗ Z))).1 e)
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] at e'
  simpa [mapBraiding] using e'

variable {θ : ∀ g, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g}

/-- **A functor that keeps the crossed braidings is one of crossed categories**, when every degree
has an object with whose image one can tensor faithfully. -/
theorem IsCrossedFunctor.of_braiding
    (hdeg : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X))
    (hbr : ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
      (mapBraiding S F g hX Y).hom ≫ (θ g).hom.app Y ▷ F.obj X =
        (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y)).hom)
    (hf : ∀ g, ∃ X, S.grading.component g X ∧
      ∀ {P Q : D} (f f' : P ⟶ Q), f ▷ F.obj X = f' ▷ F.obj X → f = f') :
    IsCrossedFunctor S S' F θ where
  component := hdeg
  isMonoidal g := by
    obtain ⟨X, hX, hf⟩ := hf g
    refine isMonoidal_of_tensor (θ g) fun Y Z => ?_
    have key : (θ g).hom.app (Y ⊗ Z) ≫ (S'.action.F g).map (δ F Y Z) ≫ δ (S'.action.F g) _ _ =
        (F.map (δ (S.action.F g) Y Z) ≫ δ F _ _) ≫ ((θ g).hom.app Y ⊗ₘ (θ g).hom.app Z) := by
      have h₁ := mapBraiding_forward (F := F) g hX Y Z
      have h₂ := S'.hexagon_forward g (F.obj X) (hdeg g X hX) (F.obj Y) (F.obj Z)
      have h₃ := S'.braiding_naturality_right g (F.obj X) (hdeg g X hX) (δ F Y Z)
      refine hf _ _ ((cancel_epi ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫
        (mapBraiding S F g hX (Y ⊗ Z)).hom)).1 ((cancel_mono (α_ _ _ _).hom).1 ?_))
      have e₁ := hbr g X hX (Y ⊗ Z)
      have e₂ := hbr g X hX Y
      have e₃ := hbr g X hX Z
      have hL : ∀ {Q} (q : _ ⟶ Q), (mapBraiding S F g hX (Y ⊗ Z)).hom ≫
          ((θ g).hom.app (Y ⊗ Z) ≫ (S'.action.F g).map (δ F Y Z) ≫ δ (S'.action.F g) _ _) ▷
            F.obj X ≫ q = F.obj X ◁ δ F Y Z ≫
              (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y ⊗ F.obj Z)).hom ≫
                δ (S'.action.F g) _ _ ▷ F.obj X ≫ q := fun q => by
        rw [comp_whiskerRight_assoc, reassoc_of% e₁, comp_whiskerRight_assoc, reassoc_of% h₃]
      have hR : (mapBraiding S F g hX Y).hom ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
          F.obj ((S.action.F g).obj Y) ◁ (mapBraiding S F g hX Z).hom ≫ (α_ _ _ _).inv ≫
            ((θ g).hom.app Y ⊗ₘ (θ g).hom.app Z) ▷ F.obj X ≫ (α_ _ _ _).hom =
          (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y)).hom ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
            (S'.action.F g).obj (F.obj Y) ◁
              (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Z)).hom := by
        have key : ∀ {P Y Z A B A' B' : D} (a : P ⊗ Y ⟶ A ⊗ P) (b : P ⊗ Z ⟶ B ⊗ P) (u : A ⟶ A')
            (v : B ⟶ B'), a ▷ Z ≫ (α_ A P Z).hom ≫ A ◁ b ≫ (α_ A B P).inv ≫ (u ⊗ₘ v) ▷ P ≫
              (α_ A' B' P).hom = (a ≫ u ▷ P) ▷ Z ≫ (α_ A' P Z).hom ≫ A' ◁ (b ≫ v ▷ P) := by
          intro P Y Z A B A' B' a b u v
          have h := whisker_exchange u b
          rw [MonoidalCategory.tensorHom_def]
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [associator_naturality_left_assoc, ← reassoc_of% h]
          simp
        rw [← e₂, ← e₃]
        exact key _ _ _ _
      calc
        _ = (α_ _ _ _).hom ≫ F.obj X ◁ (μ F Y Z ≫ δ F Y Z) ≫
              (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y ⊗ F.obj Z)).hom ≫
                δ (S'.action.F g) _ _ ▷ F.obj X ≫ (α_ _ _ _).hom := by
          simp only [Category.assoc, hL, MonoidalCategory.whiskerLeft_comp]
        _ = _ := by
          rw [Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp, h₂, ← hR,
            ← reassoc_of% h₁, Iso.hom_inv_id_assoc, comp_whiskerRight _ (_ ⊗ₘ _)]
          simp only [Category.assoc]
          rfl
    have h := congrArg (fun t => (μ F _ _ ≫ F.map (μ (S.action.F g) Y Z)) ≫ t ≫
      μ (S'.action.F g) _ _ ≫ (S'.action.F g).map (μ F Y Z)) key
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp,
      Functor.Monoidal.δ_μ, ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc] at h
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)).trans h)
  map_γ g h Z := by
    obtain ⟨X, hX, fX⟩ := hf g
    obtain ⟨Y, hY, fY⟩ := hf h
    have hXY := S.grading.tensor_mem hX hY
    have faith : ∀ {P Q : D} (f f' : P ⟶ Q), f ▷ F.obj (X ⊗ Y) = f' ▷ F.obj (X ⊗ Y) → f = f' := by
      intro P Q f f' e
      refine fX _ _ (fY _ _ ((cancel_epi (α_ P (F.obj X) (F.obj Y)).inv).1
        ((cancel_mono (α_ Q (F.obj X) (F.obj Y)).hom).1 ?_)))
      simp only [Category.assoc, ← whiskerRight_tensor]
      rw [← cancel_mono (Q ◁ μ F X Y), ← whisker_exchange, ← whisker_exchange, e]
    have h₁ := mapBraiding_reverse (F := F) g h hX hY Z
    have h₂ := S'.hexagon_reverse g h (F.obj X) (F.obj Y) (hdeg g X hX) (hdeg h Y hY) (F.obj Z)
    have h₃ := S'.braiding_naturality_left (g * h)
      (S'.grading.tensor_mem (hdeg g X hX) (hdeg h Y hY)) (hdeg _ _ hXY) (μ F X Y) (F.obj Z)
    have h₄ := S'.braiding_naturality_right g (F.obj X) (hdeg g X hX) ((θ h).hom.app Z)
    have e₁ := hbr (g * h) (X ⊗ Y) hXY Z
    have e₂ := hbr h Y hY Z
    have e₃ := hbr g X hX ((S.action.F h).obj Z)
    have key : (θ (g * h)).hom.app Z ≫ (S'.action.γ g h).inv.app (F.obj Z) =
        F.map ((S.action.γ g h).inv.app Z) ≫ (θ g).hom.app ((S.action.F h).obj Z) ≫
          (S'.action.F g).map ((θ h).hom.app Z) := by
      refine faith _ _ ((cancel_epi ((α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z ≫
        (mapBraiding S F (g * h) hXY Z).hom)).1 ((cancel_mono (_ ◁ δ F X Y ≫
          (α_ _ _ _).inv)).1 ?_))
      calc
        _ = (α_ _ _ _).inv ≫ μ F X Y ▷ F.obj Z ≫ (S'.braiding (g * h) _ (hdeg _ _ hXY) _).hom ≫
              _ ◁ δ F X Y ≫ (S'.action.γ g h).inv.app (F.obj Z) ▷ (F.obj X ⊗ F.obj Y) ≫
                (α_ _ _ _).inv := by
          rw [← e₁]
          simp only [Category.assoc, comp_whiskerRight]
          rw [whisker_exchange_assoc]
        _ = F.obj X ◁ (S'.braiding h (F.obj Y) (hdeg h Y hY) (F.obj Z)).hom ≫ (α_ _ _ _).inv ≫
              (S'.braiding g (F.obj X) (hdeg g X hX) _).hom ▷ F.obj Y := by
          rw [reassoc_of% h₃, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
          exact h₂
        _ = F.obj X ◁ (mapBraiding S F h hY Z).hom ≫ (α_ _ _ _).inv ≫
              (mapBraiding S F g hX ((S.action.F h).obj Z)).hom ▷ F.obj Y ≫
                ((θ g).hom.app ((S.action.F h).obj Z) ≫ (S'.action.F g).map ((θ h).hom.app Z)) ▷
                  F.obj X ▷ F.obj Y := by
          have key : ∀ {P Q A B B' E E' : D} (c : Q ⊗ A ⟶ B ⊗ Q) (t : B ⟶ B')
              (c' : P ⊗ B' ⟶ E' ⊗ P) (d : P ⊗ B ⟶ E ⊗ P) (s : E ⟶ E'),
              P ◁ t ≫ c' = d ≫ s ▷ P → P ◁ (c ≫ t ▷ Q) ≫ (α_ P B' Q).inv ≫ c' ▷ Q =
                P ◁ c ≫ (α_ P B Q).inv ≫ d ▷ Q ≫ s ▷ P ▷ Q := by
            intro P Q A B B' E E' c t c' d s h
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
              associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h, comp_whiskerRight]
          refine (congrArg (fun t => F.obj X ◁ t ≫ _) e₂.symm).trans (key _ _ _ _ _ (h₄.trans ?_))
          exact (congrArg (· ≫ _) e₃.symm).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _).symm))
        _ = _ := by
          have key : ∀ {E E' : D} (q : E ⟶ E'), E ◁ δ F X Y ≫ (α_ _ _ _).inv ≫
              q ▷ F.obj X ▷ F.obj Y = q ▷ F.obj (X ⊗ Y) ≫ E' ◁ δ F X Y ≫ (α_ _ _ _).inv := by
            intro E E' q
            rw [← associator_inv_naturality_left, whisker_exchange_assoc]
          rw [← reassoc_of% h₁, comp_whiskerRight (F.map _)]
          simp only [Category.assoc]
          exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (key _))))
    have h := congrArg (fun t => F.map ((S.action.γ g h).hom.app Z) ≫ t ≫
      (S'.action.γ g h).hom.app (F.obj Z)) key
    simp only [Category.assoc, Iso.inv_hom_id_app, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  map_braiding g X hX Y := by
    rw [← hbr g X hX Y]
    simp [mapBraiding]

end Braiding

end FieldTheoryResults.SurgeryHQFT

end
