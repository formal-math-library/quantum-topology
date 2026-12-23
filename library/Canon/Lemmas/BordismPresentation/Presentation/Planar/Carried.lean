/-
Cells between maps of modules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SlideLoop
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorZigzag
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder

/-!
# Cells carried by actions

An object `X` with a 1-cell `μ : Z ⊗ X → X` is acted on by `Z`, and a 1-cell `P` between such
objects with an isomorphism `(1 ⊗ P) ≫ μ ≅ μ ≫ P` is a map of them.  A cell between two maps is
carried when tensoring it with `Z` agrees with whiskering it by `μ`.  Carried cells are closed
under composition, inverses and whiskering by maps, and contain the coherence cells.  For a
product `m` and its two-sided adjoint `d`, which are maps by an associator and by a seam, the
four cells of the adjunctions are carried.

## Main definitions

* `BordismPresentation.Planar.carryId`, `carryComp`: identities and composites of maps.
* `BordismPresentation.Planar.Carries`: a cell between maps is carried.

## Main results

* `BordismPresentation.Planar.Carries.comp`, `Carries.inv`, `Carries.whiskerLeft`,
  `Carries.whiskerRight`.
* `BordismPresentation.Planar.carries_eta`, `carries_etaDagger`, `carries_epsilon`,
  `carries_epsilonDagger`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {Z X Y W V : B}
  {μX : S.tensorObj Z X ⟶ X} {μY : S.tensorObj Z Y ⟶ Y} {μW : S.tensorObj Z W ⟶ W}
  {μV : S.tensorObj Z V ⟶ V}

variable (μX) in
/-- An identity is a map. -/
def carryId : S.tensorHom (𝟙 Z) (𝟙 X) ≫ μX ≅ μX ≫ 𝟙 X :=
  whiskerRightIso (S.tensorIdIso Z X) μX ≪≫ λ_ μX ≪≫ (ρ_ μX).symm

/-- A composite of maps is a map. -/
def carryComp {P : X ⟶ Y} {Q : Y ⟶ W} (i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P)
    (j : S.tensorHom (𝟙 Z) Q ≫ μW ≅ μY ≫ Q) :
    S.tensorHom (𝟙 Z) (P ≫ Q) ≫ μW ≅ μX ≫ P ≫ Q :=
  whiskerRightIso (S.tensorCompLeft Z P Q) μW ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ j ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso i Q ≪≫ α_ _ _ _

/-- A cell between two maps is carried by the actions. -/
def Carries {P P' : X ⟶ Y} (i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P)
    (j : S.tensorHom (𝟙 Z) P' ≫ μY ≅ μX ≫ P') (x : P ⟶ P') : Prop :=
  tensorMap₂ S.tensor (𝟙 (𝟙 Z)) x ▷ μY ≫ j.hom = i.hom ≫ μX ◁ x

section Closure

variable {P P' P'' : X ⟶ Y} {i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P}
  {i' : S.tensorHom (𝟙 Z) P' ≫ μY ≅ μX ≫ P'} {i'' : S.tensorHom (𝟙 Z) P'' ≫ μY ≅ μX ≫ P''}

/-- A composite of carried cells is carried. -/
theorem Carries.comp {x : P ⟶ P'} {y : P' ⟶ P''} (hx : Carries i i' x) (hy : Carries i' i'' y) :
    Carries i i'' (x ≫ y) := by
  unfold Carries at hx hy ⊢
  rw [show tensorMap₂ S.tensor (𝟙 (𝟙 Z)) (x ≫ y) =
      tensorMap₂ S.tensor (𝟙 (𝟙 Z)) x ≫ tensorMap₂ S.tensor (𝟙 (𝟙 Z)) y by
    rw [← tensorMap₂_comp, Category.id_comp]]
  rw [comp_whiskerRight, Category.assoc, hy, reassoc_of% hx, whiskerLeft_comp]

/-- The inverse of a carried isomorphism is carried. -/
theorem Carries.inv {x : P ≅ P'} (hx : Carries i i' x.hom) : Carries i' i x.inv := by
  unfold Carries at hx ⊢
  rw [← cancel_mono (μX ◁ x.hom), Category.assoc, ← hx, ← reassoc_of% comp_whiskerRight,
    ← tensorMap₂_comp]
  simp

/-- A carried cell whiskered on the left by a map is carried. -/
theorem Carries.whiskerLeft {R : W ⟶ X} (r : S.tensorHom (𝟙 Z) R ≫ μX ≅ μW ≫ R) {x : P ⟶ P'}
    (hx : Carries i i' x) : Carries (carryComp r i) (carryComp r i') (R ◁ x) := by
  unfold Carries at hx ⊢
  simp only [carryComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  calc _ = (S.tensorCompLeft Z R P).hom ▷ μY ≫ (α_ _ _ _).hom ≫
        S.tensorHom (𝟙 Z) R ◁ (tensorMap₂ S.tensor (𝟙 (𝟙 Z)) x ▷ μY ≫ i'.hom) ≫
          (α_ _ _ _).inv ≫ r.hom ▷ P' ≫ (α_ _ _ _).hom := by
        rw [tensorMap₂_whiskerLeft_right]
        simp [← comp_whiskerRight_assoc]
    _ = (S.tensorCompLeft Z R P).hom ▷ μY ≫ (α_ _ _ _).hom ≫ S.tensorHom (𝟙 Z) R ◁ i.hom ≫
          (α_ _ _ _).inv ≫ ((S.tensorHom (𝟙 Z) R ≫ μX) ◁ x ≫ r.hom ▷ P') ≫ (α_ _ _ _).hom := by
        rw [hx]; simp
    _ = _ := by rw [whisker_exchange]; simp

/-- A carried cell whiskered on the right by a map is carried. -/
theorem Carries.whiskerRight {x : P ⟶ P'} (hx : Carries i i' x) {R : Y ⟶ W}
    (r : S.tensorHom (𝟙 Z) R ≫ μW ≅ μY ≫ R) :
    Carries (carryComp i r) (carryComp i' r) (x ▷ R) := by
  unfold Carries at hx ⊢
  simp only [carryComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  calc _ = (S.tensorCompLeft Z P R).hom ▷ μW ≫ (α_ _ _ _).hom ≫
        (tensorMap₂ S.tensor (𝟙 (𝟙 Z)) x ▷ (S.tensorHom (𝟙 Z) R ≫ μW) ≫
          S.tensorHom (𝟙 Z) P' ◁ r.hom) ≫
          (α_ _ _ _).inv ≫ i'.hom ▷ R ≫ (α_ _ _ _).hom := by
        rw [tensorMap₂_whiskerRight_right]
        simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
        simp
    _ = (S.tensorCompLeft Z P R).hom ▷ μW ≫ (α_ _ _ _).hom ≫ S.tensorHom (𝟙 Z) P ◁ r.hom ≫
          (α_ _ _ _).inv ≫ (tensorMap₂ S.tensor (𝟙 (𝟙 Z)) x ▷ μY ≫ i'.hom) ▷ R ≫
            (α_ _ _ _).hom := by
        rw [← whisker_exchange]; simp
    _ = _ := by rw [hx]; simp

end Closure

/-- A left unitor is carried. -/
theorem carries_leftUnitor {P : X ⟶ Y} (i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P) :
    Carries (carryComp (carryId μX) i) i (λ_ P).hom := by
  unfold Carries
  rw [tensorMap₂_leftUnitor_right]
  simp only [carryComp, carryId, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc, comp_whiskerRight]
  congr 1
  calc _ = 𝟙 _ ⊗≫ ((S.tensorIdIso Z X).hom ▷ (S.tensorHom (𝟙 Z) P ≫ μY) ≫
        𝟙 (S.tensorObj Z X) ◁ i.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An associator is carried. -/
theorem carries_associator {P : X ⟶ Y} {Q : Y ⟶ W} {R : W ⟶ V}
    (i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P) (j : S.tensorHom (𝟙 Z) Q ≫ μW ≅ μY ≫ Q)
    (k : S.tensorHom (𝟙 Z) R ≫ μV ≅ μW ≫ R) :
    Carries (carryComp (carryComp i j) k) (carryComp i (carryComp j k)) (α_ P Q R).hom := by
  unfold Carries
  rw [tensorMap₂_associator_right]
  simp only [carryComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [inv_hom_whiskerRight_assoc]
  congr 1
  calc _ = 𝟙 _ ⊗≫ (S.tensorCompLeft Z P Q).hom ▷ (S.tensorHom (𝟙 Z) R ≫ μV) ⊗≫
        S.tensorHom (𝟙 Z) P ◁
          (((S.tensorCompLeft Z Q R).inv ≫ (S.tensorCompLeft Z Q R).hom) ▷ μV) ⊗≫
        (S.tensorHom (𝟙 Z) P ≫ S.tensorHom (𝟙 Z) Q) ◁ k.hom ⊗≫
          S.tensorHom (𝟙 Z) P ◁ j.hom ▷ R ⊗≫ i.hom ▷ (Q ≫ R) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((S.tensorCompLeft Z P Q).hom ▷ (S.tensorHom (𝟙 Z) R ≫ μV) ≫
        (S.tensorHom (𝟙 Z) P ≫ S.tensorHom (𝟙 Z) Q) ◁ k.hom) ⊗≫
          S.tensorHom (𝟙 Z) P ◁ j.hom ▷ R ⊗≫ i.hom ▷ (Q ≫ R) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A right unitor is carried. -/
theorem carries_rightUnitor {P : X ⟶ Y} (i : S.tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P) :
    Carries (carryComp i (carryId μY)) i (ρ_ P).hom := by
  unfold Carries
  rw [tensorMap₂_rightUnitor_right]
  simp only [carryComp, carryId, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  congr 1
  bicategory

section Adjoints

variable {s : B} {a₁ : S.tensorObj Z (S.tensorObj Z X) ⟶ s} {mr : s ⟶ S.tensorObj Z X}
  (m : S.tensorObj Z X ⟶ X) (d : X ⟶ S.tensorObj Z X)
  (α : S.tensorHom (𝟙 Z) m ≫ m ≅ a₁ ≫ mr ≫ m)
  (φ : S.tensorHom (𝟙 Z) d ≫ a₁ ≫ mr ≅ m ≫ d)
  (η : 𝟙 (S.tensorObj Z X) ⟶ m ≫ d) (ε : d ≫ m ⟶ 𝟙 X)
  (εd : 𝟙 X ⟶ d ≫ m) (ηd : m ≫ d ⟶ 𝟙 (S.tensorObj Z X))

/-- The product, as a map by an associator. -/
abbrev mulMap : S.tensorHom (𝟙 Z) m ≫ m ≅ (a₁ ≫ mr) ≫ m := α ≪≫ (α_ _ _ _).symm

variable {m d}

/-- **The unit of `m ⊣ d` is carried.** -/
theorem carries_eta (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (h' : rightZigzag η ε = (ρ_ d).hom ≫ (λ_ d).inv)
    (hφ : φ.hom = closeSeam η (S.leftTensorCounit Z ε) α.inv) :
    Carries (carryId (a₁ ≫ mr)) (carryComp (mulMap m α) φ) η := by
  have hz := leftZigzag_leftTensor S (Adjunction.mk η ε h h') Z
  have hu : tensorMap₂ S.tensor (𝟙 (𝟙 Z)) η ≫ (S.tensorCompLeft Z m d).hom =
      (S.tensorIdIso Z (S.tensorObj Z X)).hom ≫ S.leftTensorUnit Z η := by
    simp [TensorAssociator.leftTensorUnit]
  unfold Carries
  simp only [carryComp, carryId, mulMap, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hu, hφ]
  generalize S.leftTensorUnit Z η = u at hz
  generalize S.leftTensorCounit Z ε = c at hz
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  calc _ = 𝟙 _ ⊗≫ (u ▷ ((a₁ ≫ mr) ≫ 𝟙 (S.tensorObj Z X)) ≫
        (S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ ((a₁ ≫ mr) ◁ η)) ⊗≫
          (S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ α.inv ▷ d ⊗≫
            S.tensorHom (𝟙 Z) m ◁ c ▷ (m ≫ d) ⊗≫ α.hom ▷ d ⊗≫ 𝟙 _ := by
        simp only [closeSeam]; bicategory
    _ = 𝟙 _ ⊗≫ (a₁ ≫ mr) ◁ η ⊗≫ (u ▷ ((a₁ ≫ mr ≫ m) ≫ d) ≫
          (S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ (α.inv ▷ d)) ⊗≫
            S.tensorHom (𝟙 Z) m ◁ c ▷ (m ≫ d) ⊗≫ α.hom ▷ d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (a₁ ≫ mr) ◁ η ⊗≫ α.inv ▷ d ⊗≫ leftZigzag u c ▷ (m ≫ d) ⊗≫
          α.hom ▷ d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ (a₁ ≫ mr) ◁ η ⊗≫ (α.inv ≫ α.hom) ▷ d ⊗≫ 𝟙 _ := by rw [hz]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **The counit of `d ⊣ m` is carried.** -/
theorem carries_etaDagger (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (hd' : leftZigzag εd ηd = (λ_ d).hom ≫ (ρ_ d).inv)
    (hφ : φ.inv = openSeam ηd (S.leftTensorUnit Z εd) α.hom) :
    Carries (carryComp (mulMap m α) φ) (carryId (a₁ ≫ mr)) ηd := by
  have hz := rightZigzag_leftTensor S (Adjunction.mk εd ηd hd' hd) Z
  have hc : tensorMap₂ S.tensor (𝟙 (𝟙 Z)) ηd ≫ (S.tensorIdIso Z (S.tensorObj Z X)).hom =
      (S.tensorCompLeft Z m d).hom ≫ S.leftTensorCounit Z ηd := by
    simp [TensorAssociator.leftTensorCounit]
  unfold Carries
  simp only [carryComp, carryId, mulMap, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hc]
  generalize S.leftTensorUnit Z εd = u at hz hφ
  generalize S.leftTensorCounit Z ηd = c at hz
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  have key : 𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ S.tensorHom (𝟙 Z) m ◁ φ.inv ⊗≫
      c ▷ (a₁ ≫ mr) ⊗≫ 𝟙 (a₁ ≫ mr) =
      𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ α.hom ▷ d ⊗≫ (a₁ ≫ mr) ◁ ηd ⊗≫ 𝟙 (a₁ ≫ mr) := by
    calc _ = 𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ S.tensorHom (𝟙 Z) m ◁ u ▷ (m ≫ d) ⊗≫
          (S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ α.hom ▷ d ⊗≫
            ((S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ ((a₁ ≫ mr) ◁ ηd) ≫
              c ▷ ((a₁ ≫ mr) ≫ 𝟙 (S.tensorObj Z X))) ⊗≫ 𝟙 (a₁ ≫ mr) := by
          rw [hφ]; simp only [openSeam]; bicategory
      _ = 𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ S.tensorHom (𝟙 Z) m ◁ u ▷ (m ≫ d) ⊗≫
          ((S.tensorHom (𝟙 Z) m ≫ S.tensorHom (𝟙 Z) d) ◁ (α.hom ▷ d) ≫
            c ▷ ((a₁ ≫ mr ≫ m) ≫ d)) ⊗≫ (a₁ ≫ mr) ◁ ηd ⊗≫ 𝟙 (a₁ ≫ mr) := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ rightZigzag u c ▷ (m ≫ d) ⊗≫
          α.hom ▷ d ⊗≫ (a₁ ≫ mr) ◁ ηd ⊗≫ 𝟙 (a₁ ≫ mr) := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = _ := by rw [hz]; bicategory
  calc _ = 𝟙 _ ⊗≫ S.tensorHom (𝟙 Z) m ◁ (φ.hom ≫ φ.inv) ⊗≫ c ▷ (a₁ ≫ mr) ⊗≫
        𝟙 (a₁ ≫ mr) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ S.tensorHom (𝟙 Z) m ◁ φ.hom ⊗≫
        (𝟙 (S.tensorHom (𝟙 Z) m ≫ m ≫ d) ⊗≫ S.tensorHom (𝟙 Z) m ◁ φ.inv ⊗≫
          c ▷ (a₁ ≫ mr) ⊗≫ 𝟙 (a₁ ≫ mr)) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [key]; bicategory

/-- **The counit of `m ⊣ d` is carried.** -/
theorem carries_epsilon (h : leftZigzag η ε = (λ_ m).hom ≫ (ρ_ m).inv)
    (hφ : φ.hom = closeSeam η (S.leftTensorCounit Z ε) α.inv) :
    Carries (carryComp φ (mulMap m α)) (carryId m) ε := by
  have hc : tensorMap₂ S.tensor (𝟙 (𝟙 Z)) ε ≫ (S.tensorIdIso Z X).hom =
      (S.tensorCompLeft Z d m).hom ≫ S.leftTensorCounit Z ε := by
    simp [TensorAssociator.leftTensorCounit]
  unfold Carries
  simp only [carryComp, carryId, mulMap, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hc, hφ]
  generalize S.leftTensorCounit Z ε = c
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  calc _ = 𝟙 _ ⊗≫ S.tensorHom (𝟙 Z) d ◁ (α.hom ≫ α.inv) ⊗≫ c ▷ m ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ S.tensorHom (𝟙 Z) d ◁ α.hom ⊗≫
        (𝟙 ((S.tensorHom (𝟙 Z) d ≫ a₁ ≫ mr) ≫ m) ⊗≫ closeSeam η c α.inv ▷ m ⊗≫
          m ◁ ε ⊗≫ 𝟙 m) ⊗≫ 𝟙 _ := by
        rw [closeSeam_whiskerRight η ε h]; bicategory
    _ = _ := by bicategory

/-- **The unit of `d ⊣ m` is carried.** -/
theorem carries_epsilonDagger (hd : rightZigzag εd ηd = (ρ_ m).hom ≫ (λ_ m).inv)
    (hφ : φ.inv = openSeam ηd (S.leftTensorUnit Z εd) α.hom) :
    Carries (carryId m) (carryComp φ (mulMap m α)) εd := by
  have hu : tensorMap₂ S.tensor (𝟙 (𝟙 Z)) εd ≫ (S.tensorCompLeft Z d m).hom =
      (S.tensorIdIso Z X).hom ≫ S.leftTensorUnit Z εd := by
    simp [TensorAssociator.leftTensorUnit]
  unfold Carries
  simp only [carryComp, carryId, mulMap, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hu]
  generalize S.leftTensorUnit Z εd = u at hφ
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  calc _ = 𝟙 (𝟙 (S.tensorObj Z X) ≫ m) ⊗≫ (𝟙 m ⊗≫ u ▷ m ⊗≫ S.tensorHom (𝟙 Z) d ◁ α.hom ⊗≫
        𝟙 ((S.tensorHom (𝟙 Z) d ≫ a₁ ≫ mr) ≫ m)) ⊗≫ φ.hom ▷ m ⊗≫
          𝟙 (m ≫ d ≫ m) := by bicategory
    _ = 𝟙 (𝟙 (S.tensorObj Z X) ≫ m) ⊗≫ m ◁ εd ⊗≫ (φ.inv ≫ φ.hom) ▷ m ⊗≫ 𝟙 (m ≫ d ≫ m) := by
        rw [← openSeam_whiskerRight εd ηd hd, ← hφ]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Adjoints

end BordismPresentation.Planar
