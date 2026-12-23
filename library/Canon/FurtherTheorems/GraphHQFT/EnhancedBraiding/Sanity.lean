import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding
import Canon.TensorCat.GCentre.Construction.Sanity

/-!
# Tests for the enhanced braiding

* Followed by the universal cone of any object `V` the enhanced braiding is `Γ`
  (`enhancedBraiding_cone`), so it does not depend on the cones chosen in its definition.
* It distributes over the tensor products of the centre (`enhancedBraiding_tensor`) and of the
  category (`enhancedBraiding_tensor_right`), it is natural in both variables
  (`enhancedBraiding_natural`) and canonical for the unit object (`enhancedBraiding_unit`).
* It induces the braiding of the centre (`enhancedBraiding_braiding`), and in degree one it is the
  half-braiding (`enhancedBraiding_degree_one`).
* For permutations of three points it exists where `A ⊗ X` and `X ⊗ A` are not isomorphic
  (`exists_enhancedBraiding_vecG`).
-/

noncomputable section

universe w w' v u

namespace DefectTQFT.EnhancedBraidingSanity

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S)

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- An identity between natural morphisms passes to retracts. -/
private theorem eq_of_retract {A P Q X B : C} {ι : X ⟶ B} {π : B ⟶ X} (hι : ι ≫ π = 𝟙 X)
    {x : A ⊗ X ⟶ X ⊗ Q} {x' : A ⊗ B ⟶ B ⊗ Q} {y : A ⊗ X ⟶ X ⊗ P} {y' : A ⊗ B ⟶ B ⊗ P} (c : Q ⟶ P)
    (hx : A ◁ ι ≫ x' = x ≫ ι ▷ Q) (hy : A ◁ ι ≫ y' = y ≫ ι ▷ P) (h : x' ≫ B ◁ c = y') :
    x ≫ X ◁ c = y := by
  have h' : (x ≫ X ◁ c) ≫ ι ▷ P = y ≫ ι ▷ P := by
    rw [← hy, ← h, reassoc_of% hx, Category.assoc, whisker_exchange]
  have h'' := congrArg (· ≫ π ▷ P) h'
  simpa only [Category.assoc, ← comp_whiskerRight, hι, id_whiskerRight, Category.comp_id] using h''

/-- The enhanced braiding followed by the cone of any object `V` is `Γ`, for all cones that induce
the braiding of the centre. -/
theorem enhancedBraiding_cone (hγ : γ.IsGFusion k)
    {L : ∀ g, GCentre.CrossingLimit γ g (S.action.F g⁻¹)}
    (hL : ∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : γ.component g B.1)
      (V : GCentre.DimensionedObject γ g) (A : γ.GCentre),
      GCentre.preBraiding V.2.1 hB' A ≫ B.1 ◁ ((L g).system V).proj A ≫
        B.1 ◁ (((L g).cone V).inv.app A).f ≫ (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
          ((S.action.invCompIso g).hom.app A).f ▷ B.1 = 𝟙 (A.1 ⊗ B.1))
    {g : G} (V : GCentre.DimensionedObject γ g) {X : C} (hX : γ.component g X) (A : γ.GCentre) :
    (hS.enhancedBraiding hX A).hom ≫ X ◁ (((L g).cone V).hom.app A).f =
      GCentre.preBraiding V.2.1 hX A ≫ X ◁ ((L g).system V).proj A := by
  obtain ⟨B, ι, π, hB, h⟩ := hγ.exists_retract hX
  have h₁ := hL g B ((hS.2.1 g B).2 hB) hB V A
  have h₂ := hS.enhancedBraiding_comp_braiding B ((hS.2.1 g B).2 hB) hB A
  rw [← Iso.eq_inv_comp, Category.comp_id] at h₂
  rw [h₂, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq_id] at h₁
  have c : (((L g).cone V).inv.app A).f ≫ (((L g).cone V).hom.app A).f = 𝟙 _ :=
    congrArg (fun m => m.f) (((L g).cone V).inv_hom_id_app A)
  have h₃ : (hS.enhancedBraiding hB A).hom ≫ B.1 ◁ (((L g).cone V).hom.app A).f =
      (((L g).system V).braiding hB A).hom := by
    rw [← h₁, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, c,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  exact eq_of_retract h _ (hS.enhancedBraiding_naturality_right hX hB ι A)
    (((L g).system V).braiding_naturality_right hX hB ι A) h₃

/-- The enhanced braiding is natural in both variables. -/
theorem enhancedBraiding_natural {g : G} {X Y : C} (hX : γ.component g X) (hY : γ.component g Y)
    (f : X ⟶ Y) {A B : γ.GCentre} (m : A ⟶ B) :
    (m.f ⊗ₘ f) ≫ (hS.enhancedBraiding hY B).hom =
      (hS.enhancedBraiding hX A).hom ≫ (f ⊗ₘ ((S.action.F g⁻¹).map m).f) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
    hS.enhancedBraiding_naturality_right hX hY f B,
    reassoc_of% hS.enhancedBraiding_naturality_left hX m, whisker_exchange]

/-- On objects of the centre the enhanced braiding is inverse to the braiding of the centre, which
moves the first factor over. -/
theorem enhancedBraiding_braiding {g : G} (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : γ.component g B.1) (A : γ.GCentre) :
    (hS.enhancedBraiding hB' A).hom ≫ (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
      ((S.action.invCompIso g).hom.app A).f ▷ B.1 = 𝟙 (A.1 ⊗ B.1) :=
  hS.enhancedBraiding_comp_braiding B hB hB' A

/-- In degree one the enhanced braiding is the half-braiding, up to the isomorphism `φ₁ ≅ 1`. -/
theorem enhancedBraiding_degree_one [IsSpherical C] (hγ : γ.IsGFusion k) {X : C}
    (hX : γ.component 1 X) (A : γ.GCentre) : (hS.enhancedBraiding hX A).hom ≫
      X ◁ ((S.action.congrIso inv_one ≪≫ S.action.unitIso).hom.app A).f = (A.2.β X hX).hom := by
  have h := (hS.inverseBraiding_properties hγ).1 X hX ((S.action.F 1⁻¹).obj A)
  have h₁ := hS.inverseBraiding_comp hX A
  let j := (S.action.congrIso inv_one ≪≫ S.action.unitIso).hom.app A
  have h₂ : (S.action.invCompIso 1).hom.app A =
      S.action.unitIso.hom.app ((S.action.F 1⁻¹).obj A) ≫ j := by
    rw [S.action.unitIso_hom_app_F]
    simp [GroupAction.invCompIso, GroupAction.congrIso_hom_app, j]
  have h₃ : ((S.action.invCompIso 1).hom.app A).f =
    (S.action.unitIso.hom.app ((S.action.F 1⁻¹).obj A)).f ≫ j.f := congrArg (fun m => m.f) h₂
  rw [← Iso.eq_inv_comp, ← h₁, h₃, comp_whiskerRight, reassoc_of% h, Category.assoc,
    Iso.eq_inv_comp]
  exact (j.comm X hX).symm

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem aux_tensor {X P Q P' Q' R A B : C} {e : X ⊗ P ⟶ P' ⊗ X} {e' : X ⊗ Q ⟶ Q' ⊗ X}
    {e'' : X ⊗ P ⊗ Q ⟶ R ⊗ X} {d : R ⟶ P' ⊗ Q'}
    (h : (α_ X P Q).hom ≫ e'' ≫ d ▷ X ≫ (α_ P' Q' X).hom =
      e ▷ Q ≫ (α_ P' X Q).hom ≫ P' ◁ e') (i : P' ⟶ A) (j : Q' ⟶ B) :
    (α_ X P Q).inv ≫ (e ≫ i ▷ X) ▷ Q ≫ (α_ A X Q).hom ≫ A ◁ (e' ≫ j ▷ X) ≫ (α_ A B X).inv =
      e'' ≫ (d ≫ (i ⊗ₘ j)) ▷ X := by
  have h' : (α_ X P Q).inv ≫ e ▷ Q ≫ (α_ P' X Q).hom ≫ P' ◁ e' =
      e'' ≫ d ▷ X ≫ (α_ P' Q' X).hom := by
    rw [← h, Iso.inv_hom_id_assoc]
  calc
    _ = (α_ X P Q).inv ≫ e ▷ Q ≫ (α_ P' X Q).hom ≫ (i ▷ (X ⊗ Q) ≫ A ◁ e') ≫ A ◁ (j ▷ X) ≫
        (α_ A B X).inv := by monoidal
    _ = ((α_ X P Q).inv ≫ e ▷ Q ≫ (α_ P' X Q).hom ≫ P' ◁ e') ≫ i ▷ (Q' ⊗ X) ≫ A ◁ (j ▷ X) ≫
        (α_ A B X).inv := by
      rw [← whisker_exchange]
      simp only [Category.assoc]
    _ = _ := by
      rw [h', MonoidalCategory.tensorHom_def]
      monoidal

/-- The enhanced braiding distributes over the tensor product of the centre. -/
theorem enhancedBraiding_tensor [IsSpherical C] (hγ : γ.IsGFusion k) {g : G} {X : C}
    (hX : γ.component g X) (A B : γ.GCentre) : hS.enhancedBraiding hX (A ⊗ B) =
      α_ A.1 B.1 X ≪≫ whiskerLeftIso A.1 (hS.enhancedBraiding hX B) ≪≫ (α_ A.1 X _).symm ≪≫
        whiskerRightIso (hS.enhancedBraiding hX A) _ ≪≫ α_ X _ _ ≪≫
          whiskerLeftIso X ((Grading.GCentre.forget γ).mapIso
            (Functor.Monoidal.μIso (S.action.F g⁻¹) A B)) := by
  refine Iso.ext_inv ?_
  have h := aux_tensor ((hS.inverseBraiding_properties hγ).2.1 g X hX ((S.action.F g⁻¹).obj A)
    ((S.action.F g⁻¹).obj B)) ((S.action.invCompIso g).hom.app A).f
      ((S.action.invCompIso g).hom.app B).f
  rw [hS.inverseBraiding_comp, hS.inverseBraiding_comp] at h
  have h₁ : (S.action.invCompIso g).hom.app (A ⊗ B) = (S.action.F g).map (δ (S.action.F g⁻¹) A B) ≫
      δ (S.action.F g) _ _ ≫
        ((S.action.invCompIso g).hom.app A ⊗ₘ (S.action.invCompIso g).hom.app B) := by
    have := NatTrans.IsMonoidal.tensor (τ := (S.action.invCompIso g).hom) A B
    simp only [comp_μ, id_μ, Category.comp_id] at this
    rw [← this]
    simp [← Functor.map_comp_assoc]
  have h₂ : ((S.action.invCompIso g).hom.app (A ⊗ B)).f =
      ((S.action.F g).map (δ (S.action.F g⁻¹) A B)).f ≫ (δ (S.action.F g) _ _).f ≫
        (((S.action.invCompIso g).hom.app A).f ⊗ₘ ((S.action.invCompIso g).hom.app B).f) :=
    congrArg (fun m => m.f) h₁
  have n {M N : γ.GCentre} {Y : C} (f : N ⟶ M) (j : ((S.action.F g).obj M).1 ⟶ Y) :
      (hS.inverseBraiding hX N).hom ≫ (((S.action.F g).map f).f ≫ j) ▷ X =
        X ◁ f.f ≫ (hS.inverseBraiding hX M).hom ≫ j ▷ X := by
    rw [comp_whiskerRight, ← reassoc_of% hS.inverseBraiding_naturality_right]
  refine (hS.inverseBraiding_comp hX _).symm.trans (((congrArg (fun m => _ ≫ m ▷ X) h₂).trans
    (n _ _)).trans ((congrArg (_ ≫ ·) h.symm).trans ?_))
  simp only [Iso.trans_inv, Category.assoc]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem aux_unit {X W : C} (e : 𝟙_ C ⊗ X ≅ X ⊗ W) (j : W ≅ 𝟙_ C)
    (h : (λ_ (𝟙_ C)).hom ▷ X ≫ e.hom = (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ e.hom ≫
      (α_ (𝟙_ C) X W).inv ≫ e.hom ▷ W ≫ (α_ X W W).hom ≫ X ◁ (j.hom ▷ W ≫ (λ_ W).hom)) :
    e.hom ≫ X ◁ j.hom = (λ_ X).hom ≫ (ρ_ X).inv := by
  have h₁ : (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ e.hom ≫ (α_ (𝟙_ C) X W).inv ≫ (λ_ X).hom ▷ W =
      (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ e.hom ≫ (α_ (𝟙_ C) X W).inv ≫
        (e.hom ≫ X ◁ j.hom ≫ (ρ_ X).hom) ▷ W := by
    calc
      _ = (λ_ (𝟙_ C)).hom ▷ X ≫ e.hom := by
        rw [← leftUnitor_tensor_hom, leftUnitor_naturality]
        monoidal
      _ = _ := by
        rw [h]
        monoidal
  simp only [cancel_epi] at h₁
  have h₂ : (λ_ X).hom ▷ 𝟙_ C = (e.hom ≫ X ◁ j.hom ≫ (ρ_ X).hom) ▷ 𝟙_ C := by
    rw [← cancel_mono (X ◁ j.inv), ← whisker_exchange, ← whisker_exchange, h₁]
  simp only [whiskerRight_id, cancel_epi, cancel_mono] at h₂
  rw [h₂, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The enhanced braiding of the unit object is canonical. -/
theorem enhancedBraiding_unit [IsSpherical C] (hγ : γ.IsGFusion k) {g : G} {X : C}
    (hX : γ.component g X) : (hS.enhancedBraiding hX (𝟙_ γ.GCentre)).hom ≫
      X ◁ (η (S.action.F g⁻¹)).f = (λ_ X).hom ≫ (ρ_ X).inv := by
  refine aux_unit (hS.enhancedBraiding hX (𝟙_ _))
    ((Grading.GCentre.forget γ).mapIso (Functor.Monoidal.εIso (S.action.F g⁻¹)).symm) ?_
  have h₂ := hS.enhancedBraiding_naturality_left hX (λ_ (𝟙_ γ.GCentre)).hom
  have h₃ : μ (S.action.F g⁻¹) (𝟙_ γ.GCentre) (𝟙_ _) ≫
      (S.action.F g⁻¹).map (λ_ (𝟙_ γ.GCentre)).hom = η (S.action.F g⁻¹) ▷ _ ≫ (λ_ _).hom := by
    rw [Functor.LaxMonoidal.left_unitality]
    simp [← comp_whiskerRight_assoc]
  refine h₂.trans ((congrArg (fun i => i.hom ≫ _)
    (enhancedBraiding_tensor hS hγ hX (𝟙_ γ.GCentre) (𝟙_ γ.GCentre))).trans ?_)
  have aux {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : C} (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃)
      (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) {f₆ : a₅ ⟶ a₆} {f₇ : a₆ ⟶ a₇} {f₈ : a₅ ⟶ a₇}
      (h : f₆ ≫ f₇ = f₈) :
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₈ := by
    simp [← h]
  exact aux _ _ _ _ _ ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (fun m => X ◁ m.f) h₃))

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem aux_comp {X Y M M' M'' N N' P A : C} {e : Y ⊗ M ⟶ M' ⊗ Y} {i : M' ⟶ N}
    {e' : X ⊗ N ⟶ N' ⊗ X} {e'' : X ⊗ M' ⟶ M'' ⊗ X} {i' : M'' ⟶ N'}
    (hi : X ◁ i ≫ e' = e'' ≫ i' ▷ X) {E : (X ⊗ Y) ⊗ M ⟶ P ⊗ X ⊗ Y} {c : P ⟶ M''}
    (h : (α_ X Y M).inv ≫ E ≫ c ▷ (X ⊗ Y) ≫ (α_ M'' X Y).inv =
      X ◁ e ≫ (α_ X M' Y).inv ≫ e'' ▷ Y) (j : N' ⟶ A) :
    (α_ X Y M).hom ≫ X ◁ (e ≫ i ▷ Y) ≫ (α_ X N Y).inv ≫ (e' ≫ j ▷ X) ▷ Y ≫ (α_ A X Y).hom =
      E ≫ (c ≫ i' ≫ j) ▷ (X ⊗ Y) := by
  have h' : (α_ X Y M).hom ≫ X ◁ e ≫ (α_ X M' Y).inv ≫ e'' ▷ Y =
      E ≫ c ▷ (X ⊗ Y) ≫ (α_ M'' X Y).inv := by
    rw [← h, Iso.hom_inv_id_assoc]
  calc
    _ = (α_ X Y M).hom ≫ X ◁ e ≫ (α_ X M' Y).inv ≫ (X ◁ i ≫ e') ▷ Y ≫ (j ▷ X) ▷ Y ≫
        (α_ A X Y).hom := by monoidal
    _ = ((α_ X Y M).hom ≫ X ◁ e ≫ (α_ X M' Y).inv ≫ e'' ▷ Y) ≫ (i' ▷ X) ▷ Y ≫ (j ▷ X) ▷ Y ≫
        (α_ A X Y).hom := by
      rw [hi]
      simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
      rw [h']
      monoidal

/-- The enhanced braiding distributes over the tensor product of the category. -/
theorem enhancedBraiding_tensor_right [IsSpherical C] (hγ : γ.IsGFusion k) {g h : G} {X Y : C}
    (hX : γ.component g X) (hY : γ.component h Y) (A : γ.GCentre) :
    hS.enhancedBraiding (γ.tensor_mem hX hY) A =
      (α_ A.1 X Y).symm ≪≫ whiskerRightIso (hS.enhancedBraiding hX A) Y ≪≫ α_ X _ Y ≪≫
        whiskerLeftIso X (hS.enhancedBraiding hY ((S.action.F g⁻¹).obj A)) ≪≫ (α_ X Y _).symm ≪≫
          whiskerLeftIso (X ⊗ Y) ((Grading.GCentre.forget γ).mapIso
            ((S.action.γ h⁻¹ g⁻¹ ≪≫ S.action.congrIso (mul_inv_rev g h).symm).app A)) := by
  refine Iso.ext_inv ?_
  let u := (S.action.γ h⁻¹ g⁻¹ ≪≫ S.action.congrIso (mul_inv_rev g h).symm).app A
  let i : (S.action.F h).obj ((S.action.F h⁻¹).obj ((S.action.F g⁻¹).obj A)) ⟶
      (S.action.F g⁻¹).obj A := (S.action.invCompIso h).hom.app _
  have h₁ := aux_comp (hS.inverseBraiding_naturality_right hX i)
    ((hS.inverseBraiding_properties hγ).2.2 g h X Y hX hY _) ((S.action.invCompIso g).hom.app A).f
  rw [hS.inverseBraiding_comp, hS.inverseBraiding_comp] at h₁
  have h₂ : (S.action.invCompIso (g * h)).hom.app A = (S.action.F (g * h)).map u.inv ≫
      (S.action.γ g h).inv.app _ ≫ (S.action.F g).map i ≫ (S.action.invCompIso g).hom.app A := by
    rw [S.action.invCompIso_mul]
    simp only [Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, u, Iso.app_inv,
      Iso.inv_hom_id_app]
    exact ((S.action.F (g * h)).map_id _ ▸ (Category.id_comp _)).symm
  have h₃ := congrArg (fun m => m.f) h₂
  have n {M N : γ.GCentre} {Z : C} (f : N ⟶ M) (j : ((S.action.F (g * h)).obj M).1 ⟶ Z) :
      (hS.inverseBraiding (γ.tensor_mem hX hY) N).hom ≫
        (((S.action.F (g * h)).map f).f ≫ j) ▷ (X ⊗ Y) =
        (X ⊗ Y) ◁ f.f ≫ (hS.inverseBraiding (γ.tensor_mem hX hY) M).hom ≫ j ▷ (X ⊗ Y) := by
    rw [comp_whiskerRight, ← reassoc_of% hS.inverseBraiding_naturality_right]
  refine (hS.inverseBraiding_comp _ _).symm.trans (((congrArg (fun m => _ ≫ m ▷ (X ⊗ Y)) h₃).trans
    (n _ _)).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_))
  simp only [Iso.trans_inv, Category.assoc]
  rfl

/-- For vector spaces graded by the permutations of three points there are an object `A` of the
centre and a line `X` with an enhanced braiding but without an isomorphism `A ⊗ X ≅ X ⊗ A`. -/
theorem exists_enhancedBraiding_vecG :
    let γ := VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _)
    ∃ (S : BraidedGCrossed ℂ (Equiv.Perm (Fin 3)) γ.GCentre) (_ : IsGCentreConstruction γ S)
      (X : VecG ℂ 1) (A : γ.GCentre), γ.component (Equiv.swap 0 1) X ∧
        IsEmpty (A.1 ⊗ X ≅ X ⊗ A.1) := by
  intro γ
  obtain ⟨S, hS⟩ := GCentreConstructionSanity.exists_isGCentreConstruction_vecG
    (G := Equiv.Perm (Fin 3))
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let X := VecG.single ℂ 1 (Equiv.swap (0 : Fin 3) 1)
  let A : γ.GCentre := ⟨VecG.single ℂ 1 y, VecG.neutralHalfBraiding (fun _ h i => h i) _⟩
  have hX := VecG.fibre_single (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _)
      (Equiv.swap (0 : Fin 3) 1)
  have hA := VecG.fibre_single (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _) y
  refine ⟨S, hS, X, A, hX, ⟨fun e => ?_⟩⟩
  have h0 := γ.eq_zero_of_ne (by decide) (γ.tensor_mem hA hX) (γ.tensor_mem hX hA) e.hom
  obtain ⟨i⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) y (Equiv.swap (0 : Fin 3) 1)
  refine VecG.not_isZero_single (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (y * Equiv.swap (0 : Fin 3) 1)
      ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  calc
    𝟙 _ = i.inv ≫ e.hom ≫ e.inv ≫ i.hom := by simp
    _ = 0 := by rw [h0]; simp

end DefectTQFT.EnhancedBraidingSanity
end
