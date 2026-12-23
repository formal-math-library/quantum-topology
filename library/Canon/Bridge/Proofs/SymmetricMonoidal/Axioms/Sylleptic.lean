/-
The sylleptic and symmetric equations of a bundled symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Braided

/-!
# The equations (SM6) and (SM7)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

section Twist

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- A unit is determined by the counit through a triangle identity. -/
theorem unit_eq_of_leftZigzag {f : a ⟶ b} {g : b ⟶ a} (e : 𝟙 a ≅ f ≫ g) (x : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ≅ 𝟙 b) (he : leftZigzag e.hom ε.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    (hx : leftZigzag x ε.hom = (λ_ _).hom ≫ (ρ_ _).inv) : x = e.hom := by
  have key : ∀ y : 𝟙 a ⟶ f ≫ g, y ▷ f = 𝟙 _ ⊗≫ leftZigzag y ε.hom ⊗≫ f ◁ ε.inv ⊗≫ 𝟙 _ :=
    fun y => by
      calc
        _ = 𝟙 _ ⊗≫ y ▷ f ⊗≫ f ◁ (ε.hom ≫ ε.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
          bicategory
        _ = _ := by
          rw [Bicategory.whiskerLeft_comp]
          bicategory
  have h : (x ≫ e.inv) ▷ f = 𝟙 _ := by
    rw [Bicategory.comp_whiskerRight, key x, hx, ← he, ← key e.hom, ← Bicategory.comp_whiskerRight,
      Iso.hom_inv_id, Bicategory.id_whiskerRight]
  have h' : x ≫ e.inv = 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ((x ≫ e.inv) ▷ 𝟙 a ≫ 𝟙 a ◁ (e.hom ≫ e.inv)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
      _ = 𝟙 _ ⊗≫ ((x ≫ e.inv) ▷ 𝟙 a ≫ 𝟙 a ◁ e.hom) ⊗≫ e.inv := by
        bicategory
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ ((x ≫ e.inv) ▷ f) ▷ g ⊗≫ e.inv := by
        rw [← Bicategory.whisker_exchange]
        bicategory
      _ = e.hom ≫ e.inv := by
        rw [h]
        bicategory
      _ = _ := e.hom_inv_id
  calc
    x = (x ≫ e.inv) ≫ e.hom := by simp
    _ = _ := by rw [h', Category.id_comp]

/-- The cell induced between inverses that differ from adjoints by invertible cells. -/
theorem isoInv_hom_twist {f g : a ⟶ b} {f' r₁ g' r₂ : b ⟶ a} (i : WeakInverse f f')
    (j : WeakInverse g g') (adj₁ : f ⊣ r₁) (adj₂ : g ⊣ r₂) (θ₁ : f' ≅ r₁) (θ₂ : r₂ ≅ g')
    (h₁ : i.counit.hom = θ₁.hom ▷ f ≫ adj₁.counit)
    (h₂ : j.unit.hom = adj₂.unit ≫ g ◁ θ₂.hom) (p : f ≅ g) :
    (i.isoInv j p).hom = θ₁.hom ≫ conjugateEquiv adj₁ adj₂ p.inv ≫ θ₂.hom := by
  simp only [WeakInverse.isoInv, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, h₁, h₂, conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ f' ◁ adj₂.unit ⊗≫ f' ◁ (g ◁ θ₂.hom ≫ p.inv ▷ g') ⊗≫
        (θ₁.hom ▷ f ≫ adj₁.counit) ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f' ◁ adj₂.unit ⊗≫ f' ◁ p.inv ▷ r₂ ⊗≫
        ((f' ≫ f) ◁ θ₂.hom ≫ (θ₁.hom ▷ f ≫ adj₁.counit) ▷ g') ⊗≫ 𝟙 _ := by
      rw [Bicategory.whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (f' ◁ (adj₂.unit ⊗≫ p.inv ▷ r₂) ≫ θ₁.hom ▷ (f ≫ r₂)) ⊗≫
        adj₁.counit ▷ r₂ ⊗≫ θ₂.hom := by
      rw [Bicategory.whisker_exchange]
      bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange]
      bicategory

/-- The counit of composite inverses that differ from adjoints by invertible cells. -/
theorem comp_counit_twist {f : a ⟶ b} {f' r : b ⟶ a} {g : b ⟶ c} {g' s : c ⟶ b}
    (i : WeakInverse f f') (j : WeakInverse g g') (adj₁ : f ⊣ r) (adj₂ : g ⊣ s) (θ : f' ≅ r)
    (φ : g' ≅ s) (h₁ : i.counit.hom = θ.hom ▷ f ≫ adj₁.counit)
    (h₂ : j.counit.hom = φ.hom ▷ g ≫ adj₂.counit) :
    (i.comp j).counit.hom = (whiskerRightIso φ f' ≪≫ whiskerLeftIso s θ).hom ▷ (f ≫ g) ≫
      (adj₁.comp adj₂).counit := by
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, h₁, h₂]
  calc
    _ = 𝟙 _ ⊗≫ (g' ◁ (θ.hom ▷ f ≫ adj₁.counit) ≫ φ.hom ▷ 𝟙 b) ▷ g ⊗≫ adj₂.counit := by
      bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange]
      bicategory

/-- The unit of composite inverses that differ from adjoints by invertible cells. -/
theorem comp_unit_twist {f : a ⟶ b} {f' r : b ⟶ a} {g : b ⟶ c} {g' s : c ⟶ b}
    (i : WeakInverse f f') (j : WeakInverse g g') (adj₁ : f ⊣ r) (adj₂ : g ⊣ s) (θ : r ≅ f')
    (φ : s ≅ g') (h₁ : i.unit.hom = adj₁.unit ≫ f ◁ θ.hom)
    (h₂ : j.unit.hom = adj₂.unit ≫ g ◁ φ.hom) :
    (i.comp j).unit.hom = (adj₁.comp adj₂).unit ≫
      (f ≫ g) ◁ (whiskerRightIso φ r ≪≫ whiskerLeftIso g' θ).hom := by
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, h₁, h₂]
  calc
    _ = adj₁.unit ⊗≫ f ◁ (𝟙 b ◁ θ.hom ≫ (adj₂.unit ≫ g ◁ φ.hom) ▷ f') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange]
      bicategory

/-- The cell induced between composites of three inverses, rebracketed on both sides. -/
theorem isoInv_comp₃_comp₃ {d b₂ c₂ : B} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c} {g' : c ⟶ b}
    {h : c ⟶ d} {h' : d ⟶ c} {l : a ⟶ b₂} {l' : b₂ ⟶ a} {m : b₂ ⟶ c₂} {m' : c₂ ⟶ b₂}
    {n : c₂ ⟶ d} {n' : d ⟶ c₂} (i : WeakInverse f f') (j : WeakInverse g g')
    (k : WeakInverse h h') (i₂ : WeakInverse l l') (j₂ : WeakInverse m m') (k₂ : WeakInverse n n')
    (p : f ≫ g ≫ h ≅ l ≫ m ≫ n) :
    ((i.comp₃ j k).isoInv (i₂.comp₃ j₂ k₂) p).hom =
      (α_ h' g' f').inv ≫ ((i.comp (j.comp k)).isoInv (i₂.comp (j₂.comp k₂)) p).hom ≫
        (α_ n' m' l').hom := by
  simp only [WeakInverse.isoInv, WeakInverse.comp₃, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

end Twist

variable (M : SymMonBicat.{w, v, u})

/-- The unit of a braiding and the opposite braiding, through the adjoint inverse. -/
theorem fullTwist_inv_eq (a b : M.carrier) :
    (M.symmetric.syllepsis.fullTwistIso a b).inv =
      (M.symmetric.braiding.bAdjunction a b).unit ≫
        M.symmetric.braiding.bApp a b ◁ (M.symmetric.syllepsis.app b a).inv := by
  refine (unit_eq_of_leftZigzag (M.symmetric.syllepsis.fullTwistIso a b).symm _
    (M.symmetric.syllepsis.fullTwistIso b a) (M.symmetric.symmetric a b) ?_).symm
  calc
    _ = 𝟙 _ ⊗≫ (M.symmetric.braiding.bAdjunction a b).unit ▷ M.symmetric.braiding.bApp a b ⊗≫
        M.symmetric.braiding.bApp a b ◁
          (((M.symmetric.syllepsis.app b a).inv ≫ (M.symmetric.syllepsis.app b a).hom) ▷
            M.symmetric.braiding.bApp a b ≫ (M.symmetric.braiding.bCounitIso a b).hom) ⊗≫ 𝟙 _ := by
      simp only [Bicategory.leftZigzag, Syllepsis.fullTwistIso, Iso.trans_hom,
        whiskerRightIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag (M.symmetric.braiding.bAdjunction a b).unit
        (M.symmetric.braiding.bCounitIso a b).hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      erw [(M.symmetric.braiding.bAdjunction a b).left_triangle]
      bicategory

/-- The syllepsis of the data is the inverse full twist of the bundle. -/
theorem symMonData_syllepsis_hom (a b : M.carrier) :
    (@SymmetricMonoidalBicategoryData.syllepsis M.carrier _ (symMonData M) a b).hom =
      (M.symmetric.syllepsis.fullTwistIso a b).inv := rfl

/-- The unit of twisted inverses tensored with an object on the left. -/
theorem tensorLeft_unit_twist {a b : M.carrier} {f : a ⟶ b} {f' r : b ⟶ a}
    (i : WeakInverse f f') (adj : f ⊣ r) (θ : r ≅ f') (h : i.unit.hom = adj.unit ≫ f ◁ θ.hom)
    (Z : M.carrier) :
    (@WeakInverse.tensorLeft M.carrier _ a b (symMonData M) Z f f' i).unit.hom =
      (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id Z) adj).unit ≫
        M.monoidal.tensorHom (𝟙 Z) f ◁
          (M.monoidal.tensor.map₂Iso (Iso.prod (Iso.refl (𝟙 Z)) θ)).hom := by
  have key : (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ r)).hom ≫
      M.monoidal.tensor.map (𝟙 Z ×ₘ f) ◁ M.monoidal.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ θ.hom) =
      M.monoidal.tensor.map₂ ((𝟙 Z ×ₘ f) ◁ (𝟙 (𝟙 Z) ×ₘ θ.hom : (𝟙 Z ×ₘ r) ⟶ (𝟙 Z ×ₘ f'))) ≫
        (M.monoidal.tensor.mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ f')).hom := by
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorAdjunction, Bicategory.Adjunction.prod, Bicategory.Adjunction.id, h,
    Pseudofunctor.mapAdjunction, symMonData_tensor, TensorAssociator.tensorHom]
  erw [key]
  erw [← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp [unitors_inv_equal]

/-- The unit of twisted inverses tensored with an object on the right. -/
theorem tensorRight_unit_twist {a b : M.carrier} {f : a ⟶ b} {f' r : b ⟶ a}
    (i : WeakInverse f f') (adj : f ⊣ r) (θ : r ≅ f') (h : i.unit.hom = adj.unit ≫ f ◁ θ.hom)
    (Z : M.carrier) :
    (@WeakInverse.tensorRight M.carrier _ a b (symMonData M) f f' i Z).unit.hom =
      (M.monoidal.tensorAdjunction adj (Bicategory.Adjunction.id Z)).unit ≫
        M.monoidal.tensorHom f (𝟙 Z) ◁
          (M.monoidal.tensor.map₂Iso (Iso.prod θ (Iso.refl (𝟙 Z)))).hom := by
  have key : (M.monoidal.tensor.mapComp (f ×ₘ 𝟙 Z) (r ×ₘ 𝟙 Z)).hom ≫
      M.monoidal.tensor.map (f ×ₘ 𝟙 Z) ◁ M.monoidal.tensor.map₂ (θ.hom ×ₘ 𝟙 (𝟙 Z)) =
      M.monoidal.tensor.map₂ ((f ×ₘ 𝟙 Z) ◁ (θ.hom ×ₘ 𝟙 (𝟙 Z) : (r ×ₘ 𝟙 Z) ⟶ (f' ×ₘ 𝟙 Z))) ≫
        (M.monoidal.tensor.mapComp (f ×ₘ 𝟙 Z) (f' ×ₘ 𝟙 Z)).hom := by
    rw [M.monoidal.tensor.map₂_whisker_left]
    simp
  simp [TensorAssociator.tensorAdjunction, Bicategory.Adjunction.prod, Bicategory.Adjunction.id, h,
    Pseudofunctor.mapAdjunction, symMonData_tensor, TensorAssociator.tensorHom]
  erw [key]
  erw [← M.monoidal.tensor.map₂_comp_assoc, ← M.monoidal.tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp [unitors_inv_equal]

/-- The unit of two braidings, through the adjoint inverse of the first. -/
theorem braidingInverse_unit (a b : M.carrier) :
    (@SymmetricMonoidalBicategoryData.braidingInverse M.carrier _ (symMonData M) a b).unit.hom =
      (M.symmetric.braiding.bAdjunction a b).unit ≫
        M.symmetric.braiding.bApp a b ◁ (M.symmetric.syllepsis.app b a).symm.hom :=
  fullTwist_inv_eq M a b

/-- The equation (SM6.i). -/
theorem symMonData_sm6i (a b c : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM6i M.carrier _ (symMonData M) a b c := by
  let := symMonData M
  let S := M.monoidal
  let β := M.symmetric.braiding
  apply Iso.ext
  refine ((M.symmetric.compatR a b c).trans ?_)
  let X₁ := (WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator b c a)).symm
  let X₂ := SymmetricMonoidalBicategoryData.braidingInverse (S.tensorObj b c) a
  let X₃ := (WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator a b c)).symm
  let Y₁ := WeakInverse.tensorLeft b (SymmetricMonoidalBicategoryData.braidingInverse c a)
  let Y₂ := (WeakInverse.ofEquivalence
    (SymmetricMonoidalBicategoryData.associator b a c)).symm
  let Y₃ := (SymmetricMonoidalBicategoryData.braidingInverse b a).tensorRight c
  let σ := M.symmetric.syllepsis
  have hX := comp_counit_twist X₁ (X₂.comp X₃) (S.assocInvAdjunction b c a)
    ((β.bAdjunction (S.tensorObj b c) a).comp (S.assocInvAdjunction a b c)) (Iso.refl _) _
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _).symm))
    (comp_counit_twist X₂ X₃ _ (S.assocInvAdjunction a b c) (σ.app a (S.tensorObj b c))
      (Iso.refl _) rfl
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _).symm)))
  have hY := comp_unit_twist Y₁ (Y₂.comp Y₃)
    (S.tensorAdjunction (Bicategory.Adjunction.id b) (β.bAdjunction c a))
    ((S.assocInvAdjunction b a c).comp
      (S.tensorAdjunction (β.bAdjunction b a) (Bicategory.Adjunction.id c))) _ _
    (tensorLeft_unit_twist M _ (β.bAdjunction c a) _ (braidingInverse_unit M c a) b)
    (comp_unit_twist Y₂ Y₃ (S.assocInvAdjunction b a c) _ (Iso.refl _) _
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm))
      (tensorRight_unit_twist M _ (β.bAdjunction b a) _ (braidingInverse_unit M b a) c))
  refine Eq.trans ?_ (isoInv_comp₃_comp₃ X₁ X₂ X₃ Y₁ Y₂ Y₃
    (M.symmetric.hexagonators.hexS b c a)).symm
  refine Eq.trans ?_ (whisker_eq _ (eq_whisker (isoInv_hom_twist _ _ _ _ _ _ hX hY _) _)).symm
  change _ = _ ≫ (_ ≫ (M.symmetric.hexagonators.hexSConj b c a).inv ≫ _) ≫ _
  simp only [Syllepsis.compatRSide, symMonData_tensor, symMonData_braiding,
    symMonData_associator_hom, symMonData_associator_inv,
    SymmetricMonoidalBicategoryData.tensorHom, SymmetricMonoidalBicategoryData.tensorObj,
    TensorAssociator.tensorHom, TensorAssociator.tensorObj, TensorAssociator.tensorHomIso,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.symm_inv, S, β, σ]
  bicategory

/-- The equation (SM6.ii). -/
theorem symMonData_sm6ii (a b c : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM6ii M.carrier _ (symMonData M) a b c := by
  let := symMonData M
  let S := M.monoidal
  let β := M.symmetric.braiding
  let σ := M.symmetric.syllepsis
  apply Iso.ext
  refine ((M.symmetric.compatS a b c).trans ?_)
  let X₁ := WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.associator c a b)
  let X₂ := SymmetricMonoidalBicategoryData.braidingInverse c (S.tensorObj a b)
  let X₃ := WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.associator a b c)
  let Y₁ := (SymmetricMonoidalBicategoryData.braidingInverse c a).tensorRight b
  let Y₂ := WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.associator a c b)
  let Y₃ := WeakInverse.tensorLeft a (SymmetricMonoidalBicategoryData.braidingInverse c b)
  have hX := comp_counit_twist X₁ (X₂.comp X₃) (S.assocAdjunction c a b)
    ((β.bAdjunction c (S.tensorObj a b)).comp (S.assocAdjunction a b c)) (Iso.refl _) _
    ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _).symm))
    (comp_counit_twist X₂ X₃ _ (S.assocAdjunction a b c) (σ.app (S.tensorObj a b) c)
      (Iso.refl _) rfl
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _).symm)))
  have hY := comp_unit_twist Y₁ (Y₂.comp Y₃)
    (S.tensorAdjunction (β.bAdjunction c a) (Bicategory.Adjunction.id b))
    ((S.assocAdjunction a c b).comp
      (S.tensorAdjunction (Bicategory.Adjunction.id a) (β.bAdjunction c b))) _ _
    (tensorRight_unit_twist M _ (β.bAdjunction c a) _ (braidingInverse_unit M c a) b)
    (comp_unit_twist Y₂ Y₃ (S.assocAdjunction a c b) _ (Iso.refl _) _
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _).symm))
      (tensorLeft_unit_twist M _ (β.bAdjunction c b) _ (braidingInverse_unit M c b) a))
  refine Eq.trans ?_ (isoInv_comp₃_comp₃ X₁ X₂ X₃ Y₁ Y₂ Y₃
    (M.symmetric.hexagonators.hexR c a b)).symm
  refine Eq.trans ?_ (whisker_eq _ (eq_whisker (isoInv_hom_twist _ _ _ _ _ _ hX hY _) _)).symm
  change _ = _ ≫ (_ ≫ (M.symmetric.hexagonators.hexRConj c a b).inv ≫ _) ≫ _
  simp only [Syllepsis.compatSSide, symMonData_tensor, symMonData_braiding,
    symMonData_associator_hom, symMonData_associator_inv,
    SymmetricMonoidalBicategoryData.tensorHom, SymmetricMonoidalBicategoryData.tensorObj,
    TensorAssociator.tensorHom, TensorAssociator.tensorObj, TensorAssociator.tensorHomIso,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.symm_inv, S, β, σ]
  bicategory

/-- The equation (SM7). -/
theorem symMonData_sm7 (a b : M.carrier) :
    @SymmetricMonoidalBicategoryData.SM7 M.carrier _ (symMonData M) a b := by
  have h := M.symmetric.symmetric a b
  simp only [SymmetricMonoidalBicategoryData.SM7, symMonData_tensor, symMonData_braiding,
    symMonData_syllepsis_hom, TensorAssociator.tensorObj]
  set p := M.symmetric.syllepsis.fullTwistIso a b
  set q := M.symmetric.syllepsis.fullTwistIso b a
  calc
    _ = 𝟙 (M.symmetric.braiding.bApp a b) ⊗≫ p.inv ▷ M.symmetric.braiding.bApp a b ⊗≫
        M.symmetric.braiding.bApp a b ◁ (q.hom ≫ q.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 (M.symmetric.braiding.bApp a b) ⊗≫ leftZigzag p.inv q.hom ⊗≫
        M.symmetric.braiding.bApp a b ◁ q.inv ⊗≫ 𝟙 _ := by
      rw [Bicategory.whiskerLeft_comp]
      bicategory
    _ = _ := by
      rw [h]
      bicategory

end Canon.Bridge
