/-
Unit cells of a tensor product of bicategories and their reduction.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.UnitReduction

/-!
# Unit cells of a tensor product

For a bicategory with tensor and associator data `S : TensorAssociator M`, the 1-cells built
from identities by tensor products, such as `𝟙 ⊗ 𝟙` or `(𝟙 ⊗ 𝟙) ⊗ 𝟙`, are trivialised by the
unit constraints of the tensor (`Triv.map`, `Triv.prod`, `Triv.iso_tensorHom_id`). This file
shows that the 2-cells the tensor builds between them are unit cells in the sense of
`Canon.Lemmas.Bicategory.UnitReduction`:

* `tensorNat_reduces`: the tensor of two unit squares is a unit square;
* `tensorIso3_reduces`: the tensor of two double unit squares is a double unit square;
* `assocNat_id_reduces`: the naturality square of the associator at identities is a unit
  square.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The image of a trivialised 1-cell under a pseudofunctor is trivialised, through the unit
constraint. -/
instance Triv.map (F : B ⥤ᵖ C) {a : B} (q : a ⟶ a) [Triv q] : Triv (F.map q) :=
  ⟨F.map₂Iso Triv.iso ≪≫ F.mapId a⟩

/-- The trivialisation of the image of a trivialised 1-cell. -/
theorem Triv.iso_map (F : B ⥤ᵖ C) {a : B} (q : a ⟶ a) [Triv q] :
    Triv.iso (t := F.map q) = F.map₂Iso Triv.iso ≪≫ F.mapId a := rfl

/-- The image of a unit square `q ≫ x ⟶ x ≫ 𝟙` under a pseudofunctor, through its composition
constraints, is the unit square of the images. -/
theorem core_map₂_unitSquare (T : B ⥤ᵖ C) {a b : B} {q : a ⟶ a} (x : a ⟶ b) (ε : q ≅ 𝟙 a)
    (φ : q ≫ x ⟶ x ≫ 𝟙 b) (hφ : φ = ε.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv) :
    (T.mapComp q x).inv ≫ T.map₂ φ ≫ (T.mapComp x (𝟙 b)).hom =
      (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ T.map x ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        T.map x ◁ (T.mapId b).inv := by
  subst hφ
  have h : T.map₂ (ρ_ x).inv ≫ (T.mapComp x (𝟙 b)).hom =
      (ρ_ (T.map x)).inv ≫ T.map x ◁ (T.mapId b).inv := by
    rw [Pseudofunctor.mapComp_id_right_hom, ← T.map₂_comp_assoc, Iso.inv_hom_id, T.map₂_id,
      Category.id_comp]
  simp [h]

/-- The image of a left unit cell `q ≫ y ⟶ y` under a pseudofunctor, through its composition
constraint, is the left unit cell of the images. -/
theorem core_map₂_leftUnit (T : B ⥤ᵖ C) {a b : B} {q : a ⟶ a} (y : a ⟶ b) (ε : q ≅ 𝟙 a) :
    (T.mapComp q y).inv ≫ T.map₂ (ε.hom ▷ y ≫ (λ_ y).hom) =
      (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ T.map y ≫ (λ_ (T.map y)).hom := by
  simp

/-- The image of a double unit square `q ≫ q' ≫ x ⟶ x ≫ 𝟙` under a pseudofunctor, through its
composition constraints, is the double unit square of the images. -/
theorem core_map₂_unitSquare₃ (T : B ⥤ᵖ C) {a b : B} {q q' : a ⟶ a} (x : a ⟶ b) (ε : q ≅ 𝟙 a)
    (ε' : q' ≅ 𝟙 a) (φ : q ≫ q' ≫ x ⟶ x ≫ 𝟙 b)
    (hφ : φ = ε.hom ▷ (q' ≫ x) ≫ 𝟙 a ◁ ε'.hom ▷ x ≫ 𝟙 a ◁ (λ_ x).hom ≫ (λ_ x).hom ≫
      (ρ_ x).inv) :
    T.map q ◁ (T.mapComp q' x).inv ≫ (T.mapComp q (q' ≫ x)).inv ≫ T.map₂ φ ≫
        (T.mapComp x (𝟙 b)).hom =
      (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ (T.map q' ≫ T.map x) ≫
        𝟙 _ ◁ (T.map₂ ε'.hom ≫ (T.mapId a).hom) ▷ T.map x ≫ 𝟙 _ ◁ (λ_ _).hom ≫ (λ_ _).hom ≫
        (ρ_ _).inv ≫ T.map x ◁ (T.mapId b).inv := by
  subst hφ
  have e1 : ε.hom ▷ (q' ≫ x) ≫ 𝟙 a ◁ ε'.hom ▷ x ≫ 𝟙 a ◁ (λ_ x).hom ≫ (λ_ x).hom ≫ (ρ_ x).inv =
      (ε.hom ▷ (q' ≫ x) ≫ (λ_ (q' ≫ x)).hom) ≫ (ε'.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv) := by
    bicategory
  have k1 := core_map₂_leftUnit T (q' ≫ x) ε
  have k2 := core_map₂_unitSquare T x ε' _ rfl
  rw [e1, T.map₂_comp]
  calc _ = T.map q ◁ (T.mapComp q' x).inv ≫ ((T.mapComp q (q' ≫ x)).inv ≫
          T.map₂ (ε.hom ▷ (q' ≫ x) ≫ (λ_ (q' ≫ x)).hom)) ≫
          T.map₂ (ε'.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv) ≫ (T.mapComp x (𝟙 b)).hom := by
        simp only [Category.assoc]
    _ = (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ (T.map q' ≫ T.map x) ≫ (λ_ _).hom ≫
          ((T.mapComp q' x).inv ≫ T.map₂ (ε'.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv) ≫
            (T.mapComp x (𝟙 b)).hom) := by
        rw [k1]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, leftUnitor_naturality_assoc]
    _ = _ := by
        rw [k2]; bicategory

/-- The image of the closing cell `r ≫ r' ⟶ 𝟙` of two trivialised 1-cells under a
pseudofunctor, through its composition constraint, is the closing cell of the images. -/
theorem core_map₂_unitClose (T : B ⥤ᵖ C) {b : B} {r r' : b ⟶ b} (η : r ≅ 𝟙 b) (η' : r' ≅ 𝟙 b) :
    (T.mapComp r r').inv ≫ T.map₂ (η.hom ▷ r' ≫ 𝟙 b ◁ η'.hom ≫ (ρ_ (𝟙 b)).hom) ≫
        (T.mapId b).hom =
      (T.map₂ η.hom ≫ (T.mapId b).hom) ▷ T.map r' ≫ 𝟙 _ ◁ (T.map₂ η'.hom ≫ (T.mapId b).hom) ≫
        (ρ_ (𝟙 (T.obj b))).hom := by
  simp

/-- The image of a unit square `q ≫ q' ≫ x ⟶ x ≫ r ≫ r'` with two trivialised 1-cells on
either side under a pseudofunctor, through its composition constraints, is the unit square of
the images. -/
theorem core_map₂_unitSquare₃₃ (T : B ⥤ᵖ C) {a b : B} {q q' : a ⟶ a} {r r' : b ⟶ b}
    (x : a ⟶ b) (ε : q ≅ 𝟙 a) (ε' : q' ≅ 𝟙 a) (η : r ≅ 𝟙 b) (η' : r' ≅ 𝟙 b)
    (φ : q ≫ q' ≫ x ⟶ x ≫ r ≫ r')
    (hφ : φ ≫ x ◁ (η.hom ▷ r' ≫ 𝟙 b ◁ η'.hom) =
      ε.hom ▷ (q' ≫ x) ≫ 𝟙 a ◁ ε'.hom ▷ x ≫ 𝟙 a ◁ (λ_ x).hom ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫
        x ◁ (ρ_ (𝟙 b)).inv) :
    (T.map q ◁ (T.mapComp q' x).inv ≫ (T.mapComp q (q' ≫ x)).inv ≫ T.map₂ φ ≫
        (T.mapComp x (r ≫ r')).hom ≫ T.map x ◁ (T.mapComp r r').hom) ≫
      T.map x ◁ ((T.map₂ η.hom ≫ (T.mapId b).hom) ▷ T.map r' ≫
        𝟙 _ ◁ (T.map₂ η'.hom ≫ (T.mapId b).hom)) =
      (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ (T.map q' ≫ T.map x) ≫
        𝟙 _ ◁ (T.map₂ ε'.hom ≫ (T.mapId a).hom) ▷ T.map x ≫ 𝟙 _ ◁ (λ_ _).hom ≫ (λ_ _).hom ≫
        (ρ_ _).inv ≫ T.map x ◁ (ρ_ (𝟙 (T.obj b))).inv := by
  have hφ' : φ ≫ x ◁ (η.hom ▷ r' ≫ 𝟙 b ◁ η'.hom ≫ (ρ_ (𝟙 b)).hom) =
      ε.hom ▷ (q' ≫ x) ≫ 𝟙 a ◁ ε'.hom ▷ x ≫ 𝟙 a ◁ (λ_ x).hom ≫ (λ_ x).hom ≫ (ρ_ x).inv := by
    simpa only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id] using congrArg (· ≫ x ◁ (ρ_ (𝟙 b)).hom) hφ
  have k := core_map₂_unitSquare₃ T x ε ε' _ hφ'
  rw [T.map₂_comp, T.map₂_whisker_left] at k
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at k
  have c := core_map₂_unitClose T η η'
  rw [← cancel_mono (T.map x ◁ (ρ_ (𝟙 (T.obj b))).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]
  rw [← c]
  simp only [whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  simpa only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id] using congrArg (· ≫ T.map x ◁ (T.mapId b).hom) k

/-- The image of a 2-cell `q ≫ q' ⟶ r ≫ r'` between composites of trivialised 1-cells that
commutes with the trivialisations, through the composition constraints of a pseudofunctor,
commutes with the trivialisations of the images. -/
theorem core_map₂_trivSquare (T : B ⥤ᵖ C) {a : B} {q q' r r' : a ⟶ a} (ε : q ≅ 𝟙 a)
    (ε' : q' ≅ 𝟙 a) (η : r ≅ 𝟙 a) (η' : r' ≅ 𝟙 a) (φ : q ≫ q' ⟶ r ≫ r')
    (hφ : φ ≫ η.hom ▷ r' ≫ 𝟙 a ◁ η'.hom = ε.hom ▷ q' ≫ 𝟙 a ◁ ε'.hom) :
    ((T.mapComp q q').inv ≫ T.map₂ φ ≫ (T.mapComp r r').hom) ≫
        (T.map₂ η.hom ≫ (T.mapId a).hom) ▷ T.map r' ≫
        𝟙 _ ◁ (T.map₂ η'.hom ≫ (T.mapId a).hom) =
      (T.map₂ ε.hom ≫ (T.mapId a).hom) ▷ T.map q' ≫ 𝟙 _ ◁ (T.map₂ ε'.hom ≫ (T.mapId a).hom) := by
  have hφ' : φ ≫ (η.hom ▷ r' ≫ 𝟙 a ◁ η'.hom ≫ (ρ_ (𝟙 a)).hom) =
      ε.hom ▷ q' ≫ 𝟙 a ◁ ε'.hom ≫ (ρ_ (𝟙 a)).hom := by
    simpa only [Category.assoc] using congrArg (· ≫ (ρ_ (𝟙 a)).hom) hφ
  rw [← cancel_mono (ρ_ (𝟙 (T.obj a))).hom]
  simp only [Category.assoc]
  rw [← core_map₂_unitClose T η η', ← core_map₂_unitClose T ε ε', ← hφ']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, PrelaxFunctor.map₂_comp]

end Pseudofunctor

section Prod

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pair of trivialised 1-cells is trivialised in the product bicategory. -/
instance Triv.prod {a : B} {b : C} (q₁ : a ⟶ a) (q₂ : b ⟶ b) [Triv q₁] [Triv q₂] :
    Triv (q₁ ×ₘ q₂) :=
  ⟨Iso.prod Triv.iso Triv.iso⟩

/-- The trivialisation of a pair of trivialised 1-cells. -/
theorem Triv.iso_prod {a : B} {b : C} (q₁ : a ⟶ a) (q₂ : b ⟶ b) [Triv q₁] [Triv q₂] :
    Triv.iso (t := q₁ ×ₘ q₂) = Iso.prod Triv.iso Triv.iso := rfl

end Prod

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The trivialisation of `𝟙 ⊗ 𝟙` is the unit comparison of the tensor. -/
theorem Triv.iso_tensorHom_id (a b : M) :
    Triv.iso (t := S.tensorHom (𝟙 a) (𝟙 b)) = S.tensorIdIso a b :=
  Iso.ext ((congrArg (· ≫ (S.tensor.mapId (a, b)).hom) (S.tensor.map₂_id _)).trans
    (Category.id_comp _))

/-- The tensor of two unit squares is a unit square. -/
theorem tensorNat_reduces {a a' b b' : M} {q₁ : a ⟶ a} {x : a ⟶ a'} {q₂ : b ⟶ b} {y : b ⟶ b'}
    [Triv q₁] [Triv q₂] (σ : q₁ ≫ x ≅ x ≫ 𝟙 a') (τ : q₂ ≫ y ≅ y ≫ 𝟙 b')
    (hσ : Reduces σ.hom (λ_ x ≪≫ (ρ_ x).symm).hom)
    (hτ : Reduces τ.hom (λ_ y ≪≫ (ρ_ y).symm).hom) :
    Reduces (S.tensorNat σ τ).hom (λ_ (S.tensorHom x y) ≪≫ (ρ_ (S.tensorHom x y)).symm).hom := by
  unfold Reduces at *
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom] at hσ hτ ⊢
  have key := core_map₂_unitSquare S.tensor (x ×ₘ y) (Iso.prod Triv.iso Triv.iso)
    (σ.hom ×ₘ τ.hom) (Prod.ext hσ hτ)
  rw [Triv.iso_tensorHom_id]
  refine (congrArg (· ≫ S.tensorHom x y ◁ (S.tensor.mapId (a', b')).hom) key).trans ?_
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]
  rfl

/-- The tensor of two double unit squares is a double unit square. -/
theorem tensorIso3_reduces {a a' b b' : M} {q₁ q₁' : a ⟶ a} {x : a ⟶ a'} {q₂ q₂' : b ⟶ b}
    {y : b ⟶ b'} [Triv q₁] [Triv q₁'] [Triv q₂] [Triv q₂'] (π₁ : q₁ ≫ q₁' ≫ x ≅ x ≫ 𝟙 a')
    (π₂ : q₂ ≫ q₂' ≫ y ≅ y ≫ 𝟙 b')
    (h₁ : Reduces π₁.hom (whiskerLeftIso (𝟙 a) (λ_ x) ≪≫ λ_ x ≪≫ (ρ_ x).symm).hom)
    (h₂ : Reduces π₂.hom (whiskerLeftIso (𝟙 b) (λ_ y) ≪≫ λ_ y ≪≫ (ρ_ y).symm).hom) :
    Reduces (S.tensorIso3 π₁ π₂).hom
      (whiskerLeftIso (𝟙 _) (λ_ (S.tensorHom x y)) ≪≫ λ_ (S.tensorHom x y) ≪≫
        (ρ_ (S.tensorHom x y)).symm).hom := by
  unfold Reduces at *
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Category.assoc] at h₁ h₂ ⊢
  have key := core_map₂_unitSquare₃ S.tensor (x ×ₘ y) (Iso.prod Triv.iso Triv.iso)
    (Iso.prod Triv.iso Triv.iso) (π₁.hom ×ₘ π₂.hom) (Prod.ext h₁ h₂)
  rw [Triv.iso_tensorHom_id]
  refine (congrArg (· ≫ S.tensorHom x y ◁ (S.tensor.mapId (a', b')).hom) key).trans ?_
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]
  rfl

/-- The trivialisation of `(𝟙 ⊗ 𝟙) ⊗ 𝟙` is the unit constraint of `(- ⊗ -) ⊗ -`. -/
theorem Triv.iso_tensorLeftAssoc (X Y Z : M) :
    (Triv.iso (t := S.tensorHom (S.tensorHom (𝟙 X) (𝟙 Y)) (𝟙 Z))).hom =
      ((tensorLeftAssoc S.tensor).mapId ((X, Y), Z)).hom := by
  have h : (Triv.iso (t := S.tensorHom (𝟙 X) (𝟙 Y))).hom = (S.tensor.mapId (X, Y)).hom :=
    congrArg Iso.hom (Triv.iso_tensorHom_id S X Y)
  exact congrArg (· ≫ (S.tensor.mapId (S.tensorObj X Y, Z)).hom)
    (congrArg S.tensor.map₂ (Prod.ext h rfl))

/-- The trivialisation of `𝟙 ⊗ (𝟙 ⊗ 𝟙)` is the unit constraint of `- ⊗ (- ⊗ -)`. -/
theorem Triv.iso_tensorRightAssoc (X Y Z : M) :
    (Triv.iso (t := S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) (𝟙 Z)))).hom =
      ((tensorRightAssoc S.tensor).mapId ((X, Y), Z)).hom := by
  have h : (Triv.iso (t := S.tensorHom (𝟙 Y) (𝟙 Z))).hom = (S.tensor.mapId (Y, Z)).hom :=
    congrArg Iso.hom (Triv.iso_tensorHom_id S Y Z)
  have h₀ : ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂Iso
      ((Bicategory.Prod.reassoc M M M).toPseudofunctor.mapId ((X, Y), Z))).hom = 𝟙 _ :=
    (((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _
  refine Eq.trans ?_ (congrArg (· ≫ ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).mapId
    (X, (Y, Z))).hom) h₀.symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact congrArg (· ≫ (S.tensor.mapId (X, S.tensorObj Y Z)).hom)
    (congrArg S.tensor.map₂ (Prod.ext rfl h))

/-- The naturality square of a strong transformation at an identity is a unit square, for any
trivialisations of the images of the identity that agree with the unit constraints. -/
theorem core_naturality_id {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}
    (η : F ⟶ G) (a : B) (εF : F.map (𝟙 a) ≅ 𝟙 (F.obj a)) (εG : G.map (𝟙 a) ≅ 𝟙 (G.obj a))
    (hF : εF.hom = (F.mapId a).hom) (hG : εG.hom = (G.mapId a).hom) :
    (η.naturality (𝟙 a)).hom ≫ η.app a ◁ εG.hom =
      εF.hom ▷ η.app a ≫ (λ_ (η.app a)).hom ≫ (ρ_ (η.app a)).inv := by
  rw [hF, hG, Pseudofunctor.StrongTrans.naturality_id_hom]
  simp

/-- The naturality square of the associator at identities is a unit square. -/
theorem assocNat_id_reduces (X Y Z : M) :
    Reduces (S.assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom
      (λ_ (S.assocApp X Y Z) ≪≫ (ρ_ (S.assocApp X Y Z)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom]
  exact core_naturality_id S.associator.hom ((X, Y), Z) _ _ (Triv.iso_tensorLeftAssoc S X Y Z)
    (Triv.iso_tensorRightAssoc S X Y Z)

/-- The tensor of two 2-cells between composites of trivialised 1-cells that reduce to the
identity reduces to the identity. -/
theorem tensorNat_triv_reduces {a b : M} {u x' x u' : a ⟶ a} {v y' y v' : b ⟶ b} [Triv u]
    [Triv x'] [Triv x] [Triv u'] [Triv v] [Triv y'] [Triv y] [Triv v'] (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') (hσ : Reduces σ.hom (𝟙 (𝟙 a ≫ 𝟙 a)))
    (hτ : Reduces τ.hom (𝟙 (𝟙 b ≫ 𝟙 b))) :
    Reduces (S.tensorNat σ τ).hom (𝟙 (𝟙 (S.tensorObj a b) ≫ 𝟙 (S.tensorObj a b))) := by
  unfold Reduces at *
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_ofTriv, Red.tgt_comp, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.comp_id] at hσ hτ ⊢
  exact core_map₂_trivSquare S.tensor (q := u ×ₘ v) (q' := x' ×ₘ y') (r := x ×ₘ y)
    (r' := u' ×ₘ v') (Iso.prod Triv.iso Triv.iso) (Iso.prod Triv.iso Triv.iso)
    (Iso.prod Triv.iso Triv.iso) (Iso.prod Triv.iso Triv.iso) (σ.hom ×ₘ τ.hom)
    (Prod.ext hσ hτ)

/-- The tensor of two 2-cells between trivialised 1-cells that reduce to the identity reduces
to the identity. -/
theorem tensorHomIso_triv_reduces {a b : M} {q₁ q₁' : a ⟶ a} {q₂ q₂' : b ⟶ b} [Triv q₁]
    [Triv q₁'] [Triv q₂] [Triv q₂'] (e₁ : q₁ ≅ q₁') (e₂ : q₂ ≅ q₂')
    (h₁ : Reduces e₁.hom (𝟙 (𝟙 a))) (h₂ : Reduces e₂.hom (𝟙 (𝟙 b))) :
    Reduces (S.tensorHomIso e₁ e₂).hom (𝟙 (𝟙 (S.tensorObj a b))) := by
  unfold Reduces at *
  simp only [Red.iso_ofTriv, Red.tgt_ofTriv, Category.comp_id] at h₁ h₂ ⊢
  exact (S.tensor.map₂_comp_assoc _ _ _).symm.trans
    (congrArg (fun θ => S.tensor.map₂ θ ≫ (S.tensor.mapId (a, b)).hom) (Prod.ext h₁ h₂))

/-- The unit comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` of the tensor reduces to the identity. -/
theorem tensorIdIso_hom_reduces (a b : M) :
    Reduces (S.tensorIdIso a b).hom (𝟙 (𝟙 (S.tensorObj a b))) :=
  Triv.iso_tensorHom_id S a b ▸ Reduces.triv_hom _

/-- The inverse of the unit comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` of the tensor reduces to the identity. -/
theorem tensorIdIso_inv_reduces (a b : M) :
    Reduces (S.tensorIdIso a b).inv (𝟙 (𝟙 (S.tensorObj a b))) :=
  Triv.iso_tensorHom_id S a b ▸ Reduces.triv_inv _

end CategoryTheory.Bicategory
