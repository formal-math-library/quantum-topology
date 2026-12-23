/-
Transfers moved along pseudofunctors and equivalences of objects.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer
import Canon.FusionFieldTheory.Proofs.Extension.MatesArrows

/-!
# Transfers moved along equivalences

A transfer of categories of 1-morphisms is read back along a pseudofunctor which is an equivalence
on the 1-morphisms between the objects concerned, and moved along equivalences of these objects.
The composites keep their natural comparisons.

## Main definitions

* `FusionFieldTheory.Dualizable.HomTransfer.comapPseudofunctor`: back along a pseudofunctor.
* `FusionFieldTheory.Dualizable.HomTransfer.conj`: along equivalences of objects.
-/

open CategoryTheory Bicategory
open FusionFieldTheory.Extension (homImage homImageComp homImageId)

universe w₃ v₃ u₃ w₂ v₂ u₂ w₁ v₁ u₁

noncomputable section

namespace FusionFieldTheory.Dualizable.HomTransfer

section Image

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {B' : Type u₃} [Bicategory.{w₃, v₃} B']
  (F : Pseudofunctor B B') {a b c : B} {a' b' c' : B'} (ha : F.obj a = a') (hb : F.obj b = b')
  (hc : F.obj c = c')

/-- The image of a whiskering on the right, between named images of the objects. -/
theorem homImage_map_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (homImage F ha hc).map (η ▷ g) ≫ (homImageComp F ha hb hc f' g).hom =
      (homImageComp F ha hb hc f g).hom ≫ (homImage F ha hb).map η ▷ (homImage F hb hc).obj g := by
  subst ha hb hc
  change F.map₂ (η ▷ g) ≫ (F.mapComp f' g).hom = (F.mapComp f g).hom ≫ F.map₂ η ▷ F.map g
  simp

/-- The image of a whiskering on the left, between named images of the objects. -/
theorem homImage_map_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (homImage F ha hc).map (f ◁ η) ≫ (homImageComp F ha hb hc f g').hom =
      (homImageComp F ha hb hc f g).hom ≫ (homImage F ha hb).obj f ◁ (homImage F hb hc).map η := by
  subst ha hb hc
  change F.map₂ (f ◁ η) ≫ (F.mapComp f g').hom = (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η
  simp

end Image

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {ι : Type} {q : ι → T}

section Pseudofunctor

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {B' : Type u₃} [Bicategory.{w₃, v₃} B']
  (F : Pseudofunctor B B') {p : ι → B} {p' : ι → B'} (hp : ∀ i, F.obj (p i) = p' i)
  [∀ i j, (homImage F (hp i) (hp j)).IsEquivalence]

/-- The images of preimages under the pseudofunctor. -/
def imageInvIso (i j : ι) :
    (homImage F (hp i) (hp j)).inv ⋙ homImage F (hp i) (hp j) ≅ 𝟭 (p' i ⟶ p' j) :=
  (homImage F (hp i) (hp j)).asEquivalence.counitIso

/-- The comparison of a composite of images of preimages. -/
def imageInvComp {i j l : ι} {x : p' i ⟶ p' j} {y : p' j ⟶ p' l} {z : p' i ⟶ p' l}
    (e : x ≫ y ≅ z) :
    (homImage F (hp i) (hp j)).inv.obj x ≫ (homImage F (hp j) (hp l)).inv.obj y ≅
      (homImage F (hp i) (hp l)).inv.obj z :=
  (homImage F (hp i) (hp l)).preimageIso
    (homImageComp F (hp i) (hp j) (hp l) _ _ ≪≫
      whiskerRightIso ((imageInvIso F hp i j).app x) _ ≪≫
      whiskerLeftIso x ((imageInvIso F hp j l).app y) ≪≫ e ≪≫
      ((imageInvIso F hp i l).app z).symm)

/-- The comparison is natural in the first factor. -/
theorem imageInvComp_natural_left {i j l : ι} {x x' : p' i ⟶ p' j} {y : p' j ⟶ p' l}
    {z z' : p' i ⟶ p' l} (e : x ≫ y ≅ z) (e' : x' ≫ y ≅ z') (m : x ⟶ x') (n : z ⟶ z')
    (h : m ▷ y ≫ e'.hom = e.hom ≫ n) :
    (homImage F (hp i) (hp j)).inv.map m ▷ _ ≫ (imageInvComp F hp e').hom =
      (imageInvComp F hp e).hom ≫ (homImage F (hp i) (hp l)).inv.map n := by
  refine (homImage F (hp i) (hp l)).map_injective ?_
  have hn : (homImage F (hp i) (hp j)).map ((homImage F (hp i) (hp j)).inv.map m) ≫
      (imageInvIso F hp i j).hom.app x' = (imageInvIso F hp i j).hom.app x ≫ m :=
    (imageInvIso F hp i j).hom.naturality m
  have hm : n ≫ (imageInvIso F hp i l).inv.app z' = (imageInvIso F hp i l).inv.app z ≫
      (homImage F (hp i) (hp l)).map ((homImage F (hp i) (hp l)).inv.map n) :=
    (imageInvIso F hp i l).inv.naturality n
  simp only [imageInvComp, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom,
    Iso.app_inv, Category.assoc]
  rw [reassoc_of% homImage_map_whiskerRight, ← comp_whiskerRight_assoc, hn,
    comp_whiskerRight_assoc, ← hm, ← reassoc_of% h]
  exact congrArg (fun t => _ ≫ _ ≫ t) (whisker_exchange_assoc _ _ _).symm

/-- The comparison is natural in the second factor. -/
theorem imageInvComp_natural_right {i j l : ι} {x : p' i ⟶ p' j} {y y' : p' j ⟶ p' l}
    {z z' : p' i ⟶ p' l} (e : x ≫ y ≅ z) (e' : x ≫ y' ≅ z') (m : y ⟶ y') (n : z ⟶ z')
    (h : x ◁ m ≫ e'.hom = e.hom ≫ n) :
    _ ◁ (homImage F (hp j) (hp l)).inv.map m ≫ (imageInvComp F hp e').hom =
      (imageInvComp F hp e).hom ≫ (homImage F (hp i) (hp l)).inv.map n := by
  refine (homImage F (hp i) (hp l)).map_injective ?_
  have hn : (homImage F (hp j) (hp l)).map ((homImage F (hp j) (hp l)).inv.map m) ≫
      (imageInvIso F hp j l).hom.app y' = (imageInvIso F hp j l).hom.app y ≫ m :=
    (imageInvIso F hp j l).hom.naturality m
  have hm : n ≫ (imageInvIso F hp i l).inv.app z' = (imageInvIso F hp i l).inv.app z ≫
      (homImage F (hp i) (hp l)).map ((homImage F (hp i) (hp l)).inv.map n) :=
    (imageInvIso F hp i l).inv.naturality n
  simp only [imageInvComp, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.app_hom,
    Iso.app_inv, Category.assoc]
  rw [reassoc_of% homImage_map_whiskerLeft]
  simp only [Functor.id_obj, Functor.comp_obj]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hn, whiskerLeft_comp_assoc, ← hm,
    ← reassoc_of% h]

/-- A transfer into images under a pseudofunctor which is an equivalence on the 1-morphisms
between the objects, read before the pseudofunctor. -/
def comapPseudofunctor (Φ : HomTransfer q p') : HomTransfer q p where
  equiv i j := (Φ.equiv i j).trans (homImage F (hp i) (hp j)).asEquivalence.symm
  compIso f g := imageInvComp F hp (Φ.compIso f g)
  idIso i := (homImage F (hp i) (hp i)).preimageIso (homImageId F (hp i) ≪≫ Φ.idIso i ≪≫
    ((imageInvIso F hp i i).app (Φ.obj (𝟙 (q i)))).symm)
  compIso_natural_left φ g := imageInvComp_natural_left F hp _ _ _ _ (Φ.compIso_natural_left φ g)
  compIso_natural_right f _ _ ψ :=
    imageInvComp_natural_right F hp _ _ _ _ (Φ.compIso_natural_right f ψ)

end Pseudofunctor

section Conj

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b c a' b' c' : B}

/-- Composition with equivalences at both ends. -/
def conjFunctor (e : Bicategory.Equivalence a a') (e' : Bicategory.Equivalence b b') :
    (a ⟶ b) ⥤ (a' ⟶ b') where
  obj x := e.inv ≫ x ≫ e'.hom
  map φ := e.inv ◁ φ ▷ e'.hom

/-- Composition back with equivalences at both ends. -/
def conjInverse (e : Bicategory.Equivalence a a') (e' : Bicategory.Equivalence b b') :
    (a' ⟶ b') ⥤ (a ⟶ b) where
  obj y := e.hom ≫ y ≫ e'.inv
  map φ := e.hom ◁ φ ▷ e'.inv

variable (e : Bicategory.Equivalence a a') (e' : Bicategory.Equivalence b b')

/-- A 1-morphism as its conjugate conjugated back. -/
def conjUnitApp (x : a ⟶ b) : x ≅ e.hom ≫ (e.inv ≫ x ≫ e'.hom) ≫ e'.inv :=
  (ρ_ x).symm ≪≫ (λ_ (x ≫ 𝟙 b)).symm ≪≫ whiskerRightIso e.unit (x ≫ 𝟙 b) ≪≫
    whiskerLeftIso (e.hom ≫ e.inv) (whiskerLeftIso x e'.unit) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso e.hom (whiskerLeftIso e.inv (α_ x e'.hom e'.inv).symm ≪≫ (α_ _ _ _).symm)

/-- A 1-morphism as its conjugate back conjugated. -/
def conjCounitApp (y : a' ⟶ b') : e.inv ≫ (e.hom ≫ y ≫ e'.inv) ≫ e'.hom ≅ y :=
  whiskerLeftIso e.inv (α_ e.hom _ e'.hom ≪≫ whiskerLeftIso e.hom (α_ y e'.inv e'.hom)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit (y ≫ e'.inv ≫ e'.hom) ≪≫ λ_ _ ≪≫
      whiskerLeftIso y e'.counit ≪≫ ρ_ y

/-- The 1-morphisms between equivalent objects are equivalent. -/
def conjHom : (a ⟶ b) ≌ (a' ⟶ b') :=
  CategoryTheory.Equivalence.mk (conjFunctor e e') (conjInverse e e')
    (NatIso.ofComponents (conjUnitApp e e') fun {x y} φ => by
      change φ ≫ (conjUnitApp e e' y).hom =
        (conjUnitApp e e' x).hom ≫ e.hom ◁ (e.inv ◁ φ ▷ e'.hom) ▷ e'.inv
      simp only [conjUnitApp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (φ ▷ 𝟙 b) ≫ e.unit.hom ▷ (y ≫ 𝟙 b)) ⊗≫
              (e.hom ≫ e.inv) ◁ y ◁ e'.unit.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ e.unit.hom ▷ (x ≫ 𝟙 b) ⊗≫
              (e.hom ≫ e.inv) ◁ (φ ▷ 𝟙 b ≫ y ◁ e'.unit.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory)
    (NatIso.ofComponents (conjCounitApp e e') fun {x y} φ => by
      change e.inv ◁ (e.hom ◁ φ ▷ e'.inv) ▷ e'.hom ≫ (conjCounitApp e e' y).hom =
        (conjCounitApp e e' x).hom ≫ φ
      simp only [conjCounitApp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ ((e.inv ≫ e.hom) ◁ (φ ▷ (e'.inv ≫ e'.hom)) ≫
              e.counit.hom ▷ (y ≫ e'.inv ≫ e'.hom)) ⊗≫ y ◁ e'.counit.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ e.counit.hom ▷ (x ≫ e'.inv ≫ e'.hom) ⊗≫
              (φ ▷ (e'.inv ≫ e'.hom) ≫ y ◁ e'.counit.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory)

/-- Composition with equivalences keeps composites. -/
def conjComp (e'' : Bicategory.Equivalence c c') (x : a ⟶ b) (y : b ⟶ c) :
    (e.inv ≫ x ≫ e'.hom) ≫ e'.inv ≫ y ≫ e''.hom ≅ e.inv ≫ (x ≫ y) ≫ e''.hom :=
  α_ e.inv (x ≫ e'.hom) _ ≪≫ whiskerLeftIso e.inv (α_ x e'.hom _ ≪≫
    whiskerLeftIso x ((α_ e'.hom e'.inv _).symm ≪≫ whiskerRightIso e'.unit.symm (y ≫ e''.hom) ≪≫
      λ_ _) ≪≫ (α_ x y e''.hom).symm)

/-- The comparisons of composites are natural in the first factor. -/
theorem conjComp_natural_left (e'' : Bicategory.Equivalence c c') {x x' : a ⟶ b} (φ : x ⟶ x')
    (y : b ⟶ c) :
    (e.inv ◁ φ ▷ e'.hom) ▷ (e'.inv ≫ y ≫ e''.hom) ≫ (conjComp e e' e'' x' y).hom =
      (conjComp e e' e'' x y).hom ≫ e.inv ◁ (φ ▷ y) ▷ e''.hom := by
  simp only [conjComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (φ ▷ ((e'.hom ≫ e'.inv) ≫ y ≫ e''.hom) ≫
          x' ◁ e'.unit.inv ▷ (y ≫ e''.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The comparisons of composites are natural in the second factor. -/
theorem conjComp_natural_right (e'' : Bicategory.Equivalence c c') (x : a ⟶ b) {y y' : b ⟶ c}
    (ψ : y ⟶ y') :
    (e.inv ≫ x ≫ e'.hom) ◁ (e'.inv ◁ ψ ▷ e''.hom) ≫ (conjComp e e' e'' x y').hom =
      (conjComp e e' e'' x y).hom ≫ e.inv ◁ (x ◁ ψ) ▷ e''.hom := by
  simp only [conjComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ x ◁ ((e'.hom ≫ e'.inv) ◁ (ψ ▷ e''.hom) ≫
          e'.unit.inv ▷ (y' ≫ e''.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {p p' : ι → B}

/-- A transfer moved along equivalences of the objects. -/
def conj (Φ : HomTransfer q p) (u : ∀ i, Bicategory.Equivalence (p i) (p' i)) :
    HomTransfer q p' where
  equiv i j := (Φ.equiv i j).trans (conjHom (u i) (u j))
  compIso {i j l} f g := conjComp (u i) (u j) (u l) (Φ.obj f) (Φ.obj g) ≪≫
    whiskerLeftIso (u i).inv (whiskerRightIso (Φ.compIso f g) (u l).hom)
  idIso i := (u i).counit.symm ≪≫ whiskerLeftIso (u i).inv (λ_ (u i).hom).symm ≪≫
    whiskerLeftIso (u i).inv (whiskerRightIso (Φ.idIso i) (u i).hom)
  compIso_natural_left {i j l f f'} φ g := by
    change ((u i).inv ◁ (Φ.equiv i j).functor.map φ ▷ (u j).hom) ▷ _ ≫
        (conjComp (u i) (u j) (u l) _ _).hom ≫ (u i).inv ◁ (Φ.compIso f' g).hom ▷ (u l).hom =
      ((conjComp (u i) (u j) (u l) _ _).hom ≫ (u i).inv ◁ (Φ.compIso f g).hom ▷ (u l).hom) ≫
        (u i).inv ◁ (Φ.equiv i l).functor.map (φ ▷ g) ▷ (u l).hom
    rw [reassoc_of% conjComp_natural_left, Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
      Φ.compIso_natural_left, ← whiskerLeft_comp, ← comp_whiskerRight]
  compIso_natural_right {i j l} f {g g'} ψ := by
    change ((u i).inv ≫ Φ.obj f ≫ (u j).hom) ◁
        ((u j).inv ◁ (Φ.equiv j l).functor.map ψ ▷ (u l).hom) ≫
        (conjComp (u i) (u j) (u l) _ _).hom ≫ (u i).inv ◁ (Φ.compIso f g').hom ▷ (u l).hom =
      ((conjComp (u i) (u j) (u l) _ _).hom ≫ (u i).inv ◁ (Φ.compIso f g).hom ▷ (u l).hom) ≫
        (u i).inv ◁ (Φ.equiv i l).functor.map (f ◁ ψ) ▷ (u l).hom
    rw [reassoc_of% conjComp_natural_right, Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
      Φ.compIso_natural_right, ← whiskerLeft_comp, ← comp_whiskerRight]

end Conj

end FusionFieldTheory.Dualizable.HomTransfer
