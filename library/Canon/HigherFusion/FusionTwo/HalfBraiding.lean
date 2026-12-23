import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Half-braided objects of a monoidal bicategory

For a monoidal bicategory `C` we define the objects, 1-morphisms and 2-morphisms of its Drinfeld
centre: an object `a` with an equivalence `h_x : a ⊗ x ⟶ x ⊗ a`, pseudonatural in `x`, and an
invertible modification which compares `h_{x ⊗ y}` with `h_x` and `h_y`.

The file also gives the operations on half-braidings that the braided monoidal structure of the
centre consists of: the composite half-braiding of a tensor product with its monoidality cell,
the cell of the associator and the cell of the braiding.

## Main definitions

* `HigherFusion.TwoHalfBraiding C a`: half-braidings of `a`.
* `HigherFusion.TwoHalfBraiding.Hom h h'`: the 1-morphisms of the centre over any 1-morphism,
  with the category structure whose morphisms are the 2-morphisms of the centre.
-/

universe w v u


open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The pseudofunctor `x ↦ a ⊗ x`, acting by `g ↦ 𝟙 a ⊗ g` on 1-morphisms. -/
abbrev tensorLeftBy (a : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectR a M).toPseudofunctor.comp S.tensor

/-- The pseudofunctor `x ↦ x ⊗ a`, acting by `g ↦ g ⊗ 𝟙 a` on 1-morphisms. -/
abbrev tensorRightBy (a : M) : M ⥤ᵖ M :=
  (Bicategory.Prod.sectL M a).toPseudofunctor.comp S.tensor

/-- A family of 1-morphisms `a ⊗ x ⟶ x ⊗ a`. -/
abbrev BraidFamily (a : M) := ∀ x : M, S.tensorObj a x ⟶ S.tensorObj x a

/-- Naturality squares of a family of 1-morphisms `a ⊗ x ⟶ x ⊗ a`. -/
abbrev FamilySquares {a : M} (h : BraidFamily S a) :=
  ∀ {x x' : M} (g : x ⟶ x'),
    S.tensorHom (𝟙 a) g ≫ h x' ≅ h x ≫ S.tensorHom g (𝟙 a)

/-- A monoidality cell of a family `h` at `x`, `y`: an invertible 2-morphism from
`a, h_{x ⊗ y}, a` to `h_x ⊗ 1, a, 1 ⊗ h_y`. -/
abbrev MonoidalityCell {a : M} (h : BraidFamily S a) (x y : M) :=
  S.assocApp a x y ≫ h (S.tensorObj x y) ≫ S.assocApp x y a ≅
    S.tensorHom (h x) (𝟙 y) ≫ S.assocApp x a y ≫ S.tensorHom (𝟙 x) (h y)

/-- A family of cells over `f : a ⟶ a'` between two families of 1-morphisms: invertible
2-morphisms `(f ⊗ 1) ≫ h'_x ≅ h_x ≫ (1 ⊗ f)`. -/
abbrev CellOver {a a' : M} (h : BraidFamily S a) (h' : BraidFamily S a') (f : a ⟶ a') :=
  ∀ x : M, S.tensorHom f (𝟙 x) ≫ h' x ≅ h x ≫ S.tensorHom (𝟙 x) f

variable {S}

/-- The 2-morphism `η ⊗ 1_x`. -/
def rightMap₂ {a a' : M} {f g : a ⟶ a'} (η : f ⟶ g) (x : M) :
    S.tensorHom f (𝟙 x) ⟶ S.tensorHom g (𝟙 x) :=
  (tensorRightBy S x).map₂ η

/-- The 2-morphism `1_x ⊗ η`. -/
def leftMap₂ {a a' : M} {f g : a ⟶ a'} (x : M) (η : f ⟶ g) :
    S.tensorHom (𝟙 x) f ⟶ S.tensorHom (𝟙 x) g :=
  (tensorLeftBy S x).map₂ η

/-- The composite of two 1-morphisms tensored with `1_x` on the right. -/
def rightComp {p q r : M} (f : p ⟶ q) (g : q ⟶ r) (x : M) :
    S.tensorHom (f ≫ g) (𝟙 x) ≅ S.tensorHom f (𝟙 x) ≫ S.tensorHom g (𝟙 x) :=
  (tensorRightBy S x).mapComp f g

/-- The composite of two 1-morphisms tensored with `1_x` on the left. -/
def leftComp (x : M) {p q r : M} (f : p ⟶ q) (g : q ⟶ r) :
    S.tensorHom (𝟙 x) (f ≫ g) ≅ S.tensorHom (𝟙 x) f ≫ S.tensorHom (𝟙 x) g :=
  (tensorLeftBy S x).mapComp f g

section Cells

variable {a a' a'' : M} {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}

/-- Naturality of cells `γ_x` over `f` in `x`: the two pastings along a 1-morphism `g : x ⟶ x'`
agree, one with the interchange of `f` and `g` on the source side, the other on the target
side. -/
def CellNatural (n : FamilySquares S h) (n' : FamilySquares S h') {f : a ⟶ a'}
    (γ : CellOver S h h' f) : Prop :=
  ∀ {x x' : M} (g : x ⟶ x'),
    S.tensorHom (𝟙 a) g ◁ (γ x').hom ≫ (pasteNat (n g) (S.tensorInterchange g f)).hom =
      (pasteNat (S.tensorInterchange f g).symm (n' g)).hom ≫
        (γ x).hom ▷ S.tensorHom g (𝟙 a')

/-- The cell at `x ⊗ y`, with `1_{x ⊗ y}` read as `1_x ⊗ 1_y`. -/
def cellAtTensor {f : a ⟶ a'} (γ : CellOver S h h' f) (x y : M) :
    S.tensorHom f (S.tensorHom (𝟙 x) (𝟙 y)) ≫ h' (S.tensorObj x y) ≅
      h (S.tensorObj x y) ≫ S.tensorHom (S.tensorHom (𝟙 x) (𝟙 y)) f :=
  whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _ ≪≫
    γ (S.tensorObj x y) ≪≫
    whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f))

/-- Monoidality of cells `γ_x` over `f`: they carry the monoidality cells of `h` to those of
`h'`. -/
def CellMonoidal (R : ∀ x y, MonoidalityCell S h x y) (R' : ∀ x y, MonoidalityCell S h' x y)
    {f : a ⟶ a'} (γ : CellOver S h h' f) : Prop :=
  ∀ x y : M,
    S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y) ◁ (R' x y).hom ≫
        (pasteNat (S.tensorNat (γ x) (idNat (𝟙 y)))
          (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) (γ y)))).hom =
      (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
          (pasteNat (cellAtTensor γ x y) (S.assocNat (𝟙 x) (𝟙 y) f))).hom ≫
        (R x y).hom ▷ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f)

/-- A 2-morphism `η : f ⟶ g` is compatible with cells over `f` and over `g`. -/
def CellCompatible {f g : a ⟶ a'} (γ : CellOver S h h' f) (δ : CellOver S h h' g)
    (η : f ⟶ g) : Prop :=
  ∀ x : M, rightMap₂ η x ▷ h' x ≫ (δ x).hom = (γ x).hom ≫ h x ◁ leftMap₂ x η

/-- The identity 2-morphism is compatible. -/
theorem CellCompatible.id {f : a ⟶ a'} (γ : CellOver S h h' f) :
    CellCompatible γ γ (𝟙 f) := fun x => by
  have hr : rightMap₂ (𝟙 f) x = 𝟙 (S.tensorHom f (𝟙 x)) := (tensorRightBy S x).map₂_id f
  have hl : leftMap₂ x (𝟙 f) = 𝟙 (S.tensorHom (𝟙 x) f) := (tensorLeftBy S x).map₂_id f
  rw [hr, hl, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Compatible 2-morphisms are closed under vertical composition. -/
theorem CellCompatible.comp {f g k : a ⟶ a'} {γ : CellOver S h h' f} {δ : CellOver S h h' g}
    {ε : CellOver S h h' k} {η : f ⟶ g} {θ : g ⟶ k} (hη : CellCompatible γ δ η)
    (hθ : CellCompatible δ ε θ) : CellCompatible γ ε (η ≫ θ) := fun x => by
  have hr : rightMap₂ (η ≫ θ) x = rightMap₂ η x ≫ rightMap₂ θ x :=
    (tensorRightBy S x).map₂_comp η θ
  have hl : leftMap₂ x (η ≫ θ) = leftMap₂ x η ≫ leftMap₂ x θ :=
    (tensorLeftBy S x).map₂_comp η θ
  rw [hr, hl, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, hθ x, ← Category.assoc, hη x, Category.assoc]

/-- The cells over an identity 1-morphism. -/
def idCell (h : BraidFamily S a) : CellOver S h h (𝟙 a) := fun x =>
  whiskerRightIso (S.tensorIdIso a x) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (S.tensorIdIso x a).symm

/-- The cells over a composite 1-morphism, pasted from those of the factors. -/
def compCell {f : a ⟶ a'} {g : a' ⟶ a''} (γ : CellOver S h h' f)
    (δ : CellOver S h' h'' g) : CellOver S h h'' (f ≫ g) := fun x =>
  whiskerRightIso (rightComp f g x) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (δ x) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (γ x) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (leftComp x f g).symm

end Cells

section Tensor

variable {a b c a' b' : M}

/-- The composite half-braiding `(a ⊗ b) ⊗ x ⟶ x ⊗ (a ⊗ b)` of a tensor product: first `b` and
then `a` passes `x`. -/
def tensorFamily (h : BraidFamily S a) (k : BraidFamily S b) :
    BraidFamily S (S.tensorObj a b) := fun x =>
  S.assocApp a b x ≫ S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫
    S.tensorHom (h x) (𝟙 b) ≫ S.assocApp x a b

variable {h : BraidFamily S a} {k : BraidFamily S b}

/-- The naturality squares of the composite half-braiding of a tensor product. -/
def tensorFamilySquares (n : FamilySquares S h) (m : FamilySquares S k) :
    FamilySquares S (tensorFamily h k) := fun g =>
  whiskerRightIso (S.tensorHomIso (S.tensorIdIso a b).symm (Iso.refl g)) _ ≪≫
    pasteNat (S.assocNat (𝟙 a) (𝟙 b) g)
      (pasteNat (S.tensorNat (idNat (𝟙 a)) (m g))
        (pasteNat (S.assocInvNat (𝟙 a) g (𝟙 b))
          (pasteNat (S.tensorNat (n g) (idNat (𝟙 b))) (S.assocNat g (𝟙 a) (𝟙 b))))) ≪≫
    whiskerLeftIso _ (S.tensorHomIso (Iso.refl g) (S.tensorIdIso a b))

/-- The cells over `f ⊗ g` between composite half-braidings, pasted from cells over `f` and
over `g`. -/
def tensorCell {h' : BraidFamily S a'} {k' : BraidFamily S b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (γ : CellOver S h h' f) (δ : CellOver S k k' g) :
    CellOver S (tensorFamily h k) (tensorFamily h' k') (S.tensorHom f g) := fun x =>
  pasteNat (S.assocNat f g (𝟙 x))
    (pasteNat (S.tensorNat (idNat f) (δ x))
      (pasteNat (S.assocInvNat f (𝟙 x) g)
        (pasteNat (S.tensorNat (γ x) (idNat g)) (S.assocNat (𝟙 x) f g))))

/-- The two paths `(a⁻¹ ⊗ 1), a` and `a, 1 ⊗ a, a⁻¹` from `(A ⊗ (B ⊗ C)) ⊗ D` to
`(A ⊗ B) ⊗ (C ⊗ D)` are isomorphic by the pentagonator. -/
def pentagonLeftIso (π : Pentagonator S) (A B C D : M) :
    S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.assocApp (S.tensorObj A B) C D ≅
      S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≫
        S.assocInvApp A B (S.tensorObj C D) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso
      (S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.assocApp (S.tensorObj A B) C D)
      (S.assocUnitIso A B (S.tensorObj C D)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (S.tensorHom (S.assocInvApp A B C) (𝟙 D)) (π.app A B C D).symm)
      (S.assocInvApp A B (S.tensorObj C D)) ≪⊗≫
    whiskerRightIso (S.whiskerTensorRight (S.assocCounitIso A B C).symm D).symm
      (S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≫
        S.assocInvApp A B (S.tensorObj C D)) ≪⊗≫ Iso.refl _

/-- The two paths `a, 1 ⊗ a⁻¹` and `a⁻¹, a ⊗ 1, a` from `(C ⊗ D) ⊗ (A ⊗ B)` to
`C ⊗ ((D ⊗ A) ⊗ B)` are isomorphic by the pentagonator. -/
def pentagonRightIso (π : Pentagonator S) (C D A B : M) :
    S.assocApp C D (S.tensorObj A B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B) ≅
      S.assocInvApp (S.tensorObj C D) A B ≫ S.tensorHom (S.assocApp C D A) (𝟙 B) ≫
        S.assocApp C (S.tensorObj D A) B :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (S.assocCounitIso (S.tensorObj C D) A B).symm
      (S.assocApp C D (S.tensorObj A B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (S.assocInvApp (S.tensorObj C D) A B) (π.app C D A B).symm)
      (S.tensorHom (𝟙 C) (S.assocInvApp D A B)) ≪⊗≫
    whiskerLeftIso (S.assocInvApp (S.tensorObj C D) A B ≫
        S.tensorHom (S.assocApp C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A) B)
      (S.whiskerTensorLeft C (S.assocUnitIso D A B)).symm ≪⊗≫ Iso.refl _

variable (π : Pentagonator S)

/-- `h_x` on the left factor and `k_y` on the right factor change their order, past a
pentagonator: the middle of the monoidality cell of a tensor product. -/
def interchangePast (h : BraidFamily S a) (k : BraidFamily S b) (x y : M) :
    S.tensorHom (S.tensorHom (h x) (𝟙 b)) (𝟙 y) ≫ S.tensorHom (S.assocApp x a b) (𝟙 y) ≫
        S.assocApp x (S.tensorObj a b) y ≫ S.tensorHom (𝟙 x) (S.assocApp a b y) ≫
        S.tensorHom (𝟙 x) (S.tensorHom (𝟙 a) (k y)) ≅
      S.assocApp (S.tensorObj a x) b y ≫ S.tensorHom (𝟙 (S.tensorObj a x)) (k y) ≫
        S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫ S.assocApp x a (S.tensorObj y b) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.tensorHom (h x) (𝟙 b)) (𝟙 y))
      (whiskerRightIso (π.app x a b y) (S.tensorHom (𝟙 x) (S.tensorHom (𝟙 a) (k y)))) ≪⊗≫
    whiskerRightIso (S.assocNat (h x) (𝟙 b) (𝟙 y) ≪≫
        whiskerLeftIso _ (S.tensorHomIso (Iso.refl (h x)) (S.tensorIdIso b y)))
      (S.assocApp x a (S.tensorObj b y) ≫ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 a) (k y))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a x) b y ≫ S.tensorHom (h x) (𝟙 (S.tensorObj b y)))
      ((S.assocNat (𝟙 x) (𝟙 a) (k y)).symm ≪≫
        whiskerRightIso (S.tensorHomIso (S.tensorIdIso x a) (Iso.refl (k y))) _) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a x) b y)
      (whiskerRightIso (S.tensorInterchange (h x) (k y))
        (S.assocApp x a (S.tensorObj y b))) ≪⊗≫ Iso.refl _

/-- The two half-braidings of `b`, brought together inside `1_a ⊗ -`. -/
def gatherRight (k : BraidFamily S b) (x y : M) :
    S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫ S.tensorHom (S.assocInvApp a x b) (𝟙 y) ≫
        S.assocApp (S.tensorObj a x) b y ≫ S.tensorHom (𝟙 (S.tensorObj a x)) (k y) ≅
      S.assocApp a (S.tensorObj b x) y ≫ S.tensorHom (𝟙 a) (S.tensorHom (k x) (𝟙 y)) ≫
        S.tensorHom (𝟙 a) (S.assocApp x b y) ≫ S.tensorHom (𝟙 a) (S.tensorHom (𝟙 x) (k y)) ≫
        S.assocInvApp a x (S.tensorObj y b) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 y))
      (whiskerRightIso (pentagonLeftIso π a x b y)
        (S.tensorHom (𝟙 (S.tensorObj a x)) (k y))) ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫
        S.assocApp a (S.tensorObj x b) y ≫ S.tensorHom (𝟙 a) (S.assocApp x b y))
      (whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso a x).symm (Iso.refl (k y))) ≪≫
        (S.assocInvNat (𝟙 a) (𝟙 x) (k y)).symm) ≪⊗≫
    whiskerRightIso (S.assocNat (𝟙 a) (k x) (𝟙 y))
      (S.tensorHom (𝟙 a) (S.assocApp x b y) ≫ S.tensorHom (𝟙 a) (S.tensorHom (𝟙 x) (k y)) ≫
        S.assocInvApp a x (S.tensorObj y b)) ≪⊗≫ Iso.refl _

/-- The two half-braidings of `a`, brought together inside `- ⊗ 1_b`. -/
def gatherLeft (h : BraidFamily S a) (x y : M) :
    S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫ S.assocApp x a (S.tensorObj y b) ≫
        S.tensorHom (𝟙 x) (S.assocInvApp a y b) ≫ S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)) ≅
      S.assocInvApp (S.tensorObj a x) y b ≫ S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 b) ≫
        S.tensorHom (S.assocApp x a y) (𝟙 b) ≫ S.tensorHom (S.tensorHom (𝟙 x) (h y)) (𝟙 b) ≫
        S.assocApp x (S.tensorObj y a) b :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (S.tensorHom (h x) (𝟙 (S.tensorObj y b)))
      (whiskerRightIso (pentagonRightIso π x a y b)
        (S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)))) ≪⊗≫
    whiskerLeftIso (S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫
        S.assocInvApp (S.tensorObj x a) y b ≫ S.tensorHom (S.assocApp x a y) (𝟙 b))
      (S.assocNat (𝟙 x) (h y) (𝟙 b)).symm ≪⊗≫
    whiskerRightIso (whiskerRightIso
          (S.tensorHomIso (Iso.refl (h x)) (S.tensorIdIso y b).symm) _ ≪≫
        S.assocInvNat (h x) (𝟙 y) (𝟙 b))
      (S.tensorHom (S.assocApp x a y) (𝟙 b) ≫ S.tensorHom (S.tensorHom (𝟙 x) (h y)) (𝟙 b) ≫
        S.assocApp x (S.tensorObj y a) b) ≪⊗≫ Iso.refl _

/-- The associators between the two monoidality cells of the factors, moved to the outside. -/
def middleAssociators (x y : M) :
    S.tensorHom (𝟙 a) (S.assocApp x y b) ≫ S.assocInvApp a x (S.tensorObj y b) ≫
        S.assocInvApp (S.tensorObj a x) y b ≅
      S.assocInvApp a (S.tensorObj x y) b ≫ S.tensorHom (S.assocInvApp a x y) (𝟙 b) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (S.assocCounitIso a (S.tensorObj x y) b).symm
      (S.tensorHom (𝟙 a) (S.assocApp x y b) ≫ S.assocInvApp a x (S.tensorObj y b) ≫
        S.assocInvApp (S.tensorObj a x) y b) ≪⊗≫
    whiskerLeftIso (S.assocInvApp a (S.tensorObj x y) b)
      (whiskerRightIso (pentagonLeftIso π a x y b).symm
        (S.assocInvApp (S.tensorObj a x) y b)) ≪⊗≫
    whiskerLeftIso (S.assocInvApp a (S.tensorObj x y) b ≫ S.tensorHom (S.assocInvApp a x y) (𝟙 b))
      (S.assocUnitIso (S.tensorObj a x) y b).symm ≪⊗≫ Iso.refl _

/-- The monoidality cell of the composite half-braiding of a tensor product in the Drinfeld
centre, in which first `b` and then `a` passes an object: it is pasted from the monoidality cells
of the two factors, the interchange and six components of the pentagonator.

See more: standard textbooks
Convention: the cell runs from `a ≫ h_{x ⊗ y} ≫ a` to `(h_x ⊗ 1) ≫ a ≫ (1 ⊗ h_y)`, as in a half-braiding, and it is defined for any such cells of the factors. -/
def tensorMonoidality (Rh : ∀ x y, MonoidalityCell S h x y)
    (Rk : ∀ x y, MonoidalityCell S k x y) (x y : M) :
    MonoidalityCell S (tensorFamily h k) x y :=
  show S.assocApp (S.tensorObj a b) x y ≫
      (S.assocApp a b (S.tensorObj x y) ≫ S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫
        S.assocInvApp a (S.tensorObj x y) b ≫ S.tensorHom (h (S.tensorObj x y)) (𝟙 b) ≫
        S.assocApp (S.tensorObj x y) a b) ≫ S.assocApp x y (S.tensorObj a b) ≅
    S.tensorHom (S.assocApp a b x ≫ S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫
        S.tensorHom (h x) (𝟙 b) ≫ S.assocApp x a b) (𝟙 y) ≫
      S.assocApp x (S.tensorObj a b) y ≫
      S.tensorHom (𝟙 x) (S.assocApp a b y ≫ S.tensorHom (𝟙 a) (k y) ≫ S.assocInvApp a y b ≫
        S.tensorHom (h y) (𝟙 b) ≫ S.assocApp y a b) from Iso.symm <|
  whiskerRightIso (rightComp _ _ y ≪≫ whiskerLeftIso _ (rightComp _ _ y ≪≫
      whiskerLeftIso _ (rightComp _ _ y ≪≫ whiskerLeftIso _ (rightComp _ _ y)))) _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (leftComp x _ _ ≪≫ whiskerLeftIso _ (leftComp x _ _ ≪≫
      whiskerLeftIso _ (leftComp x _ _ ≪≫ whiskerLeftIso _ (leftComp x _ _))))) ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.assocApp a b x) (𝟙 y) ≫
        S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 y) ≫ S.tensorHom (S.assocInvApp a x b) (𝟙 y))
      (whiskerRightIso (interchangePast π h k x y)
        (S.tensorHom (𝟙 x) (S.assocInvApp a y b) ≫
          S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)) ≫
          S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.assocApp a b x) (𝟙 y))
      (whiskerRightIso (gatherRight π k x y)
        (S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫ S.assocApp x a (S.tensorObj y b) ≫
          S.tensorHom (𝟙 x) (S.assocInvApp a y b) ≫
          S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)) ≫
          S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.tensorHom (S.assocApp a b x) (𝟙 y) ≫ S.assocApp a (S.tensorObj b x) y)
      (whiskerRightIso (S.tensorLeftIso3 a (Rk x y).symm)
        (S.assocInvApp a x (S.tensorObj y b) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫
          S.assocApp x a (S.tensorObj y b) ≫ S.tensorHom (𝟙 x) (S.assocInvApp a y b) ≫
          S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)) ≫
          S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerRightIso (π.app a b x y)
      (S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫ S.tensorHom (𝟙 a) (S.assocApp x y b) ≫
        S.assocInvApp a x (S.tensorObj y b) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj y b)) ≫
        S.assocApp x a (S.tensorObj y b) ≫ S.tensorHom (𝟙 x) (S.assocInvApp a y b) ≫
        S.tensorHom (𝟙 x) (S.tensorHom (h y) (𝟙 b)) ≫
        S.tensorHom (𝟙 x) (S.assocApp y a b)) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) x y ≫ S.assocApp a b (S.tensorObj x y) ≫
        S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫ S.tensorHom (𝟙 a) (S.assocApp x y b) ≫
        S.assocInvApp a x (S.tensorObj y b))
      (whiskerRightIso (gatherLeft π h x y) (S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) x y ≫ S.assocApp a b (S.tensorObj x y) ≫
        S.tensorHom (𝟙 a) (k (S.tensorObj x y)))
      (whiskerRightIso (middleAssociators π x y)
        (S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 b) ≫ S.tensorHom (S.assocApp x a y) (𝟙 b) ≫
          S.tensorHom (S.tensorHom (𝟙 x) (h y)) (𝟙 b) ≫
          S.assocApp x (S.tensorObj y a) b ≫ S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) x y ≫ S.assocApp a b (S.tensorObj x y) ≫
        S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫ S.assocInvApp a (S.tensorObj x y) b ≫
        S.tensorHom (S.assocInvApp a x y) (𝟙 b))
      (whiskerRightIso (S.tensorRightIso3 (Rh x y).symm b)
        (S.assocApp x (S.tensorObj y a) b ≫ S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) x y ≫ S.assocApp a b (S.tensorObj x y) ≫
        S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫ S.assocInvApp a (S.tensorObj x y) b)
      (whiskerRightIso (S.whiskerTensorRight (S.assocCounitIso a x y).symm b).symm
        (S.tensorHom (h (S.tensorObj x y)) (𝟙 b) ≫ S.tensorHom (S.assocApp x y a) (𝟙 b) ≫
          S.assocApp x (S.tensorObj y a) b ≫ S.tensorHom (𝟙 x) (S.assocApp y a b))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) x y ≫ S.assocApp a b (S.tensorObj x y) ≫
        S.tensorHom (𝟙 a) (k (S.tensorObj x y)) ≫ S.assocInvApp a (S.tensorObj x y) b ≫
        S.tensorHom (h (S.tensorObj x y)) (𝟙 b))
      (π.app x y a b) ≪⊗≫ Iso.refl _

/-- The cells that make the associator `(a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c)` a 1-morphism of the Drinfeld
centre between the two composite half-braidings of a threefold tensor product, pasted from the
naturality of the associator and four components of the pentagonator.

See more: standard textbooks
Convention: the cells at `x` run from `(a ⊗ 1_x) ≫ h'_x` to `h_x ≫ (1_x ⊗ a)`, as for every 1-morphism of the centre. -/
def associatorCell (h : BraidFamily S a) (k : BraidFamily S b) (l : BraidFamily S c) :
    CellOver S (tensorFamily (tensorFamily h k) l) (tensorFamily h (tensorFamily k l))
      (S.assocApp a b c) := fun x =>
  show S.tensorHom (S.assocApp a b c) (𝟙 x) ≫
      S.assocApp a (S.tensorObj b c) x ≫
        S.tensorHom (𝟙 a) (S.assocApp b c x ≫ S.tensorHom (𝟙 b) (l x) ≫ S.assocInvApp b x c ≫
          S.tensorHom (k x) (𝟙 c) ≫ S.assocApp x b c) ≫
        S.assocInvApp a x (S.tensorObj b c) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫
        S.assocApp x a (S.tensorObj b c) ≅
    (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c ≫
        S.tensorHom (S.assocApp a b x ≫ S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫
          S.tensorHom (h x) (𝟙 b) ≫ S.assocApp x a b) (𝟙 c) ≫
        S.assocApp x (S.tensorObj a b) c) ≫ S.tensorHom (𝟙 x) (S.assocApp a b c) from
  whiskerLeftIso _ (whiskerLeftIso (S.assocApp a (S.tensorObj b c) x) (whiskerRightIso
    (leftComp a _ _ ≪≫ whiskerLeftIso _ (leftComp a _ _ ≪≫ whiskerLeftIso _ (leftComp a _ _ ≪≫
      whiskerLeftIso _ (leftComp a _ _)))) _)) ≪⊗≫
    whiskerRightIso (π.app a b c x)
      (S.tensorHom (𝟙 a) (S.tensorHom (𝟙 b) (l x)) ≫ S.tensorHom (𝟙 a) (S.assocInvApp b x c) ≫
        S.tensorHom (𝟙 a) (S.tensorHom (k x) (𝟙 c)) ≫ S.tensorHom (𝟙 a) (S.assocApp x b c) ≫
        S.assocInvApp a x (S.tensorObj b c) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫
        S.assocApp x a (S.tensorObj b c)) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x)
      (whiskerRightIso ((S.assocNat (𝟙 a) (𝟙 b) (l x)).symm ≪≫
          whiskerRightIso (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl (l x))) _)
        (S.tensorHom (𝟙 a) (S.assocInvApp b x c) ≫
          S.tensorHom (𝟙 a) (S.tensorHom (k x) (𝟙 c)) ≫ S.tensorHom (𝟙 a) (S.assocApp x b c) ≫
          S.assocInvApp a x (S.tensorObj b c) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫
          S.assocApp x a (S.tensorObj b c))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x))
      (whiskerRightIso (pentagonRightIso π a b x c)
        (S.tensorHom (𝟙 a) (S.tensorHom (k x) (𝟙 c)) ≫ S.tensorHom (𝟙 a) (S.assocApp x b c) ≫
          S.assocInvApp a x (S.tensorObj b c) ≫ S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫
          S.assocApp x a (S.tensorObj b c))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c ≫ S.tensorHom (S.assocApp a b x) (𝟙 c))
      (whiskerRightIso (S.assocNat (𝟙 a) (k x) (𝟙 c)).symm
        (S.tensorHom (𝟙 a) (S.assocApp x b c) ≫ S.assocInvApp a x (S.tensorObj b c) ≫
          S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫ S.assocApp x a (S.tensorObj b c))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c ≫ S.tensorHom (S.assocApp a b x) (𝟙 c) ≫
        S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 c))
      (whiskerRightIso (pentagonLeftIso π a x b c).symm
        (S.tensorHom (h x) (𝟙 (S.tensorObj b c)) ≫ S.assocApp x a (S.tensorObj b c))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c ≫ S.tensorHom (S.assocApp a b x) (𝟙 c) ≫
        S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 c) ≫ S.tensorHom (S.assocInvApp a x b) (𝟙 c))
      (whiskerRightIso (whiskerLeftIso _
            (S.tensorHomIso (Iso.refl (h x)) (S.tensorIdIso b c).symm) ≪≫
          (S.assocNat (h x) (𝟙 b) (𝟙 c)).symm)
        (S.assocApp x a (S.tensorObj b c))) ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c ≫ S.tensorHom (S.assocApp a b x) (𝟙 c) ≫
        S.tensorHom (S.tensorHom (𝟙 a) (k x)) (𝟙 c) ≫ S.tensorHom (S.assocInvApp a x b) (𝟙 c) ≫
        S.tensorHom (S.tensorHom (h x) (𝟙 b)) (𝟙 c))
      (π.app x a b c).symm ≪⊗≫
    whiskerLeftIso (S.assocApp (S.tensorObj a b) c x ≫ S.tensorHom (𝟙 (S.tensorObj a b)) (l x) ≫
        S.assocInvApp (S.tensorObj a b) x c)
      (whiskerRightIso (rightComp (S.assocApp a b x) _ c ≪≫
          whiskerLeftIso _ (rightComp (S.tensorHom (𝟙 a) (k x)) _ c ≪≫
          whiskerLeftIso _ (rightComp (S.assocInvApp a x b) _ c ≪≫
          whiskerLeftIso _ (rightComp (S.tensorHom (h x) (𝟙 b)) (S.assocApp x a b) c)))).symm
        (S.assocApp x (S.tensorObj a b) c ≫ S.tensorHom (𝟙 x) (S.assocApp a b c))) ≪⊗≫
    Iso.refl _

/-- The cells that make the braiding `h_c : a ⊗ c ⟶ c ⊗ a` of the Drinfeld centre a 1-morphism
between the composite half-braidings, pasted from the monoidality of `h` at `(c, x)` and `(x, c)`
and its naturality at the half-braiding `l_x` of `c`.

See more: standard textbooks
Convention: the braiding of two objects of the centre is the half-braiding of the first at the second, so its cell at `x` runs from `(h_c ⊗ 1_x) ≫ (l ⊗ h)_x` to `(h ⊗ l)_x ≫ (1_x ⊗ h_c)`. -/
def braidingCell {h : BraidFamily S a} (n : FamilySquares S h)
    (Rh : ∀ x y, MonoidalityCell S h x y) (l : BraidFamily S c) :
    CellOver S (tensorFamily h l) (tensorFamily l h) (h c) := fun x =>
  show S.tensorHom (h c) (𝟙 x) ≫ S.assocApp c a x ≫ S.tensorHom (𝟙 c) (h x) ≫
      S.assocInvApp c x a ≫ S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a ≅
    (S.assocApp a c x ≫ S.tensorHom (𝟙 a) (l x) ≫ S.assocInvApp a x c ≫
      S.tensorHom (h x) (𝟙 c) ≫ S.assocApp x a c) ≫ S.tensorHom (𝟙 x) (h c) from
  Iso.refl _ ≪⊗≫
    whiskerRightIso (Rh c x).symm
      (S.assocInvApp c x a ≫ S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a) ≪⊗≫
    whiskerLeftIso (S.assocApp a c x ≫ h (S.tensorObj c x))
      (whiskerRightIso (S.assocUnitIso c x a).symm
        (S.tensorHom (l x) (𝟙 a) ≫ S.assocApp x c a)) ≪⊗≫
    whiskerLeftIso (S.assocApp a c x) (whiskerRightIso (n (l x)).symm (S.assocApp x c a)) ≪⊗≫
    whiskerLeftIso (S.assocApp a c x ≫ S.tensorHom (𝟙 a) (l x))
      (whiskerRightIso (S.assocCounitIso a x c).symm
        (h (S.tensorObj x c) ≫ S.assocApp x c a)) ≪⊗≫
    whiskerLeftIso (S.assocApp a c x ≫ S.tensorHom (𝟙 a) (l x) ≫ S.assocInvApp a x c)
      (Rh x c) ≪⊗≫ Iso.refl _

/-- The hexagonator `S` of the centre: the half-braiding of `a ⊗ b`, freed of its outer
associators. -/
def hexagonCell (h : BraidFamily S a) (k : BraidFamily S b) (x : M) :
    S.assocInvApp a b x ≫ tensorFamily h k x ≫ S.assocInvApp x a b ≅
      S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫ S.tensorHom (h x) (𝟙 b) :=
  show S.assocInvApp a b x ≫ (S.assocApp a b x ≫ S.tensorHom (𝟙 a) (k x) ≫
      S.assocInvApp a x b ≫ S.tensorHom (h x) (𝟙 b) ≫ S.assocApp x a b) ≫
      S.assocInvApp x a b ≅
    S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫ S.tensorHom (h x) (𝟙 b) from
  Iso.refl _ ≪⊗≫ whiskerRightIso (S.assocCounitIso a b x)
      (S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫ S.tensorHom (h x) (𝟙 b) ≫
        S.assocApp x a b ≫ S.assocInvApp x a b) ≪⊗≫
    whiskerLeftIso (S.tensorHom (𝟙 a) (k x) ≫ S.assocInvApp a x b ≫ S.tensorHom (h x) (𝟙 b))
      (S.assocUnitIso x a b).symm ≪⊗≫ Iso.refl _

end Tensor

section Cocycle

variable {a : M} {h : BraidFamily S a}

/-- One side of the cocycle law at `x, y, z`, through the monoidality cell at `(x, y ⊗ z)`. -/
def cocycleA (π : Pentagonator S) (n : FamilySquares S h)
    (R : ∀ x y, MonoidalityCell S h x y) (x y z : M) :
    S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫
        h (S.tensorObj (S.tensorObj x y) z) ≫ S.assocApp (S.tensorObj x y) z a ≫
        S.assocApp x y (S.tensorObj z a) ⟶
      S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z ≫ S.tensorHom (𝟙 x) (S.assocApp a y z) ≫
        S.tensorHom (𝟙 x) (h (S.tensorObj y z)) ≫ S.tensorHom (𝟙 x) (S.assocApp y z a) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫
      h (S.tensorObj (S.tensorObj x y) z)) ◁ (π.app x y z a).inv ⊗≫
    ((S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z) ◁
        (n (S.assocApp x y z)).inv) ▷
      (S.assocApp x (S.tensorObj y z) a ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (π.app a x y z).hom ▷ (h (S.tensorObj x (S.tensorObj y z)) ≫
      S.assocApp x (S.tensorObj y z) a ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (S.assocApp (S.tensorObj a x) y z ◁ (R x (S.tensorObj y z)).hom) ▷
      S.tensorHom (𝟙 x) (S.assocApp y z a) ⊗≫
    (S.assocNat (h x) (𝟙 y) (𝟙 z) ≪≫ whiskerLeftIso _
        (S.tensorHomIso (Iso.refl (h x)) (S.tensorIdIso y z))).inv ▷
      (S.assocApp x a (S.tensorObj y z) ≫ S.tensorHom (𝟙 x) (h (S.tensorObj y z)) ≫
        S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫
    (S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 z) ◁ (π.app x a y z).inv) ▷
      (S.tensorHom (𝟙 x) (h (S.tensorObj y z)) ≫ S.tensorHom (𝟙 x) (S.assocApp y z a)) ⊗≫ 𝟙 _

/-- The other side of the cocycle law, through the monoidality cell at `(x ⊗ y, z)`. -/
def cocycleB (π : Pentagonator S) (R : ∀ x y, MonoidalityCell S h x y) (x y z : M) :
    S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.assocApp a (S.tensorObj x y) z ≫
        h (S.tensorObj (S.tensorObj x y) z) ≫ S.assocApp (S.tensorObj x y) z a ≫
        S.assocApp x y (S.tensorObj z a) ⟶
      S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z ≫ S.tensorHom (𝟙 x) (S.assocApp a y z) ≫
        S.tensorHom (𝟙 x) (h (S.tensorObj y z)) ≫ S.tensorHom (𝟙 x) (S.assocApp y z a) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp a x y) (𝟙 z) ◁ (R (S.tensorObj x y) z).hom) ▷
      S.assocApp x y (S.tensorObj z a) ⊗≫
    (S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.tensorHom (h (S.tensorObj x y)) (𝟙 z) ≫
        S.assocApp (S.tensorObj x y) a z) ◁
      (whiskerRightIso (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl (h z))) _ ≪≫
        S.assocNat (𝟙 x) (𝟙 y) (h z)).hom ⊗≫
    ((S.tensorHom (S.assocApp a x y) (𝟙 z) ≫ S.tensorHom (h (S.tensorObj x y)) (𝟙 z)) ◁
        (π.app x y a z).inv) ▷ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (h z)) ⊗≫
    (S.tensorRightIso3 (R x y) z).hom ▷
      (S.assocApp x (S.tensorObj y a) z ≫ S.tensorHom (𝟙 x) (S.assocApp y a z) ≫
        S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (h z))) ⊗≫
    ((S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z)) ◁
        (S.assocNat (𝟙 x) (h y) (𝟙 z)).hom) ▷
      (S.tensorHom (𝟙 x) (S.assocApp y a z) ≫ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (h z))) ⊗≫
    (S.tensorHom (S.tensorHom (h x) (𝟙 y)) (𝟙 z) ≫ S.tensorHom (S.assocApp x a y) (𝟙 z) ≫
        S.assocApp x (S.tensorObj a y) z) ◁ (S.tensorLeftIso3 x (R y z).symm).hom ⊗≫ 𝟙 _

end Cocycle

variable (C : MonoidalBicategory M)

/-- A **half-braiding** of an object `a` of a monoidal bicategory `C`, making `a` an object of
the Drinfeld centre of `C`: an equivalence `h_x : a ⊗ x ⟶ x ⊗ a` pseudonatural in `x`, with an
invertible modification `R` which compares `h_{x ⊗ y}` with `h_x ⊗ 1` and `1 ⊗ h_y` and which is
coherent at three objects.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: composition is diagrammatic and the associators are written out, so `R` runs from `a ≫ h_{x ⊗ y} ≫ a` to `(h_x ⊗ 1) ≫ a ≫ (1 ⊗ h_y)`; a condition at the unit object is not a separate field, as for the braidings of the library, since it follows from the others. -/
structure TwoHalfBraiding (a : M) where
  /-- The half-braiding `h`, with its naturality cells. -/
  braid : tensorLeftBy C.toTensorAssociator a ⟶ tensorRightBy C.toTensorAssociator a
  /-- Each component of the half-braiding is an equivalence. -/
  isEquivalence : braid.IsPseudonaturalEquivalence
  /-- The monoidality cell `R_{x,y}`. -/
  monoidality (x y : M) : MonoidalityCell C.toTensorAssociator braid.app x y
  /-- `R` is a modification. -/
  monoidality_naturality {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y') :
    C.tensorHom (C.tensorHom (𝟙 a) g) g' ◁ (monoidality x' y').hom ≫
        (pasteNat (C.tensorNat (braid.naturality g) (idNat g'))
          (pasteNat (C.assocNat g (𝟙 a) g')
            (C.tensorNat (idNat g) (braid.naturality g')))).hom =
      (pasteNat (C.assocNat (𝟙 a) g g')
          (pasteNat (braid.naturality (C.tensorHom g g')) (C.assocNat g g' (𝟙 a)))).hom ≫
        (monoidality x y).hom ▷ C.tensorHom g (C.tensorHom g' (𝟙 a))
  /-- The two ways to decompose `h` at `x ⊗ y ⊗ z` agree. -/
  cocycle (x y z : M) :
    cocycleA C.pentagonator (fun g => braid.naturality g) monoidality x y z =
      cocycleB C.pentagonator monoidality x y z

namespace TwoHalfBraiding

variable {C}
variable {a b : M}

/-- The components `h_x : a ⊗ x ⟶ x ⊗ a`. -/
abbrev app (h : TwoHalfBraiding C a) : BraidFamily C.toTensorAssociator a := h.braid.app

/-- The naturality cells of the components. -/
abbrev squares (h : TwoHalfBraiding C a) : FamilySquares C.toTensorAssociator h.app :=
  fun g => h.braid.naturality g

/-- A **1-morphism of the Drinfeld centre** from `(a, h)` to `(b, k)`: a 1-morphism `hom : a ⟶ b`
of `C` with invertible 2-morphisms `(hom ⊗ 1) ≫ k_x ≅ h_x ≫ (1 ⊗ hom)` that are natural and
monoidal in `x`. The 2-morphisms of the centre from one of these to another are the
2-morphisms of `C` between their underlying 1-morphisms that commute with these cells.

See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: composition is diagrammatic and the cells run from `(hom ⊗ 1) ≫ k_x` to `h_x ≫ (1 ⊗ hom)`, so they are the inverses of the printed cells. -/
structure Hom (h : TwoHalfBraiding C a) (k : TwoHalfBraiding C b) where
  /-- The underlying 1-morphism. -/
  hom : a ⟶ b
  /-- The cells `γ_x`. -/
  cell : CellOver C.toTensorAssociator h.app k.app hom
  /-- The cells are natural in `x`. -/
  natural : CellNatural h.squares k.squares cell
  /-- The cells are monoidal in `x`. -/
  monoidal : CellMonoidal h.monoidality k.monoidality cell

variable {h : TwoHalfBraiding C a} {k : TwoHalfBraiding C b}

/-- The category of 1-morphisms of the centre between two objects: a morphism is a 2-morphism of
`C` compatible with the cells. -/
instance Hom.category : Category (Hom h k) where
  Hom f g := {η : f.hom ⟶ g.hom // CellCompatible f.cell g.cell η}
  id f := ⟨𝟙 f.hom, CellCompatible.id f.cell⟩
  comp η θ := ⟨η.1 ≫ θ.1, η.2.comp θ.2⟩

end TwoHalfBraiding

end HigherFusion

end
