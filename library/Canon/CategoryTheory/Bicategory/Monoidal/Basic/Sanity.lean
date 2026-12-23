import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.Gray
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalUnit
import Canon.CategoryTheory.Bicategory.Monoidal.Unitors
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.DoubleDeloop
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.Bicategory.InterchangeModel
import Canon.Lemmas.Bicategory.LocallyDiscreteCells
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.OrdDeloopCells
import Canon.Lemmas.Bicategory.UnitTwist
import Canon.Lemmas.Checks.MonoidalBicategory.ConjugatedAssociator
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Morita.SymmetricMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the data of a monoidal bicategory

Four families of examples are used.

* The double delooping `B²A` of an abelian group `A` (one object, one 1-cell, 2-cells the elements
  of `A`), with the tensor homomorphism that sends a pair of 2-cells `(η, θ)` to `η + φ θ` and has
  composition constraint `c`. Here every 2-cell of the structure is an element of `A`, so that the
  direction and the number of occurrences of each cell in a pasting can be read off.
* The locally discrete bicategory of a monoidal category `C`, where the tensor product, the
  associator and the unitors are those of `C`; for a free monoidal category the tensor is not
  associative on objects.
* The bicategory `OrdDeloop G A` of a preordered monoid `G` with monotone sum (objects `G`, a
  1-cell from `a` to `b` when `a ≤ b`, 2-cells the elements of `A`). It has 1-cells between
  distinct objects, so that the modification law of a pentagonator is a condition on its
  components there, and several objects, so that the associahedron axiom is the 4-cocycle
  equation in five variables.
* The locally discrete bicategory of the one-object category of a commutative group `G` (one
  object, 1-cells the elements of `G`), with the product of `G` as tensor and an associator and
  unitors whose components are chosen elements of `G`. Here the component of a transformation
  and that of its inverse are distinct 1-cells with the same source and target, so that the
  direction of the associator and of the unitors can be read off.

The first and the fourth family each contain a Gray monoid, `deloopGray A` and `oneObjGray G`:
the last two sections compare the tensor homomorphism, the associator, the pentagonator, the
unitors and the 2-unitors of these families with the tensor and the identities of the Gray
monoid.

The bicategory of algebras, bimodules and maps of bimodules over a commutative ring shows the
tensor product of 2-cells and the tensorator on elements, and the tensor unit with its unitors.

Every bicategory with tensor product and associator has a 1-skeletal and a skeletal replacement,
with the associator conjugated from the given one.

A last part tests the 2-unitors in the models of the library: the values that the unit axioms
force, their uniqueness for monoidal categories and for the cartesian product of categories, and
a twisted unit without 2-unitors.
-/

namespace CategoryTheory.Bicategory.BasicSanity

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Product

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁] {C₂ : Type u₄} [Bicategory.{w₄, v₄} C₂]
  (F : B₁ ⥤ᵖ C₁) (G : B₂ ⥤ᵖ C₂)

/-- The product of two homomorphisms acts on 2-cells componentwise. -/
theorem prod_map₂ {X Y : B₁ × B₂} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.prod G).map₂ η = F.map₂ η.1 ×ₘ G.map₂ η.2 := rfl

/-- The unit constraint of a product of two homomorphisms is the pair of their unit
constraints. -/
theorem prod_mapId (X : B₁ × B₂) :
    (F.prod G).mapId X = Iso.prod (F.mapId X.1) (G.mapId X.2) := rfl

/-- The composition constraint of a product of two homomorphisms is the pair of their
composition constraints. -/
theorem prod_mapComp {X Y Z : B₁ × B₂} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.prod G).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2) := rfl

/-- The product of the identity homomorphisms of two bicategories is the identity homomorphism
of the product bicategory. -/
theorem id_prod_id :
    (Pseudofunctor.id B₁).prod (Pseudofunctor.id B₂) = Pseudofunctor.id (B₁ × B₂) := rfl

universe w₅ w₆ v₅ v₆ u₅ u₆

/-- The product is compatible with the composition of homomorphisms: the composite of the
products `F × G` and `F' × G'` is the product of the composites of `F` with `F'` and of `G`
with `G'`. -/
theorem prod_comp_prod {D₁ : Type u₅} [Bicategory.{w₅, v₅} D₁] {D₂ : Type u₆}
    [Bicategory.{w₆, v₆} D₂] (F' : C₁ ⥤ᵖ D₁) (G' : C₂ ⥤ᵖ D₂) :
    (F.prod G).comp (F'.prod G') = (F.comp F').prod (G.comp G') := rfl

variable (B₁ B₂) (B₃ : Type u₃) [Bicategory.{w₃, v₃} B₃]

/-- The reassociation of products sends the object `((X, Y), Z)` to `(X, (Y, Z))`. -/
theorem associator_obj (X : B₁) (Y : B₂) (Z : B₃) :
    (Prod.reassoc B₁ B₂ B₃).obj ((X, Y), Z) = (X, (Y, Z)) := rfl

/-- The reassociation of products reassociates triples of 2-cells. -/
theorem associator_map₂ {X Y : (B₁ × B₂) × B₃} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.map₂ η = η.1.1 ×ₘ (η.1.2 ×ₘ η.2) := rfl

/-- The unit constraint of the reassociation of products is an identity. -/
theorem associator_mapId (X : (B₁ × B₂) × B₃) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapId X = Iso.refl _ := rfl

/-- The composition constraint of the reassociation of products is an identity. -/
theorem associator_mapComp {X Y Z : (B₁ × B₂) × B₃} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapComp f g = Iso.refl _ := rfl

end Product

section Pasting

variable {M : Type u} [Bicategory.{w, v} M] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The naturality 2-cell of a composite of two strong transformations is the pasting of their
naturality 2-cells. -/
theorem naturality_comp_eq_pasteNat {F G H : B ⥤ᵖ M} (η : F ⟶ G) (θ : G ⟶ H) {a b : B}
    (f : a ⟶ b) : (η ≫ θ).naturality f = pasteNat (η.naturality f) (θ.naturality f) := rfl

/-- The naturality 2-cell of an identity transformation is the square `idNat`. -/
theorem naturality_id_eq_idNat (F : B ⥤ᵖ M) {a b : B} (f : a ⟶ b) :
    (𝟙 F : F ⟶ F).naturality f = idNat (F.map f) := rfl

/-- The identity square of an identity 1-cell is an identity 2-cell. -/
theorem idNat_id (a : M) : idNat (𝟙 a) = Iso.refl (𝟙 a ≫ 𝟙 a) := by
  ext
  simp [idNat]

/-- Pasting an identity square on the left of a square gives that square back, up to the left
unitors of its horizontal sides. -/
theorem pasteNat_idNat_left {a a' c c' : M} {u : a ⟶ a'} {w : c ⟶ c'} {x : a ⟶ c}
    {x' : a' ⟶ c'} (n : u ≫ x' ≅ x ≫ w) :
    pasteNat (idNat u) n =
      whiskerLeftIso u (λ_ x') ≪≫ n ≪≫ whiskerRightIso (λ_ x).symm w := by
  ext
  simp [pasteNat, idNat]

/-- Pasting an identity square on the right of a square gives that square back, up to the right
unitors of its horizontal sides. -/
theorem pasteNat_idNat_right {a a' c c' : M} {u : a ⟶ a'} {w : c ⟶ c'} {x : a ⟶ c}
    {x' : a' ⟶ c'} (n : u ≫ x' ≅ x ≫ w) :
    pasteNat n (idNat w) =
      whiskerLeftIso u (ρ_ x') ≪≫ n ≪≫ whiskerRightIso (ρ_ x).symm w := by
  ext
  simp [pasteNat, idNat]

end Pasting

section Tensorator

/-- A pair of 2-cells, as a 2-cell of the product of two bicategories. -/
abbrev cellPair {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
    {a a' : B₁} {b b' : B₂} {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    (f₁ ×ₘ g₁ : (a, b) ⟶ (a', b')) ⟶ (f₂ ×ₘ g₂) := (η, θ)

variable {M : Type u} [Bicategory.{w, v} M] {a a' a'' b b' b'' : M} (T : M × M ⥤ᵖ M)

/-- The tensorator is natural in its first pair of 1-cells. -/
theorem tensorator_naturality_left {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} (η : f₁ ⟶ f₂)
    (θ : g₁ ⟶ g₂) (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    T.map₂ (cellPair η θ) ▷ T.map (f' ×ₘ g') ≫ (tensorator T f₂ f' g₂ g').hom =
      (tensorator T f₁ f' g₁ g').hom ≫ T.map₂ (cellPair (η ▷ f') (θ ▷ g')) := by
  have h : T.map₂ (cellPair (η ▷ f') (θ ▷ g')) = _ :=
    T.map₂_whisker_right (cellPair η θ) (f' ×ₘ g')
  rw [h]
  simp [tensorator]

/-- The tensorator is natural in its second pair of 1-cells. -/
theorem tensorator_naturality_right (f : a ⟶ a') (g : b ⟶ b') {f₁ f₂ : a' ⟶ a''}
    {g₁ g₂ : b' ⟶ b''} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    T.map (f ×ₘ g) ◁ T.map₂ (cellPair η θ) ≫ (tensorator T f f₂ g g₂).hom =
      (tensorator T f f₁ g g₁).hom ≫ T.map₂ (cellPair (f ◁ η) (g ◁ θ)) := by
  have h : T.map₂ (cellPair (f ◁ η) (g ◁ θ)) = _ :=
    T.map₂_whisker_left (f ×ₘ g) (cellPair η θ)
  rw [h]
  simp [tensorator]

/-- Associativity law: the two ways to compose three tensors `(f ⊗ g) ≫ (f' ⊗ g') ≫ (f'' ⊗ g'')`
into `(f ≫ f' ≫ f'') ⊗ (g ≫ g' ≫ g'')` by tensorators agree, up to the associators. -/
theorem tensorator_assoc {a''' b''' : M} (f : a ⟶ a') (f' : a' ⟶ a'') (f'' : a'' ⟶ a''')
    (g : b ⟶ b') (g' : b' ⟶ b'') (g'' : b'' ⟶ b''') :
    (tensorator T f f' g g').hom ▷ T.map (f'' ×ₘ g'') ≫
        (tensorator T (f ≫ f') f'' (g ≫ g') g'').hom ≫
        T.map₂ (cellPair (α_ f f' f'').hom (α_ g g' g'').hom) =
      (α_ (T.map (f ×ₘ g)) (T.map (f' ×ₘ g')) (T.map (f'' ×ₘ g''))).hom ≫
        T.map (f ×ₘ g) ◁ (tensorator T f' f'' g' g'').hom ≫
        (tensorator T f (f' ≫ f'') g (g' ≫ g'')).hom := by
  have h : T.map₂ (cellPair (α_ f f' f'').hom (α_ g g' g'').hom) = _ :=
    T.map₂_associator (f ×ₘ g) (f' ×ₘ g') (f'' ×ₘ g'')
  rw [h]
  simp [tensorator]

variable (S : TensorAssociator M)

/-- Left unit law: the tensorator of identities with `(f, g)`, followed by the tensor of the two
left unitors, is the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` followed by the left unitor of `f ⊗ g`. -/
theorem tensorator_id_left (f : a ⟶ a') (g : b ⟶ b') :
    (tensorator S.tensor (𝟙 a) f (𝟙 b) g).hom ≫ (S.tensorHomIso (λ_ f) (λ_ g)).hom =
      (S.tensorIdIso a b).hom ▷ S.tensorHom f g ≫ (λ_ (S.tensorHom f g)).hom := by
  have h : (S.tensorHomIso (λ_ f) (λ_ g)).hom = _ := S.tensor.map₂_left_unitor (f ×ₘ g)
  rw [h]
  simp [tensorator, TensorAssociator.tensorIdIso]

/-- Right unit law: the tensorator of `(f, g)` with identities, followed by the tensor of the two
right unitors, is the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` followed by the right unitor of `f ⊗ g`. -/
theorem tensorator_id_right (f : a ⟶ a') (g : b ⟶ b') :
    (tensorator S.tensor f (𝟙 a') g (𝟙 b')).hom ≫ (S.tensorHomIso (ρ_ f) (ρ_ g)).hom =
      S.tensorHom f g ◁ (S.tensorIdIso a' b').hom ≫ (ρ_ (S.tensorHom f g)).hom := by
  have h : (S.tensorHomIso (ρ_ f) (ρ_ g)).hom = _ := S.tensor.map₂_right_unitor (f ×ₘ g)
  rw [h]
  simp [tensorator, TensorAssociator.tensorIdIso]

/-- The tensor of invertible 2-cells respects vertical composition. -/
theorem tensorHomIso_trans {f₁ f₂ f₃ : a ⟶ a'} {g₁ g₂ g₃ : b ⟶ b'} (e₁ : f₁ ≅ f₂)
    (e₁' : f₂ ≅ f₃) (e₂ : g₁ ≅ g₂) (e₂' : g₂ ≅ g₃) :
    S.tensorHomIso (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') = S.tensorHomIso e₁ e₂ ≪≫ S.tensorHomIso e₁' e₂' := by
  ext
  exact S.tensor.map₂_comp (cellPair e₁.hom e₂.hom) (cellPair e₁'.hom e₂'.hom)

/-- The tensor of two squares of identities is, up to the comparisons `𝟙 ⊗ 𝟙 ≅ 𝟙`, the
square of identities of the tensor. -/
theorem tensorNat_idNat (f : a ⟶ a') (g : b ⟶ b') :
    S.tensorNat (idNat f) (idNat g) =
      whiskerLeftIso (S.tensorHom f g) (S.tensorIdIso a' b') ≪≫ idNat (S.tensorHom f g) ≪≫
        whiskerRightIso (S.tensorIdIso a b).symm (S.tensorHom f g) := by
  have hl : tensorator S.tensor (𝟙 a) f (𝟙 b) g ≪≫ S.tensorHomIso (λ_ f) (λ_ g) =
      whiskerRightIso (S.tensorIdIso a b) (S.tensorHom f g) ≪≫ λ_ (S.tensorHom f g) :=
    Iso.ext (tensorator_id_left S f g)
  have hr := tensorator_id_right S f g
  have hl' := congrArg Iso.inv hl
  have h₁ : (S.tensorHomIso (idNat f) (idNat g)).hom =
      (S.tensorHomIso (ρ_ f) (ρ_ g)).hom ≫ (S.tensorHomIso (λ_ f) (λ_ g)).inv :=
    congrArg Iso.hom (tensorHomIso_trans S (ρ_ f) (λ_ f).symm (ρ_ g) (λ_ g).symm)
  ext
  simp only [Iso.trans_inv, whiskerRightIso_inv] at hl'
  simp only [TensorAssociator.tensorNat, Iso.trans_hom, Iso.symm_hom, h₁, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, hl']
  rw [reassoc_of% hr]
  simp [idNat]

/-- On objects, the left bracketing is `(X ⊗ Y) ⊗ Z`. -/
theorem tensorLeftAssoc_obj (X Y Z : M) :
    (tensorLeftAssoc T).obj ((X, Y), Z) = T.obj (T.obj (X, Y), Z) := rfl

/-- On objects, the right bracketing is `X ⊗ (Y ⊗ Z)`. -/
theorem tensorRightAssoc_obj (X Y Z : M) :
    (tensorRightAssoc T).obj ((X, Y), Z) = T.obj (X, T.obj (Y, Z)) := rfl

end Tensorator

section Equivalences

variable {M : Type u} [Bicategory.{w, v} M] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The component at an object of an invertible modification between strong transformations. -/
def appIso {F G : B ⥤ᵖ M} {η θ : F ⟶ G} (e : η ≅ θ) (a : B) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.inv_hom_id

variable (S : TensorAssociator M)

/-- Each component `a_{X,Y,Z}` of the associator is an equivalence in `M`: the component of the
inverse transformation is inverse to it up to invertible 2-cells. -/
theorem assocApp_comp_inv_app (X Y Z : M) :
    Nonempty (S.assocApp X Y Z ≫ S.associator.inv.app ((X, Y), Z) ≅ 𝟙 _) ∧
      Nonempty (S.associator.inv.app ((X, Y), Z) ≫ S.assocApp X Y Z ≅ 𝟙 _) :=
  ⟨⟨(appIso S.associator.unit ((X, Y), Z)).symm⟩, ⟨appIso S.associator.counit ((X, Y), Z)⟩⟩

/-- Each component `a_{X,Y,Z}` of the associator has an inverse up to invertible 2-cells. A natural
family of maps `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` without inverses, such as the zero maps of abelian
groups, is no associator. -/
theorem exists_assocApp_inverse (X Y Z : M) :
    ∃ g : S.tensorObj X (S.tensorObj Y Z) ⟶ S.tensorObj (S.tensorObj X Y) Z,
      Nonempty (S.assocApp X Y Z ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ S.assocApp X Y Z ≅ 𝟙 _) :=
  ⟨_, assocApp_comp_inv_app S X Y Z⟩

/-- The naturality 2-cells of the associator are natural in the three 1-cells. -/
theorem assocNat_naturality {X Y Z X' Y' Z' : M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {h h' : Z ⟶ Z'} (η : f ⟶ f') (θ : g ⟶ g') (κ : h ⟶ h') :
    S.tensor.map₂ (cellPair (S.tensor.map₂ (cellPair η θ)) κ) ▷ S.assocApp X' Y' Z' ≫
        (S.assocNat f' g' h').hom =
      (S.assocNat f g h).hom ≫
        S.assocApp X Y Z ◁ S.tensor.map₂ (cellPair η (S.tensor.map₂ (cellPair θ κ))) :=
  S.associator.hom.naturality_naturality (cellPair (cellPair η θ) κ)

/-- The unit law of the pseudonaturality of the associator: at identity 1-cells its naturality
2-cell is the unit constraint of `⊗ ∘ (⊗ × 1)`, the unitors, and the inverse of the unit
constraint of `⊗ ∘ (1 × ⊗)`. -/
theorem assocNat_id (X Y Z : M) :
    (S.assocNat (𝟙 X) (𝟙 Y) (𝟙 Z)).hom =
      (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (𝟙 Z)) ≪≫ S.tensorIdIso _ Z).hom ▷
          S.assocApp X Y Z ≫ (λ_ (S.assocApp X Y Z)).hom ≫ (ρ_ (S.assocApp X Y Z)).inv ≫
        S.assocApp X Y Z ◁
          (S.tensorHomIso (Iso.refl (𝟙 X)) (S.tensorIdIso Y Z) ≪≫ S.tensorIdIso X _).inv := by
  have h := S.associator.hom.naturality_id ((X, Y), Z)
  have hl : ((tensorLeftAssoc S.tensor).mapId ((X, Y), Z)).hom =
      (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (𝟙 Z)) ≪≫ S.tensorIdIso _ Z).hom := by
    rfl
  have hr : ((tensorRightAssoc S.tensor).mapId ((X, Y), Z)).hom =
      (S.tensorHomIso (Iso.refl (𝟙 X)) (S.tensorIdIso Y Z) ≪≫ S.tensorIdIso X _).hom := by
    show _ ≫ _ = _
    exact ((congrArg (· ≫ _)
      ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _))).trans
        ((Category.id_comp _).trans rfl)
  rw [hl, hr] at h
  have h' := (Iso.eq_comp_inv (whiskerLeftIso (S.assocApp X Y Z)
    (S.tensorHomIso (Iso.refl (𝟙 X)) (S.tensorIdIso Y Z) ≪≫ S.tensorIdIso X _))).2 h
  exact h'.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

variable {S} (U : CategoryTheory.TensorUnit S)

/-- Each component `l_X` of the left unitor is an equivalence in `M`. -/
theorem lApp_comp_inv_app (X : M) :
    Nonempty (U.lApp X ≫ U.leftUnitor.inv.app X ≅ 𝟙 _) ∧
      Nonempty (U.leftUnitor.inv.app X ≫ U.lApp X ≅ 𝟙 _) :=
  ⟨⟨(appIso U.leftUnitor.unit X).symm⟩, ⟨appIso U.leftUnitor.counit X⟩⟩

/-- Each component `r_X` of the right unitor is an equivalence in `M`. -/
theorem rApp_comp_inv_app (X : M) :
    Nonempty (U.rApp X ≫ U.rightUnitor.inv.app X ≅ 𝟙 _) ∧
      Nonempty (U.rightUnitor.inv.app X ≫ U.rApp X ≅ 𝟙 _) :=
  ⟨⟨(appIso U.rightUnitor.unit X).symm⟩, ⟨appIso U.rightUnitor.counit X⟩⟩

/-- The naturality 2-cells of the left unitor are natural in the 1-cell. -/
theorem lNat_naturality {X X' : M} {x x' : X ⟶ X'} (η : x ⟶ x') :
    S.tensor.map₂ (cellPair (𝟙 (𝟙 U.unit)) η) ▷ U.lApp X' ≫ (U.lNat x').hom =
      (U.lNat x).hom ≫ U.lApp X ◁ η :=
  U.leftUnitor.hom.naturality_naturality η

/-- The naturality 2-cells of the right unitor are natural in the 1-cell. -/
theorem rNat_naturality {X X' : M} {x x' : X ⟶ X'} (η : x ⟶ x') :
    S.tensor.map₂ (cellPair η (𝟙 (𝟙 U.unit))) ▷ U.rApp X' ≫ (U.rNat x').hom =
      (U.rNat x).hom ≫ U.rApp X ◁ η :=
  U.rightUnitor.hom.naturality_naturality η

end Equivalences

section Deloop

open DoubleDeloop

attribute [local simp] prod_map₂ prod_mapId prod_mapComp associator_map₂ associator_mapId
  associator_mapComp

variable {A : Type u} [AddCommGroup A]

section Cells

variable {a b c a' b' c' : DoubleDeloop A}

/-- In `B²A`, the pasting of two squares is their sum. -/
theorem val_pasteNat_hom {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    val A (pasteNat n₁ n₂).hom = val A n₁.hom + val A n₂.hom := by
  simp [pasteNat]

/-- In `B²A`, the square of identities is `0`. -/
theorem val_idNat_hom (f : a ⟶ b) : val A (idNat f).hom = 0 := by
  simp [idNat]

/-- Where the two unit constraints differ, with the values `n` on the right and `0` on the left,
the identity square at the 1-cell `n` has the value `n`: it undoes the left constraint and applies
the right one, from `f ≫ 𝟙` to `𝟙 ≫ f`. -/
theorem val_idNat_hom_unitTwist (n : ℤ) :
    UnitTwist.val (idNat (UnitTwist.cell n)).hom = n :=
  add_zero n

/-- At the 1-cell `1` that value is `1`, and `-1` for the square read backwards. -/
theorem val_idNat_hom_unitTwist_one : UnitTwist.val (idNat (UnitTwist.cell 1)).hom = 1 :=
  val_idNat_hom_unitTwist 1

end Cells

section Tensor

variable (c : A) (φ : A →+ A) {a a' a'' b b' b'' : DoubleDeloop A}

/-- The tensorator of the tensor homomorphism with composition constraint `c` is `-c`: it is the
inverse of the composition constraint. -/
theorem val_tensorator_hom (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensor c φ) f f' g g').hom = -c := rfl

/-- Over the integers, with composition constraint `1`, the tensorator of identity 1-cells is
`-1`, and not `1`. -/
theorem val_tensorator_hom_one :
    val ℤ (tensorator (tensor 1 (weight ℤ true)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
      (𝟙 (pt ℤ))).hom = -1 := rfl

end Tensor

section Associator

variable (c : A) (b : Bool) (e : A)

/-- The tensor homomorphism of `B²A` with composition constraint `c` and weight `weight A b`,
with an associator: the adjoint equivalence whose naturality 2-cells are `weight A b c - c` and
whose unit is `e`. -/
def deloopAssociator : TensorAssociator (DoubleDeloop A) where
  tensor := tensor c (weight A b)
  associator := equiv (fun _ => weight A b c - c)
    (fun η => by simp [tensorLeftAssoc, tensorRightAssoc]; abel)
    (fun a => by simp [tensorLeftAssoc, tensorRightAssoc]; abel)
    (fun f g => by simp [tensorLeftAssoc, tensorRightAssoc]; abel) e

/-- The tensor homomorphism of `deloopAssociator c b e` is `tensor c (weight A b)`. -/
theorem deloopAssociator_tensor : (deloopAssociator c b e).tensor = tensor c (weight A b) := rfl

variable {X X' Y Y' Z Z' : DoubleDeloop A}

/-- The tensor of two invertible 2-cells `η`, `θ` is `η + φ θ`. -/
theorem val_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    val A ((deloopAssociator c b e).tensorHomIso e₁ e₂).hom =
      val A e₁.hom + weight A b (val A e₂.hom) := rfl

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `-c`. -/
theorem val_tensorIdIso_hom (X Y : DoubleDeloop A) :
    val A ((deloopAssociator c b e).tensorIdIso X Y).hom = -c := rfl

/-- Over the integers, with composition constraint `1`, the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `-1`, and
not `1`. -/
theorem val_tensorIdIso_hom_one :
    val ℤ ((deloopAssociator (1 : ℤ) true 0).tensorIdIso (pt ℤ) (pt ℤ)).hom = -1 := rfl

/-- The naturality 2-cells of the associator are `φ c - c`. -/
theorem val_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((deloopAssociator c b e).assocNat f g h).hom = weight A b c - c := rfl

/-- In `B²A` the unit law of the pseudonaturality of the associator says that its naturality
2-cell at identity 1-cells is the difference of the unit constraints of the two bracketings. -/
theorem val_assocNat_hom_id :
    val A ((deloopAssociator c b e).assocNat (𝟙 (pt A)) (𝟙 (pt A)) (𝟙 (pt A))).hom =
      val A ((deloopAssociator c b e).tensorHomIso ((deloopAssociator c b e).tensorIdIso (pt A)
          (pt A)) (Iso.refl (𝟙 (pt A))) ≪≫
        (deloopAssociator c b e).tensorIdIso (pt A) (pt A)).hom +
      val A ((deloopAssociator c b e).tensorHomIso (Iso.refl (𝟙 (pt A)))
          ((deloopAssociator c b e).tensorIdIso (pt A) (pt A)) ≪≫
        (deloopAssociator c b e).tensorIdIso (pt A) (pt A)).inv := by
  have h := congrArg (val A) (assocNat_id (deloopAssociator c b e) (pt A) (pt A) (pt A))
  refine h.trans ?_
  simp

/-- Over the integers, with composition constraint `1` and weight zero, the naturality 2-cells
of the associator are `-1`, and not `1`. -/
theorem val_assocNat_hom_one :
    val ℤ ((deloopAssociator (1 : ℤ) false 0).assocNat (𝟙 (pt ℤ)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ))).hom =
      -1 := rfl

/-- The tensor of two squares `σ`, `τ` is `σ + φ τ`: the two tensorators cancel. -/
theorem val_tensorNat_hom {a₁ b₁ a₂ b₂ d₁ k₁ d₂ k₂ : DoubleDeloop A} {u : a₁ ⟶ a₂}
    {u' : b₁ ⟶ b₂} {x : a₁ ⟶ b₁} {x' : a₂ ⟶ b₂} {v : d₁ ⟶ d₂} {v' : k₁ ⟶ k₂} {y : d₁ ⟶ k₁}
    {y' : d₂ ⟶ k₂} (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    val A ((deloopAssociator c b e).tensorNat σ τ).hom =
      val A σ.hom + weight A b (val A τ.hom) := by
  simp [TensorAssociator.tensorNat, val_tensorHomIso_hom, deloopAssociator_tensor]

/-- The tensor of two pentagon-shaped 2-cells `π₁`, `π₂` is `π₁ + φ π₂ - c`: of the three
tensorators that enter, two are cancelled by one inverse. -/
theorem val_tensorIso3_hom {a₁ b₁ d₁ k₁ b₂ a₂ l m n l' : DoubleDeloop A} {x₁ : a₁ ⟶ b₁}
    {x₂ : b₁ ⟶ d₁} {x₃ : d₁ ⟶ k₁} {y₁ : a₁ ⟶ b₂} {y₂ : b₂ ⟶ k₁} {z₁ : a₂ ⟶ l} {z₂ : l ⟶ m}
    {z₃ : m ⟶ n} {w₁ : a₂ ⟶ l'} {w₂ : l' ⟶ n} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    val A ((deloopAssociator c b e).tensorIso3 π₁ π₂).hom =
      val A π₁.hom + weight A b (val A π₂.hom) - c := by
  simp [TensorAssociator.tensorIso3, val_tensorHomIso_hom, deloopAssociator_tensor]
  abel

end Associator

section Bracketings

variable (c : A) (φ : A →+ A) {X Y : (DoubleDeloop A × DoubleDeloop A) × DoubleDeloop A}

/-- The left bracketing of `tensor c φ` sends a triple of 2-cells `(η, θ, κ)` to
`(η + φ θ) + φ κ`. -/
theorem val_tensorLeftAssoc_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    val A ((tensorLeftAssoc (tensor c φ)).map₂ η) =
      val A η.1.1 + φ (val A η.1.2) + φ (val A η.2) := rfl

/-- The right bracketing of `tensor c φ` sends a triple of 2-cells `(η, θ, κ)` to
`η + φ (θ + φ κ)`. -/
theorem val_tensorRightAssoc_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    val A ((tensorRightAssoc (tensor c φ)).map₂ η) =
      val A η.1.1 + φ (val A η.1.2 + φ (val A η.2)) := rfl

/-- The composition constraint of the left bracketing of `tensor c φ` is `c + c`. -/
theorem val_tensorLeftAssoc_mapComp_hom {Z : (DoubleDeloop A × DoubleDeloop A) × DoubleDeloop A}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    val A ((tensorLeftAssoc (tensor c φ)).mapComp f g).hom = c + c := by
  simp [tensorLeftAssoc]

/-- The composition constraint of the right bracketing of `tensor c φ` is `c + φ c`. -/
theorem val_tensorRightAssoc_mapComp_hom {Z : (DoubleDeloop A × DoubleDeloop A) × DoubleDeloop A}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    val A ((tensorRightAssoc (tensor c φ)).mapComp f g).hom = c + φ c := by
  simp [tensorRightAssoc, add_comm]

/-- A tensor homomorphism `tensor c φ` of `B²A` that has an associator has an idempotent
weight `φ`: the two bracketings of the triple of 2-cells `(0, 0, κ)` are `φ κ` and
`φ (φ κ)`. -/
theorem weight_idempotent_of_tensorAssociator (S : TensorAssociator (DoubleDeloop A))
    (h : S.tensor = tensor c φ) (κ : A) : φ (φ κ) = φ κ := by
  obtain ⟨T, α⟩ := S
  subst h
  have h₂ := congrArg (val A) (α.hom.naturality_naturality
    (cellPair (cellPair (𝟙 (𝟙 (pt A))) (𝟙 (𝟙 (pt A)))) (cell (𝟙 (pt A)) (𝟙 (pt A)) κ)))
  simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_tensorLeftAssoc_map₂,
    val_tensorRightAssoc_map₂, val_id, val_cell, map_zero, zero_add, add_zero] at h₂
  exact add_left_cancel (h₂.symm.trans (add_comm _ _))

/-- Over the integers, the tensor homomorphism with weight multiplication by `2` has no
associator. -/
theorem not_exists_tensorAssociator_two :
    ¬ ∃ S : TensorAssociator (DoubleDeloop ℤ),
      S.tensor = tensor 0 ((2 : ℤ) • AddMonoidHom.id ℤ) := by
  rintro ⟨S, h⟩
  have h₂ := weight_idempotent_of_tensorAssociator 0 _ S h 1
  norm_num at h₂

end Bracketings

section Pentagonator

attribute [local simp] val_pasteNat_hom val_idNat_hom val_tensorHomIso_hom val_tensorIdIso_hom
  val_assocNat_hom val_tensorNat_hom val_tensorIso3_hom

variable (c : A) (b : Bool) (e p : A)

/-- The pentagonator of `deloopAssociator c b e` with all components equal to `p`. -/
def deloopPentagonator : Pentagonator (deloopAssociator c b e) where
  app _ _ _ _ := isoOf p
  naturality f g h k := val_injective (by
    simp [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat]
    abel)

/-- The components of `deloopPentagonator c b e p` are `p`. -/
theorem val_deloopPentagonator_app_hom (X Y Z W : DoubleDeloop A) :
    val A ((deloopPentagonator c b e p).app X Y Z W).hom = p := rfl

/-- A tensor homomorphism with associator of `B²A` that has a pentagonator has equal pastings
of naturality 2-cells along the two sides of the pentagon. -/
theorem val_pentagonSourceNat_eq_of_pentagonator {S : TensorAssociator (DoubleDeloop A)}
    (π : Pentagonator S) {X Y Z W X' Y' Z' W' : DoubleDeloop A} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (k : W ⟶ W') :
    val A (S.pentagonSourceNat f g h k).hom = val A (S.pentagonTargetNat f g h k).hom := by
  have h₂ := congrArg (val A) (π.naturality f g h k)
  simp only [val_comp, val_whiskerLeft, val_whiskerRight] at h₂
  exact (add_left_cancel (h₂.trans (add_comm _ _))).symm

/-- The associahedron axiom for the pentagonator `p` of `deloopAssociator c b e` is the
equation `p - φ p = 2 (φ c - c)`, where `φ` is the weight: the left side of the axiom has the
cells `π ⊗ 1`, `π`, an inverse naturality 2-cell of the associator with the comparison
`𝟙 ⊗ 𝟙 ≅ 𝟙`, and `π`; the right side has a naturality 2-cell, `1 ⊗ π`, `π`, a naturality 2-cell
with the comparison, and `π`. -/
theorem associahedron_iff :
    (deloopPentagonator c b e p).Associahedron ↔
      p - weight A b p = (weight A b c - c) + (weight A b c - c) := by
  constructor
  · intro h
    have h' := congrArg (val A) (h (pt A) (pt A) (pt A) (pt A) (pt A))
    simp [bicategoricalComp, val_deloopPentagonator_app_hom] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z W V
    apply val_injective
    simp [bicategoricalComp, val_deloopPentagonator_app_hom]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- For the identity weight every pentagonator of `B²A` satisfies the associahedron axiom. -/
theorem associahedron_of_weight_true : (deloopPentagonator c true e p).Associahedron :=
  (associahedron_iff c true e p).2 (by simp)

/-- For the zero weight the associahedron axiom holds exactly for the pentagonator `-2c`. -/
theorem associahedron_weight_false_iff :
    (deloopPentagonator c false e p).Associahedron ↔ p = -(c + c) := by
  rw [associahedron_iff]
  simp

/-- Over the integers, for the zero weight and composition constraint `1`, the pentagonator `0`
fails the associahedron axiom. -/
theorem not_associahedron_zero : ¬ (deloopPentagonator (1 : ℤ) false 0 0).Associahedron := by
  rw [associahedron_weight_false_iff]
  decide

/-- Over the integers, for the zero weight and composition constraint `1`, the pentagonator
`-2` satisfies the associahedron axiom. -/
theorem associahedron_neg_two : (deloopPentagonator (1 : ℤ) false 0 (-2)).Associahedron := by
  rw [associahedron_weight_false_iff]
  decide

end Pentagonator

section Unit

variable (c e eₗ eᵣ : A)

/-- The unit of `B²A` for the tensor homomorphism with identity weight: the left and right
unitors are the adjoint equivalences whose naturality 2-cells are `-c` and whose units are
`eₗ`, `eᵣ`. -/
def deloopUnit : CategoryTheory.TensorUnit (deloopAssociator c true e) where
  unit := pt A
  leftUnitor := equiv (fun _ => -c)
    (fun η => by simpa [deloopAssociator_tensor] using add_comm _ _)
    (fun a => by simp [deloopAssociator_tensor]) (fun f g => by simp [deloopAssociator_tensor]) eₗ
  rightUnitor := equiv (fun _ => -c)
    (fun η => by simpa [deloopAssociator_tensor] using add_comm _ _)
    (fun a => by simp [deloopAssociator_tensor]) (fun f g => by simp [deloopAssociator_tensor]) eᵣ

variable {X X' : DoubleDeloop A}

/-- The naturality 2-cells of the left unitor are `-c`. -/
theorem val_lNat_hom (x : X ⟶ X') : val A ((deloopUnit c e eₗ eᵣ).lNat x).hom = -c := rfl

/-- The naturality 2-cells of the right unitor are `-c`. -/
theorem val_rNat_hom (x : X ⟶ X') : val A ((deloopUnit c e eₗ eᵣ).rNat x).hom = -c := rfl

/-- Over the integers, with composition constraint `1`, the naturality 2-cell of the left
unitor at an identity is `-1`, and not `1`. -/
theorem val_lNat_hom_one :
    val ℤ ((deloopUnit (1 : ℤ) 0 0 0).lNat (𝟙 (pt ℤ))).hom = -1 := rfl

/-- Over the integers, with composition constraint `1`, the naturality 2-cell of the right
unitor at an identity is `-1`, and not `1`. -/
theorem val_rNat_hom_one :
    val ℤ ((deloopUnit (1 : ℤ) 0 0 0).rNat (𝟙 (pt ℤ))).hom = -1 := rfl

/-- A tensor homomorphism `tensor c φ` of `B²A` with a unit has the identity weight: the left
unitor compares the 2-cell `𝟙 ⊗ θ = φ θ` with `θ`. -/
theorem weight_eq_of_tensorUnit (φ : A →+ A) {S : TensorAssociator (DoubleDeloop A)}
    (h : S.tensor = tensor c φ) (U : CategoryTheory.TensorUnit S) (θ : A) : φ θ = θ := by
  obtain ⟨T, α⟩ := S
  subst h
  have h₂ := congrArg (val A) (U.leftUnitor.hom.naturality_naturality
    (cell (𝟙 (pt A)) (𝟙 (pt A)) θ))
  simp only [val_comp, val_whiskerLeft, val_whiskerRight, id_map₂, val_cell] at h₂
  have h₃ : val A (((Prod.sectR U.unit (DoubleDeloop A)).toPseudofunctor.comp (tensor c φ)).map₂
      (cell (𝟙 (pt A)) (𝟙 (pt A)) θ)) = φ θ := zero_add _
  rw [h₃] at h₂
  exact add_right_cancel (h₂.trans (add_comm _ _))

/-- Over the integers, the tensor homomorphism with zero weight has no unit. -/
theorem isEmpty_tensorUnit_weight_false (c e : ℤ) :
    IsEmpty (CategoryTheory.TensorUnit (deloopAssociator c false e)) :=
  ⟨fun U => by
    have h := weight_eq_of_tensorUnit c (weight ℤ false) rfl U 1
    simp at h⟩

variable (l m r : A)

/-- The 2-unitors of `deloopUnit c e eₗ eᵣ` with all components of `λ`, `μ`, `ρ` equal to `l`,
`m`, `r`. -/
def deloopTwoUnitors : TwoUnitors (deloopUnit c e eₗ eᵣ) :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => isoOf l)
    (left_naturality := fun f g => val_injective (by
      simp [val_tensorNat_hom, val_assocNat_hom, val_lNat_hom]
      abel))
    (middleApp := fun _ _ => isoOf m)
    (middle_naturality := fun f g => val_injective (by
      simp [val_tensorNat_hom, val_assocNat_hom, val_lNat_hom, val_rNat_hom]
      abel))
    (rightApp := fun _ _ => isoOf r)
    (right_naturality := fun f g => val_injective (by
      simp [val_tensorNat_hom, val_assocNat_hom, val_rNat_hom]
      abel))

/-- In `B²A` the three 2-unitors are independent: any three elements of `A` are the components
of 2-unitors of `deloopUnit c e eₗ eᵣ`. -/
theorem exists_twoUnitors_val :
    ∃ ν : TwoUnitors (deloopUnit c e eₗ eᵣ), val A (ν.leftApp (pt A) (pt A)).hom = l ∧
      val A (ν.middleApp (pt A) (pt A)).hom = m ∧ val A (ν.rightApp (pt A) (pt A)).hom = r :=
  ⟨deloopTwoUnitors c e eₗ eᵣ l m r, rfl, rfl, rfl⟩

end Unit

end Deloop

section Discrete

open LocallyDiscrete MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a monoidal category `C`, as a tensor homomorphism of the locally
discrete bicategory of `C`, with the associator of `C`. -/
def discreteAssociator : TensorAssociator (LocallyDiscrete C) where
  tensor := tensorPseudofunctor C
  associator := equivOfNatIso (fun X => α_ X.1.1.as X.1.2.as X.2.as) (fun f => by
    exact associator_naturality f.1.1.as f.1.2.as f.2.as)

/-- The tensor of two objects of the locally discrete bicategory is their tensor in `C`. -/
theorem discreteAssociator_tensorObj (X Y : LocallyDiscrete C) :
    ((discreteAssociator C).tensorObj X Y).as = X.as ⊗ Y.as := rfl

/-- The component of the associator of the locally discrete bicategory is the associator of
`C`. -/
theorem discreteAssociator_assocApp (X Y Z : LocallyDiscrete C) :
    ((discreteAssociator C).assocApp X Y Z).as = (α_ X.as Y.as Z.as).hom := rfl

/-- The tensor of two 1-cells of the locally discrete bicategory is their tensor in `C`. -/
theorem discreteAssociator_tensorHom {X X' Y Y' : LocallyDiscrete C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((discreteAssociator C).tensorHom f g).as = f.as ⊗ₘ g.as := rfl

/-- The pentagonator of the locally discrete bicategory of `C`: the pentagon identity. -/
def discretePentagonator : Pentagonator (discreteAssociator C) where
  app X Y Z W := isoOfEq (by
    simp only [comp_as, discreteAssociator_tensorHom, discreteAssociator_assocApp,
      discreteAssociator_tensorObj, id_as, tensorHom_id, id_tensorHom,
      MonoidalCategory.pentagon])
  naturality := by intros; exact Subsingleton.elim _ _

/-- The pentagonator of the locally discrete bicategory satisfies the associahedron axiom. -/
theorem discretePentagonator_associahedron : (discretePentagonator C).Associahedron := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

/-- A monoidal category gives a pentagonator on its locally discrete bicategory that satisfies
the associahedron axiom. -/
theorem exists_pentagonator_discrete :
    ∃ π : Pentagonator (discreteAssociator C), π.Associahedron :=
  ⟨discretePentagonator C, discretePentagonator_associahedron C⟩

/-- The unit of the locally discrete bicategory of `C`: the unit object of `C` with its two
unitors. -/
def discreteUnit : CategoryTheory.TensorUnit (discreteAssociator C) where
  unit := ⟨𝟙_ C⟩
  leftUnitor := equivOfNatIso (fun X => λ_ X.as) (fun {a b} f => by
    show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ (λ_ b.as).hom = (λ_ a.as).hom ≫ f.as
    rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality])
  rightUnitor := equivOfNatIso (fun X => ρ_ X.as) (fun {a b} f => by
    show (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ b.as).hom = (ρ_ a.as).hom ≫ f.as
    rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality])

/-- The component of the left unitor of the locally discrete bicategory is the left unitor of
`C`. -/
theorem discreteUnit_lApp (X : LocallyDiscrete C) :
    ((discreteUnit C).lApp X).as = (λ_ X.as).hom := rfl

/-- The component of the right unitor of the locally discrete bicategory is the right unitor of
`C`. -/
theorem discreteUnit_rApp (X : LocallyDiscrete C) :
    ((discreteUnit C).rApp X).as = (ρ_ X.as).hom := rfl

/-- A unit of the locally discrete bicategory of `C` is isomorphic to the unit object of `C`,
as its left unitor at that object is invertible. -/
theorem nonempty_iso_of_tensorUnit (U : CategoryTheory.TensorUnit (discreteAssociator C)) :
    Nonempty (U.unit.as ≅ 𝟙_ C) :=
  ⟨(ρ_ U.unit.as).symm ≪≫
    { hom := (U.lApp ⟨𝟙_ C⟩).as
      inv := (U.leftUnitor.inv.app ⟨𝟙_ C⟩).as
      hom_inv_id := congrArg Discrete.as (eq_of_hom (U.leftUnitor.unit.hom.as.app ⟨𝟙_ C⟩)).symm
      inv_hom_id := congrArg Discrete.as (eq_of_hom (U.leftUnitor.counit.hom.as.app ⟨𝟙_ C⟩)) }⟩

/-- The 2-unitors of the locally discrete bicategory of `C`: the three triangle identities. -/
def discreteTwoUnitors : TwoUnitors (discreteUnit C) :=
  TwoUnitors.ofInverse
    (leftApp := fun X Y => isoOfEq (by
      simp only [comp_as, discreteAssociator_tensorHom, discreteAssociator_assocApp,
        discreteAssociator_tensorObj, discreteUnit_lApp, id_as]
      show (α_ (𝟙_ C) X.as Y.as).hom ≫ (λ_ (X.as ⊗ Y.as)).hom = (λ_ X.as).hom ⊗ₘ 𝟙 Y.as
      rw [tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]))
    (left_naturality := by intros; exact Subsingleton.elim _ _)
    (middleApp := fun X Y => isoOfEq (by
      simp only [comp_as, discreteAssociator_tensorHom, discreteAssociator_assocApp,
        discreteUnit_lApp, discreteUnit_rApp, id_as]
      show (α_ X.as (𝟙_ C) Y.as).hom ≫ (𝟙 X.as ⊗ₘ (λ_ Y.as).hom) = (ρ_ X.as).hom ⊗ₘ 𝟙 Y.as
      rw [tensorHom_id, id_tensorHom, MonoidalCategory.triangle]))
    (middle_naturality := by intros; exact Subsingleton.elim _ _)
    (rightApp := fun X Y => isoOfEq (by
      simp only [comp_as, discreteAssociator_tensorHom, discreteAssociator_assocApp,
        discreteAssociator_tensorObj, discreteUnit_rApp, id_as]
      show (α_ X.as Y.as (𝟙_ C)).hom ≫ (𝟙 X.as ⊗ₘ (ρ_ Y.as).hom) = (ρ_ (X.as ⊗ Y.as)).hom
      rw [id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]))
    (right_naturality := by intros; exact Subsingleton.elim _ _)

/-- A monoidal category gives a unit with 2-unitors on its locally discrete bicategory. -/
theorem nonempty_twoUnitors_discrete : Nonempty (TwoUnitors (discreteUnit C)) :=
  ⟨discreteTwoUnitors C⟩

end Discrete

section Ordered

open OrdDeloop TensorAssociator

attribute [local simp] prod_map₂ prod_mapId prod_mapComp associator_map₂ associator_mapId
  associator_mapComp

variable {G : Type u} {A : Type w} [AddMonoid G] [Preorder G] [AddLeftMono G] [AddRightMono G]
  [AddCommGroup A]

variable (G A) in
/-- The sum of a preordered monoid `G` with monotone sum, as a tensor homomorphism of
`OrdDeloop G A`, with the associator whose components are the 1-cells of the equations
`(a + b) + c = a + (b + c)` and whose naturality 2-cells are `0`. -/
def ordAssociator : TensorAssociator (OrdDeloop G A) :=
  ⟨OrdDeloop.tensor G A, equivOfEq _ _ (fun _ => OrdDeloop.ext (add_assoc _ _ _))
    (fun η => add_assoc (val A η.1.1) (val A η.1.2) (val A η.2))
    (fun _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp⟩

variable {X X' Y Y' Z Z' : OrdDeloop G A}

/-- The tensor of two objects of `OrdDeloop G A` is their sum. -/
theorem ordAssociator_tensorObj_pt (X Y : OrdDeloop G A) :
    ((ordAssociator G A).tensorObj X Y).pt = X.pt + Y.pt := rfl

/-- In `OrdDeloop G A` the tensor of two invertible 2-cells has the sum of their values. -/
theorem val_ord_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    val A ((ordAssociator G A).tensorHomIso e₁ e₂).hom = val A e₁.hom + val A e₂.hom := rfl

/-- In `OrdDeloop G A` the tensorator is `0`. -/
theorem val_ord_tensorator_hom {a a' a'' b b' b'' : OrdDeloop G A} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (ordAssociator G A).tensor f f' g g').hom = 0 := neg_zero

/-- In `OrdDeloop G A` the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `0`. -/
theorem val_ord_tensorIdIso_hom (X Y : OrdDeloop G A) :
    val A ((ordAssociator G A).tensorIdIso X Y).hom = 0 := rfl

/-- In `OrdDeloop G A` the naturality 2-cells of the associator are `0`. -/
theorem val_ord_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((ordAssociator G A).assocNat f g h).hom = 0 := rfl

omit [AddMonoid G] [AddLeftMono G] [AddRightMono G] in
/-- In `OrdDeloop G A` a pasting of two squares has the sum of their values. -/
theorem val_ord_pasteNat_hom {a b c a' b' c' : OrdDeloop G A} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    val A (pasteNat n₁ n₂).hom = val A n₁.hom + val A n₂.hom := by
  simp [pasteNat]

omit [AddMonoid G] [AddLeftMono G] [AddRightMono G] in
/-- In `OrdDeloop G A` the square of identities is `0`. -/
theorem val_ord_idNat_hom {a b : OrdDeloop G A} (f : a ⟶ b) : val A (idNat f).hom = 0 := by
  simp [idNat]

/-- In `OrdDeloop G A` the tensor of two squares has the sum of their values. -/
theorem val_ord_tensorNat_hom {a b a' b' c d c' d' : OrdDeloop G A} {u : a ⟶ a'}
    {u' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {q : c ⟶ d}
    {q' : c' ⟶ d'} (σ : u ≫ p' ≅ p ≫ u') (τ : v ≫ q' ≅ q ≫ v') :
    val A ((ordAssociator G A).tensorNat σ τ).hom = val A σ.hom + val A τ.hom := by
  simp [tensorNat, val_ord_tensorator_hom, val_ord_tensorHomIso_hom]

/-- In `OrdDeloop G A` the tensor of two pentagon-shaped 2-cells has the sum of their values. -/
theorem val_ord_tensorIso3_hom {a b c d b' a' e f g e' : OrdDeloop G A} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f}
    {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    val A ((ordAssociator G A).tensorIso3 π₁ π₂).hom = val A π₁.hom + val A π₂.hom := by
  simp [tensorIso3, val_ord_tensorator_hom, val_ord_tensorHomIso_hom]

attribute [local simp] val_ord_tensorHomIso_hom val_ord_tensorator_hom val_ord_tensorIdIso_hom
  val_ord_assocNat_hom val_ord_pasteNat_hom val_ord_idNat_hom val_ord_tensorNat_hom
  val_ord_tensorIso3_hom

/-- The modification law of a pentagonator of `OrdDeloop G A`: its components at `(a, b, c, d)`
and at `(a', b', c', d')` agree whenever `a ≤ a'`, `b ≤ b'`, `c ≤ c'` and `d ≤ d'`, since
there are then 1-cells between these objects. -/
theorem val_pentagonator_app_hom_of_le (π : Pentagonator (ordAssociator G A))
    {a a' b b' c c' d d' : OrdDeloop G A} (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt)
    (hc : c.pt ≤ c'.pt) (hd : d.pt ≤ d'.pt) :
    val A (π.app a' b' c' d').hom = val A (π.app a b c d).hom := by
  have h := congrArg (val A)
    (π.naturality (OrdDeloop.homOfLE ha) (OrdDeloop.homOfLE hb) (OrdDeloop.homOfLE hc)
      (OrdDeloop.homOfLE hd))
  simpa [pentagonTargetNat, pentagonSourceNat] using h

/-- Over the natural numbers with their order every pentagonator is constant: each object
receives a 1-cell from `0`. -/
theorem val_pentagonator_app_hom_nat (π : Pentagonator (ordAssociator ℕ ℤ))
    (a b c d : OrdDeloop ℕ ℤ) :
    val ℤ (π.app a b c d).hom = val ℤ (π.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom :=
  val_pentagonator_app_hom_of_le π (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _)

/-- The pentagonator of `ordAssociator G A` with components `f a b c d`, for a function `f`
that takes the same value at `(a, b, c, d)` and at `(a', b', c', d')` whenever `a ≤ a'`,
`b ≤ b'`, `c ≤ c'` and `d ≤ d'`. -/
def ordPentagonator (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) : Pentagonator (ordAssociator G A) where
  app a b c d := isoOf (f a.pt b.pt c.pt d.pt)
  naturality p q r s := val_injective (by
    simp [pentagonTargetNat, pentagonSourceNat, hf (Cell.le p) (Cell.le q) (Cell.le r) (Cell.le s)])

/-- The functions `f` that are the components of a pentagonator of `OrdDeloop G A` are those
that take the same value at `(a, b, c, d)` and at `(a', b', c', d')` whenever `a ≤ a'`,
`b ≤ b'`, `c ≤ c'` and `d ≤ d'`. -/
theorem exists_pentagonator_val_iff (f : G → G → G → G → A) :
    (∃ π : Pentagonator (ordAssociator G A),
        ∀ a b c d : OrdDeloop G A, val A (π.app a b c d).hom = f a.pt b.pt c.pt d.pt) ↔
      ∀ a a' b b' c c' d d' : G, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
        f a' b' c' d' = f a b c d := by
  constructor
  · rintro ⟨π, h⟩ a a' b b' c c' d d' ha hb hc hd
    rw [← h ⟨a'⟩ ⟨b'⟩ ⟨c'⟩ ⟨d'⟩, ← h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩]
    exact val_pentagonator_app_hom_of_le π ha hb hc hd
  · intro hf
    exact ⟨ordPentagonator f fun ha hb hc hd => hf _ _ _ _ _ _ _ _ ha hb hc hd, fun _ _ _ _ => rfl⟩

/-- Over the natural numbers, the function `(a, b, c, d) ↦ a` is not the family of components
of a pentagonator. -/
theorem not_exists_pentagonator_val_fst :
    ¬ ∃ π : Pentagonator (ordAssociator ℕ ℤ),
      ∀ a b c d : OrdDeloop ℕ ℤ, val ℤ (π.app a b c d).hom = (a.pt : ℤ) := by
  intro h
  have h' := (exists_pentagonator_val_iff fun (a : ℕ) _ _ _ => (a : ℤ)).1 h 0 1 0 0 0 0 0 0
    (Nat.zero_le _) le_rfl le_rfl le_rfl
  norm_num at h'

/-- The associahedron axiom for the pentagonator of `OrdDeloop G A` with components
`f a b c d` is the 4-cocycle equation for `f`, at all five objects: the naturality squares of
the associator and the comparisons `𝟙 ⊗ 𝟙 ≅ 𝟙` are `0`, the left side has the cells
`π_{a,b,c,d} ⊗ 1`, `π_{a,b,c+d,e}`, `π_{a+b,c,d,e}` and the right side `1 ⊗ π_{b,c,d,e}`,
`π_{a,b+c,d,e}`, `π_{a,b,c,d+e}`. -/
theorem ordPentagonator_associahedron_iff (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) :
    (ordPentagonator f hf).Associahedron ↔
      ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
        f a b c d + f a b (c + d) e + f (a + b) c d e := by
  have hv : ∀ a b c d : OrdDeloop G A,
      val A ((ordPentagonator f hf).app a b c d).hom = f a.pt b.pt c.pt d.pt := fun _ _ _ _ => rfl
  constructor
  · intro h a b c d e
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)
    simp [bicategoricalComp, hv, ordAssociator_tensorObj_pt] at h'
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp h').symm
  · intro h a b c d e
    apply val_injective
    simp [bicategoricalComp, hv, ordAssociator_tensorObj_pt]
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp (h a.pt b.pt c.pt d.pt e.pt)).symm

/-- Every constant pentagonator of `OrdDeloop G A` satisfies the associahedron axiom: each
side has three pentagonators. -/
theorem ordPentagonator_const_associahedron (p : A) :
    (ordPentagonator (G := G) (fun _ _ _ _ => p) fun _ _ _ _ => rfl).Associahedron :=
  (ordPentagonator_associahedron_iff _ _).2 fun _ _ _ _ _ => rfl

variable (G A) in
/-- The object `0` as a unit of `ordAssociator G A`: the unitors are the 1-cells of the equations
`0 + a = a` and `a + 0 = a`, with naturality 2-cells `0`. -/
def ordUnit : CategoryTheory.TensorUnit (ordAssociator G A) where
  unit := ⟨0⟩
  leftUnitor := equivOfEq _ _ (fun _ => OrdDeloop.ext (zero_add _))
    (fun η => zero_add (val A η))
    (fun _ => by show ((0 : A) + 0) + 0 = 0; simp) fun _ _ => by show ((0 : A) + 0) + 0 = 0; simp
  rightUnitor := equivOfEq _ _ (fun _ => OrdDeloop.ext (add_zero _))
    (fun η => add_zero (val A η))
    (fun _ => by show ((0 : A) + 0) + 0 = 0; simp) fun _ _ => by show ((0 : A) + 0) + 0 = 0; simp

/-- In `OrdDeloop G A` the naturality 2-cells of the unitors are `0`. -/
theorem val_ord_unit_nat_hom (x : X ⟶ X') :
    val A ((ordUnit G A).lNat x).hom = 0 ∧ val A ((ordUnit G A).rNat x).hom = 0 :=
  ⟨rfl, rfl⟩

/-- The modification laws of 2-unitors of `OrdDeloop G A`: the components `λ`, `μ`, `ρ` at
`(a, b)` and at `(a', b')` agree whenever `a ≤ a'` and `b ≤ b'`. -/
theorem val_twoUnitors_app_hom_of_le (ν : TwoUnitors (ordUnit G A))
    {a a' b b' : OrdDeloop G A} (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt) :
    val A (ν.leftApp a' b').hom = val A (ν.leftApp a b).hom ∧
      val A (ν.middleApp a' b').hom = val A (ν.middleApp a b).hom ∧
      val A (ν.rightApp a' b').hom = val A (ν.rightApp a b).hom := by
  have h₁ := congrArg (val A) (ν.left_naturality (OrdDeloop.homOfLE ha) (OrdDeloop.homOfLE hb))
  have h₂ := congrArg (val A) (ν.middle_naturality (OrdDeloop.homOfLE ha) (OrdDeloop.homOfLE hb))
  have h₃ := congrArg (val A) (ν.right_naturality (OrdDeloop.homOfLE ha) (OrdDeloop.homOfLE hb))
  exact ⟨by simpa [val_ord_unit_nat_hom] using h₁, by simpa [val_ord_unit_nat_hom] using h₂,
    by simpa [val_ord_unit_nat_hom] using h₃⟩

/-- Over the natural numbers, `(a, b) ↦ a` is the family of components neither of `λ`, nor of
`μ`, nor of `ρ`: each of the three is a modification. -/
theorem not_exists_twoUnitors_val_fst :
    (¬ ∃ ν : TwoUnitors (ordUnit ℕ ℤ),
      ∀ a b : OrdDeloop ℕ ℤ, val ℤ (ν.leftApp a b).hom = (a.pt : ℤ)) ∧
    (¬ ∃ ν : TwoUnitors (ordUnit ℕ ℤ),
      ∀ a b : OrdDeloop ℕ ℤ, val ℤ (ν.middleApp a b).hom = (a.pt : ℤ)) ∧
    ¬ ∃ ν : TwoUnitors (ordUnit ℕ ℤ),
      ∀ a b : OrdDeloop ℕ ℤ, val ℤ (ν.rightApp a b).hom = (a.pt : ℤ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨ν, h⟩ <;>
    have h' := val_twoUnitors_app_hom_of_le ν (a := ⟨0⟩) (a' := ⟨1⟩) (b := ⟨0⟩) (b' := ⟨0⟩)
      (Nat.zero_le _) le_rfl
  · have := h'.1
    rw [h, h] at this
    norm_num at this
  · have := h'.2.1
    rw [h, h] at this
    norm_num at this
  · have := h'.2.2
    rw [h, h] at this
    norm_num at this

end Ordered

section Free

open LocallyDiscrete MonoidalCategory

variable (C : Type u)

/-- In the free monoidal category the two bracketings of a triple tensor product of the unit
are distinct objects. -/
theorem free_tensorObj_ne :
    (discreteAssociator (FreeMonoidalCategory C)).tensorObj
        ((discreteAssociator (FreeMonoidalCategory C)).tensorObj ⟨𝟙_ _⟩ ⟨𝟙_ _⟩) ⟨𝟙_ _⟩ ≠
      (discreteAssociator (FreeMonoidalCategory C)).tensorObj ⟨𝟙_ _⟩
        ((discreteAssociator (FreeMonoidalCategory C)).tensorObj ⟨𝟙_ _⟩ ⟨𝟙_ _⟩) := by
  intro h
  have h' : FreeMonoidalCategory.tensor (FreeMonoidalCategory.tensor .unit .unit) .unit =
      FreeMonoidalCategory.tensor (.unit : FreeMonoidalCategory C)
        (FreeMonoidalCategory.tensor .unit .unit) := congrArg LocallyDiscrete.as h
  injection h' with h₁ h₂
  cases h₁

/-- The tensor product of the free monoidal category on a type, as a tensor homomorphism of its
locally discrete bicategory, has an associator, although it is not associative on objects
(`free_tensorObj_ne`): the associator is an equivalence, not an equality. -/
theorem exists_tensorAssociator_free :
    ∃ S : TensorAssociator (LocallyDiscrete (FreeMonoidalCategory C)),
      S.tensor = tensorPseudofunctor (FreeMonoidalCategory C) :=
  ⟨discreteAssociator (FreeMonoidalCategory C), rfl⟩

end Free

section Factors

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c c' : A) (φ φ' : A →+ A)
  {X Y Z : (DoubleDeloop A × DoubleDeloop A) × (DoubleDeloop A × DoubleDeloop A)}

/-- The product `F × G` applies `F` to the first factor and `G` to the second: the product of
two tensor homomorphisms of `B²A` sends a pair of pairs of 2-cells `((η₁, η₂), (θ₁, θ₂))` to
`(η₁ + φ η₂, θ₁ + φ' θ₂)`. -/
theorem val_prod_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    val A (((tensor c φ).prod (tensor c' φ')).map₂ η).1 = val A η.1.1 + φ (val A η.1.2) ∧
      val A (((tensor c φ).prod (tensor c' φ')).map₂ η).2 = val A η.2.1 + φ' (val A η.2.2) :=
  ⟨rfl, rfl⟩

/-- The composition constraint of the product of two tensor homomorphisms of `B²A` with
composition constraints `c` and `c'` is the pair `(c, c')`. -/
theorem val_prod_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    val A (((tensor c φ).prod (tensor c' φ')).mapComp f g).hom.1 = c ∧
      val A (((tensor c φ).prod (tensor c' φ')).mapComp f g).hom.2 = c' :=
  ⟨rfl, rfl⟩

/-- Over the integers, the composition constraint of the product of the tensor homomorphisms
with composition constraints `1` and `2` has first component `1`, the constraint of the first
factor, and not `2`. -/
theorem val_prod_mapComp_hom_one :
    val ℤ (((tensor (1 : ℤ) 0).prod (tensor 2 0)).mapComp
      (𝟙 ((pt ℤ, pt ℤ), (pt ℤ, pt ℤ))) (𝟙 ((pt ℤ, pt ℤ), (pt ℤ, pt ℤ)))).hom.1 = 1 := rfl

end Factors

section OneObject

open LocallyDiscrete

variable (G : Type u) [CommGroup G]

/-- The tensor homomorphism of the locally discrete bicategory of the one-object category of a
commutative group `G` (one object, the elements of `G` as 1-cells, only identity 2-cells): the
product of `G` on 1-cells. -/
def oneObjTensor : LocallyDiscrete (SingleObj G) × LocallyDiscrete (SingleObj G) ⥤ᵖ
    LocallyDiscrete (SingleObj G) where
  obj _ := ⟨SingleObj.star G⟩
  map f := ⟨(f.1.as * f.2.as : G)⟩
  map₂ η := eqToHom (Discrete.ext (by rw [eq_of_hom η.1, eq_of_hom η.2]))
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  mapId X := isoOfEq (mul_one (1 : G))
  mapComp f g := isoOfEq (mul_mul_mul_comm (g.1.as : G) f.1.as g.2.as f.2.as)
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- The automorphism of the object of the one-object category that an element of `G` is. -/
def starIso (z : G) : SingleObj.star G ≅ SingleObj.star G where
  hom := z
  inv := z⁻¹
  hom_inv_id := inv_mul_cancel z
  inv_hom_id := mul_inv_cancel z

variable {G}

/-- The tensor homomorphism `oneObjTensor G` with the associator whose components are all the
1-cell `z`; the components of the inverse equivalence are `z⁻¹`. -/
def oneObjAssociator (z : G) : TensorAssociator (LocallyDiscrete (SingleObj G)) where
  tensor := oneObjTensor G
  associator := equivOfNatIso (fun _ => starIso G z) (fun f => by
    show z * ((f.1.1.as * f.1.2.as) * f.2.as : G) = (f.1.1.as * (f.1.2.as * f.2.as)) * z
    rw [mul_comm z, mul_assoc (f.1.1.as : G)])

/-- The tensor of two 1-cells of `oneObjAssociator z` is their product in `G`. -/
theorem oneObjAssociator_tensorHom (z : G) {X X' Y Y' : LocallyDiscrete (SingleObj G)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ((oneObjAssociator z).tensorHom f g).as = (f.as * g.as : G) := rfl

/-- The component `a_{X,Y,Z}` of the associator of `oneObjAssociator z` is the 1-cell `z` of
the transformation, and not `z⁻¹`, the component of the inverse equivalence. -/
theorem oneObjAssociator_assocApp (z : G) (X Y Z : LocallyDiscrete (SingleObj G)) :
    ((oneObjAssociator z).assocApp X Y Z).as = z := rfl

/-- The unit of `oneObjAssociator z`: the object, with the unitors whose components are the
1-cells `l` and `r`; the components of their inverses are `l⁻¹` and `r⁻¹`. -/
def oneObjUnit (z l r : G) : CategoryTheory.TensorUnit (oneObjAssociator z) where
  unit := ⟨SingleObj.star G⟩
  leftUnitor := equivOfNatIso (fun _ => starIso G l) (fun f => by
    show l * ((1 : G) * f.as) = f.as * l
    rw [one_mul, mul_comm])
  rightUnitor := equivOfNatIso (fun _ => starIso G r) (fun f => by
    show r * (f.as * (1 : G)) = f.as * r
    rw [mul_one, mul_comm])

/-- The component `l_X` of the left unitor of `oneObjUnit z l r` is the 1-cell `l`, and not
`l⁻¹` or `r`. -/
theorem oneObjUnit_lApp (z l r : G) (X : LocallyDiscrete (SingleObj G)) :
    ((oneObjUnit z l r).lApp X).as = l := rfl

/-- The component `r_X` of the right unitor of `oneObjUnit z l r` is the 1-cell `r`, and not
`r⁻¹` or `l`. -/
theorem oneObjUnit_rApp (z l r : G) (X : LocallyDiscrete (SingleObj G)) :
    ((oneObjUnit z l r).rApp X).as = r := rfl

/-- The unit `oneObjUnit z l r` has 2-unitors exactly when `z = 1` and `r = l`: the three
triangles read `l * z = l`, `l * z = r` and `r * z = r` in `G`, and there are no other 2-cells. -/
theorem nonempty_twoUnitors_oneObj_iff (z l r : G) :
    Nonempty (TwoUnitors (oneObjUnit z l r)) ↔ z = 1 ∧ r = l := by
  constructor
  · rintro ⟨ν⟩
    let p : LocallyDiscrete (SingleObj G) := ⟨SingleObj.star G⟩
    have h₁ : l * z = l * (1 : G) := congrArg Discrete.as (eq_of_hom (ν.leftApp p p).hom)
    have h₂ : (1 * l) * z = r * (1 : G) :=
      congrArg Discrete.as (eq_of_hom (ν.middleApp p p).hom)
    have hz : z = 1 := mul_left_cancel h₁
    subst hz
    simp only [mul_one, one_mul] at h₂
    exact ⟨rfl, h₂.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨TwoUnitors.ofInverse
      (leftApp := fun _ _ => isoOfEq (show r * (1 : G) = r * 1 from rfl))
      (left_naturality := by intros; exact Subsingleton.elim _ _)
      (middleApp := fun _ _ => isoOfEq (show (1 * r) * (1 : G) = r * 1 by rw [one_mul]))
      (middle_naturality := by intros; exact Subsingleton.elim _ _)
      (rightApp := fun _ _ => isoOfEq (show (1 * r) * (1 : G) = r by rw [one_mul, mul_one]))
      (right_naturality := by intros; exact Subsingleton.elim _ _)⟩

/-- Over the units of `ℤ`, the unit with associator component `-1` has no 2-unitors, and neither
has the one with unitor components `1` and `-1`. -/
theorem isEmpty_twoUnitors_oneObj :
    IsEmpty (TwoUnitors (oneObjUnit (-1 : ℤˣ) 1 1)) ∧
      IsEmpty (TwoUnitors (oneObjUnit (1 : ℤˣ) 1 (-1))) :=
  ⟨⟨fun ν => absurd ((nonempty_twoUnitors_oneObj_iff _ _ _).1 ⟨ν⟩).1 (by decide)⟩,
    ⟨fun ν => absurd ((nonempty_twoUnitors_oneObj_iff _ _ _).1 ⟨ν⟩).2 (by decide)⟩⟩

end OneObject

section GrayOneObject

open LocallyDiscrete

variable (G : Type u) [CommGroup G]

/-- The Gray monoid on the locally discrete bicategory of the one-object category of a
commutative group `G`: tensoring with the object on either side is the identity on 1-cells, so
that the tensor of two 1-cells is their composite, and the interchange 2-cell is the equality
`g * f = f * g`. -/
def oneObjGray : GrayMonoid (LocallyDiscrete (SingleObj G)) where
  tensorObj _ _ := ⟨SingleObj.star G⟩
  tensorUnit := ⟨SingleObj.star G⟩
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  leftTensor _ := 𝟭 _
  rightTensor _ := 𝟭 _
  leftTensor_id _ _ := rfl
  leftTensor_comp := by intros; rfl
  rightTensor_id _ _ := rfl
  rightTensor_comp := by intros; rfl
  leftTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  leftTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerLeft := by intros; exact Subsingleton.elim _ _
  rightTensor_whiskerRight := by intros; exact Subsingleton.elim _ _
  leftTensor_unit _ _ := HEq.rfl
  rightTensor_unit _ _ := HEq.rfl
  leftTensor_tensor _ _ _ _ := HEq.rfl
  rightTensor_tensor _ _ _ _ := HEq.rfl
  leftTensor_rightTensor _ _ _ _ := HEq.rfl
  interchange f g := eqToIso (Discrete.ext (mul_comm (g.as : G) f.as))
  interchange_naturality_left := by intros; exact Subsingleton.elim _ _
  interchange_naturality_right := by intros; exact Subsingleton.elim _ _
  interchange_comp_left := by intros; exact Subsingleton.elim _ _
  interchange_comp_right := by intros; exact Subsingleton.elim _ _
  leftTensor_interchange := by intros; exact HEq.rfl
  rightTensor_interchange := by intros; exact HEq.rfl
  interchange_middle := by intros; exact HEq.rfl

variable {G}

/-- The tensor of two 1-cells under `oneObjTensor G` is their tensor in the Gray monoid
`oneObjGray G`: the composite of `f ⊗ Y` and `X' ⊗ g`. -/
theorem oneObjAssociator_tensorHom_gray (z : G) {X X' Y Y' : LocallyDiscrete (SingleObj G)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (oneObjAssociator z).tensorHom f g =
      ((oneObjGray G).rightTensor Y).obj f ≫ ((oneObjGray G).leftTensor X').obj g :=
  Discrete.ext (mul_comm (f.as : G) g.as)

/-- The associator of `oneObjAssociator z` is that of the Gray monoid `oneObjGray G`, whose
components are the identity 1-cells along `(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)`, exactly when `z = 1`. -/
theorem oneObjAssociator_assocApp_eq_eqToHom_iff (z : G) (X Y Z : LocallyDiscrete (SingleObj G)) :
    (oneObjAssociator z).assocApp X Y Z = eqToHom ((oneObjGray G).tensorObj_assoc X Y Z) ↔
      z = 1 :=
  ⟨fun h => congrArg Discrete.as h, fun h => Discrete.ext h⟩

/-- The left unitor of `oneObjUnit z l r` is that of the Gray monoid `oneObjGray G`, whose
components are the identity 1-cells along `I ⊗ X = X`, exactly when `l = 1`. -/
theorem oneObjUnit_lApp_eq_eqToHom_iff (z l r : G) (X : LocallyDiscrete (SingleObj G)) :
    (oneObjUnit z l r).lApp X = eqToHom ((oneObjGray G).tensorObj_unit_left X) ↔ l = 1 :=
  ⟨fun h => congrArg Discrete.as h, fun h => Discrete.ext h⟩

/-- The right unitor of `oneObjUnit z l r` is that of the Gray monoid `oneObjGray G`, whose
components are the identity 1-cells along `X ⊗ I = X`, exactly when `r = 1`. -/
theorem oneObjUnit_rApp_eq_eqToHom_iff (z l r : G) (X : LocallyDiscrete (SingleObj G)) :
    (oneObjUnit z l r).rApp X = eqToHom ((oneObjGray G).tensorObj_unit_right X) ↔ r = 1 :=
  ⟨fun h => congrArg Discrete.as h, fun h => Discrete.ext h⟩

/-- In the Gray monoid `oneObjGray G` the two bracketings of the threefold tensor agree on
1-cells, `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)`; the identity associator goes between them. -/
theorem oneObjTensor_tensorLeftAssoc_map
    {X Y : (LocallyDiscrete (SingleObj G) × LocallyDiscrete (SingleObj G)) ×
      LocallyDiscrete (SingleObj G)} (f : X ⟶ Y) :
    (tensorLeftAssoc (oneObjTensor G)).map f = (tensorRightAssoc (oneObjTensor G)).map f :=
  Discrete.ext (mul_assoc (f.1.1.as : G) f.1.2.as f.2.as)

end GrayOneObject

section GrayDeloop

open DoubleDeloop

variable (A : Type u) [AddCommGroup A]

/-- The bicategory `B²A` is strict. -/
theorem deloopStrict : Bicategory.Strict (DoubleDeloop A) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

attribute [local instance] deloopStrict

/-- The Gray monoid `B²A`: tensoring with the object on either side is the identity on 2-cells,
so that the tensor of two 2-cells is their sum, and the interchange 2-cell is `0`. -/
def deloopGray : GrayMonoid (DoubleDeloop A) where
  tensorObj _ _ := ⟨⟩
  tensorUnit := ⟨⟩
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  leftTensor _ := 𝟭 _
  rightTensor _ := 𝟭 _
  leftTensor_id _ _ := rfl
  leftTensor_comp := by intros; rfl
  rightTensor_id _ _ := rfl
  rightTensor_comp := by intros; rfl
  leftTensor_whiskerLeft := by intros; exact val_injective (by simp)
  leftTensor_whiskerRight := by intros; exact val_injective (by simp)
  rightTensor_whiskerLeft := by intros; exact val_injective (by simp)
  rightTensor_whiskerRight := by intros; exact val_injective (by simp)
  leftTensor_unit _ _ := HEq.rfl
  rightTensor_unit _ _ := HEq.rfl
  leftTensor_tensor _ _ _ _ := HEq.rfl
  rightTensor_tensor _ _ _ _ := HEq.rfl
  leftTensor_rightTensor _ _ _ _ := HEq.rfl
  interchange _ _ := isoOf 0
  interchange_naturality_left := by intros; exact val_injective (by simp)
  interchange_naturality_right := by intros; exact val_injective (by simp)
  interchange_comp_left := by intros; exact val_injective (by simp)
  interchange_comp_right := by intros; exact val_injective (by simp)
  leftTensor_interchange := by intros; exact HEq.rfl
  rightTensor_interchange := by intros; exact HEq.rfl
  interchange_middle := by intros; exact HEq.rfl

variable {A}

/-- The tensor of two 2-cells under the tensor homomorphism of `deloopAssociator c true e` is
their tensor in the Gray monoid `deloopGray A`: the horizontal composite of `η₁ ⊗ X₂` and
`Y₁ ⊗ η₂`. -/
theorem deloopAssociator_tensor_map₂_gray (c e : A) {X Y : DoubleDeloop A × DoubleDeloop A}
    {f g : X ⟶ Y} (η : f ⟶ g) :
    (deloopAssociator c true e).tensor.map₂ η =
      ((deloopGray A).rightTensor X.2).map η.1 ▷ ((deloopGray A).leftTensor Y.1).obj f.2 ≫
        ((deloopGray A).rightTensor X.2).obj g.1 ◁ ((deloopGray A).leftTensor Y.1).map η.2 :=
  rfl

/-- The tensorator of the tensor homomorphism `tensor c φ` of `B²A` is that of the Gray monoid
`deloopGray A`, the inverse of an interchange 2-cell, exactly when `c = 0`. -/
theorem tensorator_gray_iff (c : A) (φ : A →+ A) {a a' a'' b b' b'' : DoubleDeloop A}
    (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensor c φ) f f' g g').hom = val A ((deloopGray A).interchange f' g).inv ↔
      c = 0 := by
  show -c = -0 ↔ c = 0
  rw [neg_zero, neg_eq_zero]

/-- The interchanger `(f ⊗ 1) ≫ (1 ⊗ g) ≅ (1 ⊗ g) ≫ (f ⊗ 1)` that the tensorators of a tensor
homomorphism of `B²A` make of two identity squares is the interchange 2-cell of the Gray monoid
`deloopGray A`. -/
theorem tensorNat_idNat_gray (c : A) (b : Bool) (e : A) {X X' Y Y' : DoubleDeloop A} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    val A ((deloopAssociator c b e).tensorNat (idNat f) (idNat g).symm).hom =
      val A ((deloopGray A).interchange f g).hom := by
  simp [val_tensorNat_hom, deloopGray]

/-- In the Gray monoid `B²A` the two bracketings of the threefold tensor agree on 2-cells. -/
theorem tensorLeftAssoc_map₂_gray (c : A)
    {X Y : (DoubleDeloop A × DoubleDeloop A) × DoubleDeloop A} {f g : X ⟶ Y} (η : f ⟶ g) :
    (tensorLeftAssoc (tensor c (weight A true))).map₂ η =
      (tensorRightAssoc (tensor c (weight A true))).map₂ η :=
  val_injective (add_assoc (val A η.1.1) (val A η.1.2) (val A η.2))

/-- The associator of the Gray monoid `B²A` is the identity: the naturality 2-cells of the
associator of `deloopAssociator 0 true e` are identity 2-cells. -/
theorem assocNat_gray (e : A) {X X' Y Y' Z Z' : DoubleDeloop A} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : ((deloopAssociator (0 : A) true e).assocNat f g h).hom = 𝟙 _ :=
  val_injective (sub_self (0 : A))

/-- The pentagonator of the Gray monoid `B²A` is the identity: the components of
`deloopPentagonator 0 true e p` are identity 2-cells exactly when `p = 0`. -/
theorem deloopPentagonator_app_gray_iff (e p : A) (X Y Z W : DoubleDeloop A) :
    ((deloopPentagonator (0 : A) true e p).app X Y Z W).hom = 𝟙 _ ↔ p = 0 :=
  Iff.rfl

/-- The identity pentagonator of the Gray monoid `B²A` satisfies the associahedron axiom. -/
theorem associahedron_gray (e : A) : (deloopPentagonator (0 : A) true e 0).Associahedron :=
  associahedron_of_weight_true 0 e 0

/-- The naturality 2-cells of the left unitor of `deloopUnit c e eₗ eᵣ` are identity 2-cells, as
for the identity unitors of the Gray monoid `B²A`, exactly when `c = 0`. -/
theorem lNat_gray_iff (c e eₗ eᵣ : A) {X X' : DoubleDeloop A} (x : X ⟶ X') :
    ((deloopUnit c e eₗ eᵣ).lNat x).hom = 𝟙 _ ↔ c = 0 :=
  neg_eq_zero

/-- The naturality 2-cells of the right unitor of `deloopUnit c e eₗ eᵣ` are identity 2-cells,
as for the identity unitors of the Gray monoid `B²A`, exactly when `c = 0`. -/
theorem rNat_gray_iff (c e eₗ eᵣ : A) {X X' : DoubleDeloop A} (x : X ⟶ X') :
    ((deloopUnit c e eₗ eᵣ).rNat x).hom = 𝟙 _ ↔ c = 0 :=
  neg_eq_zero

/-- The 2-unitors of the Gray monoid `B²A` are identities: the components of
`deloopTwoUnitors 0 e eₗ eᵣ l m r` are identity 2-cells exactly when `l = 0`, `m = 0` and
`r = 0`. -/
theorem deloopTwoUnitors_gray_iff (e eₗ eᵣ l m r : A) (X Y : DoubleDeloop A) :
    (((deloopTwoUnitors (0 : A) e eₗ eᵣ l m r).leftApp X Y).hom = 𝟙 _ ∧
      ((deloopTwoUnitors (0 : A) e eₗ eᵣ l m r).middleApp X Y).hom = 𝟙 _ ∧
        ((deloopTwoUnitors (0 : A) e eₗ eᵣ l m r).rightApp X Y).hom = 𝟙 _) ↔
      l = 0 ∧ m = 0 ∧ r = 0 :=
  Iff.rfl

end GrayDeloop

section UnitorLaws

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}
  (U : CategoryTheory.TensorUnit S)

/-- Unit law of the pseudonaturality of the left unitor: its naturality 2-cell at an identity
1-cell is the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` followed by the unitors of the component `l_X`. -/
theorem lNat_id (X : M) :
    (U.lNat (𝟙 X)).hom =
      (S.tensorIdIso U.unit X).hom ▷ U.lApp X ≫ (λ_ (U.lApp X)).hom ≫ (ρ_ (U.lApp X)).inv := by
  have h : (U.lNat (𝟙 X)).hom ≫ U.lApp X ◁ 𝟙 (𝟙 X) =
      (S.tensor.map₂ (𝟙 (𝟙 (U.unit, X))) ≫ (S.tensorIdIso U.unit X).hom) ▷ U.lApp X ≫
        (λ_ (U.lApp X)).hom ≫ (ρ_ (U.lApp X)).inv :=
    U.leftUnitor.hom.naturality_id X
  rw [S.tensor.map₂_id, Category.id_comp] at h
  simpa using h

/-- Composition law of the pseudonaturality of the left unitor: its naturality 2-cell at a
composite `x ≫ y` is the pasting of the naturality 2-cells at `x` and at `y`, after the
composition constraint `𝟙 ⊗ (x ≫ y) ≅ (𝟙 ⊗ x) ≫ (𝟙 ⊗ y)` of `I ⊗ -`, the inverse of a
tensorator. -/
theorem lNat_comp {X X' X'' : M} (x : X ⟶ X') (y : X' ⟶ X'') :
    (U.lNat (x ≫ y)).hom =
      (S.tensorHomIso (ρ_ (𝟙 U.unit)).symm (Iso.refl (x ≫ y))).hom ▷ U.lApp X'' ≫
        (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) x y).inv ▷ U.lApp X'' ≫
        (α_ _ _ _).hom ≫ S.tensorHom (𝟙 U.unit) x ◁ (U.lNat y).hom ≫ (α_ _ _ _).inv ≫
        (U.lNat x).hom ▷ y ≫ (α_ _ _ _).hom := by
  have h : (U.lNat (x ≫ y)).hom ≫ U.lApp X ◁ 𝟙 (x ≫ y) =
      ((S.tensorHomIso (ρ_ (𝟙 U.unit)).symm (Iso.refl (x ≫ y))).hom ≫
        (tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) x y).inv) ▷ U.lApp X'' ≫
        (α_ _ _ _).hom ≫ S.tensorHom (𝟙 U.unit) x ◁ (U.lNat y).hom ≫ (α_ _ _ _).inv ≫
        (U.lNat x).hom ▷ y ≫ (α_ _ _ _).hom :=
    U.leftUnitor.hom.naturality_comp x y
  simpa using h

/-- Unit law of the pseudonaturality of the right unitor: its naturality 2-cell at an identity
1-cell is the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` followed by the unitors of the component `r_X`. -/
theorem rNat_id (X : M) :
    (U.rNat (𝟙 X)).hom =
      (S.tensorIdIso X U.unit).hom ▷ U.rApp X ≫ (λ_ (U.rApp X)).hom ≫ (ρ_ (U.rApp X)).inv := by
  have h : (U.rNat (𝟙 X)).hom ≫ U.rApp X ◁ 𝟙 (𝟙 X) =
      (S.tensor.map₂ (𝟙 (𝟙 (X, U.unit))) ≫ (S.tensorIdIso X U.unit).hom) ▷ U.rApp X ≫
        (λ_ (U.rApp X)).hom ≫ (ρ_ (U.rApp X)).inv :=
    U.rightUnitor.hom.naturality_id X
  rw [S.tensor.map₂_id, Category.id_comp] at h
  simpa using h

/-- Composition law of the pseudonaturality of the right unitor: its naturality 2-cell at a
composite `x ≫ y` is the pasting of the naturality 2-cells at `x` and at `y`, after the
composition constraint `(x ≫ y) ⊗ 𝟙 ≅ (x ⊗ 𝟙) ≫ (y ⊗ 𝟙)` of `- ⊗ I`, the inverse of a
tensorator. -/
theorem rNat_comp {X X' X'' : M} (x : X ⟶ X') (y : X' ⟶ X'') :
    (U.rNat (x ≫ y)).hom =
      (S.tensorHomIso (Iso.refl (x ≫ y)) (λ_ (𝟙 U.unit)).symm).hom ▷ U.rApp X'' ≫
        (tensorator S.tensor x y (𝟙 U.unit) (𝟙 U.unit)).inv ▷ U.rApp X'' ≫
        (α_ _ _ _).hom ≫ S.tensorHom x (𝟙 U.unit) ◁ (U.rNat y).hom ≫ (α_ _ _ _).inv ≫
        (U.rNat x).hom ▷ y ≫ (α_ _ _ _).hom := by
  have h : (U.rNat (x ≫ y)).hom ≫ U.rApp X ◁ 𝟙 (x ≫ y) =
      ((S.tensorHomIso (Iso.refl (x ≫ y)) (λ_ (𝟙 U.unit)).symm).hom ≫
        (tensorator S.tensor x y (𝟙 U.unit) (𝟙 U.unit)).inv) ▷ U.rApp X'' ≫
        (α_ _ _ _).hom ≫ S.tensorHom x (𝟙 U.unit) ◁ (U.rNat y).hom ≫ (α_ _ _ _).inv ≫
        (U.rNat x).hom ▷ y ≫ (α_ _ _ _).hom :=
    U.rightUnitor.hom.naturality_comp x y
  simpa using h

end UnitorLaws

section UnitorLawsDeloop

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c e eₗ eᵣ : A) {X X' X'' : DoubleDeloop A}

/-- In `B²A` the composition law of the left unitor reads `-c = c + (-c) + (-c)`: the naturality
2-cell at a composite is the sum of the inverse tensorator and of the naturality 2-cells at the
two factors. -/
theorem val_lNat_hom_comp (x : X ⟶ X') (y : X' ⟶ X'') :
    val A ((deloopUnit c e eₗ eᵣ).lNat (x ≫ y)).hom =
      val A (tensorator (deloopAssociator c true e).tensor (𝟙 (pt A)) (𝟙 (pt A)) x y).inv +
        val A ((deloopUnit c e eₗ eᵣ).lNat y).hom + val A ((deloopUnit c e eₗ eᵣ).lNat x).hom := by
  show -c = c + -c + -c
  abel

/-- In `B²A` the composition law of the right unitor reads `-c = c + (-c) + (-c)`. -/
theorem val_rNat_hom_comp (x : X ⟶ X') (y : X' ⟶ X'') :
    val A ((deloopUnit c e eₗ eᵣ).rNat (x ≫ y)).hom =
      val A (tensorator (deloopAssociator c true e).tensor x y (𝟙 (pt A)) (𝟙 (pt A))).inv +
        val A ((deloopUnit c e eₗ eᵣ).rNat y).hom + val A ((deloopUnit c e eₗ eᵣ).rNat x).hom := by
  show -c = c + -c + -c
  abel

/-- Over the integers, with composition constraint `1`, the composition law of the left unitor
at two identity 1-cells reads `-1 = 1 + (-1) + (-1)`. -/
theorem val_lNat_hom_comp_one :
    val ℤ ((deloopUnit (1 : ℤ) 0 0 0).lNat (𝟙 (pt ℤ) ≫ 𝟙 (pt ℤ))).hom =
      val ℤ (tensorator (deloopAssociator (1 : ℤ) true 0).tensor (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
        (𝟙 (pt ℤ)) (𝟙 (pt ℤ))).inv +
        val ℤ ((deloopUnit (1 : ℤ) 0 0 0).lNat (𝟙 (pt ℤ))).hom +
        val ℤ ((deloopUnit (1 : ℤ) 0 0 0).lNat (𝟙 (pt ℤ))).hom := rfl

/-- Over the integers, with composition constraint `1`, the composition law of the right unitor
at two identity 1-cells reads `-1 = 1 + (-1) + (-1)`. -/
theorem val_rNat_hom_comp_one :
    val ℤ ((deloopUnit (1 : ℤ) 0 0 0).rNat (𝟙 (pt ℤ) ≫ 𝟙 (pt ℤ))).hom =
      val ℤ (tensorator (deloopAssociator (1 : ℤ) true 0).tensor (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
        (𝟙 (pt ℤ)) (𝟙 (pt ℤ))).inv +
        val ℤ ((deloopUnit (1 : ℤ) 0 0 0).rNat (𝟙 (pt ℤ))).hom +
        val ℤ ((deloopUnit (1 : ℤ) 0 0 0).rNat (𝟙 (pt ℤ))).hom := rfl

end UnitorLawsDeloop

namespace TwoUnitorTests

section TwoUnitorLink

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- The helpers `leftApp`, `middleApp`, `rightApp` are the inverse components of `λ`, `μ`, `ρ`, and
`ofInverse` rebuilds the 2-unitors from them. -/
theorem ofInverse_inverse {U : CategoryTheory.TensorUnit S} (e : TwoUnitors U) :
    TwoUnitors.ofInverse e.leftApp e.left_naturality e.middleApp e.middle_naturality e.rightApp
        e.right_naturality = e ∧
      ∀ A B : M, (e.leftApp A B).hom = (e.lambda A B).inv ∧
        (e.middleApp A B).hom = (e.mu A B).inv ∧ (e.rightApp A B).hom = (e.rho A B).inv :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The component `λ_{A,B}` cancels against its inverse on either side. -/
theorem lambda_hom_inv {U : CategoryTheory.TensorUnit S} (e : TwoUnitors U) (A B : M) :
    (e.lambda A B).hom ≫ (e.lambda A B).inv = 𝟙 (S.tensorHom (U.lApp A) (𝟙 B)) ∧
      (e.lambda A B).inv ≫ (e.lambda A B).hom =
        𝟙 (S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B)) :=
  ⟨(e.lambda A B).hom_inv_id, (e.lambda A B).inv_hom_id⟩

/-- The modification law of `μ`, solved for the component at the target pair of objects: the
component at `(A', B')`, whiskered by `(f ⊗ I) ⊗ g`, is the conjugate of the component at
`(A, B)` by the pseudonaturality 2-cells of the two sides of the triangle. -/
theorem mu_whiskerLeft_eq {U : CategoryTheory.TensorUnit S} (e : TwoUnitors U) {A B A' B' : M}
    (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (e.mu A' B').hom =
      (S.tensorNat (U.rNat f) (idNat g)).hom ≫ (e.mu A B).hom ▷ S.tensorHom f g ≫
        (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact e.mu_naturality f g

/-- The modification law of `ρ`, solved for the component at the target pair of objects. -/
theorem rho_whiskerLeft_eq {U : CategoryTheory.TensorUnit S} (e : TwoUnitors U) {A B A' B' : M}
    (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (e.rho A' B').hom =
      (U.rNat (S.tensorHom f g)).hom ≫ (e.rho A B).hom ▷ S.tensorHom f g ≫
        (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact e.rho_naturality f g

end TwoUnitorLink

section TwoUnitorsDeloop

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c e eₗ eᵣ l m r : A)

/-- The 2-unitors of the unit of `B²A` (for the tensor product with composition constraint `c`)
whose components `λ`, `μ`, `ρ` are the elements `l`, `m`, `r` of `A`. -/
def deloop : TwoUnitors (DoubleDeloop.tensorUnit c e eₗ eᵣ) where
  lambda _ _ := isoOf l
  lambda_naturality f g := val_injective (by simpa using add_comm _ _)
  mu _ _ := isoOf m
  mu_naturality f g := val_injective (by simpa using add_comm _ _)
  rho _ _ := isoOf r
  rho_naturality f g := val_injective (by simpa using add_comm _ _)

/-- The components of the 2-unitors `deloop c e eₗ eᵣ l m r` of `B²A` are `l`, `m` and `r`. -/
theorem val_deloop (X Y : DoubleDeloop A) :
    val A ((deloop c e eₗ eᵣ l m r).lambda X Y).hom = l ∧
      val A ((deloop c e eₗ eᵣ l m r).mu X Y).hom = m ∧
      val A ((deloop c e eₗ eᵣ l m r).rho X Y).hom = r :=
  ⟨rfl, rfl, rfl⟩

/-- Every triple of 2-unitors of the unit of `B²A` is `deloop c e eₗ eᵣ l m r` for the values
`l`, `m`, `r` of its three components: in `B²A` the modification laws hold for all components. -/
theorem eq_deloop (t : TwoUnitors (DoubleDeloop.tensorUnit c e eₗ eᵣ)) :
    t = deloop c e eₗ eᵣ (val A (t.lambda ⟨⟩ ⟨⟩).hom) (val A (t.mu ⟨⟩ ⟨⟩).hom)
      (val A (t.rho ⟨⟩ ⟨⟩).hom) := by
  cases t
  simp only [deloop]
  congr <;> funext X Y <;> exact Iso.ext rfl

/-- The 2-unitors of `B²A` with `λ = l`, `μ = m`, `ρ = r` have inverse components `-l`, `-m`,
`-r`. -/
theorem deloop_eq_twoUnitors :
    deloop c e eₗ eᵣ l m r = DoubleDeloop.twoUnitors c e eₗ eᵣ (-l) (-m) (-r) := by
  simp only [TwoUnitors.ofInverse, deloop, DoubleDeloop.twoUnitors]
  congr <;> funext X Y <;> exact Iso.ext (val_injective (by simp))

variable (p : A)

/-- In `B²A` with pentagonator `p`, the unit axiom that involves `λ` holds for the 2-unitors
with components `l`, `m`, `r` exactly when `l = -(p + 3c)`: the component `λ` of the source runs
against the pasting of the pentagonator with three tensorators. -/
theorem unitPrism₂_deloop_iff :
    ((deloop c e eₗ eᵣ l m r)).UnitPrism₂
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ l = -(p + (c + c + c)) := by
  rw [deloop_eq_twoUnitors, unitPrism₂_iff, eq_comm, neg_eq_iff_eq_neg]

/-- In `B²A` with pentagonator `p`, the unit axiom that involves `ρ` holds for the 2-unitors
with components `l`, `m`, `r` exactly when `r = -(p + c)`. -/
theorem unitPrism₃_deloop_iff :
    ((deloop c e eₗ eᵣ l m r)).UnitPrism₃
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ r = -(p + c) := by
  rw [deloop_eq_twoUnitors, unitPrism₃_iff, eq_comm, neg_eq_iff_eq_neg]

/-- Over the integers, with trivial tensorator and pentagonator `1`, the 2-unitors with
`λ = ρ = -1` satisfy both unit axioms, and those with `λ = ρ = 1` satisfy neither: the direction
of the components is visible in the axioms. -/
theorem unitPrism_int :
    (((deloop (0 : ℤ) 0 0 0 (-1) 0 (-1))).UnitPrism₂
        (pentagonator 0 (AddMonoidHom.id ℤ) (fun _ => rfl) 0 1) ∧
      ((deloop (0 : ℤ) 0 0 0 (-1) 0 (-1))).UnitPrism₃
        (pentagonator 0 (AddMonoidHom.id ℤ) (fun _ => rfl) 0 1)) ∧
    ¬ ((deloop (0 : ℤ) 0 0 0 1 0 1)).UnitPrism₂
        (pentagonator 0 (AddMonoidHom.id ℤ) (fun _ => rfl) 0 1) ∧
    ¬ ((deloop (0 : ℤ) 0 0 0 1 0 1)).UnitPrism₃
        (pentagonator 0 (AddMonoidHom.id ℤ) (fun _ => rfl) 0 1) := by
  simp only [unitPrism₂_deloop_iff, unitPrism₃_deloop_iff]
  decide

end TwoUnitorsDeloop

section TwoUnitorsDiscrete

open MonoidalCategory LocallyDiscrete

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The 2-unitors of the locally discrete bicategory of a monoidal category `C`: the three
triangle identities of `C`, each read from the single edge to the composite through the
associator. -/
def discrete : TwoUnitors (LocallyDiscrete.tensorUnit C) where
  lambda X Y := isoOfEq (by
    show (λ_ X.as).hom ⊗ₘ 𝟙 Y.as = (α_ (𝟙_ C) X.as Y.as).hom ≫ (λ_ (X.as ⊗ Y.as)).hom
    rw [tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc])
  lambda_naturality := by intros; exact Subsingleton.elim _ _
  mu X Y := isoOfEq (by
    show (ρ_ X.as).hom ⊗ₘ 𝟙 Y.as = (α_ X.as (𝟙_ C) Y.as).hom ≫ (𝟙 X.as ⊗ₘ (λ_ Y.as).hom)
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.triangle])
  mu_naturality := by intros; exact Subsingleton.elim _ _
  rho X Y := isoOfEq (by
    show (ρ_ (X.as ⊗ Y.as)).hom = (α_ X.as Y.as (𝟙_ C)).hom ≫ (𝟙 X.as ⊗ₘ (ρ_ Y.as).hom)
    rw [id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom])
  rho_naturality := by intros; exact Subsingleton.elim _ _

/-- Over a locally discrete bicategory two triples of 2-unitors of the same unit are equal:
there is at most one 2-cell between two 1-cells. -/
theorem eq_of_locallyDiscrete {U : CategoryTheory.TensorUnit (LocallyDiscrete.tensorAssociator C)}
    (e e' : TwoUnitors U) : e = e' := by
  cases e
  cases e'
  congr <;> funext X Y <;> exact Iso.ext (Subsingleton.elim _ _)

/-- The locally discrete bicategory of a monoidal category has exactly one triple of
2-unitors. -/
theorem existsUnique_discrete :
    ∃ e : TwoUnitors (LocallyDiscrete.tensorUnit C), ∀ e', e' = e :=
  ⟨discrete C, fun _ => eq_of_locallyDiscrete C _ _⟩

/-- The three components of 2-unitors of the locally discrete bicategory of `C` say that the
three triangles of unitors and associators of `C` commute. -/
theorem triangles_of_twoUnitors
    (e : TwoUnitors (LocallyDiscrete.tensorUnit C)) (X Y : C) :
    (λ_ X).hom ▷ Y = (α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom ∧
      (ρ_ X).hom ▷ Y = (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom ∧
      (ρ_ (X ⊗ Y)).hom = (α_ X Y (𝟙_ C)).hom ≫ X ◁ (ρ_ Y).hom := by
  have h₁ := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.lambda ⟨X⟩ ⟨Y⟩).hom)
  have h₂ := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.mu ⟨X⟩ ⟨Y⟩).hom)
  have h₃ := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.rho ⟨X⟩ ⟨Y⟩).hom)
  refine ⟨?_, ?_, ?_⟩
  · rw [← tensorHom_id]
    exact h₁
  · rw [← tensorHom_id, ← id_tensorHom]
    exact h₂
  · rw [← id_tensorHom]
    exact h₃

/-- The unit of the locally discrete bicategory of `C` with its left unitor twisted by an
automorphism `u` of the unit object: `l_X = λ_X ∘ (u ⊗ X)`, and `r_X = ρ_X`. -/
def twistedUnit (u : 𝟙_ C ≅ 𝟙_ C) :
    CategoryTheory.TensorUnit (LocallyDiscrete.tensorAssociator C) where
  unit := ⟨𝟙_ C⟩
  leftUnitor := equivOfNatIso (fun X => MonoidalCategory.whiskerRightIso u X.as ≪≫ λ_ X.as)
    (fun {a b} f => by
      show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ u.hom ▷ b.as ≫ (λ_ b.as).hom =
        (u.hom ▷ a.as ≫ (λ_ a.as).hom) ≫ f.as
      rw [id_tensorHom, MonoidalCategory.whisker_exchange_assoc,
        MonoidalCategory.leftUnitor_naturality,
        Category.assoc])
  rightUnitor := (LocallyDiscrete.tensorUnit C).rightUnitor

/-- For the unit whose left unitor is twisted by an automorphism `u` of the unit object, the
triangles of `λ` and `ρ` still commute: invertible 2-cells of the shapes of `λ_{X,Y}` and
`ρ_{X,Y}` exist for every `u`. -/
theorem twistedUnit_lambda_rho (u : 𝟙_ C ≅ 𝟙_ C) (X Y : LocallyDiscrete C) :
    Nonempty ((LocallyDiscrete.tensorAssociator C).tensorHom ((twistedUnit C u).lApp X) (𝟙 Y) ≅
        (LocallyDiscrete.tensorAssociator C).assocApp (twistedUnit C u).unit X Y ≫
          (twistedUnit C u).lApp ((LocallyDiscrete.tensorAssociator C).tensorObj X Y)) ∧
      Nonempty ((twistedUnit C u).rApp ((LocallyDiscrete.tensorAssociator C).tensorObj X Y) ≅
        (LocallyDiscrete.tensorAssociator C).assocApp X Y (twistedUnit C u).unit ≫
          (LocallyDiscrete.tensorAssociator C).tensorHom (𝟙 X) ((twistedUnit C u).rApp Y)) := by
  refine ⟨⟨isoOfEq ?_⟩, ⟨isoOfEq ?_⟩⟩
  · show (u.hom ▷ X.as ≫ (λ_ X.as).hom) ⊗ₘ 𝟙 Y.as =
      (α_ (𝟙_ C) X.as Y.as).hom ≫ u.hom ▷ (X.as ⊗ Y.as) ≫ (λ_ (X.as ⊗ Y.as)).hom
    rw [tensorHom_id, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.leftUnitor_tensor_hom, MonoidalCategory.whiskerRight_tensor]
    simp
  · show (ρ_ (X.as ⊗ Y.as)).hom = (α_ X.as Y.as (𝟙_ C)).hom ≫ (𝟙 X.as ⊗ₘ (ρ_ Y.as).hom)
    rw [id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]

/-- The unit with left unitor twisted by `u` has 2-unitors exactly when `u` is the identity:
the triangle of `μ` at the unit object compares `ρ ⊗ I` with `(I ⊗ λ) ∘ (I ⊗ (u ⊗ I)) ∘ a`. -/
theorem nonempty_twistedUnit_iff (u : 𝟙_ C ≅ 𝟙_ C) :
    Nonempty (TwoUnitors (twistedUnit C u)) ↔ u = Iso.refl _ := by
  constructor
  · rintro ⟨e⟩
    have h : (ρ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C) = (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        (𝟙 (𝟙_ C) ⊗ₘ (u.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)) :=
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.mu ⟨𝟙_ C⟩ ⟨𝟙_ C⟩).hom)
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.triangle, cancel_epi] at h
    have h' : 𝟙_ C ◁ u.hom ▷ 𝟙_ C = 𝟙 _ := by
      rw [← cancel_mono (𝟙_ C ◁ (λ_ (𝟙_ C)).hom), ← h, Category.id_comp]
    rw [MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id] at h'
    have h'' := congrArg (fun t => (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C ⊗ 𝟙_ C)).inv ≫ t ≫
      (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom) h'
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Category.id_comp] at h''
    exact Iso.ext h''
  · rintro rfl
    exact ⟨{
      lambda := fun X Y => (twistedUnit_lambda_rho C (Iso.refl _) X Y).1.some
      lambda_naturality := by intros; exact Subsingleton.elim _ _
      mu := fun X Y => isoOfEq (by
        show (ρ_ X.as).hom ⊗ₘ 𝟙 Y.as = (α_ X.as (𝟙_ C) Y.as).hom ≫
          (𝟙 X.as ⊗ₘ ((Iso.refl (𝟙_ C)).hom ▷ Y.as ≫ (λ_ Y.as).hom))
        rw [Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp, tensorHom_id,
          id_tensorHom, MonoidalCategory.triangle])
      mu_naturality := by intros; exact Subsingleton.elim _ _
      rho := fun X Y => (twistedUnit_lambda_rho C (Iso.refl _) X Y).2.some
      rho_naturality := by intros; exact Subsingleton.elim _ _ }⟩

/-- The automorphism `-1` of the unit object `ℤ` of the monoidal category of abelian groups
(modules over `ℤ`). -/
def negUnit : 𝟙_ (ModuleCat.{0} ℤ) ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
  (LinearEquiv.neg ℤ (M := ℤ)).toModuleIso

/-- Over abelian groups, the unit whose left unitor is twisted by the sign `-1` of `ℤ` has no
2-unitors. -/
theorem isEmpty_twistedUnit_neg :
    IsEmpty (TwoUnitors (twistedUnit (ModuleCat.{0} ℤ) negUnit)) := by
  rw [← not_nonempty_iff, nonempty_twistedUnit_iff]
  intro h
  have h' := congrArg (fun t : 𝟙_ (ModuleCat.{0} ℤ) ≅ 𝟙_ (ModuleCat.{0} ℤ) =>
    t.hom.hom (1 : ℤ)) h
  simp [negUnit] at h'

end TwoUnitorsDiscrete

section TwoUnitorsCartesian

open Cat Cat.Cartesian

variable {A B : Cat.{u, u}}

/-- The functor from the one-object discrete category `I` to a category `A` that picks the
object `x`, as a 1-cell of `Cat`. -/
def pointOf (x : A) : (tensorUnit.{u}).unit ⟶ A :=
  ((Functor.const (Discrete PUnit.{u + 1})).obj x).toCatHom

/-- A 2-cell of `Cat` between functors into `I × I` has identity components: `I × I` has one
object and one morphism. -/
theorem isEqToHom_of_unit {C : Cat.{u, u}}
    {F G : C ⟶ tensorAssociator.tensorObj (tensorUnit.{u}).unit (tensorUnit.{u}).unit}
    (θ : F ⟶ G) : θ.IsEqToHom := by
  refine ⟨fun X => ⟨?_, ?_⟩⟩
  · exact Prod.ext (Subsingleton.elim (α := Discrete PUnit.{u + 1}) _ _)
      (Subsingleton.elim (α := Discrete PUnit.{u + 1}) _ _)
  · apply Prod.hom_ext
    · exact Subsingleton.elim (α := (_ : Discrete PUnit.{u + 1}) ⟶ _) _ _
    · exact Subsingleton.elim (α := (_ : Discrete PUnit.{u + 1}) ⟶ _) _ _

/-- In the cartesian product of categories the components of `μ` have identity components:
the modification law at the two functors `I ⥤ A`, `I ⥤ B` that pick a pair of objects compares
`μ_{A,B}` at this pair with `μ_{I,I}`. -/
theorem mu_isEqToHom (e : TwoUnitors tensorUnit.{u}) (A B : Cat.{u, u}) :
    (e.mu A B).hom.IsEqToHom := by
  refine ⟨fun X => ?_⟩
  have h := e.mu_naturality (pointOf X.1.1) (pointOf X.2)
  have : (e.mu tensorUnit.unit tensorUnit.unit).hom.IsEqToHom := isEqToHom_of_unit _
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  have h' : (tensorAssociator.tensorHom (tensorAssociator.tensorHom (pointOf X.1.1)
      (𝟙 tensorUnit.unit)) (pointOf X.2) ◁ (e.mu A B).hom).IsEqToHom := by
    rw [h]
    infer_instance
  exact h'.exists_eq ((⟨⟨⟩⟩, ⟨⟨⟩⟩), ⟨⟨⟩⟩)

/-- In the cartesian product of categories the components of `λ` have identity components. -/
theorem lambda_isEqToHom (e : TwoUnitors tensorUnit.{u}) (A B : Cat.{u, u}) :
    (e.lambda A B).hom.IsEqToHom := by
  refine ⟨fun X => ?_⟩
  have h := e.lambda_naturality (pointOf X.1.2) (pointOf X.2)
  have : (e.lambda tensorUnit.unit tensorUnit.unit).hom.IsEqToHom := isEqToHom_of_unit _
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  have h' : (tensorAssociator.tensorHom (tensorAssociator.tensorHom (𝟙 tensorUnit.unit)
      (pointOf X.1.2)) (pointOf X.2) ◁ (e.lambda A B).hom).IsEqToHom := by
    rw [h]
    infer_instance
  exact h'.exists_eq ((⟨⟨⟩⟩, ⟨⟨⟩⟩), ⟨⟨⟩⟩)

/-- In the cartesian product of categories the components of `ρ` have identity components. -/
theorem rho_isEqToHom (e : TwoUnitors tensorUnit.{u}) (A B : Cat.{u, u}) :
    (e.rho A B).hom.IsEqToHom := by
  refine ⟨fun X => ?_⟩
  have h := e.rho_naturality (pointOf X.1.1) (pointOf X.1.2)
  have : (e.rho tensorUnit.unit tensorUnit.unit).hom.IsEqToHom := isEqToHom_of_unit _
  rw [← Iso.eq_comp_inv, Category.assoc] at h
  have h' : (tensorAssociator.tensorHom (tensorAssociator.tensorHom (pointOf X.1.1)
      (pointOf X.1.2)) (𝟙 tensorUnit.unit) ◁ (e.rho A B).hom).IsEqToHom := by
    rw [h]
    infer_instance
  exact h'.exists_eq ((⟨⟨⟩⟩, ⟨⟨⟩⟩), ⟨⟨⟩⟩)

/-- The cartesian product of categories has at most one triple of 2-unitors: the modification
laws determine every component. -/
theorem eq_of_cartesian (e e' : TwoUnitors tensorUnit.{u}) : e = e' := by
  have h₁ := lambda_isEqToHom e
  have h₁' := lambda_isEqToHom e'
  have h₂ := mu_isEqToHom e
  have h₂' := mu_isEqToHom e'
  have h₃ := rho_isEqToHom e
  have h₃' := rho_isEqToHom e'
  cases e
  cases e'
  congr <;> funext A B <;> apply Iso.ext
  · exact Hom₂.eq_of_isEqToHom _ _ (hη := h₁ A B) (hθ := h₁' A B)
  · exact Hom₂.eq_of_isEqToHom _ _ (hη := h₂ A B) (hθ := h₂' A B)
  · exact Hom₂.eq_of_isEqToHom _ _ (hη := h₃ A B) (hθ := h₃' A B)

/-- Among small categories, with `B` the one-object category of the group of units `ℤˣ`: the
component `μ_{I,B}` of every triple of 2-unitors of the cartesian product has identity
components, although the functor that it transforms has the non-identity automorphism `-1`. -/
theorem mu_isEqToHom_units :
    ∀ e : TwoUnitors tensorUnit.{0},
      (e.mu tensorUnit.unit (Cat.of (SingleObj ℤˣ))).hom.IsEqToHom :=
  fun e => mu_isEqToHom e _ _

/-- The cartesian product of categories has exactly one triple of 2-unitors: the one whose
components are the inverses of the identity 2-cells of the three commuting triangles. -/
theorem existsUnique_cartesian :
    ∃ e : TwoUnitors tensorUnit.{u},
      (∀ A B : Cat.{u, u}, (e.lambda A B).hom = (twoUnitors.leftApp A B).inv ∧
        (e.mu A B).hom = (twoUnitors.middleApp A B).inv ∧
        (e.rho A B).hom = (twoUnitors.rightApp A B).inv) ∧ ∀ e', e' = e :=
  ⟨twoUnitors, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ => eq_of_cartesian _ _⟩

end TwoUnitorsCartesian

end TwoUnitorTests

section ProductFactors

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁] {C₂ : Type u₄} [Bicategory.{w₄, v₄} C₂]
  (F : B₁ ⥤ᵖ C₁) (G : B₂ ⥤ᵖ C₂)

/-- On each category of 1-cells the product of two homomorphisms is Mathlib's product of the two
functors that they induce there. -/
theorem prod_mapFunctor (X Y : B₁ × B₂) :
    (F.prod G).mapFunctor X Y = (F.mapFunctor X.1 Y.1).prod (G.mapFunctor X.2 Y.2) := rfl

/-- The first projection after `F × G` is `F` after the first projection, and likewise for the
second, on objects, 1-cells and 2-cells. -/
theorem prod_comp_projections {X Y : B₁ × B₂} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((Prod.fst C₁ C₂).obj ((F.prod G).obj X) = F.obj ((Prod.fst B₁ B₂).obj X) ∧
      (Prod.fst C₁ C₂).map₂ ((F.prod G).map₂ η) = F.map₂ ((Prod.fst B₁ B₂).map₂ η)) ∧
    ((Prod.snd C₁ C₂).obj ((F.prod G).obj X) = G.obj ((Prod.snd B₁ B₂).obj X) ∧
      (Prod.snd C₁ C₂).map₂ ((F.prod G).map₂ η) = G.map₂ ((Prod.snd B₁ B₂).map₂ η)) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The product of two strong transformations `σ : F ⟶ F'`, `τ : G ⟶ G'`, between the products
`F × G` and `F' × G'`: the product acts on transformations too, componentwise. -/
abbrev prodTrans {F F' : B₁ ⥤ᵖ C₁} {G G' : B₂ ⥤ᵖ C₂} (σ : F ⟶ F') (τ : G ⟶ G') :
    F.prod G ⟶ F'.prod G' where
  app X := σ.app X.1 ×ₘ τ.app X.2
  naturality f := Iso.prod (σ.naturality f.1) (τ.naturality f.2)
  naturality_naturality η := Prod.ext (σ.naturality_naturality η.1) (τ.naturality_naturality η.2)
  naturality_id X := Prod.ext (σ.naturality_id X.1) (τ.naturality_id X.2)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1) (τ.naturality_comp f.2 g.2)

/-- Exchanging the factors carries `F × G` to `G × F`. -/
theorem prod_swap_map₂ {X Y : B₁ × B₂} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Prod.swap C₁ C₂).map₂ ((F.prod G).map₂ η) = (G.prod F).map₂ ((Prod.swap B₁ B₂).map₂ η) :=
  rfl

end ProductFactors

section SkeletalReplacement

open Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- **The 1-skeletal replacement.** A bicategory `M` with tensor product and associator is
equivalent to a 1-skeletal bicategory `N` with the same objects. For the inclusion `J` of `N` and a
homomorphism `P` back to `N`, the product `J × J` followed by the tensor product of `M` and by `P`
is a tensor product on `N`, and its associator is conjugated from that of `M`. -/
theorem exists_associator_oneSkeletal :
    ∃ (N : Type u) (_ : Bicategory.{w, v} N) (J : N ⥤ᵖ M) (P : M ⥤ᵖ N)
      (ε : P.comp J ⟶ Pseudofunctor.id M)
      (a : Equivalence (tensorLeftAssoc ((J.prod J).comp (S.tensor.comp P)))
        (tensorRightAssoc ((J.prod J).comp (S.tensor.comp P)))),
      IsOneSkeletal N ∧ J.IsEquivalence ∧ J.obj.Bijective ∧ (∀ X, IsEquivalence (ε.app X)) ∧
      ∀ X Y Z : N, a.hom.app ((X, Y), Z) ≫ P.map (S.tensorHom (𝟙 (J.obj X)) (ε.app _)) =
        P.map (S.tensorHom (ε.app _) (𝟙 (J.obj Z))) ≫
          P.map (S.assocApp (J.obj X) (J.obj Y) (J.obj Z)) := by
  have h (X : M) : ∃ Y : M, Equivalent M (id Y) X := ⟨X, 𝟙 X, isEquivalence_id X⟩
  obtain ⟨P, ε, a, hε, ha⟩ := exists_conjugate_representatives S h
  exact ⟨Representatives id, inferInstance, inclusion id, P, ε, a, isOneSkeletal_representatives id,
    isEquivalence_inclusion id h, ⟨fun ⟨_⟩ ⟨_⟩ => congrArg _, fun X => ⟨⟨X⟩, rfl⟩⟩, hε, ha⟩

/-- **The skeletal replacement.** The same holds for a skeletal bicategory `N`. -/
theorem exists_associator_skeletal :
    ∃ (N : Type u) (_ : Bicategory.{w, v} N) (J : N ⥤ᵖ M) (P : M ⥤ᵖ N)
      (ε : P.comp J ⟶ Pseudofunctor.id M)
      (a : Equivalence (tensorLeftAssoc ((J.prod J).comp (S.tensor.comp P)))
        (tensorRightAssoc ((J.prod J).comp (S.tensor.comp P)))),
      IsSkeletal N ∧ J.IsEquivalence ∧ (∀ X, IsEquivalence (ε.app X)) ∧
      ∀ X Y Z : N, a.hom.app ((X, Y), Z) ≫ P.map (S.tensorHom (𝟙 (J.obj X)) (ε.app _)) =
        P.map (S.tensorHom (ε.app _) (𝟙 (J.obj Z))) ≫
          P.map (S.assocApp (J.obj X) (J.obj Y) (J.obj Z)) := by
  obtain ⟨I, o, h, hI⟩ := exists_representatives M
  obtain ⟨P, ε, a, hε, ha⟩ := exists_conjugate_representatives S h
  exact ⟨Representatives o, inferInstance, inclusion o, P, ε, a,
    ⟨isZeroSkeletal_representatives hI, isOneSkeletal_representatives o⟩,
    isEquivalence_inclusion o h, hε, ha⟩

end SkeletalReplacement

section TensorHomIso

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M) {a a' a'' b b' b'' : M}

/-- The tensor of invertible 2-cells sends identities to an identity and inverses to the inverse,
and its two directions are the values of `⊗` on the two directions. -/
theorem tensorHomIso_functorial {f f' : a ⟶ a'} {g g' : b ⟶ b'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    S.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl (S.tensorHom f g) ∧
      S.tensorHomIso e₁.symm e₂.symm = (S.tensorHomIso e₁ e₂).symm ∧
      (S.tensorHomIso e₁ e₂).hom = S.tensor.map₂ (cellPair e₁.hom e₂.hom) ∧
      (S.tensorHomIso e₁ e₂).inv = S.tensor.map₂ (cellPair e₁.inv e₂.inv) :=
  ⟨Iso.ext (S.tensor.map₂_id _), rfl, rfl, rfl⟩

/-- The tensorator `(f ⊗ g) ≫ (f' ⊗ g') ≅ (f ≫ f') ⊗ (g ≫ g')` is natural in all four 1-cells
for the action of `⊗` on invertible 2-cells: this is the naturality of the composition
constraint of `⊗`. -/
theorem tensorator_natural_tensorHomIso {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} {p₁ p₂ : a' ⟶ a''}
    {q₁ q₂ : b' ⟶ b''} (e : f₁ ≅ f₂) (e' : g₁ ≅ g₂) (d : p₁ ≅ p₂) (d' : q₁ ≅ q₂) :
    whiskerRightIso (S.tensorHomIso e e') (S.tensorHom p₁ q₁) ≪≫
        whiskerLeftIso (S.tensorHom f₂ g₂) (S.tensorHomIso d d') ≪≫
        tensorator S.tensor f₂ p₂ g₂ q₂ =
      tensorator S.tensor f₁ p₁ g₁ q₁ ≪≫
        S.tensorHomIso (whiskerRightIso e p₁ ≪≫ whiskerLeftIso f₂ d)
          (whiskerRightIso e' q₁ ≪≫ whiskerLeftIso g₂ d') := by
  rw [tensorHomIso_trans S]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  show S.tensor.map₂ (cellPair e.hom e'.hom) ▷ S.tensor.map (p₁ ×ₘ q₁) ≫
      S.tensor.map (f₂ ×ₘ g₂) ◁ S.tensor.map₂ (cellPair d.hom d'.hom) ≫
      (tensorator S.tensor f₂ p₂ g₂ q₂).hom =
    (tensorator S.tensor f₁ p₁ g₁ q₁).hom ≫
      S.tensor.map₂ (cellPair (e.hom ▷ p₁) (e'.hom ▷ q₁)) ≫
      S.tensor.map₂ (cellPair (f₂ ◁ d.hom) (g₂ ◁ d'.hom))
  rw [tensorator_naturality_right, reassoc_of% tensorator_naturality_left]

open DoubleDeloop in
/-- Over the integers the tensor of the invertible 2-cells `3` and `5` is `8` for the identity
weight and `3` for weight zero: the cells enter in this order and forwards. -/
theorem val_tensorHomIso_hom_three_five :
    val ℤ ((deloopAssociator (1 : ℤ) true 0).tensorHomIso
        (isoOf (f := 𝟙 (pt ℤ)) (g := 𝟙 (pt ℤ)) 3)
        (isoOf (f := 𝟙 (pt ℤ)) (g := 𝟙 (pt ℤ)) 5)).hom = 8 ∧
      val ℤ ((deloopAssociator (1 : ℤ) false 0).tensorHomIso
        (isoOf (f := 𝟙 (pt ℤ)) (g := 𝟙 (pt ℤ)) 3)
        (isoOf (f := 𝟙 (pt ℤ)) (g := 𝟙 (pt ℤ)) 5)).hom = 3 :=
  ⟨rfl, rfl⟩

/-- The tensorator writes `f ⊗ g` as the composite of `f ⊗ 𝟙` and `𝟙 ⊗ g`. Along it, the tensor of
two invertible 2-cells is the horizontal composite of `e₁ ⊗ 𝟙` and `𝟙 ⊗ e₂`. -/
theorem tensorHomIso_eq_tensorator_conj {f f' : a ⟶ a'} {g g' : b ⟶ b'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    S.tensorHomIso e₁ e₂ =
      S.tensorHomIso (ρ_ f).symm (λ_ g).symm ≪≫ (tensorator S.tensor f (𝟙 a') (𝟙 b) g).symm ≪≫
        whiskerRightIso (S.tensorHomIso e₁ (Iso.refl (𝟙 b))) (S.tensorHom (𝟙 a') g) ≪≫
        whiskerLeftIso (S.tensorHom f' (𝟙 b)) (S.tensorHomIso (Iso.refl (𝟙 a')) e₂) ≪≫
        tensorator S.tensor f' (𝟙 a') (𝟙 b) g' ≪≫ S.tensorHomIso (ρ_ f') (λ_ g') := by
  have h := tensorator_natural_tensorHomIso S e₁ (Iso.refl (𝟙 b)) (Iso.refl (𝟙 a')) e₂
  have h₁ : whiskerRightIso e₁ (𝟙 a') ≪≫ whiskerLeftIso f' (Iso.refl (𝟙 a')) =
      ρ_ f ≪≫ e₁ ≪≫ (ρ_ f').symm := by ext; simp
  have h₂ : whiskerRightIso (Iso.refl (𝟙 b)) g ≪≫ whiskerLeftIso (𝟙 b) e₂ =
      λ_ g ≪≫ e₂ ≪≫ (λ_ g').symm := by ext; simp
  rw [h₁, h₂] at h
  have h' := congrArg (fun x => S.tensorHomIso (ρ_ f).symm (λ_ g).symm ≪≫
    (tensorator S.tensor f (𝟙 a') (𝟙 b) g).symm ≪≫ x ≪≫ S.tensorHomIso (ρ_ f') (λ_ g')) h
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, tensorHomIso_trans] at h'
  simp only [← tensorHomIso_trans] at h'
  simpa using h'.symm

end TensorHomIso

section Algebras

open Morita Morita.Bimodule
open scoped TensorProduct

variable (k : Type u) [CommRing k]

/-- For algebras, bimodules and maps of bimodules over `k`, the tensor of two isomorphisms of
bimodules `e` and `e'` is the map `m ⊗ n ↦ e m ⊗ e' n`. -/
theorem alg_tensorHomIso_tmul {A A' B B' : Alg2.{u} k} {M M' : A ⟶ A'} {N N' : B ⟶ B'}
    (e : M ≅ M') (e' : N ≅ N') (m : M.carrier) (n : N.carrier) :
    ((Alg2.tensorAssociator k).tensorHomIso e e').hom (m ⊗ₜ[k] n) = e.hom m ⊗ₜ[k] e'.hom n :=
  rfl

/-- For algebras, bimodules and maps of bimodules over `k`, the tensorator exchanges the tensor
product over `k` with the relative tensor products: `(m ⊗ n) ⊗ (m' ⊗ n')` in
`(M ⊗ N) ⊗_{A' ⊗ B'} (M' ⊗ N')` goes to `(m ⊗ m') ⊗ (n ⊗ n')`. -/
theorem alg_tensorator_tmul {A A' A'' B B' B'' : Alg2.{u} k} (M : A ⟶ A') (M' : A' ⟶ A'')
    (N : B ⟶ B') (N' : B' ⟶ B'') (m : M.carrier) (n : N.carrier) (m' : M'.carrier)
    (n' : N'.carrier) :
    (tensorator (Alg2.tensorAssociator k).tensor M M' N N').hom
        (tmul ((Alg2.tensorAssociator k).tensorHom M N).str
          ((Alg2.tensorAssociator k).tensorHom M' N').str (m ⊗ₜ[k] n) (m' ⊗ₜ[k] n')) =
      tmul M.str M'.str m m' ⊗ₜ[k] tmul N.str N'.str n n' :=
  rfl

/-- The tensor unit of the algebras over `k` is `k`, and the unitors are the bimodules of the
isomorphisms `k ⊗ A ≃ A` and `A ⊗ k ≃ A`. -/
theorem alg_tensorUnit (A : Alg2.{u} k) :
    (Alg2.tensorUnit k).unit = Alg2.of k k ∧
      (Alg2.tensorUnit k).lApp A = Alg2.companion (Algebra.TensorProduct.lid k A.carrier) ∧
        (Alg2.tensorUnit k).rApp A = Alg2.companion (Algebra.TensorProduct.rid k k A.carrier) :=
  ⟨rfl, rfl, rfl⟩

/-- The canonical pentagonator of the algebras over `k` satisfies the associahedron axiom. -/
theorem alg_associahedron : (Alg2.pentagonator k).Associahedron :=
  Alg2.associahedron k

end Algebras

section AssociatorComposition

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The composition law of the pseudonaturality of the associator: its naturality 2-cell at three
composites is the pasting of those at the two factors, between the tensorators of the two
bracketings. -/
theorem assocNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    (S.assocNat (f ≫ f') (g ≫ g') (h ≫ h')).hom ≫ S.assocApp X Y Z ◁
        ((S.tensorHomIso (Iso.refl (f ≫ f')) (tensorator S.tensor g g' h h')).inv ≫
          (tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h')).inv) =
      ((S.tensorHomIso (tensorator S.tensor f f' g g') (Iso.refl (h ≫ h'))).inv ≫
          (tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') h h').inv) ▷
          S.assocApp X'' Y'' Z'' ≫ (α_ _ _ _).hom ≫
        S.tensorHom (S.tensorHom f g) h ◁ (S.assocNat f' g' h').hom ≫ (α_ _ _ _).inv ≫
        (S.assocNat f g h).hom ▷ S.tensorHom f' (S.tensorHom g' h') ≫ (α_ _ _ _).hom := by
  have e := S.associator.hom.naturality_comp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')
  have hr : ((tensorRightAssoc S.tensor).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom =
      (S.tensorHomIso (Iso.refl (f ≫ f')) (tensorator S.tensor g g' h h')).inv ≫
        (tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h')).inv := by
    show _ ≫ _ = _
    exact (congrArg (· ≫ _)
      ((((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂_id _)).trans
        ((Category.id_comp _).trans rfl)
  rw [hr] at e
  exact e

open InterchangeModel in
/-- In the interchange model the naturality 2-cell of the associator is `1` at a 1-cell of
degree `(1, 0)` in the first place, `0` in the middle and `-1` in the last: the three arguments
keep their places and the 2-cell its direction. -/
theorem val_assocNat_places (X : Obj) :
    val (assoc.assocNat (oneCell X X (1, 0)) (oneCell X X 0) (oneCell X X 0)).hom = 1 ∧
      val (assoc.assocNat (oneCell X X 0) (oneCell X X (1, 0)) (oneCell X X 0)).hom = 0 ∧
      val (assoc.assocNat (oneCell X X 0) (oneCell X X 0) (oneCell X X (1, 0))).hom = -1 :=
  ⟨rfl, rfl, rfl⟩

end AssociatorComposition

section UnitSides

open LocallyDiscrete

variable (G : Type u) [CommGroup G]

/-- The tensor homomorphism of the one-object category of `G` that keeps the second factor:
`f ⊗ g = g`. It is associative, and `1 ⊗ g = g`, while `g ⊗ 1 = 1`. -/
def sndTensor : LocallyDiscrete (SingleObj G) × LocallyDiscrete (SingleObj G) ⥤ᵖ
    LocallyDiscrete (SingleObj G) :=
  (Prod.snd (LocallyDiscrete (SingleObj G)) (LocallyDiscrete (SingleObj G))).toPseudofunctor

/-- The tensor homomorphism of the one-object category of `G` that keeps the first factor. -/
def fstTensor : LocallyDiscrete (SingleObj G) × LocallyDiscrete (SingleObj G) ⥤ᵖ
    LocallyDiscrete (SingleObj G) :=
  (Prod.fst (LocallyDiscrete (SingleObj G)) (LocallyDiscrete (SingleObj G))).toPseudofunctor

/-- The tensor `sndTensor G` with its identity associator. -/
def sndAssociator : TensorAssociator (LocallyDiscrete (SingleObj G)) where
  tensor := sndTensor G
  associator := equivOfNatIso (fun _ => starIso G 1) (fun f => by
    show (1 : G) * f.2.as = f.2.as * 1
    rw [one_mul, mul_one])

/-- The tensor `fstTensor G` with its identity associator. -/
def fstAssociator : TensorAssociator (LocallyDiscrete (SingleObj G)) where
  tensor := fstTensor G
  associator := equivOfNatIso (fun _ => starIso G 1) (fun f => by
    show (1 : G) * f.1.1.as = f.1.1.as * 1
    rw [one_mul, mul_one])

/-- A unit needs a unitor on each side: the tensor that keeps the second factor has a left
unitor and no unit, and so has its mirror image, which has a right one. -/
theorem isEmpty_tensorUnit_projection (x : G) (hx : x ≠ 1) :
    IsEmpty (CategoryTheory.TensorUnit (sndAssociator G)) ∧
      IsEmpty (CategoryTheory.TensorUnit (fstAssociator G)) := by
  refine ⟨⟨fun U => hx ?_⟩, ⟨fun U => hx ?_⟩⟩
  · have h : (U.rApp ⟨SingleObj.star G⟩).as * (1 : G) = x * (U.rApp ⟨SingleObj.star G⟩).as :=
      congrArg Discrete.as (eq_of_hom
        (U.rNat (⟨x⟩ : (⟨SingleObj.star G⟩ : LocallyDiscrete _) ⟶ ⟨SingleObj.star G⟩)).hom)
    rw [mul_one] at h
    exact mul_eq_right.1 h.symm
  · have h : (U.lApp ⟨SingleObj.star G⟩).as * (1 : G) = x * (U.lApp ⟨SingleObj.star G⟩).as :=
      congrArg Discrete.as (eq_of_hom
        (U.lNat (⟨x⟩ : (⟨SingleObj.star G⟩ : LocallyDiscrete _) ⟶ ⟨SingleObj.star G⟩)).hom)
    rw [mul_one] at h
    exact mul_eq_right.1 h.symm

open OrdDeloop in
/-- Over the ordered integers the only unit is `0`: an object `u ≤ 0` has 1-cells `u + a ⟶ a`,
and these are equivalences only when also `a ≤ u + a`. -/
theorem unit_pt_eq_zero (U : CategoryTheory.TensorUnit (ordAssociator ℤ ℤ)) : U.unit.pt = 0 := by
  have h₁ := OrdDeloop.le_of_hom (U.lApp ⟨0⟩)
  have h₂ := OrdDeloop.le_of_hom (U.leftUnitor.inv.app ⟨0⟩)
  change U.unit.pt + 0 ≤ 0 at h₁
  change (0 : ℤ) ≤ U.unit.pt + 0 at h₂
  omega

end UnitSides

section TwistedUnit

open OrdDeloop

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {G : Type u} [Preorder G]
  {F F' : X ⥤ᵖ OrdDeloop G ℤ}

/-- A strong transformation between homomorphisms that agree on values, with naturality 2-cell
`ψ b - ψ a` at a 1-cell from `a` to `b`. -/
def shiftTrans (ψ : X → ℤ) (hc : ∀ a, (F.obj a).pt ≤ (F'.obj a).pt)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val ℤ (F.map₂ η) = val ℤ (F'.map₂ η))
    (hid : ∀ a : X, val ℤ (F.mapId a).hom = val ℤ (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val ℤ (F.mapComp f g).hom = val ℤ (F'.mapComp f g).hom) : F ⟶ F' where
  app a := ⟨hc a⟩
  naturality {a b} _ := isoOf (ψ b - ψ a)
  naturality_naturality η := val_injective (by simp [h₂ η]; ring)
  naturality_id a := val_injective (by simp [hid a])
  naturality_comp f g := val_injective (by simp [hcomp f g]; ring)

/-- The adjoint equivalence with forward transformation `shiftTrans ψ`. -/
def shiftEquiv (ψ : X → ℤ) (hc : ∀ a, F.obj a = F'.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val ℤ (F.map₂ η) = val ℤ (F'.map₂ η))
    (hid : ∀ a : X, val ℤ (F.mapId a).hom = val ℤ (F'.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val ℤ (F.mapComp f g).hom = val ℤ (F'.mapComp f g).hom) :
    Bicategory.Equivalence F F' :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := shiftTrans ψ (fun a => (congrArg OrdDeloop.pt (hc a)).le) h₂ hid hcomp)
    (g := shiftTrans (fun a => -ψ a) (fun a => (congrArg OrdDeloop.pt (hc a)).ge)
      (fun η => (h₂ η).symm) (fun a => (hid a).symm) fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ =>
      val_injective (by simp [shiftTrans]))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ =>
      val_injective (by simp [shiftTrans]))

end TwistedUnit

section TwistedUnitValues

open OrdDeloop

/-- The unit `0` of `OrdDeloop ℕ ℤ` with both unitors twisted: their naturality 2-cell at a
1-cell from `a` to `b` is `b - a`. -/
def natTwistedUnit : CategoryTheory.TensorUnit (ordAssociator ℕ ℤ) where
  unit := ⟨0⟩
  leftUnitor := shiftEquiv (fun a => (a.pt : ℤ)) (fun _ => OrdDeloop.ext (zero_add _))
    (fun η => zero_add (val ℤ η))
    (fun _ => by show ((0 : ℤ) + 0) + 0 = 0; simp) fun _ _ => by show ((0 : ℤ) + 0) + 0 = 0; simp
  rightUnitor := shiftEquiv (fun a => (a.pt : ℤ)) (fun _ => OrdDeloop.ext (add_zero _))
    (fun η => add_zero (val ℤ η))
    (fun _ => by show ((0 : ℤ) + 0) + 0 = 0; simp) fun _ _ => by show ((0 : ℤ) + 0) + 0 = 0; simp

/-- The naturality 2-cells of the twisted unitors are `b - a`. -/
theorem val_natTwistedUnit {a b : OrdDeloop ℕ ℤ} (x : a ⟶ b) :
    val ℤ (natTwistedUnit.lNat x).hom = (b.pt : ℤ) - a.pt ∧
      val ℤ (natTwistedUnit.rNat x).hom = (b.pt : ℤ) - a.pt :=
  ⟨rfl, rfl⟩

/-- The twisted unit has 2-unitors with the components `λ_{a,b} = -b`, `μ_{a,b} = a - b` and
`ρ_{a,b} = a`, in the source's direction from the single edge to the composite. -/
def natTwistedTwoUnitors : TwoUnitors natTwistedUnit where
  lambda _ b := isoOf (-(b.pt : ℤ))
  lambda_naturality f g := val_injective (by
    simp [val_ord_tensorNat_hom, val_ord_pasteNat_hom, val_ord_assocNat_hom, val_ord_idNat_hom,
      val_natTwistedUnit, ordAssociator_tensorObj_pt]
    try ring)
  mu a b := isoOf ((a.pt : ℤ) - b.pt)
  mu_naturality f g := val_injective (by
    simp [val_ord_tensorNat_hom, val_ord_pasteNat_hom, val_ord_assocNat_hom, val_ord_idNat_hom,
      val_natTwistedUnit]
    try ring)
  rho a _ := isoOf (a.pt : ℤ)
  rho_naturality f g := val_injective (by
    simp [val_ord_tensorNat_hom, val_ord_pasteNat_hom, val_ord_assocNat_hom, val_ord_idNat_hom,
      val_natTwistedUnit, ordAssociator_tensorObj_pt]
    try ring)

/-- There are 2-unitors of the twisted unit with the values `-b`, `a - b`, `a`. -/
theorem exists_twoUnitors_natTwisted :
    ∃ ν : TwoUnitors natTwistedUnit, ∀ a b : OrdDeloop ℕ ℤ,
      val ℤ (ν.lambda a b).hom = -(b.pt : ℤ) ∧ val ℤ (ν.mu a b).hom = (a.pt : ℤ) - b.pt ∧
        val ℤ (ν.rho a b).hom = (a.pt : ℤ) :=
  ⟨natTwistedTwoUnitors, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The modification laws force these values up to the three values at `(0, 0)`: with a component
in the other direction the sign would be the opposite one. -/
theorem val_twoUnitors_natTwisted (ν : TwoUnitors natTwistedUnit) (a b : OrdDeloop ℕ ℤ) :
    val ℤ (ν.lambda a b).hom = val ℤ (ν.lambda ⟨0⟩ ⟨0⟩).hom - b.pt ∧
      val ℤ (ν.mu a b).hom = val ℤ (ν.mu ⟨0⟩ ⟨0⟩).hom + a.pt - b.pt ∧
      val ℤ (ν.rho a b).hom = val ℤ (ν.rho ⟨0⟩ ⟨0⟩).hom + a.pt := by
  let f : (⟨0⟩ : OrdDeloop ℕ ℤ) ⟶ a := OrdDeloop.homOfLE (Nat.zero_le _)
  let g : (⟨0⟩ : OrdDeloop ℕ ℤ) ⟶ b := OrdDeloop.homOfLE (Nat.zero_le _)
  have h₁ := congrArg (val ℤ) (ν.lambda_naturality f g)
  have h₂ := congrArg (val ℤ) (ν.mu_naturality f g)
  have h₃ := congrArg (val ℤ) (ν.rho_naturality f g)
  simp [val_ord_tensorNat_hom, val_ord_pasteNat_hom, val_ord_assocNat_hom, val_ord_idNat_hom,
    val_natTwistedUnit, ordAssociator_tensorObj_pt] at h₁ h₂ h₃
  exact ⟨by linarith, by linarith, by linarith⟩

end TwistedUnitValues

section IdentityConstraint

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is determined by the tensorator: it is the only 2-cell that
satisfies the left unit law with the tensorator at identity 1-cells. -/
theorem tensorIdIso_unique (a b : M)
    (e : S.tensorHom (𝟙 a) (𝟙 b) ⟶ 𝟙 (S.tensorObj a b))
    (h : (tensorator S.tensor (𝟙 a) (𝟙 a) (𝟙 b) (𝟙 b)).hom ≫
        (S.tensorHomIso (λ_ (𝟙 a)) (λ_ (𝟙 b))).hom =
      e ▷ S.tensorHom (𝟙 a) (𝟙 b) ≫ (λ_ (S.tensorHom (𝟙 a) (𝟙 b))).hom) :
    e = (S.tensorIdIso a b).hom := by
  rw [tensorator_id_left S (𝟙 a) (𝟙 b), cancel_mono] at h
  have h' : e ▷ 𝟙 (S.tensorObj a b) = (S.tensorIdIso a b).hom ▷ 𝟙 (S.tensorObj a b) := by
    have := congrArg (· ≫ 𝟙 (S.tensorObj a b) ◁ (S.tensorIdIso a b).hom) h
    simp only [← whisker_exchange] at this
    exact ((cancel_epi _).1 this).symm
  simpa using h'

/-- In particular the tensorator at identity 1-cells and the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` determine
each other in `B²A`: their values agree, `-c`. -/
theorem val_tensorIdIso_eq_tensorator {A : Type u} [AddCommGroup A] (c : A) (b : Bool) (e : A)
    (X Y : DoubleDeloop A) :
    DoubleDeloop.val A ((deloopAssociator c b e).tensorIdIso X Y).hom =
      DoubleDeloop.val A
        (tensorator (deloopAssociator c b e).tensor (𝟙 X) (𝟙 X) (𝟙 Y) (𝟙 Y)).hom :=
  rfl

end IdentityConstraint

section SquareTensor

open InterchangeModel

/-- In the interchange model the tensor of two identity squares is not an identity: the tensorator
at the composable pair of the source has the value `det (0, 1) (1, 0) = -1`, and that of the
target `0`, so the two pairs at which it is inserted can be read off. -/
theorem val_tensorNat_pairs (X : Obj) :
    val (assoc.tensorNat
      (isoOf (f := oneCell X X 0 ≫ oneCell X X (1, 0))
        (g := oneCell X X (1, 0) ≫ oneCell X X 0) rfl 0)
      (isoOf (f := oneCell X X (0, 1) ≫ oneCell X X 0)
        (g := oneCell X X 0 ≫ oneCell X X (0, 1)) rfl 0)).hom = -1 :=
  rfl

/-- With the roles of the two sides exchanged the value is `1`: the source is read with the
tensorator and the target with its inverse. -/
theorem val_tensorNat_pairs_exchanged (X : Obj) :
    val (assoc.tensorNat
      (isoOf (f := oneCell X X (1, 0) ≫ oneCell X X 0)
        (g := oneCell X X 0 ≫ oneCell X X (1, 0)) rfl 0)
      (isoOf (f := oneCell X X 0 ≫ oneCell X X (0, 1))
        (g := oneCell X X (0, 1) ≫ oneCell X X 0) rfl 0)).hom = 1 :=
  rfl

/-- In the interchange model the tensorator `(f ⊗ g) ≫ (f' ⊗ g') ⇒ (f ≫ f') ⊗ (g ≫ g')` moves `f'`
past `g`: it has the value `det (1, 0) (0, 1) = 1` when these two have the degrees `(0, 1)` and
`(1, 0)`, and the value `0` when `g'` and `f` have them. -/
theorem val_tensorator_places (X : Obj) :
    val (tensorator tensor (oneCell X X 0) (oneCell X X (0, 1)) (oneCell X X (1, 0))
        (oneCell X X 0)).hom = 1 ∧
      val (tensorator tensor (oneCell X X (1, 0)) (oneCell X X 0) (oneCell X X 0)
        (oneCell X X (0, 1))).hom = 0 :=
  ⟨rfl, rfl⟩

end SquareTensor

section FactorLinks

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor of squares gives the tensorator back: it is the tensor of the squares
`f ≫ f' ≅ (f ≫ f') ≫ 𝟙` and `g ≫ g' ≅ (g ≫ g') ≫ 𝟙`, up to the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
theorem tensorator_eq_tensorNat {a a' a'' b b' b'' : M} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') :
    tensorator S.tensor f f' g g' = S.tensorNat (ρ_ (f ≫ f')).symm (ρ_ (g ≫ g')).symm ≪≫
      whiskerLeftIso _ (S.tensorIdIso a'' b'') ≪≫ ρ_ _ := by
  have h : tensorator S.tensor (f ≫ f') (𝟙 a'') (g ≫ g') (𝟙 b'') ≪≫
      S.tensorHomIso (ρ_ (f ≫ f')) (ρ_ (g ≫ g')) =
        whiskerLeftIso _ (S.tensorIdIso a'' b'') ≪≫ ρ_ _ := Iso.ext (tensorator_id_right S _ _)
  rw [← h, TensorAssociator.tensorNat]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← tensorHomIso_trans, Iso.symm_self_id, Iso.symm_self_id]
  exact Iso.ext ((Category.comp_id _).symm.trans (congrArg _ (S.tensor.map₂_id _).symm))

/-- The tensor of two squares is the naturality 2-cell of a transformation into `M × M` composed
with `⊗`: for `σ : G ⟶ G'` its square at `f` is the tensor of the two squares of `σ` at `f`. -/
theorem tensorNat_eq_postWhisker {B : Type u₁} [Bicategory.{w₁, v₁} B] {G G' : B ⥤ᵖ M × M}
    (σ : G ⟶ G') {a b : B} (f : a ⟶ b) :
    ((Pseudofunctor.StrongTrans.postWhisker σ S.tensor).naturality f).hom =
      (S.tensorNat
        (⟨(σ.naturality f).hom.1, (σ.naturality f).inv.1,
          congrArg _root_.Prod.fst (σ.naturality f).hom_inv_id,
          congrArg _root_.Prod.fst (σ.naturality f).inv_hom_id⟩ :
          (G.map f).1 ≫ (σ.app b).1 ≅ (σ.app a).1 ≫ (G'.map f).1)
        (⟨(σ.naturality f).hom.2, (σ.naturality f).inv.2,
          congrArg _root_.Prod.snd (σ.naturality f).hom_inv_id,
          congrArg _root_.Prod.snd (σ.naturality f).inv_hom_id⟩ :
          (G.map f).2 ≫ (σ.app b).2 ≅ (σ.app a).2 ≫ (G'.map f).2)).hom :=
  rfl

/-- The face `π ⊗ E` is the image of `π` under the pseudofunctor `- ⊗ E`, read between composites
of images by its composition constraints. -/
theorem tensorIso3_eq_image {a b c d b' E : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) :
    (S.tensorIso3 π (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom =
      (whiskerLeftIso _
          (((Bicategory.Prod.sectL M E).toPseudofunctor.comp S.tensor).mapComp x₂ x₃).symm ≪≫
        (((Bicategory.Prod.sectL M E).toPseudofunctor.comp S.tensor).mapComp x₁ (x₂ ≫ x₃)).symm ≪≫
        ((Bicategory.Prod.sectL M E).toPseudofunctor.comp S.tensor).map₂Iso π ≪≫
        ((Bicategory.Prod.sectL M E).toPseudofunctor.comp S.tensor).mapComp y₁ y₂).hom := by
  have hn := tensorator_naturality_right S.tensor x₁ (𝟙 E) (𝟙 (x₂ ≫ x₃)) (λ_ (𝟙 E)).hom
  have hn' : S.tensor.map (x₁ ×ₘ 𝟙 E) ◁ S.tensor.map₂ (cellPair (𝟙 (x₂ ≫ x₃)) (λ_ (𝟙 E)).hom) ≫
      (S.tensor.mapComp (x₁ ×ₘ 𝟙 E) ((x₂ ≫ x₃) ×ₘ 𝟙 E)).inv =
      (S.tensor.mapComp (x₁ ×ₘ 𝟙 E) ((x₂ ≫ x₃) ×ₘ (𝟙 E ≫ 𝟙 E))).inv ≫
        S.tensor.map₂ (cellPair (x₁ ◁ 𝟙 (x₂ ≫ x₃)) (𝟙 E ◁ (λ_ (𝟙 E)).hom)) := hn
  show (S.tensor.map (x₁ ×ₘ 𝟙 E) ◁ (S.tensor.mapComp (x₂ ×ₘ 𝟙 E) (x₃ ×ₘ 𝟙 E)).inv ≫
      (S.tensor.mapComp (x₁ ×ₘ 𝟙 E) ((x₂ ≫ x₃) ×ₘ (𝟙 E ≫ 𝟙 E))).inv ≫
      S.tensor.map₂ (cellPair π.hom (𝟙 E ◁ (λ_ (𝟙 E)).hom)) ≫
      (S.tensor.mapComp (y₁ ×ₘ 𝟙 E) (y₂ ×ₘ 𝟙 E)).hom) =
    S.tensor.map (x₁ ×ₘ 𝟙 E) ◁ ((S.tensor.mapComp (x₂ ×ₘ 𝟙 E) (x₃ ×ₘ 𝟙 E)).inv ≫
        S.tensor.map₂ (cellPair (𝟙 (x₂ ≫ x₃)) (λ_ (𝟙 E)).hom)) ≫
      ((S.tensor.mapComp (x₁ ×ₘ 𝟙 E) ((x₂ ≫ x₃) ×ₘ 𝟙 E)).inv ≫
        S.tensor.map₂ (cellPair (𝟙 (x₁ ≫ x₂ ≫ x₃)) (λ_ (𝟙 E)).hom)) ≫
      S.tensor.map₂ (cellPair π.hom (𝟙 (𝟙 E))) ≫
      (S.tensor.map₂ (cellPair (𝟙 (y₁ ≫ y₂)) (λ_ (𝟙 E)).inv) ≫
        (S.tensor.mapComp (y₁ ×ₘ 𝟙 E) (y₂ ×ₘ 𝟙 E)).hom)
  rw [Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hn']
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 4
  exact _root_.Prod.ext (by simp [cellPair]) (by simp [cellPair])

/-- The face `A ⊗ π` is the image of `π` under the pseudofunctor `A ⊗ -`, read between composites
of images by its composition constraints. -/
theorem tensorIso3_eq_image_right {a b c d b' A : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) :
    (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) π).hom =
      (whiskerLeftIso _
          (((Bicategory.Prod.sectR A M).toPseudofunctor.comp S.tensor).mapComp x₂ x₃).symm ≪≫
        (((Bicategory.Prod.sectR A M).toPseudofunctor.comp S.tensor).mapComp x₁ (x₂ ≫ x₃)).symm ≪≫
        ((Bicategory.Prod.sectR A M).toPseudofunctor.comp S.tensor).map₂Iso π ≪≫
        ((Bicategory.Prod.sectR A M).toPseudofunctor.comp S.tensor).mapComp y₁ y₂).hom := by
  have hn : S.tensor.map (𝟙 A ×ₘ x₁) ◁ S.tensor.map₂ (cellPair (ρ_ (𝟙 A)).hom (𝟙 (x₂ ≫ x₃))) ≫
      (S.tensor.mapComp (𝟙 A ×ₘ x₁) (𝟙 A ×ₘ (x₂ ≫ x₃))).inv =
      (S.tensor.mapComp (𝟙 A ×ₘ x₁) ((𝟙 A ≫ 𝟙 A) ×ₘ (x₂ ≫ x₃))).inv ≫
        S.tensor.map₂ (cellPair (𝟙 A ◁ (ρ_ (𝟙 A)).hom) (x₁ ◁ 𝟙 (x₂ ≫ x₃))) :=
    tensorator_naturality_right S.tensor (𝟙 A) x₁ (ρ_ (𝟙 A)).hom (𝟙 (x₂ ≫ x₃))
  show (S.tensor.map (𝟙 A ×ₘ x₁) ◁ (S.tensor.mapComp (𝟙 A ×ₘ x₂) (𝟙 A ×ₘ x₃)).inv ≫
      (S.tensor.mapComp (𝟙 A ×ₘ x₁) ((𝟙 A ≫ 𝟙 A) ×ₘ (x₂ ≫ x₃))).inv ≫
      S.tensor.map₂ (cellPair (𝟙 A ◁ (λ_ (𝟙 A)).hom) π.hom) ≫
      (S.tensor.mapComp (𝟙 A ×ₘ y₁) (𝟙 A ×ₘ y₂)).hom) =
    S.tensor.map (𝟙 A ×ₘ x₁) ◁ ((S.tensor.mapComp (𝟙 A ×ₘ x₂) (𝟙 A ×ₘ x₃)).inv ≫
        S.tensor.map₂ (cellPair (ρ_ (𝟙 A)).hom (𝟙 (x₂ ≫ x₃)))) ≫
      ((S.tensor.mapComp (𝟙 A ×ₘ x₁) (𝟙 A ×ₘ (x₂ ≫ x₃))).inv ≫
        S.tensor.map₂ (cellPair (ρ_ (𝟙 A)).hom (𝟙 (x₁ ≫ x₂ ≫ x₃)))) ≫
      S.tensor.map₂ (cellPair (𝟙 (𝟙 A)) π.hom) ≫
      (S.tensor.map₂ (cellPair (ρ_ (𝟙 A)).inv (𝟙 (y₁ ≫ y₂))) ≫
        (S.tensor.mapComp (𝟙 A ×ₘ y₁) (𝟙 A ×ₘ y₂)).hom)
  rw [Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 4
  exact _root_.Prod.ext (by simp [cellPair]) (by simp [cellPair])

/-- The short side `a ≫ a` of the pentagon consists of the associator restricted along
`((A, B), C, D) ↦ (A ⊗ B, C, D)` and along `((A, B), C, D) ↦ (A, B, C ⊗ D)`: its naturality
2-cell is the pasting of theirs. -/
theorem pentagonTargetNat_edges {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :
    S.pentagonTargetNat f g h k = pasteNat
      ((Pseudofunctor.StrongTrans.preWhisker
        ((S.tensor.prod (Pseudofunctor.id M)).prod (Pseudofunctor.id M))
        S.associator.hom).naturality (((f ×ₘ g) ×ₘ h) ×ₘ k))
      ((Pseudofunctor.StrongTrans.preWhisker
        ((Bicategory.Prod.reassoc (M × M) M M).toPseudofunctor.comp
        ((Pseudofunctor.id (M × M)).prod S.tensor))
        S.associator.hom).naturality (((f ×ₘ g) ×ₘ h) ×ₘ k)) := rfl

/-- The long side `(a ⊗ 1) ≫ a ≫ (1 ⊗ a)` of the pentagon consists of `⊗` applied to `a × 1`, the
associator restricted along `((A, B), C, D) ↦ (A, B ⊗ C, D)`, and `⊗` applied to `1 × a`: its
naturality 2-cell is the pasting of theirs, in this order. -/
theorem pentagonSourceNat_edges {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :
    S.pentagonSourceNat f g h k = pasteNat
      ((Pseudofunctor.StrongTrans.postWhisker
        (prodTrans S.associator.hom (𝟙 (Pseudofunctor.id M))) S.tensor).naturality
        (((f ×ₘ g) ×ₘ h) ×ₘ k))
      (pasteNat
        ((Pseudofunctor.StrongTrans.preWhisker
          (((Bicategory.Prod.reassoc M M M).toPseudofunctor.comp
          ((Pseudofunctor.id M).prod S.tensor)).prod (Pseudofunctor.id M))
          S.associator.hom).naturality (((f ×ₘ g) ×ₘ h) ×ₘ k))
        ((Pseudofunctor.StrongTrans.postWhisker
          (prodTrans (𝟙 (Pseudofunctor.id M)) S.associator.hom) S.tensor).naturality
          (f ×ₘ ((g ×ₘ h) ×ₘ k)))) := rfl

end FactorLinks

section UnitLinks

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- An object with unitors in the sense of `Pseudofunctor.Unitors` is exactly this part of a
monoidal unit. -/
theorem nonempty_tensorUnit_iff_unitors (I : M) :
    (∃ U : CategoryTheory.TensorUnit S, U.unit = I) ↔ Nonempty (Pseudofunctor.Unitors S.tensor I) :=
  ⟨fun ⟨U, h⟩ => h ▸ ⟨⟨U.leftUnitor, U.rightUnitor⟩⟩,
    fun ⟨u⟩ => ⟨⟨I, u.left, u.right⟩, rfl⟩⟩

/-- **The bundle in the whole.** A monoidal bicategory is a tensor product with associator, a
pentagonator that satisfies the associahedron equation, and a monoidal unit in full. Its field
`tensorUnit` is the bundle in this unit and its field `twoUnitors` are the 2-unitors, so no law of
the unit is lost. -/
theorem exists_equiv_monoidalUnit :
    ∃ e : MonoidalBicategory M ≃ Σ (S : TensorAssociator M)
        (π : {π : Pentagonator S // π.Associahedron}), TensorUnit S π.1,
      ∀ B : MonoidalBicategory M, HEq (e B).2.2.toTensorUnit B.tensorUnit ∧
        HEq (e B).2.2.twoUnitors B.twoUnitors :=
  ⟨Checks.MonoidalBicategory.equivMonoidalUnit M, fun _ => ⟨HEq.rfl, HEq.rfl⟩⟩

/-- A symmetric structure is given over a bundle and over 2-unitors for it. In a symmetric monoidal
bicategory both belong to one monoidal unit in full. -/
theorem exists_monoidalUnit_symMonBicat (B : SymMonBicat.{w, v, u}) :
    ∃ U : TensorUnit B.monoidal.toTensorAssociator B.monoidal.pentagonator,
      U.toTensorUnit = B.monoidal.tensorUnit ∧
        Nonempty (SymmetricMonoidalBicategory B.monoidal.toTensorAssociator
          B.monoidal.pentagonator B.monoidal.associahedron U.toTensorUnit U.twoUnitors) :=
  ⟨Checks.MonoidalBicategory.monoidalUnit B.monoidal, rfl, ⟨B.symmetric⟩⟩

/-- The whole monoidal unit is this part together with 2-unitors and the four unit equations:
nothing else and nothing twice. -/
theorem nonempty_monoidalUnit_iff (π : Pentagonator S) :
    Nonempty (TensorUnit S π) ↔ ∃ (U : CategoryTheory.TensorUnit S) (ν : TwoUnitors U),
      ν.UnitPrism₁ π ∧ ν.UnitPrism₂ π ∧ ν.UnitPrism₃ π ∧ ν.UnitPrism₄ π :=
  ⟨fun ⟨U⟩ => ⟨U.toTensorUnit, U.twoUnitors, U.unitPrism₁, U.unitPrism₂, U.unitPrism₃,
      U.unitPrism₄⟩,
    fun ⟨U, ν, h₁, h₂, h₃, h₄⟩ => ⟨⟨U, ν, h₁, h₂, h₃, h₄⟩⟩⟩

/-- Two monoidal units are equal when their units with unitors are and, over these, their
2-unitors. -/
theorem monoidalUnit_ext {π : Pentagonator S} (U U' : TensorUnit S π)
    (h : U.toTensorUnit = U'.toTensorUnit) (h' : HEq U.twoUnitors U'.twoUnitors) : U = U' := by
  obtain ⟨V, ν, _, _, _, _⟩ := U
  obtain ⟨V', ν', _, _, _, _⟩ := U'
  obtain rfl : V = V' := h
  obtain rfl : ν = ν' := eq_of_heq h'
  rfl

end UnitLinks

section UnitUniqueness

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- A monoidal bicategory has one unit up to equivalence: between the objects of any two units
for one tensor there are 1-cells that are inverse up to invertible 2-cells, through
`I ⊗ I'`. -/
theorem exists_equivalence_unit (U U' : CategoryTheory.TensorUnit S) :
    ∃ (f : U.unit ⟶ U'.unit) (g : U'.unit ⟶ U.unit),
      Nonempty (f ≫ g ≅ 𝟙 U.unit) ∧ Nonempty (g ≫ f ≅ 𝟙 U'.unit) := by
  let r := U'.rApp U.unit
  let l := U.lApp U'.unit
  let r' := U'.rightUnitor.inv.app U.unit
  let l' := U.leftUnitor.inv.app U'.unit
  obtain ⟨⟨er⟩, ⟨er'⟩⟩ := rApp_comp_inv_app U' U.unit
  obtain ⟨⟨el⟩, ⟨el'⟩⟩ := lApp_comp_inv_app U U'.unit
  exact ⟨r' ≫ l, l' ≫ r,
    ⟨α_ r' l (l' ≫ r) ≪≫ whiskerLeftIso r' ((α_ l l' r).symm ≪≫ whiskerRightIso el r ≪≫ λ_ r) ≪≫
      er'⟩,
    ⟨α_ l' r (r' ≫ l) ≪≫ whiskerLeftIso l' ((α_ r r' l).symm ≪≫ whiskerRightIso er l ≪≫ λ_ l) ≪≫
      el'⟩⟩

end UnitUniqueness

end CategoryTheory.Bicategory.BasicSanity
