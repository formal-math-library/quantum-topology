import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.DoubleDeloop

/-!
# Monoidal structures on the double delooping of an abelian group

The tensor homomorphisms `DoubleDeloop.tensor c φ` of `B²A` with their associators,
pentagonators, units and 2-unitors, and the values in `A` of the 2-cells that these structures
give.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DoubleDeloop

section Homomorphisms

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {C₁ : Type u₃} [Bicategory.{w₃, v₃} C₁] {C₂ : Type u₄} [Bicategory.{w₄, v₄} C₂]
  (F : B₁ ⥤ᵖ C₁) (G : B₂ ⥤ᵖ C₂)

/-- The product of two homomorphisms acts on 2-cells componentwise. -/
@[simp] theorem prod_map₂ {X Y : B₁ × B₂} {f g : X ⟶ Y} (η : f ⟶ g) :
    (F.prod G).map₂ η = F.map₂ η.1 ×ₘ G.map₂ η.2 := rfl

/-- The unit constraint of a product of two homomorphisms, componentwise. -/
@[simp] theorem prod_mapId (X : B₁ × B₂) :
    (F.prod G).mapId X = Iso.prod (F.mapId X.1) (G.mapId X.2) := rfl

/-- The composition constraint of a product of two homomorphisms, componentwise. -/
@[simp] theorem prod_mapComp {X Y Z : B₁ × B₂} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.prod G).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2) := rfl

variable (B₁ B₂) (B₃ : Type u₃) [Bicategory.{w₃, v₃} B₃]

/-- The reassociation of products of bicategories reassociates triples of 2-cells. -/
@[simp] theorem associator_map₂ {X Y : (B₁ × B₂) × B₃} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.map₂ η = η.1.1 ×ₘ (η.1.2 ×ₘ η.2) := rfl

/-- The unit constraint of the reassociation of products of bicategories is an identity. -/
@[simp] theorem associator_mapId (X : (B₁ × B₂) × B₃) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapId X = Iso.refl _ := rfl

/-- The composition constraint of the reassociation of products of bicategories is an
identity. -/
@[simp] theorem associator_mapComp {X Y Z : (B₁ × B₂) × B₃} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapComp f g = Iso.refl _ := rfl

end Homomorphisms


variable {A : Type u} [AddCommGroup A]

section Pasting

variable {a b c a' b' c' : DoubleDeloop A}

/-- In `B²A`, the pasting of two naturality squares is their sum. -/
@[simp] theorem val_pasteNat_hom {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    val A (pasteNat n₁ n₂).hom = val A n₁.hom + val A n₂.hom := by
  simp [pasteNat]

/-- In `B²A`, the naturality square of an identity transformation is `0`. -/
@[simp] theorem val_idNat_hom (f : a ⟶ b) : val A (idNat f).hom = 0 := by
  simp [idNat]

end Pasting

section Tensorator

variable (c : A) (φ : A →+ A) {a a' a'' b b' b'' : DoubleDeloop A}

/-- The tensorator of `tensor c φ` is `-c`. -/
@[simp] theorem val_tensorator_hom (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensor c φ) f f' g g').hom = -c := rfl

/-- The inverse of the tensorator of `tensor c φ` is `c`. -/
@[simp] theorem val_tensorator_inv (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensor c φ) f f' g g').inv = c := rfl

end Tensorator

section Associator

variable (c : A) (φ : A →+ A) (hφ : ∀ a, φ (φ a) = φ a) (e : A)

/-- The tensor homomorphism `tensor c φ` of `B²A`, for an idempotent `φ`, with an associator:
the adjoint equivalence whose naturality 2-cells are `φ c - c` and whose unit is `e`. -/
def tensorAssociator : TensorAssociator (DoubleDeloop A) where
  tensor := tensor c φ
  associator := equiv (fun _ => φ c - c)
    (fun η => by simp [tensorLeftAssoc, tensorRightAssoc, hφ]; abel)
    (fun a => by simp [tensorLeftAssoc, tensorRightAssoc]; abel)
    (fun f g => by simp [tensorLeftAssoc, tensorRightAssoc]; abel) e

/-- The tensor homomorphism of `tensorAssociator c φ hφ e` is `tensor c φ`. -/
@[simp] theorem tensorAssociator_tensor : (tensorAssociator c φ hφ e).tensor = tensor c φ := rfl

variable {X X' Y Y' Z Z' : DoubleDeloop A}

/-- The tensor of two invertible 2-cells `η`, `θ` is `η + φ θ`. -/
@[simp] theorem val_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val A ((tensorAssociator c φ hφ e).tensorHomIso e₁ e₂).hom =
      val A e₁.hom + φ (val A e₂.hom) := rfl

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `-c`. -/
@[simp] theorem val_tensorIdIso_hom (X Y : DoubleDeloop A) :
    val A ((tensorAssociator c φ hφ e).tensorIdIso X Y).hom = -c := rfl

/-- The naturality 2-cells of the associator are `φ c - c`. -/
@[simp] theorem val_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((tensorAssociator c φ hφ e).assocNat f g h).hom = φ c - c := rfl

/-- The tensor of two naturality squares `σ`, `τ` is `σ + φ τ`. -/
@[simp] theorem val_tensorNat_hom {a b a' b' d k d' k' : DoubleDeloop A} {u : a ⟶ a'}
    {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : d ⟶ d'} {v' : k ⟶ k'} {y : d ⟶ k}
    {y' : d' ⟶ k'} (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    val A ((tensorAssociator c φ hφ e).tensorNat σ τ).hom = val A σ.hom + φ (val A τ.hom) := by
  simp [TensorAssociator.tensorNat]

/-- The tensor of two pentagon-shaped 2-cells `π₁`, `π₂` is `π₁ + φ π₂ - c`. -/
@[simp] theorem val_tensorIso3_hom {a b d k b' a' l m n l' : DoubleDeloop A} {x₁ : a ⟶ b}
    {x₂ : b ⟶ d} {x₃ : d ⟶ k} {y₁ : a ⟶ b'} {y₂ : b' ⟶ k} {z₁ : a' ⟶ l} {z₂ : l ⟶ m}
    {z₃ : m ⟶ n} {w₁ : a' ⟶ l'} {w₂ : l' ⟶ n} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    val A ((tensorAssociator c φ hφ e).tensorIso3 π₁ π₂).hom =
      val A π₁.hom + φ (val A π₂.hom) - c := by
  simp [TensorAssociator.tensorIso3]
  abel

/-- The inverses of the naturality 2-cells of the associator are `-(φ c - c)`. -/
@[simp] theorem val_assocNat_inv (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((tensorAssociator c φ hφ e).assocNat f g h).inv = -(φ c - c) := rfl

end Associator

section Pentagonator

variable (c : A) (φ : A →+ A) (hφ : ∀ a, φ (φ a) = φ a) (e p : A)

/-- The pentagonator of `tensorAssociator c φ hφ e` with all components equal to `p`. -/
def pentagonator : Pentagonator (tensorAssociator c φ hφ e) where
  app _ _ _ _ := isoOf p
  naturality f g h k := val_injective (by
    simp [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat, hφ]
    abel)

/-- The components of `pentagonator c φ hφ e p` are `p`. -/
@[simp] theorem val_pentagonator_app_hom (X Y Z W : DoubleDeloop A) :
    val A ((pentagonator c φ hφ e p).app X Y Z W).hom = p := rfl

/-- The associahedron axiom for the pentagonator `p` of `tensorAssociator c φ hφ e` is the
equation `p - φ p = 2 (φ c - c)`. -/
theorem associahedron_iff :
    (pentagonator c φ hφ e p).Associahedron ↔ p - φ p = (φ c - c) + (φ c - c) := by
  constructor
  · intro h
    have h' := congrArg (val A) (h ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩)
    simp [bicategoricalComp] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z W V
    apply val_injective
    simp [bicategoricalComp]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

end Pentagonator

section Unit

variable (c e eₗ eᵣ : A)

/-- The unit of `B²A` for the tensor homomorphism `tensor c id`: the left and right unitors are
the adjoint equivalences whose naturality 2-cells are `-c` and whose units are `eₗ`, `eᵣ`. -/
def tensorUnit : TensorUnit (tensorAssociator c (AddMonoidHom.id A) (fun _ => rfl) e) where
  unit := ⟨⟩
  leftUnitor := equiv (fun _ => -c) (fun η => by simpa using add_comm _ _) (fun a => by simp)
    (fun f g => by simp) eₗ
  rightUnitor := equiv (fun _ => -c) (fun η => by simpa using add_comm _ _) (fun a => by simp)
    (fun f g => by simp) eᵣ

variable {X X' : DoubleDeloop A}

/-- The naturality 2-cells of the left unitor are `-c`. -/
@[simp] theorem val_lNat_hom (x : X ⟶ X') : val A ((tensorUnit c e eₗ eᵣ).lNat x).hom = -c := rfl

/-- The naturality 2-cells of the right unitor are `-c`. -/
@[simp] theorem val_rNat_hom (x : X ⟶ X') : val A ((tensorUnit c e eₗ eᵣ).rNat x).hom = -c := rfl

variable (l m r : A)

/-- The 2-unitors of `tensorUnit c e eₗ eᵣ` with all components of `λ⁻¹`, `μ⁻¹`, `ρ⁻¹` equal to `l`,
`m`, `r`. -/
def twoUnitors : TwoUnitors (tensorUnit c e eₗ eᵣ) :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => isoOf l)
    (left_naturality := fun f g => val_injective (by simpa using add_comm _ _))
    (middleApp := fun _ _ => isoOf m)
    (middle_naturality := fun f g => val_injective (by simpa using add_comm _ _))
    (rightApp := fun _ _ => isoOf r)
    (right_naturality := fun f g => val_injective (by simpa using add_comm _ _))

/-- The components `λ⁻¹` of `twoUnitors c e eₗ eᵣ l m r` are `l`. -/
@[simp] theorem val_twoUnitors_leftApp_hom (X Y : DoubleDeloop A) :
    val A ((twoUnitors c e eₗ eᵣ l m r).leftApp X Y).hom = l := rfl

/-- The components `μ⁻¹` of `twoUnitors c e eₗ eᵣ l m r` are `m`. -/
@[simp] theorem val_twoUnitors_middleApp_hom (X Y : DoubleDeloop A) :
    val A ((twoUnitors c e eₗ eᵣ l m r).middleApp X Y).hom = m := rfl

/-- The components `ρ⁻¹` of `twoUnitors c e eₗ eᵣ l m r` are `r`. -/
@[simp] theorem val_twoUnitors_rightApp_hom (X Y : DoubleDeloop A) :
    val A ((twoUnitors c e eₗ eᵣ l m r).rightApp X Y).hom = r := rfl

variable (p : A)

/-- The unit axiom (SM2.i) for the 2-unitors `l`, `m`, `r` and the pentagonator `p` over
`tensor c id` is the equation `p + 3c = l`. -/
theorem unitPrism₂_iff :
    (twoUnitors c e eₗ eᵣ l m r).UnitPrism₂
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ p + (c + c + c) = l := by
  constructor
  · intro h
    have h' := congrArg (val A) (h ⟨⟩ ⟨⟩ ⟨⟩)
    simp [bicategoricalComp] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z
    apply val_injective
    simp [bicategoricalComp]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- The unit axiom (SM2.ii) for the 2-unitors `l`, `m`, `r` and the pentagonator `p` over
`tensor c id` is the equation `p + c = r`. -/
theorem unitPrism₃_iff :
    (twoUnitors c e eₗ eᵣ l m r).UnitPrism₃
        (pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p) ↔ p + c = r := by
  constructor
  · intro h
    have h' := congrArg (val A) (h ⟨⟩ ⟨⟩ ⟨⟩)
    simp [bicategoricalComp] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  · intro h X Y Z
    apply val_injective
    simp [bicategoricalComp]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- The monoidal bicategory `B²A` with tensor `tensor c id`, pentagonator `p`, and 2-unitors
`λ⁻¹ = p + 3c`, `μ⁻¹ = m`, `ρ⁻¹ = p + c`. -/
def monoidalBicategory : MonoidalBicategory (DoubleDeloop A) where
  toTensorAssociator := tensorAssociator c (AddMonoidHom.id A) (fun _ => rfl) e
  pentagonator := pentagonator c (AddMonoidHom.id A) (fun _ => rfl) e p
  associahedron := (associahedron_iff c (AddMonoidHom.id A) (fun _ => rfl) e p).2 (by simp)
  tensorUnit := tensorUnit c e eₗ eᵣ
  twoUnitors := twoUnitors c e eₗ eᵣ (p + (c + c + c)) m (p + c)
  unitPrism₂ := (unitPrism₂_iff c e eₗ eᵣ _ m _ p).2 rfl
  unitPrism₃ := (unitPrism₃_iff c e eₗ eᵣ _ m _ p).2 rfl

end Unit

end CategoryTheory.Bicategory.DoubleDeloop
