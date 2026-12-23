import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Left duals and half-braidings

The mirror images of the lemmas of `Canon.Lemmas.DrinfeldCenter.Dual`, from which the left
duals of the centre of a rigid monoidal category are built.  Each is obtained from its
original in the monoidal opposite category, where a half-braiding on `X` gives the half-braiding
on `X` made of the inverses, and a pairing of `X'` with `X` gives a pairing of `X` with `X'`.

* `CategoryTheory.ExactPairing.rotateLeft`: for an exact pairing of `B` and `A`, a morphism
  `A ⊗ Z ⟶ Z ⊗ A` is bent into a morphism `Z ⊗ B ⟶ B ⊗ Z`.
* `CategoryTheory.oplax_hom_inv_id`, `CategoryTheory.oplax_inv_hom_id`: a natural,
  multiplicative and unital family `U ⊗ Y ⟶ Y ⊗ U` is invertible at every object with a right
  dual.
* `CategoryTheory.HalfBraiding.β_hom_eq_rotateLeft`: a half-braiding at an object with a right
  dual is the bent inverse half-braiding at the dual.
* `CategoryTheory.HalfBraiding.rotateLeft_naturality`, `rotateLeft_monoidal`, `rotateLeft_unit`:
  a half-braiding on `X`, bent along an exact pairing of `X'` and `X`, is such a family on `X'`.
* `CategoryTheory.HalfBraiding.coevaluation_comm_left`, `evaluation_comm_left`: the coevaluation
  and the evaluation of the pairing commute with the half-braidings.
-/

open CategoryTheory MonoidalCategory ExactPairing MonoidalOpposite

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of `X` and `Y` is an exact pairing of `Y` and `X` in the monoidal opposite
category, with the same coevaluation and evaluation. -/
@[reducible]
def exactPairingMop (X Y : C) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := Quiver.Hom.unmop_inj (evaluation_coevaluation X Y)
  evaluation_coevaluation' := Quiver.Hom.unmop_inj (coevaluation_evaluation X Y)

/-- A half-braiding on `X` gives a half-braiding on `X` in the monoidal opposite category: its
component at `U` is the inverse of the given one. -/
def HalfBraiding.toMop {X : C} (b : HalfBraiding X) : HalfBraiding (mop X) where
  β U := (b.β U.unmop).symm.mop
  monoidal U V := Quiver.Hom.unmop_inj (b.monoidal_inv V.unmop U.unmop)
  naturality {U V} f := Quiver.Hom.unmop_inj (by
    have n := b.naturality f.unmop
    change f.unmop ▷ X ≫ (b.β V.unmop).inv = (b.β U.unmop).inv ≫ X ◁ f.unmop
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, n])

/-- Bending along an exact pairing of `B` and `A`: a morphism `m : A ⊗ Z ⟶ Z ⊗ A` gives the
morphism `Z ⊗ B ⟶ B ⊗ Z` that creates `B ⊗ A` on the left by the coevaluation, applies `m`
in the middle and removes `A ⊗ B` on the right by the evaluation. -/
def ExactPairing.rotateLeft (A B : C) [ExactPairing B A] {Z : C} (m : A ⊗ Z ⟶ Z ⊗ A) :
    Z ⊗ B ⟶ B ⊗ Z :=
  (λ_ (Z ⊗ B)).inv ≫ η_ B A ▷ (Z ⊗ B) ≫ (α_ (B ⊗ A) Z B).inv ≫ (α_ B A Z).hom ▷ B ≫
    (B ◁ m) ▷ B ≫ (α_ B Z A).inv ▷ B ≫ (α_ (B ⊗ Z) A B).hom ≫ (B ⊗ Z) ◁ ε_ B A ≫
      (ρ_ (B ⊗ Z)).hom

/-- The morphism bent to the left, with the coherence isomorphisms left implicit. -/
theorem ExactPairing.rotateLeft_eq (A B : C) [ExactPairing B A] {Z : C} (m : A ⊗ Z ⟶ Z ⊗ A) :
    rotateLeft A B m =
      𝟙 _ ⊗≫ η_ B A ▷ (Z ⊗ B) ⊗≫ B ◁ m ▷ B ⊗≫ (B ⊗ Z) ◁ ε_ B A ⊗≫ 𝟙 _ := by
  dsimp only [rotateLeft]; monoidal

/-- Bending to the left is bending in the monoidal opposite category. -/
theorem ExactPairing.unmop_rotate_mop (A B : C) [ExactPairing B A] {Z : C}
    (m : A ⊗ Z ⟶ Z ⊗ A) :
    (@rotate Cᴹᵒᵖ _ _ (mop A) (mop B) (exactPairingMop B A) (mop Z) m.mop).unmop =
      rotateLeft A B m := by
  rw [rotate_eq_comp]
  rfl

/-- A morphism that the coevaluation of a pairing of `B` with `A` intertwines with `m` is `m`
bent to the left along the pairing. -/
theorem ExactPairing.eq_rotateLeft (A B : C) [ExactPairing B A] {Z : C} (m : A ⊗ Z ⟶ Z ⊗ A)
    (g : Z ⊗ B ⟶ B ⊗ Z)
    (h : (ρ_ Z).inv ≫ Z ◁ η_ B A ≫ (α_ Z B A).inv ≫ g ▷ A =
      (λ_ Z).inv ≫ η_ B A ▷ Z ≫ (α_ B A Z).hom ≫ B ◁ m ≫ (α_ B Z A).inv) :
    g = rotateLeft A B m := by
  have h' := congrArg Quiver.Hom.unmop (@eq_rotate Cᴹᵒᵖ _ _ (mop A) (mop B)
    (exactPairingMop B A) (mop Z) m.mop g.mop (Quiver.Hom.unmop_inj h))
  rw [← unmop_rotate_mop]
  exact h'

section OpLax

variable {Y : C} (δ : ∀ U : C, U ⊗ Y ⟶ Y ⊗ U)

/-- A family of morphisms `δ U : U ⊗ Y ⟶ Y ⊗ U` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a right inverse at every object `U` with a right
dual `U'`: the morphism `δ U'` bent along the pairing. -/
theorem oplax_hom_inv_id
    (nat : ∀ {U V : C} (f : U ⟶ V), f ▷ Y ≫ δ V = δ U ≫ Y ◁ f)
    (mon : ∀ U V : C, δ (U ⊗ V) =
      (α_ U V Y).hom ≫ U ◁ δ V ≫ (α_ U Y V).inv ≫ δ U ▷ V ≫ (α_ Y U V).hom)
    (unit : δ (𝟙_ C) = (λ_ Y).hom ≫ (ρ_ Y).inv)
    (U U' : C) [ExactPairing U U'] :
    δ U ≫ rotateLeft U' U (δ U') = 𝟙 (U ⊗ Y) := by
  have h := congrArg Quiver.Hom.unmop (@lax_hom_inv_id Cᴹᵒᵖ _ _ (mop Y)
    (fun V => (δ V.unmop).mop) (fun f => Quiver.Hom.unmop_inj (nat f.unmop))
    (fun V W => Quiver.Hom.unmop_inj (mon W.unmop V.unmop)) (Quiver.Hom.unmop_inj unit)
    (mop U') (mop U) (exactPairingMop U U'))
  simp only [rotate_eq_comp] at h
  exact h

/-- A family of morphisms `δ U : U ⊗ Y ⟶ Y ⊗ U` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a left inverse at every object `U` with a right
dual `U'`: the morphism `δ U'` bent along the pairing. -/
theorem oplax_inv_hom_id
    (nat : ∀ {U V : C} (f : U ⟶ V), f ▷ Y ≫ δ V = δ U ≫ Y ◁ f)
    (mon : ∀ U V : C, δ (U ⊗ V) =
      (α_ U V Y).hom ≫ U ◁ δ V ≫ (α_ U Y V).inv ≫ δ U ▷ V ≫ (α_ Y U V).hom)
    (unit : δ (𝟙_ C) = (λ_ Y).hom ≫ (ρ_ Y).inv)
    (U U' : C) [ExactPairing U U'] :
    rotateLeft U' U (δ U') ≫ δ U = 𝟙 (Y ⊗ U) := by
  have h := congrArg Quiver.Hom.unmop (@lax_inv_hom_id Cᴹᵒᵖ _ _ (mop Y)
    (fun V => (δ V.unmop).mop) (fun f => Quiver.Hom.unmop_inj (nat f.unmop))
    (fun V W => Quiver.Hom.unmop_inj (mon W.unmop V.unmop)) (Quiver.Hom.unmop_inj unit)
    (mop U') (mop U) (exactPairingMop U U'))
  simp only [rotate_eq_comp] at h
  exact h

end OpLax

/-- The half-braiding on `Y` at an object `U` with a right dual `U'` is the inverse of the
half-braiding at `U'` bent to the left along the pairing. -/
theorem HalfBraiding.β_hom_eq_rotateLeft {Y : C} (b : HalfBraiding Y) (U U' : C)
    [ExactPairing U U'] : (b.β U).hom = rotateLeft U' U (b.β U').inv := by
  have nat : ∀ {V W : C} (f : V ⟶ W), f ▷ Y ≫ (b.β W).inv = (b.β V).inv ≫ Y ◁ f := by
    intro V W f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, b.naturality]
  have unit : (b.β (𝟙_ C)).inv = (λ_ Y).hom ≫ (ρ_ Y).inv := by
    apply Iso.inv_ext
    rw [b.β_tensorUnit_hom_eq]
    simp
  have h := oplax_inv_hom_id (fun V => (b.β V).inv) nat (fun V W => b.monoidal_inv V W) unit U U'
  rw [← cancel_mono (b.β U).inv, Iso.hom_inv_id]
  exact h.symm

section LeftDual

variable {X : C} (b : HalfBraiding X) (X' : C) [ExactPairing X' X]

/-- A half-braiding on `X`, bent along a pairing of `X'` with `X`, is natural in the second
object. -/
theorem HalfBraiding.rotateLeft_naturality {U V : C} (f : U ⟶ V) :
    f ▷ X' ≫ rotateLeft X X' (b.β V).hom = rotateLeft X X' (b.β U).hom ≫ X' ◁ f := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_naturality Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U) (mop V) f.mop)
  simp only [rotate_eq_comp] at h
  exact h

/-- A half-braiding on `X`, bent along a pairing of `X'` with `X`, is multiplicative: the value
at `U ⊗ V` is the composite of the values at `V` and at `U`. -/
theorem HalfBraiding.rotateLeft_monoidal (U V : C) :
    rotateLeft X X' (b.β (U ⊗ V)).hom =
      (α_ U V X').hom ≫ U ◁ rotateLeft X X' (b.β V).hom ≫ (α_ U X' V).inv ≫
        rotateLeft X X' (b.β U).hom ▷ V ≫ (α_ X' U V).hom := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_monoidal Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop V) (mop U))
  simp only [rotate_eq_comp] at h
  exact h

/-- A half-braiding on `X` at the unit, bent along a pairing of `X'` with `X`, is the canonical
isomorphism `𝟙_ C ⊗ X' ≅ X' ⊗ 𝟙_ C`. -/
theorem HalfBraiding.rotateLeft_unit :
    rotateLeft X X' (b.β (𝟙_ C)).hom = (λ_ X').hom ≫ (ρ_ X').inv := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_unit Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X))
  simp only [rotate_eq_comp] at h
  exact h

/-- The coevaluation of a pairing of `X'` with `X` commutes with the half-braidings, when `X'`
carries the isomorphisms whose inverses are the bent half-braiding of `X` and the unit the
canonical one. -/
theorem HalfBraiding.coevaluation_comm_left {U : C} (e : X' ⊗ U ≅ U ⊗ X')
    (he : e.inv = rotateLeft X X' (b.β U).hom) :
    η_ X' X ▷ U ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X' X := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.coevaluation_comm Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U))
  simp only [rotate_eq_comp] at h
  have h' : U ◁ η_ X' X ≫ (α_ U X' X).inv ≫ rotateLeft X X' (b.β U).hom ▷ X ≫
      (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫ (α_ X' X U).inv =
        ((ρ_ U).hom ≫ (λ_ U).inv) ≫ η_ X' X ▷ U := h
  rw [← he] at h'
  have key : (α_ U X' X).inv ≫ e.inv ▷ X ≫ (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫
      (α_ X' X U).inv ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom = 𝟙 _ := by
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  calc η_ X' X ▷ U ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom
      = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (((ρ_ U).hom ≫ (λ_ U).inv) ≫ η_ X' X ▷ U) ≫
          (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
            (α_ U X' X).hom := by simp
    _ = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X' X ≫ ((α_ U X' X).inv ≫ e.inv ▷ X ≫
          (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫ (α_ X' X U).inv ≫ (α_ X' X U).hom ≫
            X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫ (α_ U X' X).hom) := by
        rw [← h']; simp only [Category.assoc]
    _ = _ := by rw [key, Category.comp_id]

/-- The evaluation of a pairing of `X'` with `X` commutes with the half-braidings, when `X'`
carries the isomorphisms whose inverses are the bent half-braiding of `X` and the unit the
canonical one. -/
theorem HalfBraiding.evaluation_comm_left {U : C} (e : X' ⊗ U ≅ U ⊗ X')
    (he : e.inv = rotateLeft X X' (b.β U).hom) :
    ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
        (α_ U X X').hom) ≫ U ◁ ε_ X' X := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.evaluation_comm Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U))
  simp only [rotate_eq_comp] at h
  have h' : U ◁ ε_ X' X ≫ (ρ_ U).hom ≫ (λ_ U).inv =
      ((α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
        X ◁ rotateLeft X X' (b.β U).hom ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U := h
  rw [← he] at h'
  have key : ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
      (α_ U X X').hom) ≫ (α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
        X ◁ e.inv ≫ (α_ X X' U).inv = 𝟙 _ := by
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  calc ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv
      = (((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
          (α_ U X X').hom) ≫ (α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
            X ◁ e.inv ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        rw [key, Category.id_comp]
    _ = ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
          (α_ U X X').hom) ≫ (((α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
            X ◁ e.inv ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        simp only [Category.assoc]
    _ = _ := by rw [← h']; simp

end LeftDual

section Braided

variable [BraidedCategory C]

/-- In a braided category, the braiding of `X` with `U`, bent to the left along a pairing of
`X'` with `X`, is the inverse of the braiding of `X'` with `U`. -/
theorem ExactPairing.rotateLeft_braiding (X X' : C) [ExactPairing X' X] (U : C) :
    rotateLeft X X' (β_ X U).hom = (β_ X' U).inv := by
  symm
  apply eq_rotateLeft
  have n := BraidedCategory.braiding_naturality_left (η_ X' X) U
  have hx : (β_ (X' ⊗ X) U).hom = (α_ X' X U).hom ≫ X' ◁ (β_ X U).hom ≫ (α_ X' U X).inv ≫
      (β_ X' U).hom ▷ X ≫ (α_ U X' X).hom := by
    rw [← cancel_epi (α_ X' X U).inv, ← cancel_mono (α_ U X' X).inv]
    simp
  rw [hx, braiding_tensorUnit_left] at n
  calc (ρ_ U).inv ≫ U ◁ η_ X' X ≫ (α_ U X' X).inv ≫ (β_ X' U).inv ▷ X
      = (λ_ U).inv ≫ (((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X' X) ≫ (α_ U X' X).inv ≫
          (β_ X' U).inv ▷ X := by simp
    _ = _ := by rw [← n]; simp [← comp_whiskerRight]

end Braided

end CategoryTheory
