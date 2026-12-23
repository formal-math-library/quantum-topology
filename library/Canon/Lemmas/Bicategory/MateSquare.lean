/-
Mates of squares over adjoint equivalences.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Mates of squares

A square `n : l₁ ≫ X' ≅ X ≫ l₂` over 1-cells with right inverses `r₁`, `r₂` has the mate
`mateSquare n : r₁ ≫ X ≅ X' ≫ r₂`.  Taking mates commutes with pasting along a leg on which the
triangle identity holds, with homomorphisms and with 2-cells between the ends.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The mate of a square, for a unit of its right leg and a counit of its left leg. -/
def mateSquare {a a' b b' : B} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'} {r₂ : b' ⟶ b}
    {X : a ⟶ b} {X' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂) (ε : r₁ ≫ l₁ ≅ 𝟙 a')
    (n : l₁ ≫ X' ≅ X ≫ l₂) : r₁ ≫ X ≅ X' ≫ r₂ :=
  whiskerLeftIso r₁ ((ρ_ X).symm ≪≫ whiskerLeftIso X η ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso n.symm r₂ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ε _ ≪≫ λ_ _

/-- The mate of two squares pasted along a leg that satisfies the triangle identity is the
pasting of the mates. -/
theorem pasteNat_mateSquare {a a' b b' c c' : B} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {l₃ : c ⟶ c'} {r₃ : c' ⟶ c} {X : a ⟶ b} {X' : a' ⟶ b'} {Y : b ⟶ c}
    {Y' : b' ⟶ c'} (η₂ : 𝟙 b ≅ l₂ ≫ r₂) (ε₂ : r₂ ≫ l₂ ≅ 𝟙 b')
    (htri : leftZigzag η₂.hom ε₂.hom = (λ_ _).hom ≫ (ρ_ _).inv) (η₃ : 𝟙 c ≅ l₃ ≫ r₃)
    (ε₁ : r₁ ≫ l₁ ≅ 𝟙 a') (n : l₁ ≫ X' ≅ X ≫ l₂) (m : l₂ ≫ Y' ≅ Y ≫ l₃) :
    pasteNat (mateSquare η₂ ε₁ n) (mateSquare η₃ ε₂ m) = mateSquare η₃ ε₁ (pasteNat n m) := by
  ext
  simp only [mateSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ η₂.hom ▷ Y ⊗≫ r₁ ◁ n.inv ▷ (r₂ ≫ Y) ⊗≫
          (ε₁.hom ▷ (X' ≫ r₂ ≫ Y) ≫ 𝟙 a' ◁ X' ◁ (r₂ ◁ ((ρ_ Y).inv ≫ Y ◁ η₃.hom ≫
            (α_ _ _ _).inv ≫ m.inv ▷ r₃ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            ε₂.hom ▷ (Y' ≫ r₃))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ η₂.hom ▷ Y ⊗≫ r₁ ◁ (n.inv ▷ (r₂ ≫ Y) ≫
          (l₁ ≫ X') ◁ (r₂ ◁ ((ρ_ Y).inv ≫ Y ◁ η₃.hom ≫ (α_ _ _ _).inv ≫ m.inv ▷ r₃ ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ ε₂.hom ▷ (Y' ≫ r₃))) ⊗≫
          ε₁.hom ▷ (X' ≫ 𝟙 b' ≫ Y' ≫ r₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ (η₂.hom ▷ Y ≫ (l₂ ≫ r₂) ◁ ((ρ_ Y).inv ≫ Y ◁ η₃.hom ≫
            (α_ _ _ _).inv ≫ m.inv ▷ r₃ ≫ (α_ _ _ _).hom)) ⊗≫
          r₁ ◁ (X ≫ l₂) ◁ ε₂.hom ▷ (Y' ≫ r₃) ⊗≫ r₁ ◁ n.inv ▷ (𝟙 b' ≫ Y' ≫ r₃) ⊗≫
          ε₁.hom ▷ (X' ≫ 𝟙 b' ≫ Y' ≫ r₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ ((ρ_ Y).inv ≫ Y ◁ η₃.hom ≫
            (α_ _ _ _).inv ≫ m.inv ▷ r₃ ≫ (α_ _ _ _).hom) ⊗≫
          r₁ ◁ X ◁ leftZigzag η₂.hom ε₂.hom ▷ (Y' ≫ r₃) ⊗≫
          r₁ ◁ n.inv ▷ (𝟙 b' ≫ Y' ≫ r₃) ⊗≫ ε₁.hom ▷ (X' ≫ 𝟙 b' ≫ Y' ≫ r₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = _ := by
      rw [htri]; bicategory

/-- 2-cells between the ends commute with the mates. -/
theorem SquareComm.mateSquare {a a' b b' : B} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {X Y : a ⟶ b} {X' Y' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂) (ε : r₁ ≫ l₁ ≅ 𝟙 a')
    {n : l₁ ≫ X' ≅ X ≫ l₂} {m : l₁ ≫ Y' ≅ Y ≫ l₂} {e : X ≅ Y} {e' : X' ≅ Y'}
    (h : SquareComm n m e.hom e'.hom) :
    SquareComm (Bicategory.mateSquare η ε n) (Bicategory.mateSquare η ε m) e'.hom e.hom := by
  have h' : e.hom ▷ l₂ ≫ m.inv = n.inv ≫ l₁ ◁ e'.hom := by
    unfold SquareComm at h
    rw [← cancel_epi n.hom, ← Category.assoc, ← h]
    simp
  unfold SquareComm
  simp only [Bicategory.mateSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ (e.hom ▷ 𝟙 b ≫ Y ◁ η.hom) ⊗≫ r₁ ◁ m.inv ▷ r₂ ⊗≫
          ε.hom ▷ (Y' ≫ r₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ η.hom ⊗≫ r₁ ◁ (e.hom ▷ l₂ ≫ m.inv) ▷ r₂ ⊗≫
          ε.hom ▷ (Y' ≫ r₂) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ X ◁ η.hom ⊗≫ r₁ ◁ n.inv ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ (e'.hom ▷ r₂) ≫ ε.hom ▷ (Y' ≫ r₂)) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- 2-cells between the ends of a pasting and of a square commute with the pasting of the mates
and the mate of the square. -/
theorem SquareComm.pasteNat_mateSquare {a a' b b' c c' : B} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a}
    {l₂ : b ⟶ b'} {r₂ : b' ⟶ b} {l₃ : c ⟶ c'} {r₃ : c' ⟶ c} {X : a ⟶ b} {X' : a' ⟶ b'}
    {Y : b ⟶ c} {Y' : b' ⟶ c'} {Z : a ⟶ c} {Z' : a' ⟶ c'} (η₂ : 𝟙 b ≅ l₂ ≫ r₂)
    (ε₂ : r₂ ≫ l₂ ≅ 𝟙 b') (htri : leftZigzag η₂.hom ε₂.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    {η₃ η₃' : 𝟙 c ≅ l₃ ≫ r₃} (hη : η₃ = η₃') (ε₁ : r₁ ≫ l₁ ≅ 𝟙 a') {n : l₁ ≫ X' ≅ X ≫ l₂}
    {m : l₂ ≫ Y' ≅ Y ≫ l₃} {q : l₁ ≫ Z' ≅ Z ≫ l₃} {e : X ≫ Y ≅ Z} {e' : X' ≫ Y' ≅ Z'}
    (h : SquareComm (pasteNat n m) q e.hom e'.hom) :
    SquareComm (pasteNat (Bicategory.mateSquare η₂ ε₁ n) (Bicategory.mateSquare η₃ ε₂ m))
      (Bicategory.mateSquare η₃' ε₁ q) e'.hom e.hom := by
  subst hη
  rw [Bicategory.pasteNat_mateSquare η₂ ε₂ htri η₃ ε₁ n m]
  exact SquareComm.mateSquare η₃ ε₁ h

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The image of a unit `𝟙 ≅ l ≫ r`. -/
def mapUnitIso (F : B ⥤ᵖ C) {a b : B} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r) :
    𝟙 (F.obj a) ≅ F.map l ≫ F.map r :=
  (F.mapId a).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp l r

/-- The image of a counit `r ≫ l ≅ 𝟙`. -/
def mapCounitIso (F : B ⥤ᵖ C) {a b : B} {l : a ⟶ b} {r : b ⟶ a} (ε : r ≫ l ≅ 𝟙 b) :
    F.map r ≫ F.map l ≅ 𝟙 (F.obj b) :=
  (F.mapComp r l).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId b

/-- The image of a unit under a composite of homomorphisms. -/
theorem mapUnitIso_comp {D : Type*} [Bicategory D] (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b : B}
    {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r) :
    (F.comp G).mapUnitIso η = G.mapUnitIso (F.mapUnitIso η) := by
  ext
  change ((G.mapId _).inv ≫ G.map₂ (F.mapId a).inv) ≫ G.map₂ (F.map₂ η.hom) ≫
      (G.map₂ (F.mapComp l r).hom ≫ (G.mapComp _ _).hom) =
    (G.mapId _).inv ≫ G.map₂ ((F.mapId a).inv ≫ F.map₂ η.hom ≫ (F.mapComp l r).hom) ≫
      (G.mapComp _ _).hom
  simp

/-- The image of a mate is the mate of the image. -/
theorem mapSquare_mateSquare (F : B ⥤ᵖ C) {a a' b b' : B} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a}
    {l₂ : b ⟶ b'} {r₂ : b' ⟶ b} {X : a ⟶ b} {X' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂)
    (ε : r₁ ≫ l₁ ≅ 𝟙 a') (n : l₁ ≫ X' ≅ X ≫ l₂) :
    F.mapSquare (mateSquare η ε n) =
      mateSquare (F.mapUnitIso η) (F.mapCounitIso ε) (F.mapSquare n) := by
  ext
  simp only [mateSquare, Pseudofunctor.mapSquare, mapUnitIso, mapCounitIso, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_left_unitor, SymBicatComp.core_map₂_associator_inv,
    Pseudofunctor.map₂_associator]
  simp [Pseudofunctor.map₂_right_unitor, F.map₂_iso_inv]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  simp

end CategoryTheory.Pseudofunctor
