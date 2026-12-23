/-
The braiding axioms of a homomorphism as relations between two pastings of squares.
-/
import Canon.Lemmas.Bicategory.CompositeSquares
import Canon.Lemmas.Bicategory.MateSquare

/-!
# (BHA1) and (BHA2) as relations between squares

For braided homomorphism data `H` the braiding cell `u` gives three squares: `braidLeft` on
`b ⊗ 1`, `braidRight` on `1 ⊗ b` and `braidOuter` on `b_{A, B ⊗ C}`.  (BHA1) says that the two
pastings of them with the squares `ωSquare`, along the two sides of the hexagonator `R`, commute
with `R` of the target and the image of `R` of the source (`bha1_iff`).  (BHA2) is the same relation
for `S`, the mates `ωStarSquare` taking the place of `ωSquare` (`bha2_iff`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- Pastings along the two sides of a hexagon, over plain cells. -/
theorem core_hexagon_iff {D : Type*} [Bicategory D]
    {P₀ P₁ P₂ P₃ P₄ P₅ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅ : D}
    {x₀ : P₀ ⟶ Q₀} {y₀ : Q₀ ⟶ G₀} {x₁ : P₁ ⟶ Q₁} {y₁ : Q₁ ⟶ G₁} {x₂ : P₂ ⟶ Q₂}
    {y₂ : Q₂ ⟶ G₂} {x₃ : P₃ ⟶ Q₃} {y₃ : Q₃ ⟶ G₃} {x₄ : P₄ ⟶ Q₄} {y₄ : Q₄ ⟶ G₄}
    {x₅ : P₅ ⟶ Q₅} {y₅ : Q₅ ⟶ G₅}
    {a₁ : P₀ ⟶ P₁} {b₁ : P₁ ⟶ P₂} {b₂ : Q₁ ⟶ Q₂} {a₂ : P₂ ⟶ P₃} {c₁ : P₀ ⟶ P₄}
    {a₃ : P₄ ⟶ P₅} {c₃ : P₅ ⟶ P₃}
    {p₁ : G₀ ⟶ G₁} {p₂ : G₁ ⟶ G₂} {p₃ : G₂ ⟶ G₃} {q₁ : G₀ ⟶ G₄} {q₂ : G₄ ⟶ G₅}
    {q₃ : G₅ ⟶ G₃} {t₁ t₁' : Q₀ ⟶ Q₄} {t₂ t₂' : Q₅ ⟶ Q₃}
    (ω₁ : x₀ ≫ y₀ ≫ p₁ ≅ a₁ ≫ x₁ ≫ y₁) (bN : x₁ ≫ b₂ ≅ b₁ ≫ x₂) (u : b₂ ≫ y₂ ≅ y₁ ≫ p₂)
    (ω₂ : x₂ ≫ y₂ ≫ p₃ ≅ a₂ ≫ x₃ ≫ y₃) (N₁ : c₁ ≫ x₄ ≅ x₀ ≫ t₁) (e : t₁ ≅ t₁')
    (n₁ : t₁' ≫ y₄ ≅ y₀ ≫ q₁) (ω₃ : x₄ ≫ y₄ ≫ q₂ ≅ a₃ ≫ x₅ ≫ y₅)
    (N₂ : c₃ ≫ x₃ ≅ x₅ ≫ t₂) (e' : t₂ ≅ t₂') (n₂ : t₂' ≫ y₃ ≅ y₅ ≫ q₃)
    (T : p₁ ≫ p₂ ≫ p₃ ≅ q₁ ≫ q₂ ≫ q₃) (T' : q₁ ≫ q₂ ≫ q₃ ≅ p₁ ≫ p₂ ≫ p₃) (hT : T' = T.symm)
    (R : a₁ ≫ b₁ ≫ a₂ ≅ c₁ ≫ a₃ ≫ c₃) (N₁' : x₀ ≫ t₁ ≅ c₁ ≫ x₄) (hN₁ : N₁' = N₁.symm)
    (N₂' : x₅ ≫ t₂ ≅ c₃ ≫ x₃) (hN₂ : N₂' = N₂.symm) {σ₁ : c₁ ≫ x₄ ≅ x₀ ≫ t₁'}
    (h₁ : σ₁ = N₁ ≪≫ whiskerLeftIso x₀ e) {σ₂ : c₃ ≫ x₃ ≅ x₅ ≫ t₂'}
    (h₂ : σ₂ = N₂ ≪≫ whiskerLeftIso x₅ e') :
    ((whiskerLeftIso x₀ (whiskerLeftIso y₀ T') ≪≫ whiskerLeftIso x₀ (α_ _ _ _).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso ω₁ _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso a₁ (α_ _ _ _) ≪≫
          whiskerLeftIso a₁ (whiskerLeftIso x₁ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso a₁ (whiskerLeftIso x₁ (whiskerRightIso u.symm p₃)) ≪≫
          whiskerLeftIso a₁ (whiskerLeftIso x₁ (α_ _ _ _)) ≪≫
          whiskerLeftIso a₁ (α_ _ _ _).symm ≪≫ whiskerLeftIso a₁ (whiskerRightIso bN _) ≪≫
          whiskerLeftIso a₁ (α_ _ _ _) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso b₁ ω₂)).hom =
      (whiskerLeftIso x₀ (α_ _ _ _).symm ≪≫
          whiskerLeftIso x₀ (whiskerRightIso (whiskerRightIso e y₄ ≪≫ n₁).symm (q₂ ≫ q₃)) ≪≫
          whiskerLeftIso x₀ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso N₁' _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso c₁ (whiskerLeftIso x₄ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso c₁ (α_ _ _ _).symm ≪≫ whiskerLeftIso c₁ (whiskerRightIso ω₃ q₃) ≪≫
          whiskerLeftIso c₁ (α_ _ _ _) ≪≫ whiskerLeftIso c₁ (whiskerLeftIso a₃ (α_ _ _ _)) ≪≫
          whiskerLeftIso c₁ (whiskerLeftIso a₃
            (whiskerLeftIso x₅ (whiskerRightIso e' y₃ ≪≫ n₂).symm)) ≪≫
          whiskerLeftIso c₁ (whiskerLeftIso a₃ (α_ _ _ _).symm) ≪≫
          whiskerLeftIso c₁ (whiskerLeftIso a₃ (whiskerRightIso N₂' y₃)) ≪≫
          whiskerLeftIso c₁ (whiskerLeftIso a₃ (α_ _ _ _)) ≪≫
          whiskerLeftIso c₁ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso R.symm _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso a₁ (α_ _ _ _)).hom) ↔
      LegsComm
        (sqVPaste (ω₁.symm ≪≫ (α_ _ _ _).symm)
          (sqVPaste (pasteNat bN.symm u) (ω₂.symm ≪≫ (α_ _ _ _).symm)))
        (sqVPaste (pasteNat σ₁ n₁) (sqVPaste (ω₃.symm ≪≫ (α_ _ _ _).symm) (pasteNat σ₂ n₂)))
        R.hom T.hom := by
  subst hT h₁ h₂ hN₁ hN₂
  set Sa := sqVPaste (ω₁.symm ≪≫ (α_ _ _ _).symm)
    (sqVPaste (pasteNat bN.symm u) (ω₂.symm ≪≫ (α_ _ _ _).symm)) with hSa
  set Sb := sqVPaste (pasteNat (N₁ ≪≫ whiskerLeftIso x₀ e) n₁)
    (sqVPaste (ω₃.symm ≪≫ (α_ _ _ _).symm) (pasteNat (N₂ ≪≫ whiskerLeftIso x₅ e') n₂)) with hSb
  have hA : (x₀ ≫ y₀) ◁ T.inv ≫ Sa.inv = Sb.inv ≫ R.inv ▷ (x₃ ≫ y₃) ↔
      LegsComm Sa Sb R.hom T.hom := by
    constructor
    · intro h
      unfold LegsComm
      rw [← cancel_epi Sa.inv, Iso.inv_hom_id_assoc, ← cancel_epi ((x₀ ≫ y₀) ◁ T.inv),
        ← whiskerLeft_comp, T.inv_hom_id, whiskerLeft_id, reassoc_of% h]
      simp
    · intro h
      have h' := LegsComm.inv R T h
      unfold LegsComm at h'
      rw [← cancel_epi Sb.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h', Iso.hom_inv_id,
        Category.comp_id]
  rw [← hA]
  refine Iff.trans ?_ ((Iso.cancel_iso_hom_left (α_ x₀ y₀ _).symm _ _).trans
    (Iso.cancel_iso_hom_right _ _ (α_ a₁ (b₁ ≫ a₂) (x₃ ≫ y₃) ≪≫
      whiskerLeftIso a₁ (α_ b₁ a₂ (x₃ ≫ y₃)))))
  simp only [hSa, hSb, sqVPaste, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  apply Iff.of_eq
  congr 1 <;> bicategory


variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

namespace BraidedMonoidalHomomorphismData

variable (H : BraidedMonoidalHomomorphismData Br Br')

/-- The square of `u` tensored with an object on the right. -/
def braidLeft (A B C : M) :
    S'.tensorHom (Br'.braiding.bApp (H.obj A) (H.obj B)) (𝟙 (H.obj C)) ≫ H.χLeft B A C ≅
      H.χLeft A B C ≫ H.map (S.tensorHom (Br.braiding.bApp A B) (𝟙 C)) :=
  pasteNat (S'.tensorNat (H.u A B) (H.idSquare C))
    (tensorComparisonNat H.χ.hom (Br.braiding.bApp A B) (𝟙 C))

/-- The square of `u` tensored with an object on the left. -/
def braidRight (A B C : M) :
    S'.tensorHom (𝟙 (H.obj A)) (Br'.braiding.bApp (H.obj B) (H.obj C)) ≫ H.χRight A C B ≅
      H.χRight A B C ≫ H.map (S.tensorHom (𝟙 A) (Br.braiding.bApp B C)) :=
  pasteNat (S'.tensorNat (H.idSquare A) (H.u B C))
    (tensorComparisonNat H.χ.hom (𝟙 A) (Br.braiding.bApp B C))

/-- The square of `u` at `(A, B ⊗ C)`. -/
def braidOuter (A B C : M) :
    Br'.braiding.bApp (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) ≫ H.χLeft B C A ≅
      H.χRight A B C ≫ H.map (Br.braiding.bApp A (S.tensorObj B C)) :=
  pasteNat (Br'.braiding.bNat (𝟙 (H.obj A)) (H.χ.hom.app (B, C))).symm (H.u A (S.tensorObj B C))

/-- (BHA1) is the relation of the two pastings of squares with the two hexagonators. -/
theorem bha1_iff : H.BHA1 ↔ ∀ A B C : M,
    LegsComm
      (sqVPaste (H.ωSquare A B C) (sqVPaste (H.braidOuter A B C) (H.ωSquare B C A)))
      (sqVPaste (H.braidLeft A B C) (sqVPaste (H.ωSquare B A C) (H.braidRight B A C)))
      (Br'.hexagonators.hexR (H.obj A) (H.obj B) (H.obj C)).hom
      ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (Br.hexagonators.hexR A B C) ≪≫
        H.mapComp₃ _ _ _).hom := by
  refine forall₃_congr fun A B C => ?_
  exact core_hexagon_iff (T := (H.mapComp₃ _ _ _).symm ≪≫
      H.map₂Iso (Br.hexagonators.hexR A B C) ≪≫ H.mapComp₃ _ _ _)
    (T' := (H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (Br.hexagonators.hexR A B C).symm ≪≫
      H.mapComp₃ _ _ _) (H.ω A B C) (Br'.braiding.bNat (𝟙 (H.obj A)) (H.χ.hom.app (B, C)))
    (H.u A (S.tensorObj B C)) (H.ω B C A) _ _
    (tensorComparisonNat H.χ.hom (Br.braiding.bApp A B) (𝟙 C)) (H.ω B A C) _ _
    (tensorComparisonNat H.χ.hom (𝟙 B) (Br.braiding.bApp A C)) (Iso.ext (Category.assoc _ _ _).symm)
    (Br'.hexagonators.hexR (H.obj A) (H.obj B) (H.obj C))
    (S'.tensorNat (H.u A B).symm (Iso.refl (𝟙 (H.obj C) ≫ 𝟙 (H.obj C))))
    (Iso.ext (Category.assoc _ _ _).symm)
    (S'.tensorNat (Iso.refl (𝟙 (H.obj B) ≫ 𝟙 (H.obj B))) (H.u A C).symm)
    (Iso.ext (Category.assoc _ _ _).symm)
    (H.toMonoidalHomomorphismData.tensorNat_idSquare_right (H.u A B) C)
    (H.toMonoidalHomomorphismData.tensorNat_idSquare_left B (H.u A C))

/-- The square of `u` at `(A ⊗ B, C)`. -/
def braidOuterLeft (A B C : M) :
    Br'.braiding.bApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) ≫ H.χRight C A B ≅
      H.χLeft A B C ≫ H.map (Br.braiding.bApp (S.tensorObj A B) C) :=
  pasteNat (Br'.braiding.bNat (H.χ.hom.app (A, B)) (𝟙 (H.obj C))).symm (H.u (S.tensorObj A B) C)

/-- The mate `ω*` as a square on the inverse associators. -/
def ωStarSquare (A B C : M) :
    S'.assocInvApp (H.obj A) (H.obj B) (H.obj C) ≫ H.χLeft A B C ≅
      H.χRight A B C ≫ H.map (S.assocInvApp A B C) :=
  (H.ωStar A B C).symm ≪≫ (α_ _ _ _).symm

/-- A square and the mate of its inverse, over plain cells. -/
theorem core_mateSquare {D : Type*} [Bicategory D] {a a' b b' c c' : D} {l₁ : a ⟶ a'}
    {r₁ : a' ⟶ a} {l₂ : b ⟶ b'} {r₂ : b' ⟶ b} {g₁ : a ⟶ c} {g₂ : c ⟶ b} {h₁ : a' ⟶ c'}
    {h₂ : c' ⟶ b'} (k : r₁ ≫ l₁ ≅ 𝟙 a') (m : l₂ ≫ r₂ ≅ 𝟙 b)
    (ω : g₁ ≫ g₂ ≫ l₂ ≅ l₁ ≫ h₁ ≫ h₂) :
    ((λ_ _).symm ≪≫ whiskerRightIso k.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso (ω.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ m)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) : h₁ ≫ h₂ ≫ r₂ ≅ r₁ ≫ g₁ ≫ g₂).symm ≪≫
        (α_ _ _ _).symm = mateSquare m.symm k (ω.symm ≪≫ (α_ g₁ g₂ l₂).symm) := by
  ext
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  bicategory

/-- `ω*` is the mate of `ω`. -/
theorem ωStarSquare_eq (A B C : M) :
    H.ωStarSquare A B C = mateSquare (H.mapUnitIso (S.assocUnitIso A B C))
      (S'.assocCounitIso (H.obj A) (H.obj B) (H.obj C)) (H.ωSquare A B C) := by
  refine (core_mateSquare _ _ (H.ω A B C)).trans ?_
  congr 1
  ext
  exact Category.assoc _ _ _

/-- (BHA2) is the relation of the two pastings of squares with the two hexagonators `S`. -/
theorem bha2_iff : H.BHA2 ↔ ∀ A B C : M,
    LegsComm
      (sqVPaste (H.ωStarSquare A B C)
        (sqVPaste (H.braidOuterLeft A B C) (H.ωStarSquare C A B)))
      (sqVPaste (H.braidRight A B C) (sqVPaste (H.ωStarSquare A C B) (H.braidLeft A C B)))
      (Br'.hexagonators.hexS (H.obj A) (H.obj B) (H.obj C)).hom
      ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (Br.hexagonators.hexS A B C) ≪≫
        H.mapComp₃ _ _ _).hom := by
  refine forall₃_congr fun A B C => ?_
  exact core_hexagon_iff (T := (H.mapComp₃ _ _ _).symm ≪≫
      H.map₂Iso (Br.hexagonators.hexS A B C) ≪≫ H.mapComp₃ _ _ _)
    (T' := (H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (Br.hexagonators.hexS A B C).symm ≪≫
      H.mapComp₃ _ _ _) (H.ωStar A B C)
    (Br'.braiding.bNat (H.χ.hom.app (A, B)) (𝟙 (H.obj C)))
    (H.u (S.tensorObj A B) C) (H.ωStar C A B) _ _
    (tensorComparisonNat H.χ.hom (𝟙 A) (Br.braiding.bApp B C)) (H.ωStar A C B) _ _
    (tensorComparisonNat H.χ.hom (Br.braiding.bApp A C) (𝟙 B)) (Iso.ext (Category.assoc _ _ _).symm)
    (Br'.hexagonators.hexS (H.obj A) (H.obj B) (H.obj C))
    (S'.tensorNat (Iso.refl (𝟙 (H.obj A) ≫ 𝟙 (H.obj A))) (H.u B C).symm)
    (Iso.ext (Category.assoc _ _ _).symm)
    (S'.tensorNat (H.u A C).symm (Iso.refl (𝟙 (H.obj B) ≫ 𝟙 (H.obj B))))
    (Iso.ext (Category.assoc _ _ _).symm)
    (H.toMonoidalHomomorphismData.tensorNat_idSquare_left A (H.u B C))
    (H.toMonoidalHomomorphismData.tensorNat_idSquare_right (H.u A C) B)

end BraidedMonoidalHomomorphismData

end CategoryTheory.Bicategory
