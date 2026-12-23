/-
Associativity squares at arbitrary ends and the pentagonators.
-/
import Canon.Lemmas.Bicategory.OverTensor
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.IdentityTransformation

/-!
# Cubes over the identity transformation

A 1-cell `e : z ⟶ H A` is a face of the identity transformation of `H` between itself and the
identity end of `H A` (`rhoFace`).  So a square at arbitrary ends closes a cube with the same
square at identity ends, and a relation between pastings at identity ends gives the one at
arbitrary ends (`LegsComm.of_cubes`).  In this way (HTA1) gives the pentagon relation at four
arbitrary 1-cells (`pentagonAt_legsComm`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A 2-cell between ends as a square whose second leg is an identity. -/
abbrev rhoFace {a a' b : D} {m : a ⟶ a'} {x' : a' ⟶ b} {x : a ⟶ b} (s : m ≫ x' ≅ x) :
    m ≫ x' ≅ x ≫ 𝟙 b :=
  s ≪≫ (ρ_ x).symm

/-- Two cubes over commuting pairs of legs transport a relation between the legs. -/
theorem LegsComm.of_cubes {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : D} {a f : a₀ ⟶ a₁} {n g : b₀ ⟶ b₁}
    {a' f' : c₀ ⟶ c₁} {n' g' : d₀ ⟶ d₁} {x : a₀ ⟶ b₀} {y : a₁ ⟶ b₁} {x' : c₀ ⟶ d₀}
    {y' : c₁ ⟶ d₁} {m₀ : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {k₀ : b₀ ⟶ d₀} {k₁ : b₁ ⟶ d₁}
    {A : m₀ ≫ a' ≅ a ≫ m₁} {A₀ : m₀ ≫ f' ≅ f ≫ m₁} {N : k₀ ≫ n' ≅ n ≫ k₁}
    {N₀ : k₀ ≫ g' ≅ g ≫ k₁} {X : m₀ ≫ x' ≅ x ≫ k₀} {Y : m₁ ≫ y' ≅ y ≫ k₁}
    {W : a ≫ y ≅ x ≫ n} {V : f ≫ y ≅ x ≫ g} {W' : a' ≫ y' ≅ x' ≫ n'} {V' : f' ≫ y' ≅ x' ≫ g'}
    {s : a ⟶ f} {t : n ⟶ g} {s' : a' ⟶ f'} {t' : n' ⟶ g'} {r : d₁ ⟶ b₁} (η : k₁ ≫ r ≅ 𝟙 b₁)
    (hW : SquareComm (Bicategory.pasteNat A Y) (Bicategory.pasteNat X N) W.hom W'.hom)
    (hV : SquareComm (Bicategory.pasteNat A₀ Y) (Bicategory.pasteNat X N₀) V.hom V'.hom)
    (hA : SquareComm A A₀ s s') (hN : SquareComm N N₀ t t') (h : LegsComm W' V' s' t') :
    LegsComm W V s t := by
  have h₁ := (hA.whiskerRight Y).comp hV
  have h₂ := hW.comp (hN.whiskerLeft X)
  unfold SquareComm LegsComm at *
  refine eq_of_whiskerRight η ?_
  rw [← cancel_epi (Bicategory.pasteNat A Y).hom, ← h₁, ← h₂, h]

/-- A conjugate of pasted squares closes a cube with its second factor. -/
theorem core_conjCube {a₀ a₁ c₀ c₁ d₀ d₁ : D} {m : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {a : a₀ ⟶ a₁}
    {a' : c₀ ⟶ c₁} {l : c₀ ⟶ d₀} {r : c₁ ⟶ d₁} {n : d₀ ⟶ d₁} {L : a₀ ⟶ d₀} {R : a₁ ⟶ d₁}
    (A : m ≫ a' ≅ a ≫ m₁) (w : a' ≫ r ≅ l ≫ n) (sL : m ≫ l ≅ L) (sR : m₁ ≫ r ≅ R)
    (N : 𝟙 d₀ ≫ n ≅ n ≫ 𝟙 d₁) (hN : N.hom = (λ_ n).hom ≫ (ρ_ n).inv) :
    SquareComm (pasteNat A (rhoFace sR)) (pasteNat (rhoFace sL) N)
      (conjSquare (pasteNat A.symm w) sL sR).hom w.hom := by
  simp only [SquareComm, pasteNat, rhoFace, conjSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, hN]
  symm
  calc
    _ = (α_ _ _ _).inv ≫ A.hom ▷ r ⊗≫ a ◁ (sR.hom ≫ sR.inv) ⊗≫ A.inv ▷ r ⊗≫ m ◁ w.hom ⊗≫
          sL.hom ▷ n ⊗≫ 𝟙 _ := by bicategory
    _ = (α_ _ _ _).inv ≫ (A.hom ≫ A.inv) ▷ r ⊗≫ m ◁ w.hom ⊗≫ sL.hom ▷ n ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An identity over an end closes a cube with an identity between identity ends. -/
theorem core_idCube {z a : D} (e : z ⟶ a) {i : a ⟶ a} (φ : i ≅ 𝟙 a)
    (N : 𝟙 a ≫ i ≅ i ≫ 𝟙 a) (hN : N.hom = (λ_ i).hom ≫ (ρ_ i).inv) :
    SquareComm (pasteNat (idNat e) (rhoFace (ρ_ e))) (pasteNat (rhoFace (ρ_ e)) N)
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e φ.symm).hom
      (whiskerLeftIso (𝟙 a) φ.symm).hom := by
  simp only [SquareComm, pasteNat, rhoFace, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, hN]
  bicategory

/-- A face of an identity transformation pasted with a contracted identity. -/
theorem core_endFace {a a' b c : D} {m : a ⟶ a'} {x' : a' ⟶ b} {x : a ⟶ b} {i : b ⟶ b}
    (φ : i ≅ 𝟙 b) (χ : b ⟶ c) (sM : m ≫ x' ≅ x) (sE : m ≫ x' ≅ x ≫ i)
    (h : sE.hom = sM.hom ≫ (ρ_ x).inv ≫ x ◁ φ.inv) :
    pasteNat sE (whiskerRightIso φ χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm) =
      rhoFace ((α_ m x' χ).symm ≪≫ whiskerRightIso sM χ) := by
  ext
  simp only [pasteNat, rhoFace, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, h]
  calc
    _ = 𝟙 _ ⊗≫ sM.hom ▷ χ ⊗≫ x ◁ (φ.inv ≫ φ.hom) ▷ χ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Plain

/-- The tensor of two identity isomorphisms is the identity. -/
theorem TensorAssociator.tensorHomIso_refl {D : Type u₂} [Bicategory.{w₂, v₂} D]
    (S : TensorAssociator D) {a a' b b' : D} (f : a ⟶ a') (g : b ⟶ b') :
    S.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl _ :=
  Iso.ext (S.tensor.map₂_id _)

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H : MonoidalHomomorphismData U U'}

/-- Two ends with 2-cells to ends, merged. -/
def endMerge {P P' Q Q' : M'} {A B : M} {m : P ⟶ P'} {m' : Q ⟶ Q'} {X' : P' ⟶ H.obj A}
    {Y' : Q' ⟶ H.obj B} {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B} (s : m ≫ X' ≅ X) (t : m' ≫ Y' ≅ Y) :
    S'.tensorHom m m' ≫ H.tensorEnd X' Y' ≅ H.tensorEnd X Y :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso s t) _

/-- The face of a merge is the tensor of the faces. -/
theorem endFace_rhoFace {P P' Q Q' : M'} {A B : M} {m : P ⟶ P'} {m' : Q ⟶ Q'}
    {X' : P' ⟶ H.obj A} {Y' : Q' ⟶ H.obj B} {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B}
    (s : m ≫ X' ≅ X) (t : m' ≫ Y' ≅ Y) :
    (SymBicatGeneral.idMTD H).endFace (rhoFace s) (rhoFace t) = rhoFace (endMerge s t) := by
  have key : (S'.tensorHomIso (s ≪≫ (ρ_ X).symm) (t ≪≫ (ρ_ Y).symm)).hom ≫
      (tensorator S'.tensor X (𝟙 (H.obj A)) Y (𝟙 (H.obj B))).inv =
      (S'.tensorHomIso s t).hom ≫ (ρ_ (S'.tensorHom X Y)).inv ≫
        S'.tensorHom X Y ◁ (S'.tensorIdIso (H.obj A) (H.obj B)).inv := by
    have h := SymBicatGeneral.tensorator_rightUnitor S' X Y (ρ_ X) (ρ_ Y) rfl rfl
    have e : (S'.tensorHomIso (s ≪≫ (ρ_ X).symm) (t ≪≫ (ρ_ Y).symm)).hom =
        (S'.tensorHomIso s t).hom ≫ (S'.tensorHomIso (ρ_ X) (ρ_ Y)).inv :=
      S'.tensor.map₂_comp (f := (m ≫ X') ×ₘ (m' ≫ Y')) (g := X ×ₘ Y)
        (h := (X ≫ 𝟙 _) ×ₘ (Y ≫ 𝟙 _)) (s.hom ×ₘ t.hom) ((ρ_ X).inv ×ₘ (ρ_ Y).inv)
    rw [e, Category.assoc]
    congr 1
    rw [← cancel_mono ((tensorator S'.tensor X (𝟙 (H.obj A)) Y (𝟙 (H.obj B))).hom ≫
      (S'.tensorHomIso (ρ_ X) (ρ_ Y)).hom)]
    conv_rhs => rw [h]
    simp
  refine core_endFace (S'.tensorIdIso (H.obj A) (H.obj B)) (H.χApp A B)
    (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso s t) _ ?_
  show (S'.tensorNat (s ≪≫ (ρ_ X).symm) (t ≪≫ (ρ_ Y).symm)).hom = _
  simp only [TensorAssociator.tensorNat, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact congrArg ((tensorator S'.tensor m X' m' Y').hom ≫ ·) key

/-- The merge of two ends with the identities is the end at identities. -/
theorem endMerge_rightUnitor {P Q : M'} {A B : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) :
    endMerge (H := H) (ρ_ X) (ρ_ Y) = whiskerLeftIso (S'.tensorHom X Y) (H.unitEnd A B) := by
  ext
  simp only [endMerge, unitEnd, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, SymBicatGeneral.tensorator_rightUnitor S' X Y (ρ_ X) (ρ_ Y) rfl rfl]
  bicategory

/-- A face at a tensored end is the tensor of the faces, through the unit end. -/
theorem endFace_unitEnd_squareComm {P Q : M'} {A B : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) :
    SquareComm ((SymBicatGeneral.idMTD H).endFace (rhoFace (ρ_ X)) (rhoFace (ρ_ Y)))
      (rhoFace (Iso.refl (S'.tensorHom X Y ≫ H.χApp A B)))
      (Iso.refl (H.tensorEnd X Y)).hom (H.unitEnd A B).hom := by
  rw [endFace_rhoFace, endMerge_rightUnitor]
  simp [SquareComm]

variable {P Q R T : M'} {A B C E : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C)
  (e₄ : T ⟶ H.obj E)

/-- An associativity square closes a cube with the one at identity ends. -/
theorem ωSquareAt_cube :
    SquareComm
      (pasteNat (S'.assocNat e₁ e₂ e₃)
        ((SymBicatGeneral.idMTD H).endFace (rhoFace (ρ_ e₁)) (rhoFace (Iso.refl (S'.tensorHom e₂
            e₃ ≫ H.χApp B C)))))
      (pasteNat ((SymBicatGeneral.idMTD H).endFace (rhoFace (Iso.refl (S'.tensorHom e₁ e₂ ≫
          H.χApp A B)))
          (rhoFace (ρ_ e₃)))
        ((SymBicatGeneral.idMTD H).naturality (S.assocApp A B C)).symm)
      (H.ωSquareAt e₁ e₂ e₃).hom (H.ωSquare A B C).hom := by
  rw [endFace_rhoFace, endFace_rhoFace]
  exact core_conjCube (S'.assocNat e₁ e₂ e₃) (H.ωSquare A B C) (H.splitLeft e₁ e₂ e₃)
    (H.splitRight e₁ e₂ e₃) _ (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- An identity over an end closes a cube with the identity square. -/
theorem idOver_cube :
    SquareComm (pasteNat (idNat e₁) (rhoFace (ρ_ e₁)))
      (pasteNat (rhoFace (ρ_ e₁)) ((SymBicatGeneral.idMTD H).naturality (𝟙 A)).symm)
      (H.toPseudofunctor.idOver e₁).hom (H.idSquare A).hom :=
  core_idCube e₁ (H.mapId A) _ (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

end

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- (HTA1) at four arbitrary 1-cells: the two pastings of associativity squares commute with the
two pentagonators. -/
theorem pentagonAt_legsComm (hH : H.HTA1 MB MB') {P Q R T : M'} {A B C E : M} (e₁ : P ⟶ H.obj A)
    (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C) (e₄ : T ⟶ H.obj E) :
    LegsComm
      (sqVPaste (H.tensorSquare (H.ωSquareAt e₁ e₂ e₃) (H.toPseudofunctor.idOver e₄))
        (sqVPaste (H.ωSquareAt e₁ (H.tensorEnd e₂ e₃) e₄)
          (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.ωSquareAt e₂ e₃ e₄))))
      (sqVPaste (H.ωSquareAt (H.tensorEnd e₁ e₂) e₃ e₄) (H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ e₄)))
      (MB'.pentagonator.app P Q R T).hom
      ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (MB.pentagonator.app A B C E) ≪≫
        H.mapComp _ _).hom := by
  let θ' := SymBicatGeneral.idMTD H
  have hω : θ'.AssocCube := θ'.mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H)
  let f₁ := rhoFace (ρ_ e₁)
  let f₂ := rhoFace (ρ_ e₂)
  let f₃ := rhoFace (ρ_ e₃)
  let f₄ := rhoFace (ρ_ e₄)
  let f₁₂ := rhoFace (Iso.refl (MB'.tensorHom e₁ e₂ ≫ H.χApp A B))
  let f₂₃ := rhoFace (Iso.refl (MB'.tensorHom e₂ e₃ ≫ H.χApp B C))
  let f₃₄ := rhoFace (Iso.refl (MB'.tensorHom e₃ e₄ ≫ H.χApp C E))
  have h₁ := θ'.tensorSquareCube (ωSquareAt_cube e₁ e₂ e₃) (idOver_cube (H := H) e₄)
  have h₂ := θ'.ωAtCube hω f₁ f₂₃ f₄
  have h₃ := θ'.tensorSquareCube (idOver_cube (H := H) e₁) (ωSquareAt_cube e₂ e₃ e₄)
  have h₄ := (θ'.ωAtCube hω f₁₂ f₃ f₄).congr_cube
    (eL := Iso.refl _) (eL' := Iso.refl _)
    (eR := H.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eR' := H.tensorEndIso (Iso.refl _) (H.unitEnd C E))
    (R' := θ'.endFace f₁₂ f₃₄)
    (W := H.ωSquareAt (H.tensorEnd e₁ e₂) e₃ e₄) (W' := H.pentagonSecond A B C E)
    (SquareComm.whiskerRight (MB'.tensorNat_squareComm (SquareComm.refl _)
      (endFace_unitEnd_squareComm e₃ e₄)) _)
    (SquareComm.refl _) (by simp [SquareComm, TensorAssociator.tensorHomIso_refl])
        (conjSquare_squareComm _ _ _)
  have h₅ := (θ'.ωAtCube hω f₁ f₂ f₃₄).congr_cube
    (eR := Iso.refl _) (eR' := Iso.refl _)
    (eL := H.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eL' := H.tensorEndIso (H.unitEnd A B) (Iso.refl _))
    (L' := θ'.endFace f₁₂ f₃₄)
    (W := H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ e₄)) (W' := H.pentagonFourth A B C E)
    (SquareComm.refl _)
    (SquareComm.whiskerRight (MB'.tensorNat_squareComm (endFace_unitEnd_squareComm e₁ e₂)
      (SquareComm.refl _)) _)
    (by simp [SquareComm, TensorAssociator.tensorHomIso_refl]) (conjSquare_squareComm _ _ _)
  refine LegsComm.of_cubes (λ_ (𝟙 _)) (SquareComm.stack h₁ (SquareComm.stack h₂ h₃))
    (SquareComm.stack h₄ h₅) (MB'.pentagonator.app_squareComm e₁ e₂ e₃ e₄) ?_
    ((hta1_iff H).1 hH A B C E)
  exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp <|
      (θ'.naturality_symm_map₂ _).comp (θ'.naturality_symm_mapComp _ _)

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
