/-
Composites of braided monoidal homomorphism data satisfy McCrudden's axiom (BHA2).
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA

/-!
# Composites satisfy (BHA2)

The square `ω*` of a composite `KH` is the pasting of that of `K` with the image of that of `H`
(`compωStarSquare`), because taking mates commutes with pasting and with homomorphisms; the
relation of `bha2_iff` for `KH` then follows as for (BHA1) (`compBraidedData_bha2`, and
`compBraided_bha2` between symmetric monoidal bicategories).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatComp

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}

section Braided

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  {Br'' : BraidedMonoidalBicategory S'' π'' hπ'' U'' ν''}
  (H : BraidedMonoidalHomomorphismData Br Br') (K : BraidedMonoidalHomomorphismData Br' Br'')

/-- `ω*` of a composite. -/
theorem compωStarSquare (A B C : M) :
    SquareComm (pasteNat (K.ωStarSquare (H.obj A) (H.obj B) (H.obj C))
        (K.mapSquare (H.ωStarSquare A B C)))
      ((compBraidedData H K).ωStarSquare A B C)
      (H.compEndRight K.toMonoidalHomomorphismData A B C).hom
      (H.compEndLeft K.toMonoidalHomomorphismData A B C).hom := by
  rw [BraidedMonoidalHomomorphismData.ωStarSquare_eq,
    BraidedMonoidalHomomorphismData.ωStarSquare_eq,
    BraidedMonoidalHomomorphismData.ωStarSquare_eq, Pseudofunctor.mapSquare_mateSquare]
  exact SquareComm.pasteNat_mateSquare _ _
    (K.toPseudofunctor.mapAdjunction
      (S'.assocAdjunction (H.obj A) (H.obj B) (H.obj C))).left_triangle
    (H.toPseudofunctor.mapUnitIso_comp K.toPseudofunctor (S.assocUnitIso A B C)).symm _
    (H.compωSquare K.toMonoidalHomomorphismData A B C)

/-- The outer braiding square at `(A ⊗ B, C)` of a composite. -/
theorem compBraidOuterLeft (A B C : M) :
    SquareComm (pasteNat (K.braidOuterLeft (H.obj A) (H.obj B) (H.obj C))
        (K.mapSquare (H.braidOuterLeft A B C)))
      ((compBraidedData H K).braidOuterLeft A B C)
      (H.compEndLeft K.toMonoidalHomomorphismData A B C).hom
      (H.compEndRight K.toMonoidalHomomorphismData C A B).hom := by
  have h₀ := SquareComm.transpose (Br''.braiding.bNat (K.map (H.χ.hom.app (A, B)))
      (K.map (𝟙 (H.obj C)))) (tensorComparisonNat K.χ.hom (𝟙 (H.obj C))
        (H.χ.hom.app (A, B)))
    (tensorComparisonNat K.χ.hom (H.χ.hom.app (A, B)) (𝟙 (H.obj C)))
    (K.mapSquare (Br'.braiding.bNat (H.χ.hom.app (A, B)) (𝟙 (H.obj C)))) (K.u _ _) (K.u _ _)
    (K.u_naturality (H.χ.hom.app (A, B)) (𝟙 (H.obj C)))
  erw [← K.toPseudofunctor.mapSquare_symm] at h₀
  exact (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
      (h₀.whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    SquareComm.whiskerRight (bNat_symm_squareComm Br''.braiding _ _
      (Iso.refl _) (λ_ _ ≪≫ K.mapId (H.obj C))) _

/-- A composite of homomorphisms satisfying (BHA2) satisfies (BHA2). -/
theorem compBraidedData_bha2 (hH : H.BHA2) (hK : K.BHA2) : (compBraidedData H K).BHA2 := by
  rw [BraidedMonoidalHomomorphismData.bha2_iff]
  intro A B C
  have hH' := (BraidedMonoidalHomomorphismData.bha2_iff _).1 hH A B C
  have hK' := (BraidedMonoidalHomomorphismData.bha2_iff _).1 hK (H.obj A) (H.obj B) (H.obj C)
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm hH').comp
      (LegsComm.inv (K.mapComp₃ _ _ _).symm (K.mapComp₃ _ _ _).symm
        (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _)))
  have hP : LegsComm _ _ _ _ := core_pasteNat_natural _ _ _ hK' hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste] at hP
  have hA := (compωStarSquare H K A B C).sqVPaste
    ((compBraidOuterLeft H K A B C).sqVPaste (compωStarSquare H K C A B))
  have hB := (compBraidRight H K A B C).sqVPaste
    ((compωStarSquare H K A C B).sqVPaste (compBraidLeft H K A C B))
  have h := hP.congr_ends _ _ hA hB
  exact (map₂_conj_comp H.toPseudofunctor K.toPseudofunctor _).symm ▸ h

end Braided

/-- A composite of homomorphisms of symmetric monoidal bicategories satisfying (BHA2) satisfies
(BHA2). -/
theorem compBraided_bha2 {Sm : SymmetricMonoidalBicategory S π hπ U ν}
    {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
    {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}
    (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') (hH : H.BHA2) (hK : K.BHA2) :
    (compBraided H K).BHA2 :=
  compBraidedData_bha2 H.toBraidedMonoidalHomomorphismData K.toBraidedMonoidalHomomorphismData
    hH hK

end SymBicatComp
