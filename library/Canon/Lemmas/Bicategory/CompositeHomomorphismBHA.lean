/-
Composites of braided monoidal homomorphism data satisfy McCrudden's axiom (BHA1).
-/
import Canon.Lemmas.Bicategory.BraidSquares
import Canon.Lemmas.Bicategory.SerreNatComp

/-!
# Composites satisfy (BHA1)

The braiding squares of a composite `KH` are, through the comparisons of the ends, the pastings
of those of `K` with the images of those of `H` (`compBraidLeft`, `compBraidRight`,
`compBraidOuter`); so the relation of `bha1_iff` for `KH` follows from those of `K` and `H` by
the interchange of the two pastings (`compBraidedData_bha1`), in particular between symmetric
monoidal bicategories (`compBraided_bha1`).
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

/-- The composite of braided homomorphism data between arbitrary braided monoidal bicategories. -/
noncomputable def compBraidedData : BraidedMonoidalHomomorphismData Br Br'' where
  toMonoidalHomomorphismData :=
    compMonoidal H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
  u := compBraidCell H.χ K.χ H.u K.u
  u_naturality := by
    intro A B A' B' f g
    refine core_grid (K.u_naturality (H.map f) (H.map g)) ?_
    dsimp only [compMonoidal, compPF]
    rw [comp_mapSquare]
    exact core_mapSquare_law K.toPseudofunctor (H.u_naturality f g)

/-- The left braiding square of a composite. -/
theorem compBraidLeft (A B C : M) :
    SquareComm (pasteNat (K.braidLeft (H.obj A) (H.obj B) (H.obj C))
        (K.mapSquare (H.braidLeft A B C)))
      ((compBraidedData H K).braidLeft A B C) (H.compEndLeft K.toMonoidalHomomorphismData A B C).hom
      (H.compEndLeft K.toMonoidalHomomorphismData B A C).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight (SquareComm.inv _ _
      (aux2_chiMove K.toMonoidalHomomorphismData (H.u A B) (H.idSquare C))) _).comp
    (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm (SquareComm.refl _)
      (H.compIdSquare K.toMonoidalHomomorphismData C))) _

/-- The right braiding square of a composite. -/
theorem compBraidRight (A B C : M) :
    SquareComm (pasteNat (K.braidRight (H.obj A) (H.obj B) (H.obj C))
        (K.mapSquare (H.braidRight A B C)))
      ((compBraidedData H K).braidRight A B C) (H.compEndRight K.toMonoidalHomomorphismData A B C).hom
      (H.compEndRight K.toMonoidalHomomorphismData A C B).hom :=
  (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
    (SquareComm.whiskerRight (SquareComm.inv _ _
      (aux2_chiMove K.toMonoidalHomomorphismData (H.idSquare A) (H.u B C))) _).comp
    (SquareComm.associator_hom _ _ _))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S''.tensorator_squareComm _ _ _ _).comp
    (S''.tensorNat_squareComm (H.compIdSquare K.toMonoidalHomomorphismData A)
      (SquareComm.refl _))) _

/-- The inverse naturality squares of a braiding at a composite, through 2-cells of the two
factors. -/
theorem bNat_symm_squareComm (β : Braiding S'') {A B A' B' A'' B'' : M''} (f : A ⟶ A')
    (g : B ⟶ B') {f' : A' ⟶ A''} {g' : B' ⟶ B''} {p : A ⟶ A''} {q : B ⟶ B''}
    (e : f ≫ f' ≅ p) (d : g ≫ g' ≅ q) :
    SquareComm (pasteNat (β.bNat f g).symm (β.bNat f' g').symm) (β.bNat p q).symm
      ((tensorator S''.tensor f f' g g' ≪≫ S''.tensorHomIso e d).hom)
      ((tensorator S''.tensor g g' f f' ≪≫ S''.tensorHomIso d e).hom) := by
  have h₁ : LegsComm (sqVPaste (β.bNat f g) (β.bNat f' g')) (β.bNat (f ≫ f') (g ≫ g'))
      (tensorator S''.tensor f f' g g').hom (tensorator S''.tensor g g' f f').hom :=
    β.bNat_comp f g f' g'
  have h₂ : LegsComm (β.bNat (f ≫ f') (g ≫ g')) (β.bNat p q)
      (S''.tensorHomIso e d).hom (S''.tensorHomIso d e).hom :=
    β.hom.naturality_naturality (f := ((f ≫ f') ×ₘ (g ≫ g') : (A, B) ⟶ (A'', B'')))
      (g := (p ×ₘ q : (A, B) ⟶ (A'', B''))) (Iso.prod e d).hom
  have h := SquareComm.of_legsComm (h₁.comp h₂)
  rw [sqVPaste_symm] at h
  exact h

/-- The outer braiding square of a composite. -/
theorem compBraidOuter (A B C : M) :
    SquareComm (pasteNat (K.braidOuter (H.obj A) (H.obj B) (H.obj C))
        (K.mapSquare (H.braidOuter A B C)))
      ((compBraidedData H K).braidOuter A B C) (H.compEndRight K.toMonoidalHomomorphismData A B C).hom
      (H.compEndLeft K.toMonoidalHomomorphismData B C A).hom := by
  have h₀ := SquareComm.transpose (Br''.braiding.bNat (K.map (𝟙 (H.obj A)))
      (K.map (H.χ.hom.app (B, C)))) (tensorComparisonNat K.χ.hom (H.χ.hom.app (B, C))
        (𝟙 (H.obj A)))
    (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) (H.χ.hom.app (B, C)))
    (K.mapSquare (Br'.braiding.bNat (𝟙 (H.obj A)) (H.χ.hom.app (B, C)))) (K.u _ _) (K.u _ _)
    (K.u_naturality (𝟙 (H.obj A)) (H.χ.hom.app (B, C)))
  erw [← K.toPseudofunctor.mapSquare_symm] at h₀
  exact (SquareComm.whiskerLeft _ (SquareComm.mapComp_hom K.toPseudofunctor _ _)).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.associator_inv _ _ _).comp <|
      (h₀.whiskerRight _).comp (SquareComm.associator_hom _ _ _))).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    SquareComm.whiskerRight (bNat_symm_squareComm Br''.braiding _ _
      (λ_ _ ≪≫ K.mapId (H.obj A)) (Iso.refl _)) _

/-- The image of a 2-cell between composites of three 1-cells, for a composite of homomorphisms. -/
theorem map₂_conj_comp {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (F : B ⥤ᵖ C)
    (G : C ⥤ᵖ D) {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {s : a ⟶ e} {t : e ⟶ f}
    {u : f ⟶ d} (θ : p ≫ q ≫ r ≅ s ≫ t ≫ u) :
    (((F.comp G).mapComp₃ p q r).symm ≪≫ (F.comp G).map₂Iso θ ≪≫
        (F.comp G).mapComp₃ s t u).hom =
      (G.mapComp₃ _ _ _).inv ≫ G.map₂ (((F.mapComp₃ p q r).symm ≪≫ F.map₂Iso θ ≪≫
        F.mapComp₃ s t u).hom) ≫ (G.mapComp₃ _ _ _).hom := by
  change (G.map (F.map p) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp q r).inv) ≫
      (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp p _).inv) ≫ G.map₂ (F.map₂ θ.hom) ≫
      (G.map₂ (F.mapComp s _).hom ≫ (G.mapComp _ _).hom) ≫
        G.map (F.map s) ◁ (G.map₂ (F.mapComp t u).hom ≫ (G.mapComp _ _).hom) = _
  simp [Pseudofunctor.mapComp₃, Pseudofunctor.map₂_whisker_left]

/-- A composite of homomorphisms satisfying (BHA1) satisfies (BHA1). -/
theorem compBraidedData_bha1 (hH : H.BHA1) (hK : K.BHA1) : (compBraidedData H K).BHA1 := by
  rw [BraidedMonoidalHomomorphismData.bha1_iff]
  intro A B C
  have hH' := (BraidedMonoidalHomomorphismData.bha1_iff _).1 hH A B C
  have hK' := (BraidedMonoidalHomomorphismData.bha1_iff _).1 hK (H.obj A) (H.obj B) (H.obj C)
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm hH').comp
      (LegsComm.inv (K.mapComp₃ _ _ _).symm (K.mapComp₃ _ _ _).symm
        (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _)))
  have hP : LegsComm _ _ _ _ := core_pasteNat_natural _ _ _ hK' hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_sqVPaste] at hP
  have hA := (H.compωSquare K.toMonoidalHomomorphismData A B C).sqVPaste
    ((compBraidOuter H K A B C).sqVPaste (H.compωSquare K.toMonoidalHomomorphismData B C A))
  have hB := (compBraidLeft H K A B C).sqVPaste
    ((H.compωSquare K.toMonoidalHomomorphismData B A C).sqVPaste (compBraidRight H K B A C))
  have h := hP.congr_ends _ _ hA hB
  exact (map₂_conj_comp H.toPseudofunctor K.toPseudofunctor _).symm ▸ h

end Braided

/-- A composite of homomorphisms of symmetric monoidal bicategories satisfying (BHA1) satisfies
(BHA1). -/
theorem compBraided_bha1 {Sm : SymmetricMonoidalBicategory S π hπ U ν}
    {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
    {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}
    (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') (hH : H.BHA1) (hK : K.BHA1) :
    (compBraided H K).BHA1 :=
  compBraidedData_bha1 H.toBraidedMonoidalHomomorphismData K.toBraidedMonoidalHomomorphismData
    hH hK

end SymBicatComp
