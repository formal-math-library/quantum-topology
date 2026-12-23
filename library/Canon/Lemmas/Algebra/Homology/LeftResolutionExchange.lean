import Canon.Lemmas.Algebra.Homology.LeftResolutionAugmentation
import Canon.Lemmas.Algebra.Homology.LeftResolutionComparison
import Canon.Lemmas.Algebra.Homology.MapExtend

/-!
# Exchanging functors with functorial resolutions

Let `G : A' ⥤ A` preserve kernels, let resolutions on `A'` and `A` be compared over `G`, and let
`ν : G ⋙ H ⟶ H' ⋙ G'` be an exchange of additive functors. Then the exchange extends to
`H (resolution (G M)) ⟶ G' (H' (resolution M))`, and this lies over `ν` through the augmentations.

## Main results

* `CategoryTheory.Abelian.LeftResolution.extendedExchange`
* `CategoryTheory.Abelian.LeftResolution.extendedExchange_augmentation`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Abelian.LeftResolution

/-- Three squares, two of them in the image of a functor, paste. -/
lemma paste_map_squares {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B)
    {P P' Q Q' W W' : A} {Z Z' : B} {a : P ⟶ P'} {b : P' ⟶ Q'} {b' : P ⟶ Q} {a' : Q ⟶ Q'}
    (h₁ : a ≫ b = b' ≫ a') {d : Q' ⟶ W'} {d' : Q ⟶ W} {a'' : W ⟶ W'}
    (h₂ : a' ≫ d = d' ≫ a'') {n : H.obj W' ⟶ Z'} {n' : H.obj W ⟶ Z} {z : Z ⟶ Z'}
    (h₃ : H.map a'' ≫ n = n' ≫ z) :
    H.map a ≫ H.map b ≫ H.map d ≫ n = (H.map b' ≫ H.map d' ≫ n') ≫ z := by
  rw [← H.map_comp_assoc a b, h₁, H.map_comp_assoc, ← H.map_comp_assoc a' d, h₂, H.map_comp_assoc,
    h₃, Category.assoc, Category.assoc]

variable {A A' B B' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A']
  [Category* B] [Preadditive B] [HasZeroObject B] [Category* B'] [Preadditive B']
  [HasZeroObject B'] {Λ : LeftResolution (𝟭 A)} {Λ' : LeftResolution (𝟭 A')} {G : A' ⥤ A}
  [G.Additive] [∀ {X Y : A'} (g : X ⟶ Y), PreservesLimit (parallelPair g 0) G]
  {H : A ⥤ B} [H.Additive] {H' : A' ⥤ B'} [H'.Additive] {G' : B' ⥤ B} [G'.Additive]
  (γ : G ⋙ Λ.F ⟶ Λ'.F ⋙ G)
  (hγ : ∀ M, γ.app M ≫ G.map (Λ'.π.app M) = Λ.π.app (G.obj M))
  (ν : G ⋙ H ⟶ H' ⋙ G')

/-- `H` of the resolution, as a cochain complex in degrees `≤ 0`. -/
abbrev extendedResolution (Λ : LeftResolution (𝟭 A)) (H : A ⥤ B) [H.Additive] :
    A ⥤ CochainComplex B ℤ :=
  Λ.chainComplexFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⋙
    H.mapHomologicalComplex _

/-- The exchange `H (resolution (G M)) ⟶ G' (H' (resolution M))`. -/
def extendedExchange :
    G ⋙ extendedResolution Λ H ⟶
      extendedResolution Λ' H' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ) where
  app M :=
    (H.mapHomologicalComplex _).map
        (HomologicalComplex.extendMap ((resolutionComparison γ hγ).app M)
          ComplexShape.embeddingDownNat) ≫
      (H.mapHomologicalComplex _).map
        (HomologicalComplex.mapExtendIso G (Λ'.chainComplexFunctor.obj M)
          ComplexShape.embeddingDownNat).inv ≫
      (NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).app
        ((Λ'.chainComplexFunctor.obj M).extend ComplexShape.embeddingDownNat)
  naturality M N a := by
    let e := ComplexShape.embeddingDownNat
    let C := Λ'.chainComplexFunctor.map a
    have h₁ : HomologicalComplex.extendMap (Λ.chainComplexFunctor.map (G.map a)) e ≫
        HomologicalComplex.extendMap ((resolutionComparison γ hγ).app N) e =
      HomologicalComplex.extendMap ((resolutionComparison γ hγ).app M) e ≫
        HomologicalComplex.extendMap ((G.mapHomologicalComplex _).map C) e := by
      rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp]
      exact congrArg (HomologicalComplex.extendMap · e)
        ((resolutionComparison γ hγ).naturality a)
    have h₂ : HomologicalComplex.extendMap ((G.mapHomologicalComplex _).map C) e ≫
          (HomologicalComplex.mapExtendIso G _ e).inv =
        (HomologicalComplex.mapExtendIso G _ e).inv ≫
          (G.mapHomologicalComplex _).map (HomologicalComplex.extendMap C e) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (HomologicalComplex.mapExtendIso_hom_naturality G e C).symm
    exact paste_map_squares (H.mapHomologicalComplex (ComplexShape.up ℤ)) h₁ h₂
      ((NatTrans.mapHomologicalComplex ν (ComplexShape.up ℤ)).naturality
        (HomologicalComplex.extendMap C e))

lemma extendAugmentation_app_f_zero (X : A) :
    (Λ.extendAugmentation.app X).f 0 =
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat embeddingDownNat_f_zero).hom ≫
        (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv := by
  change (HomologicalComplex.extendMap (Λ.augmentationApp X) _).f 0 ≫ _ = _
  rw [HomologicalComplex.extendMap_f _ _ embeddingDownNat_f_zero, augmentationApp_f_zero]
  change _ ≫ (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat X 0 0
    embeddingDownNat_f_zero).hom.f 0 = _
  rw [HomologicalComplex.extendSingleIso_hom_f]
  have key : ∀ {P Q Q' R S T : A} (e : P ⟶ Q) (p : Q ⟶ Q') (z : R ≅ Q') (x : Q' ≅ S) (y : T ≅ S),
      (e ≫ p ≫ z.inv) ≫ z.hom ≫ x.hom ≫ y.inv = e ≫ p ≫ x.hom ≫ y.inv :=
    fun e p z x y => by simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine (key _ _ _ (Iso.refl X) _).trans (congrArg _ ?_)
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _)

/-- The augmentation of `H` of a resolution in degree `0`. -/
def mapAugmentation (Λ : LeftResolution (𝟭 A)) (H : A ⥤ B) [H.Additive] :
    extendedResolution Λ H ⟶ H ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0 :=
  Functor.whiskerRight Λ.extendAugmentation (H.mapHomologicalComplex _) ≫
    (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom

/-- The exchange lies over `ν` through the augmentations. -/
theorem extendedExchange_augmentation (M : A') :
    (extendedExchange γ hγ ν).app M ≫
        (G'.mapHomologicalComplex _).map ((mapAugmentation Λ' H').app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0).hom.app
          (H'.obj M) =
      (mapAugmentation Λ H).app (G.obj M) ≫
        (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (ν.app M) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  let e := ComplexShape.embeddingDownNat
  let h₀ := embeddingDownNat_f_zero
  let C := Λ'.chainComplexFunctor.obj M
  change (H.map ((HomologicalComplex.extendMap ((resolutionComparison γ hγ).app M) e).f 0) ≫
      H.map (HomologicalComplex.mapExtendXIso G C e 0).inv ≫ ν.app ((C.extend e).X 0)) ≫
    G'.map (H'.map ((Λ'.extendAugmentation.app M).f 0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex H' (ComplexShape.up ℤ) 0).hom.app M).f 0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0).hom.app
        (H'.obj M)).f 0 =
    (H.map ((Λ.extendAugmentation.app (G.obj M)).f 0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).hom.app
        (G.obj M)).f 0) ≫ ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (ν.app M)).f 0
  rw [HomologicalComplex.extendMap_f _ e h₀, HomologicalComplex.mapExtendXIso_eq G C e h₀,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, extendAugmentation_app_f_zero,
    extendAugmentation_app_f_zero]
  have key : ∀ {E X₀ R U : A} {E' K' U' : A'} {W V : B} {W' : B'} (x : E ≅ X₀)
      (z : X₀ ≅ Λ.F.obj (G.obj M)) (x' : E' ≅ K') (z' : K' ≅ Λ'.F.obj M) (r : R ≅ G.obj K')
      (s : U ≅ G.obj M) (s' : U' ≅ M) (t : W ≅ H.obj (G.obj M)) (t' : W' ≅ H'.obj M)
      (v : V ≅ G'.obj (H'.obj M)) (γ₀ : X₀ ⟶ G.obj K')
      (_ : γ₀ = z.hom ≫ γ.app M ≫ G.map z'.inv),
      (H.map (x.hom ≫ γ₀ ≫ r.inv) ≫ H.map (G.mapIso x' ≪≫ r.symm).inv ≫ ν.app E') ≫
          G'.map (H'.map (x'.hom ≫ z'.hom ≫ Λ'.π.app M ≫ s'.inv) ≫ H'.map s'.hom ≫ t'.inv) ≫
          G'.map t'.hom ≫ v.inv =
        (H.map (x.hom ≫ z.hom ≫ Λ.π.app (G.obj M) ≫ s.inv) ≫ H.map s.hom ≫ t.inv) ≫
          t.hom ≫ ν.app M ≫ v.inv := by
    intro E X₀ R U E' K' U' W V W' x z x' z' r s s' t t' v γ₀ hγ₀
    have hn := fun {P Q : A'} (f : P ⟶ Q) {Z : B} (h : G'.obj (H'.obj Q) ⟶ Z) =>
      ν.naturality_assoc f h
    dsimp at hn
    subst hγ₀
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, H.map_comp, G'.map_comp,
      H'.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc, ← hn]
    simp only [← H.map_comp_assoc, ← G.map_comp_assoc]
    simp only [← hγ M, H.map_comp, Category.assoc, G.map_comp, Iso.map_inv_hom_id_assoc]
    simp
  exact key _ _ _ _ _ _ _ _ _ _ _ (resolutionComparisonApp_f_zero γ hγ M)

end CategoryTheory.Abelian.LeftResolution
