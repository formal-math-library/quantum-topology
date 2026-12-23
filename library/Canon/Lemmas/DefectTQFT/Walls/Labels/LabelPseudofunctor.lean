/-
The pseudofunctor from labels to algebras of bimodules over the pair.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.Lemmas.DefectTQFT.Walls.Labels.Comparison
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Labels as algebras of bimodules, with their bimodules

* `DefectTQFT.Walls.labelAlgebras`: the pseudofunctor from labels, with the bimodules over
  `(A, B)` between them, to algebras and bimodules in the category of bimodules over the pair.
* `DefectTQFT.Walls.labelAlgebras_mapFunctor_isEquivalence`: it is an equivalence on the
  categories of bimodules.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E] [BraidedCategory E] {A B : E}
  [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  [RightRigidCategory E] [PivotalCategoryB E]

/-- A label, as a bimodule over itself, has its own actions of `A` and `B`. -/
def regularPairIso (F : WallLabel A B) :
    pairBimod (Bimod.regular F.mon) ≅ labelBimod F.algebra :=
  Bimod.isoOfIso (Iso.refl _)
    (by
      change (leftElement F.algebra ▷ F.algebra.obj ≫ μ[F.algebra.obj]) ≫ 𝟙 _ =
        A ◁ 𝟙 _ ≫ F.algebra.bimodule.actLeft
      rw [leftElement_mul]; simp)
    (by
      change (F.algebra.obj ◁ rightElement F.algebra ≫ μ[F.algebra.obj]) ≫ 𝟙 _ =
        𝟙 _ ▷ B ≫ F.algebra.bimodule.actRight
      rw [mul_rightElement]; simp)

/-- The identity line of a label is the identity bimodule of its algebra. -/
noncomputable def labelRegularIso (F : WallLabel A B) :
    labelBimodule hA hB (Bimod.regular F.mon) (WallLabel.isBimoduleOver_regular F) ≅
      Bimod.regular (labelMon hA hB F) :=
  Bimod.isoOfIso (regularPairIso F)
    (by
      apply Bimod.hom_ext
      refine (cancel_epi (proj hA hB (labelBimod F.algebra)
        (pairBimod (Bimod.regular F.mon)))).1 ?_
      change proj hA hB _ _ ≫
        (labelActLeft hA hB _ (WallLabel.isBimoduleOver_regular F)).hom ≫ 𝟙 _ =
        proj hA hB _ _ ≫ (tensorMap hA hB (𝟙 (labelBimod F.algebra)) (regularPairIso F).hom).hom ≫
          (labelMul hA hB F.algebra).hom
      rw [reassoc_of% proj_labelActLeft, proj_tensorMap_assoc, Bimod.id_hom', id_tensorHom,
        proj_labelMul]
      simp [regularPairIso, Bimod.regular])
    (by
      apply Bimod.hom_ext
      refine (cancel_epi (proj hA hB (pairBimod (Bimod.regular F.mon))
        (labelBimod F.algebra))).1 ?_
      change proj hA hB _ _ ≫
        (labelActRight hA hB _ (WallLabel.isBimoduleOver_regular F)).hom ≫ 𝟙 _ =
        proj hA hB _ _ ≫ (tensorMap hA hB (regularPairIso F).hom (𝟙 (labelBimod F.algebra))).hom ≫
          (labelMul hA hB F.algebra).hom
      rw [reassoc_of% proj_labelActRight, proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id,
        proj_labelMul]
      simp [regularPairIso, Bimod.regular])

variable {F G H K : WallLabel A B} [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Laws

variable {P P' : Bimod F.mon G.mon} {Q Q' : Bimod G.mon H.mon} {L : Bimod H.mon K.mon}
  (hP : WallLabel.isBimoduleOver F G P) (hP' : WallLabel.isBimoduleOver F G P')
  (hQ : WallLabel.isBimoduleOver G H Q) (hQ' : WallLabel.isBimoduleOver G H Q')
  (hL : WallLabel.isBimoduleOver H K L)

/-- The comparison is natural in the second line. -/
theorem whiskerLeft_labelComparison (f : Q ⟶ Q') :
    labelBimoduleMap hA hB (WallLabel.isBimoduleOver_tensor hP hQ)
        (WallLabel.isBimoduleOver_tensor hP hQ') (Bimod.whiskerLeft P f) =
      (labelComparison hA hB hP hQ).hom ≫
        Bimod.whiskerLeft (labelBimodule hA hB P hP) (labelBimoduleMap hA hB hQ hQ' f) ≫
          (labelComparison hA hB hP hQ').inv := by
  apply hom_ext_carrierMap
  refine (cancel_epi (Bimod.tensorπ P Q)).1 ?_
  refine (Bimod.tensorπ_whiskerLeft_hom P f).trans ?_
  change _ = Bimod.tensorπ P Q ≫ (carrierMap (labelComparison hA hB hP hQ).hom).hom ≫
    (carrierMap (Bimod.whiskerLeft (labelBimodule hA hB P hP)
      (labelBimoduleMap hA hB hQ hQ' f))).hom ≫
    (carrierMap (labelComparison hA hB hP hQ').inv).hom
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (tensorπ_labelComparison hA hB hP hQ)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (labelπ_whiskerLeft (labelBimodule hA hB P hP)
    (labelBimodule hA hB Q hQ) (labelBimoduleMap hA hB hQ hQ' f))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (congrArg (P.X ◁ f.hom ≫ ·) (labelπ_labelComparison_inv hA hB hP hQ')).symm

/-- The comparison is natural in the first line. -/
theorem whiskerRight_labelComparison (f : P ⟶ P') :
    labelBimoduleMap hA hB (WallLabel.isBimoduleOver_tensor hP hQ)
        (WallLabel.isBimoduleOver_tensor hP' hQ) (Bimod.whiskerRight f Q) =
      (labelComparison hA hB hP hQ).hom ≫
        Bimod.whiskerRight (labelBimoduleMap hA hB hP hP' f) (labelBimodule hA hB Q hQ) ≫
          (labelComparison hA hB hP' hQ).inv := by
  apply hom_ext_carrierMap
  refine (cancel_epi (Bimod.tensorπ P Q)).1 ?_
  refine (Bimod.tensorπ_whiskerRight_hom f Q).trans ?_
  change _ = Bimod.tensorπ P Q ≫ (carrierMap (labelComparison hA hB hP hQ).hom).hom ≫
    (carrierMap (Bimod.whiskerRight (labelBimoduleMap hA hB hP hP' f)
      (labelBimodule hA hB Q hQ))).hom ≫
    (carrierMap (labelComparison hA hB hP' hQ).inv).hom
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (tensorπ_labelComparison hA hB hP hQ)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (labelπ_whiskerRight (labelBimodule hA hB P hP)
    (labelBimodule hA hB Q hQ) (labelBimoduleMap hA hB hP hP' f))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (congrArg (f.hom ▷ Q.X ≫ ·) (labelπ_labelComparison_inv hA hB hP' hQ)).symm

/-- The comparison respects the associators. -/
theorem associator_labelComparison :
    labelBimoduleMap hA hB
        (WallLabel.isBimoduleOver_tensor (WallLabel.isBimoduleOver_tensor hP hQ) hL)
        (WallLabel.isBimoduleOver_tensor hP (WallLabel.isBimoduleOver_tensor hQ hL))
        (Bimod.associatorBimod P Q L).hom =
      (labelComparison hA hB (WallLabel.isBimoduleOver_tensor hP hQ) hL).hom ≫
        Bimod.whiskerRight (labelComparison hA hB hP hQ).hom (labelBimodule hA hB L hL) ≫
          (Bimod.associatorBimod (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)
            (labelBimodule hA hB L hL)).hom ≫
            Bimod.whiskerLeft (labelBimodule hA hB P hP) (labelComparison hA hB hQ hL).inv ≫
              (labelComparison hA hB hP (WallLabel.isBimoduleOver_tensor hQ hL)).inv := by
  apply hom_ext_carrierMap
  refine (cancel_epi (Bimod.tensorπ (P.tensorBimod Q) L)).1 ?_
  refine (cancel_epi (Bimod.tensorπ P Q ▷ L.X)).1 ?_
  refine (Bimod.tensorπ_tensorπ_associator_hom P Q L).trans ?_
  let a := labelBimodule hA hB P hP
  let b := labelBimodule hA hB Q hQ
  let c := labelBimodule hA hB L hL
  let c₁ := labelComparison hA hB hP hQ
  let c₂ := labelComparison hA hB hQ hL
  let hPQ := WallLabel.isBimoduleOver_tensor hP hQ
  let hQL := WallLabel.isBimoduleOver_tensor hQ hL
  change _ = Bimod.tensorπ P Q ▷ L.X ≫ Bimod.tensorπ (P.tensorBimod Q) L ≫
    (carrierMap (labelComparison hA hB hPQ hL).hom).hom ≫
    (carrierMap (Bimod.whiskerRight c₁.hom c)).hom ≫
    (carrierMap (Bimod.associatorBimod a b c).hom).hom ≫
    (carrierMap (Bimod.whiskerLeft a c₂.inv)).hom ≫
    (carrierMap (labelComparison hA hB hP hQL).inv).hom
  -- push the quotient morphisms through, one factor at a time
  refine Eq.trans ?_ (congrArg (Bimod.tensorπ P Q ▷ L.X ≫ ·) (((congrArg (· ≫ _)
    (tensorπ_labelComparison hA hB hPQ hL)).symm).trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg (Bimod.tensorπ P Q ▷ L.X ≫ ·) (((congrArg (· ≫ _)
    (labelπ_whiskerRight (labelBimodule hA hB (P.tensorBimod Q) hPQ) c c₁.hom)).symm).trans
      (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg (Bimod.tensorπ P Q ▷ L.X ≫ ·) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((comp_whiskerRight_assoc (Bimod.tensorπ P Q) (carrierMap c₁.hom).hom L.X _))
  refine Eq.trans ?_ (congrArg (fun t => t ▷ L.X ≫ _)
    (tensorπ_labelComparison hA hB hP hQ)).symm
  refine Eq.trans ?_ ((((congrArg (· ≫ _) (labelπ_associator a b c)).symm).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  refine congrArg ((α_ P.X Q.X L.X).hom ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (P.X ◁ productπ hA hB hQ hL ≫ ·) (((congrArg (· ≫ _)
    (labelπ_whiskerLeft a ((labelBimodule hA hB Q hQ).tensorBimod c) c₂.inv)).symm).trans
      (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg (P.X ◁ productπ hA hB hQ hL ≫ ·) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((MonoidalCategory.whiskerLeft_comp_assoc P.X (productπ hA hB hQ hL)
    (carrierMap c₂.inv).hom _))
  refine Eq.trans ?_ (congrArg (fun t => P.X ◁ t ≫ _)
    (labelπ_labelComparison_inv hA hB hQ hL)).symm
  exact (congrArg (P.X ◁ Bimod.tensorπ Q L ≫ ·) (labelπ_labelComparison_inv hA hB hP hQL)).symm

/-- The comparison respects the left unitors. -/
theorem leftUnitor_labelComparison :
    labelBimoduleMap hA hB
        (WallLabel.isBimoduleOver_tensor (WallLabel.isBimoduleOver_regular F) hP) hP
        (Bimod.leftUnitorBimod P).hom =
      (labelComparison hA hB (WallLabel.isBimoduleOver_regular F) hP).hom ≫
        Bimod.whiskerRight (labelRegularIso hA hB F).hom (labelBimodule hA hB P hP) ≫
          (Bimod.leftUnitorBimod (labelBimodule hA hB P hP)).hom := by
  apply hom_ext_carrierMap
  refine (cancel_epi (Bimod.tensorπ (Bimod.regular F.mon) P)).1 ?_
  refine (Bimod.tensorπ_leftUnitor_hom P).trans ?_
  change _ = Bimod.tensorπ (Bimod.regular F.mon) P ≫
    (carrierMap (labelComparison hA hB (WallLabel.isBimoduleOver_regular F) hP).hom).hom ≫
    (carrierMap (Bimod.whiskerRight (labelRegularIso hA hB F).hom
      (labelBimodule hA hB P hP))).hom ≫
    (carrierMap (Bimod.leftUnitorBimod (labelBimodule hA hB P hP)).hom).hom
  refine Eq.trans ?_ (((congrArg (· ≫ _) (tensorπ_labelComparison hA hB
    (WallLabel.isBimoduleOver_regular F) hP)).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (((congrArg (· ≫ _) (labelπ_whiskerRight _ (labelBimodule hA hB P hP)
    (labelRegularIso hA hB F).hom)).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (labelπ_leftUnitor _)).symm
  exact ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
    ((Category.id_comp _).trans (proj_labelActLeft hA hB P hP))).symm

/-- The comparison respects the right unitors. -/
theorem rightUnitor_labelComparison :
    labelBimoduleMap hA hB
        (WallLabel.isBimoduleOver_tensor hP (WallLabel.isBimoduleOver_regular G)) hP
        (Bimod.rightUnitorBimod P).hom =
      (labelComparison hA hB hP (WallLabel.isBimoduleOver_regular G)).hom ≫
        Bimod.whiskerLeft (labelBimodule hA hB P hP) (labelRegularIso hA hB G).hom ≫
          (Bimod.rightUnitorBimod (labelBimodule hA hB P hP)).hom := by
  apply hom_ext_carrierMap
  refine (cancel_epi (Bimod.tensorπ P (Bimod.regular G.mon))).1 ?_
  refine (Bimod.tensorπ_rightUnitor_hom P).trans ?_
  change _ = Bimod.tensorπ P (Bimod.regular G.mon) ≫
    (carrierMap (labelComparison hA hB hP (WallLabel.isBimoduleOver_regular G)).hom).hom ≫
    (carrierMap (Bimod.whiskerLeft (labelBimodule hA hB P hP)
      (labelRegularIso hA hB G).hom)).hom ≫
    (carrierMap (Bimod.rightUnitorBimod (labelBimodule hA hB P hP)).hom).hom
  refine Eq.trans ?_ (((congrArg (· ≫ _) (tensorπ_labelComparison hA hB hP
    (WallLabel.isBimoduleOver_regular G))).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (((congrArg (· ≫ _) (labelπ_whiskerLeft (labelBimodule hA hB P hP) _
    (labelRegularIso hA hB G).hom)).symm).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (labelπ_rightUnitor _)).symm
  exact ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
    ((Category.id_comp _).trans (proj_labelActRight hA hB P hP))).symm

end Laws

/-- Labels and their bimodules over `(A, B)`, as algebras and bimodules in the category of
bimodules over the pair. -/
noncomputable def labelAlgebras :
    Pseudofunctor (WallLabel A B) (AlgebraBicat (BimodulesOverPair hA hB)) where
  obj F := ⟨labelMon hA hB F⟩
  map P := labelBimodule hA hB P.obj P.property
  map₂ := fun {_ _ P Q} f => labelBimoduleMap hA hB P.property Q.property f.hom
  map₂_id _ := hom_ext_carrierMap rfl
  map₂_comp _ _ := hom_ext_carrierMap rfl
  mapId F := labelRegularIso hA hB F
  mapComp P Q := labelComparison hA hB P.property Q.property
  map₂_whisker_left := fun {_ _ _} P {Q Q'} f =>
    whiskerLeft_labelComparison hA hB P.property Q.property Q'.property f.hom
  map₂_whisker_right := fun {_ _ _ P P'} f Q =>
    whiskerRight_labelComparison hA hB P.property P'.property Q.property f.hom
  map₂_associator P Q L :=
    associator_labelComparison hA hB P.property Q.property L.property
  map₂_left_unitor P := leftUnitor_labelComparison hA hB P.property
  map₂_right_unitor P := rightUnitor_labelComparison hA hB P.property

/-- Between two labels it is an equivalence of categories. -/
theorem labelAlgebras_mapFunctor_isEquivalence (F G : WallLabel A B) :
    ((labelAlgebras hA hB).mapFunctor F G).IsEquivalence :=
  labelBimoduleFunctor_isEquivalence hA hB F G

end DefectTQFT.Walls
