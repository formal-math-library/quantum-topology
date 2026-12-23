/-
Two 1-morphisms have a product in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.Lemmas.SharedLemmasB.BimoduleCells.Proofs.CompactProducts
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.CategoryTheory.IndDiagram.Balanced
import Canon.Lemmas.Checks.HigherFusion.IndProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.LinearPairs
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Restrict
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndBimodule
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCompact
import Canon.Lemmas.Links3.Proofs.TensDuality.Linear
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# Existence of the product of bimodule categories in `Alg₁(Cat_k)`

The product of two bimodule categories is presented by a universal property. Products exist: the
compact objects of a product of the ind-completions are one.

* `Checks.BimodCatC.exists_bimodCatC_externalProduct`: any two bimodule categories have a product.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherFusion SharedLemmasB
open CategoryTheory.IndDiagram SharedLemmasB.IndCompletions Published3.Links.TensDuals

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

attribute [local instance] TensorCat.prodLeftAction TensorCat.prodRightAction
  TensorCat.prodBimoduleCategory

namespace Checks.BimodCatC

variable {k : Type u} [Field k] {A B : TensorCatC k}

/-- A bimodule category in its ind-completion. -/
abbrev indEmbed (M : BimodCatC k A B) : M.carrier ⥤ M.ind.carrier :=
  embed

/-- A bimodule category is acted on from both sides as in its ind-completion. -/
theorem isBilinearOver_indEmbed (M : BimodCatC k A B) :
    TensorCat.IsBilinearOver
      (show TensorCat.LeftLinearOver (TensorCatC.indEmbed B) (indEmbed M) from embedLeftLinear)
      (show TensorCat.RightLinearOver (TensorCatC.indEmbed A) (indEmbed M) from
        embedRightLinear) := fun b m a =>
  IndDiagram.hom_ext fun _ => congrArg Point.mk
    (show (TensorCat.BimoduleCategory.middleAssocIso b m a).hom ≫ 𝟙 _ ≫ b ⊴ₗ 𝟙 (m ⊙ᵣ a) =
      𝟙 _ ≫ 𝟙 (b ⊙ₗ m) ⊵ᵣ a ≫ (TensorCat.BimoduleCategory.middleAssocIso b m a).hom by simp)

/-- The compact objects of the ind-completion of a tensor category. -/
noncomputable def compactInd (A : TensorCatC k) : TensorCatC k :=
  compactTensor A.ind A.isTensor_ind

/-- A tensor category among the compact objects of its ind-completion. -/
noncomputable def compactEmbed (A : TensorCatC k) : A.carrier ⥤ (compactInd A).carrier :=
  (ObjectProperty.isFinitelyPresentable.{u} A.ind.carrier).lift (TensorCatC.indEmbed A)
    fun a => isIndCompletion_embed.isFinitelyPresentable_obj a

noncomputable instance monoidalCompactEmbed (A : TensorCatC k) : (compactEmbed A).Monoidal :=
  haveI := isMonoidal_isFinitelyPresentable A.isTensor_ind
  TensorCat.SubcategoryLift.monoidal _ (TensorCatC.indEmbed A) _

theorem isRightExactLinear_compactEmbed (A : TensorCatC k) :
    TensorCat.IsRightExactLinear k (compactEmbed A) := by
  have := A.isTensor_ind.1
  let ι : (compactInd A).carrier ⥤ A.ind.carrier := compactι A.ind.carrier
  have : ι.Full := inferInstanceAs (compactι A.ind.carrier).Full
  have : ι.Faithful := inferInstanceAs (compactι A.ind.carrier).Faithful
  have : ι.Additive := inferInstanceAs (compactι A.ind.carrier).Additive
  have : ι.Linear k := inferInstanceAs ((compactι A.ind.carrier).Linear k)
  have h : TensorCat.IsRightExactLinear k (compactEmbed A ⋙ ι) :=
    isRightExactLinear_embed k A.carrier
  exact isRightExactLinear_of_comp ι h

variable {P : PrTensor.BimodCatB B.ind A.ind} (hP : IsCompactBimod P)

/-- The compact objects of a bimodule category over two ind-completions, as a bimodule category over
the completed tensor categories. -/
noncomputable def compactPart : BimodCatC k A B :=
  BimodCatC.restrict (isRightExactLinear_compactEmbed B) (isRightExactLinear_compactEmbed A)
    (show BimodCatC k (compactInd A) (compactInd B) from
      compactBimod B.isTensor_ind A.isTensor_ind P hP)

variable {C D X : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} X] [MonoidalLeftAction C X] [MonoidalRightAction D X]
  {J : C ⥤ B.carrier} [J.Monoidal] {K : D ⥤ A.carrier} [K.Monoidal] {G : X ⥤ P.carrier}
  (hG : ∀ x, IsFinitelyPresentable.{u} (G.obj x))

/-- A functor with compact values, as a functor to the compact objects. -/
noncomputable def toCompactPart : X ⥤ (compactPart hP).carrier :=
  (ObjectProperty.isFinitelyPresentable.{u} P.carrier).lift G hG

/-- A functor with compact values that commutes with left actions does so as a functor to the
compact objects. -/
noncomputable def liftLeftLinear
    (l : TensorCat.LeftLinearOver (J ⋙ TensorCatC.indEmbed B) G) :
    TensorCat.LeftLinearOver J (toCompactPart hP hG) where
  iso c x := ObjectProperty.isoMk _ (l.iso c x)
  naturality_left f x := ObjectProperty.hom_ext _ (l.naturality_left f x)
  naturality_right c _ _ g := ObjectProperty.hom_ext _ (l.naturality_right c g)
  associativity c c' x := ObjectProperty.hom_ext _ (by
    have h := l.associativity c c' x
    rw [Functor.OplaxMonoidal.comp_δ, MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h
    exact h)
  unitality x := ObjectProperty.hom_ext _ (by
    have h := l.unitality x
    rw [Functor.OplaxMonoidal.comp_η, MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h
    exact h)

/-- A functor with compact values that commutes with right actions does so as a functor to the
compact objects. -/
noncomputable def liftRightLinear
    (r : TensorCat.RightLinearOver (K ⋙ TensorCatC.indEmbed A) G) :
    TensorCat.RightLinearOver K (toCompactPart hP hG) where
  iso x d := ObjectProperty.isoMk _ (r.iso x d)
  naturality_left g d := ObjectProperty.hom_ext _ (r.naturality_left g d)
  naturality_right x _ _ f := ObjectProperty.hom_ext _ (r.naturality_right x f)
  associativity x d d' := ObjectProperty.hom_ext _ (by
    have h := r.associativity x d d'
    rw [Functor.OplaxMonoidal.comp_δ, MonoidalRightAction.actionHomRight_comp, Category.assoc] at h
    exact h)
  unitality x := ObjectProperty.hom_ext _ (by
    have h := r.unitality x
    rw [Functor.OplaxMonoidal.comp_η, MonoidalRightAction.actionHomRight_comp, Category.assoc] at h
    exact h)

/-- Compatible structures stay compatible on the functor to the compact objects. -/
theorem isBilinearOver_lift [TensorCat.BimoduleCategory C D X]
    {l : TensorCat.LeftLinearOver (J ⋙ TensorCatC.indEmbed B) G}
    {r : TensorCat.RightLinearOver (K ⋙ TensorCatC.indEmbed A) G}
    (h : TensorCat.IsBilinearOver l r) :
    TensorCat.IsBilinearOver (liftLeftLinear hP hG l) (liftRightLinear hP hG r) := fun c x d =>
  ObjectProperty.hom_ext _ (h c x d)

/-- The ind-completion of a bimodule category is compactly generated as such. -/
theorem isCompactBimod_ind (M : BimodCatC k A B) : IsCompactBimod M.ind :=
  ⟨isLocallyFinitelyPresentable (M := M.carrier),
    fun _ _ => isFinitelyPresentable_map₂_obj
      (MonoidalLeftAction.curriedAction B.carrier M.carrier),
    fun _ _ hm hd => isFinitelyPresentable_map₂_obj
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip hm hd⟩

/-- **Any two 1-morphisms have a product** in the Morita 3-category of finitely cocomplete linear
categories, over any presentations of the products of the tensor categories that act. -/
theorem exists_bimodCatC_externalProduct {A₁ A₂ A B₁ B₂ B : TensorCatC k} (M : BimodCatC k A₁ B₁)
    (N : BimodCatC k A₂ B₂) (TA : TensorCatC.Product A₁ A₂ A) (TB : TensorCatC.Product B₁ B₂ B) :
    ∃ P : BimodCatC k A B, Nonempty (BimodCatC.ExternalProduct M N TA TB P) := by
  obtain ⟨P, ⟨T⟩⟩ := BraidedDualizability.exists_externalProduct M.ind N.ind
    (TensorCatC.indProduct TB) (TensorCatC.indProduct TA)
  have hP : IsCompactBimod P := isCompactBimod_of_externalProduct (hA₁ := B₁.isTensor_ind)
    (hA₂ := B₂.isTensor_ind) (hB₁ := A₁.isTensor_ind) (hB₂ := A₂.isTensor_ind)
    (isCompactBimod_ind M) (isCompactBimod_ind N) T
  let G := Functor.uncurry.obj T.functor
  have hG : PrTensor.IsDeligneKellyProduct k (Functor.curry.obj G) :=
    (Functor.curry_obj_uncurry_obj T.functor).symm ▸ T.isDeligneKellyProduct
  have := (isCompactBimod_ind M).1
  have := (isCompactBimod_ind N).1
  have := hP.1
  have := P.isLocallyPresentable
  have hc (x : M.carrier × N.carrier) :
      IsFinitelyPresentable.{u} (((indEmbed M).prod (indEmbed N) ⋙ G).obj x) :=
    (isLocallyFinitelyPresentable_and_preservesCompactPairs hG).2
      ⟨embed.obj x.1, isIndCompletion_embed.isFinitelyPresentable_obj x.1⟩
      ⟨embed.obj x.2, isIndCompletion_embed.isFinitelyPresentable_obj x.2⟩
  have : NatTrans.IsMonoidal (TensorCatC.indProductIso TA).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (TensorCatC.indProductIso TA).inv)
  have : NatTrans.IsMonoidal (TensorCatC.indProductIso TB).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (TensorCatC.indProductIso TB).inv)
  have Z := ((isBilinearOver_prod (isBilinearOver_indEmbed M) (isBilinearOver_indEmbed N)).comp
    (BraidedDualizability.TensDual.isBilinearOver_external T)).ofIso
      (TensorCatC.indProductIso TB).symm (TensorCatC.indProductIso TA).symm
  have h : TensorCat.IsDeligneKellyProduct k (Functor.curry.obj
      ((ObjectProperty.isFinitelyPresentable.{u} P.carrier).lift _ hc)) :=
    isDeligneKellyProduct_of_indCompletion isIndCompletion_embed
      (isRightExactLinear_embed k M.carrier) isIndCompletion_embed
      (isRightExactLinear_embed k N.carrier) Checks.CompactFunctors.isIndCompletion_ι
      ⟨inferInstance, inferInstance, inferInstance⟩ hG
      (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _) fun f =>
          (Category.comp_id _).trans ((congrArg (fun g => G.map (Prod.mkHom g (embed.map f)))
            ((indEmbed M).map_id m)).symm.trans (Category.id_comp _).symm)) fun f => by
        ext n
        exact (Category.comp_id _).trans ((congrArg (fun g => G.map (Prod.mkHom (embed.map f) g))
          ((indEmbed N).map_id n)).symm.trans (Category.id_comp _).symm))
  exact ⟨compactPart hP,
    ⟨HigherFusion.BimodCatC.externalProductOfLinearOver h (isBilinearOver_lift hP hc Z)⟩⟩

end Checks.BimodCatC
