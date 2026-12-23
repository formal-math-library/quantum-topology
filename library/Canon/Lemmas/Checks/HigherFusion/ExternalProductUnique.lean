/-
The product of two 1-morphisms in the Morita 3-category of finitely cocomplete categories is
determined up to an equivalence of bimodule categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.Lemmas.Checks.HigherFusion.DenseLineators
import Canon.Lemmas.Checks.HigherFusion.ProductUnique
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseBimoduleHom
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIsoRight
import Canon.Lemmas.TensorCat.Dual.ProductAction

/-!
# Uniqueness of the product of bimodule categories in `Alg₁(Cat_k)`

A product `P` of two bimodule categories `M` and `N` is presented by a functor `(m, n) ↦ m ⊠ n` with
the universal property of the Deligne–Kelly product, that commutes with the actions. The universal
property speaks of categories and right exact functors alone. It determines the two actions as well:
an equivalence that carries `m ⊠ n` to `m ⊠ n` is a bimodule functor.

* `Checks.isRexDense_of_isDeligneKellyProduct`: the objects `m ⊠ n` generate a Deligne–Kelly
  product.
* `Checks.BimodCatC.exists_bimodCatC_equivalence`: two products of the same bimodule categories are
  equivalent as bimodule categories.
-/

namespace Checks

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open FurtherTheorems.CentreMonoidality (leftLinearOverMop middle_of_isRexDense)

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

universe w v u

section Dense

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [HasFiniteColimits M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [HasFiniteColimits N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The functor `(m, n) ↦ m ⊠ n` of a Deligne–Kelly product is dense for right exact functors. -/
theorem isRexDense_of_isDeligneKellyProduct {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) : IsRexDense k T := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · have : HasFiniteBiproducts M := .of_hasFiniteCoproducts
    have : HasFiniteBiproducts N := .of_hasFiniteCoproducts
    obtain ⟨r, c, d, a, ha⟩ := exists_epi_of_isDeligneKellyProduct hT p
    refine ⟨(⨁ c, ⨁ d), ∑ i, T.map (biproduct.π c i ×ₘ biproduct.π d i) ≫ a i, ⟨fun f g h => ?_⟩⟩
    refine ha f g fun i => ?_
    have key : T.map (biproduct.ι c i ×ₘ biproduct.ι d i) ≫
        ∑ j, T.map (biproduct.π c j ×ₘ biproduct.π d j) ≫ a j = a i := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [← T.map_comp_assoc]
        simp
      · intro j _ hj
        have := (hT.rexBifunctor.1 (c i)).1
        have h₀ : T.map (𝟙 (c i) ×ₘ (0 : d i ⟶ d j)) = 0 :=
          ((Functor.curry.obj T).obj (c i)).map_zero _ _
        have h : ((0 : c i ⟶ c j) ×ₘ (0 : d i ⟶ d j)) = (𝟙 (c i) ×ₘ 0) ≫ (0 ×ₘ 𝟙 (d j)) := by
          simp
        rw [← T.map_comp_assoc, prod_comp, biproduct.ι_π_ne c hj.symm, biproduct.ι_π_ne d hj.symm,
          h, T.map_comp, h₀, Limits.zero_comp, Limits.zero_comp]
      · simp
    rw [← key, Category.assoc, h, Category.assoc]
  · obtain ⟨γ, hγ⟩ := TensorCatC.exists_natTrans hT hF hG (fun x => τ.app x)
      fun f => τ.naturality f
    exact ⟨γ, hγ⟩

end Dense

namespace BimodCatC

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : TensorCatC k} {M : BimodCatC k A₁ B₁}
  {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A} {TB : TensorCatC.Product B₁ B₂ B}
  {P P' : BimodCatC k A B}

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

section LinearOver

variable (E : BimodCatC.ExternalProduct M N TA TB P)

/-- The functor `(m, n) ↦ m ⊠ n` of a product of bimodule categories, as a functor of pairs. -/
abbrev pairing : M.carrier × N.carrier ⥤ P.carrier :=
  Functor.uncurry.obj E.functor

/-- The functor of pairs has the universal property of the Deligne–Kelly product. -/
theorem isDeligneKellyProduct_pairing :
    IsDeligneKellyProduct k (Functor.curry.obj (pairing E)) := by
  rw [Functor.curry_obj_uncurry_obj]
  exact E.isDeligneKellyProduct

/-- The functor `(m, n) ↦ m ⊠ n` commutes with the left actions. -/
def pairingLeftLinearOver : LeftLinearOver TB.functor (pairing E) where
  iso b x := E.leftIso b.1 b.2 x.1 x.2
  naturality_left f x := by
    have h := E.leftIso_naturality f.1 f.2 (𝟙 x.1) (𝟙 x.2)
    simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  naturality_right b _ _ g := by
    have h := E.leftIso_naturality (𝟙 b.1) (𝟙 b.2) g.1 g.2
    have h' : TB.functor.map (𝟙 b.1 ×ₘ 𝟙 b.2) = 𝟙 _ := TB.functor.map_id b
    rw [h'] at h
    simp only [MonoidalLeftAction.id_actionHom] at h
    exact (Category.assoc _ _ _).trans h
  associativity b b' x :=
    (E.leftIso_associativity b.1 b'.1 b.2 b'.2 x.1 x.2).symm.trans (Category.assoc _ _ _).symm
  unitality x := E.leftIso_unitality x.1 x.2

/-- The functor `(m, n) ↦ m ⊠ n` commutes with the right actions. -/
def pairingRightLinearOver : RightLinearOver TA.functor (pairing E) where
  iso x a := E.rightIso x.1 x.2 a.1 a.2
  naturality_left g a := by
    have h := E.rightIso_naturality g.1 g.2 (𝟙 a.1) (𝟙 a.2)
    have h' : TA.functor.map (𝟙 a.1 ×ₘ 𝟙 a.2) = 𝟙 _ := TA.functor.map_id a
    rw [h'] at h
    simp only [MonoidalRightAction.actionHom_id] at h
    exact (Category.assoc _ _ _).trans h
  naturality_right x _ _ f := by
    have h := E.rightIso_naturality (𝟙 x.1) (𝟙 x.2) f.1 f.2
    simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  associativity x a a' :=
    (E.rightIso_associativity x.1 x.2 a.1 a'.1 a.2 a'.2).symm.trans (Category.assoc _ _ _).symm
  unitality x := E.rightIso_unitality x.1 x.2

/-- The functor `(m, n) ↦ m ⊠ n` respects the middle associators. -/
theorem isBilinearOver_pairing :
    IsBilinearOver (pairingLeftLinearOver E) (pairingRightLinearOver E) := fun b x a =>
  (Category.assoc _ _ _).trans (E.middle b.1 b.2 x.1 x.2 a.1 a.2)

end LinearOver

variable (E : BimodCatC.ExternalProduct M N TA TB P) (E' : BimodCatC.ExternalProduct M N TA TB P')
  {e : P.carrier ⥤ P'.carrier} (he : IsRightExactLinear k e) (i : pairing E ⋙ e ≅ pairing E')

include he in
/-- A right exact functor that carries `m ⊠ n` to `m ⊠ n` commutes with the left actions. -/
theorem exists_leftLinear_of_pairs : ∃ _ : e.LeftLinear B.carrier, ∀ b x,
    e.map ((pairingLeftLinearOver E).iso b x).hom ≫ δₗ e (TB.functor.obj b) ((pairing E).obj x) =
      (((pairingLeftLinearOver E').ofNatIso i).iso b x).hom := by
  obtain ⟨γ, hγ⟩ := TensorCatC.exists_natIso₂ TB.isDeligneKellyProduct
    (isDeligneKellyProduct_pairing E)
    (F₁ := MonoidalLeftAction.curriedAction B.carrier P'.carrier ⋙
      (Functor.whiskeringLeft _ _ _).obj e)
    (F₂ := MonoidalLeftAction.curriedAction B.carrier P.carrier ⋙
      (Functor.whiskeringRight _ _ _).obj e)
    ⟨fun b => rexFunctors_comp k _ he (P'.leftAction_bilinear.1 b),
      fun p => P'.leftAction_bilinear.2 (e.obj p)⟩
    ⟨fun b => rexFunctors_comp k _ (P.leftAction_bilinear.1 b) he,
      fun p => rexFunctors_comp k _ (P.leftAction_bilinear.2 p) he⟩
    (generatorLineator (pairingLeftLinearOver E) ((pairingLeftLinearOver E').ofNatIso i))
    (fun f x => generatorLineator_natural_left _ _ f x)
    fun b _ _ g => generatorLineator_natural_right _ _ b g
  exact exists_leftLinear_of_generators
    (isRexDense_of_isDeligneKellyProduct TB.isDeligneKellyProduct)
    (isRexDense_of_isDeligneKellyProduct (isDeligneKellyProduct_pairing E)) P'.leftAction_bilinear
    he _ _ (fun b p => (γ.app b).app p) (fun f p => congrArg (fun t => t.app p)
      (γ.hom.naturality f)) (fun b _ _ g => (γ.hom.app b).naturality g) hγ

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction in
include he in
/-- A right exact functor that carries `m ⊠ n` to `m ⊠ n` commutes with the right actions. -/
theorem exists_rightLinear_of_pairs : ∃ _ : e.RightLinear A.carrier, ∀ x a,
    e.map ((pairingRightLinearOver E).iso x a).hom ≫ δᵣ e ((pairing E).obj x) (TA.functor.obj a) =
      (((pairingRightLinearOver E').ofNatIso i).iso x a).hom := by
  let l := leftLinearOverMop (pairingRightLinearOver E)
  let g := leftLinearOverMop ((pairingRightLinearOver E').ofNatIso i)
  obtain ⟨γ, hγ⟩ := TensorCatC.exists_natIso₂ TA.isDeligneKellyProduct
    (isDeligneKellyProduct_pairing E)
    (F₁ := MonoidalRightAction.curriedAction A.carrier P'.carrier ⋙
      (Functor.whiskeringLeft _ _ _).obj e)
    (F₂ := MonoidalRightAction.curriedAction A.carrier P.carrier ⋙
      (Functor.whiskeringRight _ _ _).obj e)
    ⟨fun b => rexFunctors_comp k _ he (P'.rightAction_bilinear.1 b),
      fun p => P'.rightAction_bilinear.2 (e.obj p)⟩
    ⟨fun b => rexFunctors_comp k _ (P.rightAction_bilinear.1 b) he,
      fun p => rexFunctors_comp k _ (P.rightAction_bilinear.2 p) he⟩
    (fun a x => generatorLineator l g (MonoidalOpposite.mop a) x)
    (fun f x => generatorLineator_natural_left l g f.mop x)
    fun a _ _ h => generatorLineator_natural_right l g (MonoidalOpposite.mop a) h
  exact exists_rightLinear_of_generators
    (isRexDense_of_isDeligneKellyProduct TA.isDeligneKellyProduct)
    (isRexDense_of_isDeligneKellyProduct (isDeligneKellyProduct_pairing E)) P'.rightAction_bilinear
    he _ _ (fun p a => (γ.app a).app p) (fun p _ _ f => congrArg (fun t => t.app p)
      (γ.hom.naturality f)) (fun g a => (γ.hom.app a).naturality g) fun x a => hγ a x

/-- **The product of two bimodule categories is unique**: two presentations of products of `M` and
`N` are related by a bimodule functor that is an equivalence and carries `m ⊠ n` to `m ⊠ n`,
compatibly with the actions. -/
theorem exists_bimodCatC_equivalence : ∃ (F : P ⟶ P') (i : pairing E ⋙ F.toFunctor ≅ pairing E'),
    F.toFunctor.IsEquivalence ∧
      (∀ (b₁ : B₁.carrier) (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier),
        F.toFunctor.map (E.leftIso b₁ b₂ m n).hom ≫
            δₗ F.toFunctor (TB.functor.obj (b₁, b₂)) ((E.functor.obj m).obj n) ≫
              TB.functor.obj (b₁, b₂) ⊴ₗ i.hom.app (m, n) =
          i.hom.app (b₁ ⊙ₗ m, b₂ ⊙ₗ n) ≫ (E'.leftIso b₁ b₂ m n).hom) ∧
      ∀ (m : M.carrier) (n : N.carrier) (a₁ : A₁.carrier) (a₂ : A₂.carrier),
        F.toFunctor.map (E.rightIso m n a₁ a₂).hom ≫
            δᵣ F.toFunctor ((E.functor.obj m).obj n) (TA.functor.obj (a₁, a₂)) ≫
              i.hom.app (m, n) ⊵ᵣ TA.functor.obj (a₁, a₂) =
          i.hom.app (m ⊙ᵣ a₁, n ⊙ᵣ a₂) ≫ (E'.rightIso m n a₁ a₂).hom := by
  obtain ⟨e, he, ⟨i⟩⟩ := TensorCatC.exists_equivalence_of_pairs (isDeligneKellyProduct_pairing E)
    (isDeligneKellyProduct_pairing E')
  obtain ⟨_, hL⟩ := exists_leftLinear_of_pairs E E' he i
  obtain ⟨_, hR⟩ := exists_rightLinear_of_pairs E E' he i
  refine ⟨{ toFunctor := e.functor
            isRightExactLinear := he
            middle := middle_of_isRexDense
              (isRexDense_of_isDeligneKellyProduct TB.isDeligneKellyProduct)
              (isRexDense_of_isDeligneKellyProduct TA.isDeligneKellyProduct)
              (isRexDense_of_isDeligneKellyProduct (isDeligneKellyProduct_pairing E))
              P.leftAction_bilinear P.rightAction_bilinear he (isBilinearOver_pairing E)
              ((isBilinearOver_pairing E').ofNatIso i) hL hR }, i, e.isEquivalence_functor,
    fun b₁ b₂ m n => ?_, fun m n a₁ a₂ => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hL (b₁, b₂) (m, n))).trans
      ((pairingLeftLinearOver E').ofNatIso_iso_hom_comp i (b₁, b₂) (m, n)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hR (m, n) (a₁, a₂))).trans
      ((pairingRightLinearOver E').ofNatIso_iso_hom_comp i (m, n) (a₁, a₂)))

end BimodCatC

end Checks
