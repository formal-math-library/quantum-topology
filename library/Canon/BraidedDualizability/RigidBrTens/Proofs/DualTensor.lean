/-
Module functors as relative products, over cp-rigid tensor categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.BraidedDualizability.BalancedEvaluation
import Canon.Lemmas.BraidedDualizability.CpGenerators
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Product
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Yoneda
import Canon.BraidedDualizability.RigidBrTens.Proofs.ModuleFunctors
import Canon.BraidedDualizability.RigidBrTens.Proofs.TensorEvaluation

/-!
# Module functors as a relative product, over a cp-rigid tensor category

Let `C` be a cp-rigid tensor category and `M`, `L` left module categories. Tensoring the module
functors from `M` to `C` with the objects of `L` exhibits the module functors from `M` to `L` as
the balanced Deligne–Kelly product.

* `BraidedDualizability.tensorFreeIso`: the tensor of a free module functor with an object is free.
* `BraidedDualizability.isBalancedDeligneKellyProduct_tensor_of_generators`: the tensor is the
  balanced product as soon as the tensors of compact projective generators are compact projective
  generators.
* `BraidedDualizability.isBalancedDeligneKellyProduct_tensor`: so it is, when `M` and `L` have
  enough compact projectives.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.3.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace BraidedDualizability

universe u

open Canon Canon.CocontinuousModuleFunctor

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [HasColimitsOfSize.{u, u} C]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight C c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C c : C ⥤ C)]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [HasColimitsOfSize.{u, u} L]
  [IsBilinearAction k C C] [IsBilinearAction k C L]
  [LocallySmall.{u} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{u} (CocontinuousModuleFunctor k C M L)]
  (hL : ∀ l : L, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))

section

variable (hLl : ∀ c : C, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))

include hL hLl in
/-- Tensoring exhibits the module functors into `L` as the balanced product of the module
functors into `C` with `L`, as soon as the tensors of compact projective generators of both
factors are compact projective generators of the module functors into `L`. -/
theorem isBalancedDeligneKellyProduct_tensor_of_generators
    [IsLocallyPresentable.{u} L]
    [IsLocallyPresentable.{u} (ShrinkHoms (CocontinuousModuleFunctor k C M C))]
    [IsLocallyPresentable.{u} (ShrinkHoms (CocontinuousModuleFunctor k C M L))]
    (hC : PrTensor.IsCpRigid k C) {ι κ : Type u}
    (X : ι → ShrinkHoms (CocontinuousModuleFunctor k C M C))
    (hX : ∀ i, PrTensor.IsCompactProjective k (X i))
    (hXgen : (ObjectProperty.ofObj X).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (d : κ → L) (hd : ∀ j, PrTensor.IsCompactProjective k (d j))
    (hdgen : (ObjectProperty.ofObj d).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hcp : ∀ i j, PrTensor.IsCompactProjective k (((tensorShrink hL).obj (X i)).obj (d j)))
    (hgen : (ObjectProperty.ofObj fun p : ι × κ =>
      ((tensorShrink (M := M) hL).obj (X p.1)).obj (d p.2)).colimitsClosure
        (fun J : Cat.{u, u} => (J : Type u)) = ⊤) :
    (tensorBalanced (M := M) hL hLl).IsBalancedDeligneKellyProduct := by
  let N := ShrinkHoms (CocontinuousModuleFunctor k C M C)
  let F := ShrinkHoms (CocontinuousModuleFunctor k C M L)
  have hr : ∀ c : C, Canon.IsCocontinuousLinear k (MonoidalRightAction.actionRight N c) := fun c =>
    ⟨(isRightExactLinear_postcomp_right c).additive, (isRightExactLinear_postcomp_right c).linear,
      preservesColimits_postcomp_right c⟩
  have hl : ∀ Y : N, Canon.IsCocontinuousLinear k (MonoidalRightAction.actionLeft C Y) := fun Y =>
    ⟨(isRightExactLinear_postcomp_left Y).additive, (isRightExactLinear_postcomp_left Y).linear,
      preservesColimits_postcomp_left Y⟩
  have := fun c => (hr c).preservesColimits
  have := fun Y => (hl Y).preservesColimits
  have := fun c => (hLl c).preservesColimits
  have := fun l => (hL l).preservesColimits
  have := hC.toIsPrTensor.locallyPresentable
  have := hC.toIsPrTensor.preservesColimits_tensorLeft
  have := hC.toIsPrTensor.preservesColimits_tensorRight
  obtain ⟨P, _, _, _, _, T, hT, hT'⟩ := exists_isBalancedDeligneKellyProduct k C N L
  have hF : HasColimitsOfSize.{u, u} F := PrTensorLemmas.hasColimits_of_isLocallyPresentable
    inferInstance
  have hB := isCocontinuousBilinear_tensorShrink (M := M) hL hLl
  let Φ := BalancedFunctor.cocontinuousPostcomp hT.isCocontinuousBilinear F
  have := hT' F
  let K := Φ.objPreimage ⟨tensorBalanced hL hLl, hB⟩
  let e : T.postcompObj (BalancedFunctor.rightExactOfCocontinuous K) ≅ tensorBalanced hL hLl :=
    (ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso ⟨tensorBalanced hL hLl, hB⟩)
  let e₀ (Y : N) (n : L) : K.obj.obj ((T.toFunctor.obj Y).obj n) ≅
      ((tensorBalanced hL hLl).toFunctor.obj Y).obj n :=
    { hom := (e.hom.toNatTrans.app Y).app n
      inv := (e.inv.toNatTrans.app Y).app n
      hom_inv_id := congrArg (fun t => (t.toNatTrans.app Y).app n) e.hom_inv_id
      inv_hom_id := congrArg (fun t => (t.toNatTrans.app Y).app n) e.inv_hom_id }
  -- in this library
  let B := TensorCat.BalancedFunctor.ofOther T
  have hB' := isRelativeDeligneKellyProduct_ofOther hT
  have hN' : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C N) :=
    ⟨fun c => isCocontinuousLinear_iff.2 (hr c), fun Y => isCocontinuousLinear_iff.2 (hl Y)⟩
  have hL' : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C L) :=
    ⟨fun c => isCocontinuousLinear_iff.2 (hLl c), fun l => isCocontinuousLinear_iff.2 (hL l)⟩
  obtain ⟨ι₀, G, hG, hGgen⟩ := hC.hasEnoughCompactProjectives.2
  have hr₀ := fun i => (hC.hasRightDual_of_isCompactProjective (G i) (hG i))
  have hl₀ := fun i => (hC.hasLeftDual_of_isCompactProjective (G i) (hG i))
  have hPcp : ∀ i j, PrTensor.IsCompactProjective k ((B.functor.obj (X i)).obj (d j)) := fun i j =>
    PrTensorLemmas.isCompactProjective_balanced_obj k hC.toIsPrTensor inferInstance hL' hN' hB'
      G hG hGgen hr₀ hl₀ (hX i) (hd j)
  have hPgen := PrTensorLemmas.colimitsClosure_balanced_eq_top k hB' X d hXgen hdgen hPcp
  have hKcp : ∀ p : ι × κ, PrTensor.IsCompactProjective k
      (K.obj.obj ((T.toFunctor.obj (X p.1)).obj (d p.2))) := fun p =>
    PrTensorLemmas.preservesColimits_linearCoyoneda_of_iso k (e₀ _ _).symm (hcp p.1 p.2)
  have hKgen : (ObjectProperty.ofObj fun p : ι × κ =>
      K.obj.obj ((T.toFunctor.obj (X p.1)).obj (d p.2))).colimitsClosure
        (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
    refine top_unique (hgen.ge.trans (ObjectProperty.colimitsClosure_le fun x hx => ?_))
    obtain ⟨p⟩ := hx
    exact ObjectProperty.prop_of_iso _ (e₀ (X p.1) (d p.2)) (ObjectProperty.colimitsClosure.of_mem _
      (ObjectProperty.ofObj_apply
        (fun p : ι × κ => K.obj.obj ((T.toFunctor.obj (X p.1)).obj (d p.2))) p))
  have hbij : ∀ p q : ι × κ, Function.Bijective (K.obj.map :
      ((T.toFunctor.obj (X p.1)).obj (d p.2) ⟶ (T.toFunctor.obj (X q.1)).obj (d q.2)) → _) := by
    intro p q
    obtain ⟨R, adj, hR, hθ⟩ := PrTensorLemmas.exists_internalHom k hC.toIsPrTensor inferInstance
      hL' G hG hGgen hr₀ hl₀ (hd p.2)
    have := hθ
    have hb := bijective_balancedEvaluation hB' hN' (hX p.1) (hPcp p.1 p.2) adj hR (X q.1) (d q.2)
    refine (Function.Bijective.of_comp_iff _ hb).1 ?_
    have ht := bijective_tensorEvaluation (M := M) hL hLl adj (X p.1) (X q.1) (d q.2)
    have heq : ∀ v, K.obj.map ((PrTensorLemmas.balancedEvaluation (c := X p.1)
        hB'.isCocontinuousBilinear adj (X q.1) (d q.2)).hom v) ≫ (e₀ _ _).hom =
          (e₀ (X p.1) (d p.2)).hom ≫ tensorEvaluation hL hLl adj (X p.1) (X q.1) (d q.2) v := by
      intro v
      have h1 := congr_app (e.hom.toNatTrans.naturality v) (d p.2)
      have h2 := e.hom.comm (X q.1) (R.obj (d q.2)) (d p.2)
      have h3 := (e.hom.toNatTrans.app (X q.1)).naturality (PrTensorLemmas.actionEval adj (d q.2))
      change K.obj.map ((T.toFunctor.map v).app (d p.2) ≫ (T.balance _ _ _).hom ≫
        (T.toFunctor.obj (X q.1)).map (PrTensorLemmas.actionEval adj (d q.2))) ≫ _ =
          (e.hom.toNatTrans.app (X p.1)).app (d p.2) ≫ ((tensorShrink hL).map v).app (d p.2) ≫
            (tensorBalance hL _ _ _).hom ≫ _
      have chain : ∀ {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F} {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃}
          {g₁ : b₀ ⟶ b₁} {g₂ : b₁ ⟶ b₂} {g₃ : b₂ ⟶ b₃} {i₀ : a₀ ⟶ b₀} {i₁ : a₁ ⟶ b₁}
          {i₂ : a₂ ⟶ b₂} {i₃ : a₃ ⟶ b₃}, f₁ ≫ i₁ = i₀ ≫ g₁ → f₂ ≫ i₂ = i₁ ≫ g₂ →
          f₃ ≫ i₃ = i₂ ≫ g₃ → (f₁ ≫ f₂ ≫ f₃) ≫ i₃ = i₀ ≫ g₁ ≫ g₂ ≫ g₃ :=
        fun p q r => by rw [Category.assoc, Category.assoc, r, reassoc_of% q, reassoc_of% p]
      rw [Functor.map_comp, Functor.map_comp]
      exact chain h1 h2 h3
    have hepi : ∀ Y n, IsIso (e₀ Y n).hom := fun Y n => (e₀ Y n).isIso_hom
    constructor
    · intro v w hvw
      apply ht.1
      rw [← cancel_epi (e₀ (X p.1) (d p.2)).hom]
      exact (heq v).symm.trans ((congrArg (· ≫ _) hvw).trans (heq w))
    · intro f
      obtain ⟨v, hv⟩ := ht.2 ((e₀ _ _).inv ≫ f ≫ (e₀ _ _).hom)
      exact ⟨v, (cancel_mono (e₀ (X q.1) (d q.2)).hom).1
        ((heq v).trans ((congrArg (_ ≫ ·) hv).trans (Iso.hom_inv_id_assoc _ _)))⟩
  have : K.obj.IsEquivalence := isEquivalence_of_generators k K.obj
    (isCocontinuousLinear_iff.2 K.property) _ hPgen (fun p => hPcp p.1 p.2) hKcp hKgen hbij
  exact (hT.postcompObj K).of_iso e hB

end

omit [HasColimitsOfSize.{u, u} C]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C c : C ⥤ C)]
  [HasColimitsOfSize.{u, u} L] [IsBilinearAction k C C] [IsBilinearAction k C L] in
/-- The tensor of the free module functor on `x : C` with `l : L` is the free module functor on
`x ⊙ l`. -/
noncomputable def tensorFreeIso {g : M} {U : M ⥤ C}
    (adj : MonoidalLeftAction.actionRight C g ⊣ U) [∀ c m, IsIso (InternalEnd.tau adj c m)]
    (hU : Canon.IsCocontinuousLinear k U)
    (hCr : ∀ x : C, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ C))
    (x : C) (l : L) :
    ((tensorShrink hL).obj ((ShrinkHoms.equivalence _).functor.obj (free adj hU hCr x))).obj l ≅
      (ShrinkHoms.equivalence _).functor.obj (free adj hU hL (x ⊙ₗ l)) :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).mapIso (isoMk
    (F := comp (free adj hU hCr x) (actObj hL l)) (G := free adj hU hL (x ⊙ₗ l))
    (NatIso.ofComponents (fun m => αₗ (U.obj m) x l) fun {m m'} f => by
      change (U.map f ▷ x) ⊵ₗ l ≫ _ = _ ≫ U.map f ⊵ₗ (x ⊙ₗ l)
      simp)
    fun c m => tensorBalance_comm (homObj adj hU) x l c m)

include hL in
/-- Over a cp-rigid tensor category, when `M` and `L` have enough compact projectives, tensoring
exhibits the module functors from `M` to `L` as the balanced product of those from `M` to `C`
with `L`. -/
theorem isBalancedDeligneKellyProduct_tensor (hC : PrTensor.IsCpRigid k C)
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} L]
    [IsLocallyPresentable.{u} (ShrinkHoms (CocontinuousModuleFunctor k C M C))]
    [IsLocallyPresentable.{u} (ShrinkHoms (CocontinuousModuleFunctor k C M L))]
    (hMr : ∀ m : M, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))
    (hMl : ∀ c : C, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
    (hM : PrTensor.HasEnoughCompactProjectives k M)
    (hLl : ∀ c : C, Canon.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))
    (hLcp : PrTensor.HasEnoughCompactProjectives k L) :
    (tensorBalanced (M := M) hL hLl).IsBalancedDeligneKellyProduct := by
  have := fun c => (hLl c).preservesColimits
  obtain ⟨_, ι, G, hG, hgen⟩ := hM
  obtain ⟨_, κ, H, hH, hHgen⟩ := hLcp
  obtain ⟨_, ι₀, A, hA, hAgen⟩ := hC.hasEnoughCompactProjectives
  choose U adj hU htau using fun i => exists_internalHom hC hMr hMl (hG i)
  have hCr : ∀ x : C, Canon.IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight C x : C ⥤ C) := fun x =>
    { additive := ⟨fun {_ _} {f f'} => MonoidalPreadditive.add_whiskerRight f f'⟩
      linear := ⟨fun f r => MonoidalLinear.smul_whiskerRight r f x⟩
      preservesColimits := hC.toIsPrTensor.preservesColimits_tensorRight x }
  let X : ι × ι₀ → ShrinkHoms (CocontinuousModuleFunctor k C M C) := fun p =>
    (ShrinkHoms.equivalence _).functor.obj (free (adj p.1) (hU p.1) hCr (A p.2))
  have hL' : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C L) :=
    ⟨fun c => isCocontinuousLinear_iff.2 (hLl c), fun l => isCocontinuousLinear_iff.2 (hL l)⟩
  let H' : ι₀ × κ → L := fun p => A p.1 ⊙ₗ H p.2
  have hH' : ∀ p, PrTensor.IsCompactProjective k (H' p) := fun p =>
    have := (hC.hasLeftDual_of_isCompactProjective _ (hA p.1)).some
    PrTensorLemmas.isCompactProjective_actionObj k hL' _ (hH p.2)
  have hH'gen : (ObjectProperty.ofObj H').colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ :=
    top_unique fun l _ => ObjectProperty.prop_of_iso _ (λₗ l)
      (PrTensorLemmas.colimitsClosure_bifunctor (MonoidalLeftAction.curriedAction C L)
        (fun c => (hLl c).preservesColimits) (fun l => (hL l).preservesColimits) A H hAgen hHgen
        (𝟙_ C) l)
  have hFgen := colimitsClosure_free_eq_top (k := k) hL hgen hH' hH'gen adj hU
  refine isBalancedDeligneKellyProduct_tensor_of_generators hL hLl hC X
    (fun p => isCompactProjective_free (adj p.1) (hU p.1) hCr (hA p.2))
    (colimitsClosure_free_eq_top (k := k) hCr hgen hA hAgen adj hU) H hH hHgen
    (fun p j => PrTensorLemmas.preservesColimits_linearCoyoneda_of_iso k
      (tensorFreeIso hL (adj p.1) (hU p.1) hCr (A p.2) (H j)).symm
      (isCompactProjective_free (adj p.1) (hU p.1) hL (hH' (p.2, j)))) ?_
  refine top_unique (hFgen.ge.trans (ObjectProperty.colimitsClosure_le fun x hx => ?_))
  obtain ⟨⟨i, a, j⟩⟩ := hx
  exact ObjectProperty.prop_of_iso _ (tensorFreeIso hL (adj i) (hU i) hCr (A a) (H j))
    (ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply
      (fun p : (ι × ι₀) × κ => ((tensorShrink hL).obj (X p.1)).obj (H p.2)) ((i, a), j)))

end BraidedDualizability
