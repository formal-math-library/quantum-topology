/-
Multiples under transposition and under faithful functors that keep them.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.AdjointComposite
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Horizontal
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.MultiplesTransport
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.SegalPair

/-!
# Multiples under transposition

Products with an endomorphism of the unit are respected by compositions with fixed 2-morphisms
and by whiskering, so transposition along an adjoint pair keeps them. Since products exist and
are unique, a full and faithful functor that keeps them reflects them.

* `HigherFusion.respectsComposition_isUnitMultiple`: products are respected.
* `HigherFusion.IsUnitMultiple.of_faithful`: they are reflected.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Abstract

universe v

variable {Y : NUpleSimplicialSpace.{v} 2} (hY : IsCompleteNFoldSegal Y) {p q r : Y.Obj}

/-- The two readings of composition as a functor agree. -/
theorem compFunctor_eq_compositionFunctor :
    compFunctor (n := 0) hY p q r = FusionFieldTheory.Core.compositionFunctor p q r hY := by
  delta compFunctor FusionFieldTheory.Core.compositionFunctor sidesEquivalence
    FusionFieldTheory.Core.witnessPair
  rfl

variable (R : ∀ {η θ : hoCat (Y.homSpace p r)}, (η ⟶ θ) → (η ⟶ θ) → Prop)

/-- Composition with a fixed arrow first, in two variables. -/
theorem compLeft_related (k : hoCat (Y.homSpace p q)) {η θ : hoCat (Y.homSpace q r)} (u u' : η ⟶ θ)
    (H : R ((FusionFieldTheory.Core.compositionFunctor p q r hY).map (Prod.mkHom (𝟙 k) u))
      ((FusionFieldTheory.Core.compositionFunctor p q r hY).map (Prod.mkHom (𝟙 k) u'))) :
    R ((compLeft (n := 0) hY r k).map u) ((compLeft (n := 0) hY r k).map u') := by
  change R ((Prod.sectR k _ ⋙ compFunctor (n := 0) hY p q r).map u)
    ((Prod.sectR k _ ⋙ compFunctor (n := 0) hY p q r).map u')
  rw [compFunctor_eq_compositionFunctor]
  exact H

/-- Composition with a fixed arrow last, in two variables. -/
theorem compRight_related (k : hoCat (Y.homSpace q r)) {η θ : hoCat (Y.homSpace p q)}
    (u u' : η ⟶ θ)
    (H : R ((FusionFieldTheory.Core.compositionFunctor p q r hY).map (Prod.mkHom u (𝟙 k)))
      ((FusionFieldTheory.Core.compositionFunctor p q r hY).map (Prod.mkHom u' (𝟙 k)))) :
    R ((compRight (n := 0) hY p k).map u) ((compRight (n := 0) hY p k).map u') := by
  change R ((Prod.sectL _ k ⋙ compFunctor (n := 0) hY p q r).map u)
    ((Prod.sectL _ k ⋙ compFunctor (n := 0) hY p q r).map u')
  rw [compFunctor_eq_compositionFunctor]
  exact H

variable {n : ℕ} {P A B D : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ D}
  {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj}

/-- Composition with a fixed first arrow takes related arrows to related ones when the third leg
takes pairs with equal firsts and related seconds to related arrows. -/
theorem arrowComp_map_related (h₀ : IsPairSpan α β) (τ : SpanPoint α β γ a b d)
    (τ' : SpanPoint α β γ a' b' d')
    (l : hoCat (A.homSpace a a'))
    (RB : ∀ {η θ : hoCat (B.homSpace b b')}, (η ⟶ θ) → (η ⟶ θ) → Prop)
    (RD : ∀ {η θ : hoCat (D.homSpace d d')}, (η ⟶ θ) → (η ⟶ θ) → Prop)
    (hB : ∀ {η θ η' θ' : hoCat (B.homSpace b b')} {u u' : η ⟶ θ} (ξ : η' ⟶ η) (χ : θ ⟶ θ'),
      RB u u' → RB (ξ ≫ u ≫ χ) (ξ ≫ u' ≫ χ))
    (h : ∀ {X Z : hoCat (P.homSpace τ.pt τ'.pt)} (w w' : X ⟶ Z),
      (hoCat.map (homSpaceMapOfEq α τ.fst_eq τ'.fst_eq)).map w =
          (hoCat.map (homSpaceMapOfEq α τ.fst_eq τ'.fst_eq)).map w' →
        RB ((hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq)).map w)
          ((hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq)).map w') →
        RD ((hoCat.map (homSpaceMapOfEq γ τ.third_eq τ'.third_eq)).map w)
          ((hoCat.map (homSpaceMapOfEq γ τ.third_eq τ'.third_eq)).map w'))
    {η θ : hoCat (B.homSpace b b')} (u u' : η ⟶ θ) (H : RB u u') :
    RD ((Prod.sectR l _ ⋙ arrowComp h₀ τ τ').map u)
      ((Prod.sectR l _ ⋙ arrowComp h₀ τ τ').map u') := by
  have := (isPairSpan_homSpaceMapOfEq h₀ τ.fst_eq τ'.fst_eq τ.snd_eq
    τ'.snd_eq).isEquivalence
  let F := Functor.prod' (hoCat.map (homSpaceMapOfEq α τ.fst_eq τ'.fst_eq))
    (hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq))
  let e := F.asEquivalence
  have hp : ∀ μ : η ⟶ θ, F.map (e.inverse.map (Prod.mkHom (𝟙 l) μ)) =
      e.counit.app _ ≫ Prod.mkHom (𝟙 l) μ ≫ e.counitInv.app _ :=
    fun μ => e.fun_inv_map _ _ _
  refine h (e.inverse.map (Prod.mkHom (𝟙 l) u)) (e.inverse.map (Prod.mkHom (𝟙 l) u'))
    ((congrArg Prod.fst (hp u)).trans (congrArg Prod.fst (hp u')).symm) ?_
  rw [show (hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq)).map
      (e.inverse.map (Prod.mkHom (𝟙 l) u)) = _ from congrArg Prod.snd (hp u),
    show (hoCat.map (homSpaceMapOfEq β τ.snd_eq τ'.snd_eq)).map
      (e.inverse.map (Prod.mkHom (𝟙 l) u')) = _ from congrArg Prod.snd (hp u')]
  exact hB _ _ H

/-- Whiskering in a composition given by three maps takes related arrows to related ones. -/
theorem whiskerFst_map_related (h₀ : IsPairSpan α β)
    (τ : (CompSpan.mk P α β γ h₀).Point a b d) (τ' : (CompSpan.mk P α β γ h₀).Point a' b' d')
    (l : hoCat (A.homSpace a a'))
    (RB : ∀ {η θ : hoCat (B.homSpace b b')}, (η ⟶ θ) → (η ⟶ θ) → Prop)
    (RD : ∀ {η θ : hoCat (D.homSpace d d')}, (η ⟶ θ) → (η ⟶ θ) → Prop)
    (hB : ∀ {η θ η' θ' : hoCat (B.homSpace b b')} {u u' : η ⟶ θ} (ξ : η' ⟶ η) (χ : θ ⟶ θ'),
      RB u u' → RB (ξ ≫ u ≫ χ) (ξ ≫ u' ≫ χ))
    (h : ∀ {t t' : P.Obj} (e₁ : objMap α t = a) (e₁' : objMap α t' = a') (e₂ : objMap β t = b)
      (e₂' : objMap β t' = b') (e₃ : objMap γ t = d) (e₃' : objMap γ t' = d')
      {X Z : hoCat (P.homSpace t t')} (w w' : X ⟶ Z),
      (hoCat.map (homSpaceMapOfEq α e₁ e₁')).map w =
          (hoCat.map (homSpaceMapOfEq α e₁ e₁')).map w' →
        RB ((hoCat.map (homSpaceMapOfEq β e₂ e₂')).map w)
          ((hoCat.map (homSpaceMapOfEq β e₂ e₂')).map w') →
        RD ((hoCat.map (homSpaceMapOfEq γ e₃ e₃')).map w)
          ((hoCat.map (homSpaceMapOfEq γ e₃ e₃')).map w'))
    {η θ : hoCat (B.homSpace b b')} (u u' : η ⟶ θ) (H : RB u u') :
    RD (((CompSpan.mk P α β γ h₀).whiskerFst τ τ' l).map u)
      (((CompSpan.mk P α β γ h₀).whiskerFst τ τ' l).map u') :=
  arrowComp_map_related h₀ τ τ' l RB RD hB
    (fun w w' => h τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq τ.third_eq τ'.third_eq w w') u u' H

/-- A relation respects composition when composition in two variables, and composition along
an object with one leg fixed, take related arrows to related ones. -/
theorem respectsComposition_of_related {m : ℕ} {X : NUpleSimplicialSpace.{v} (m + 3)}
    (hX : IsCompleteNFoldSegal X)
    (R : ∀ {x z : X.Obj} {f f' : (X.homSpace x z).Obj}
      {η θ : hoCat ((X.homSpace x z).homSpace f f')}, (η ⟶ θ) → (η ⟶ θ) → Prop)
    (hR : ∀ {x z : X.Obj} {f f' : (X.homSpace x z).Obj}
      {η θ η' θ' : hoCat ((X.homSpace x z).homSpace f f')} {r r' : η ⟶ θ} (ξ : η' ⟶ η)
      (χ : θ ⟶ θ'), R r r' → R (ξ ≫ r ≫ χ) (ξ ≫ r' ≫ χ))
    (hl : ∀ {x z : X.Obj} {f f' f₀ : (X.homSpace x z).Obj}
      (k : hoCat ((X.homSpace x z).homSpace f₀ f))
      {η θ : hoCat ((X.homSpace x z).homSpace f f')} (r r' : η ⟶ θ), R r r' →
      R ((compLeft (isCompleteNFoldSegal_homSpace hX x z) f' k).map r)
        ((compLeft (isCompleteNFoldSegal_homSpace hX x z) f' k).map r'))
    (hr : ∀ {x z : X.Obj} {f f' f₁ : (X.homSpace x z).Obj}
      (k : hoCat ((X.homSpace x z).homSpace f' f₁))
      {η θ : hoCat ((X.homSpace x z).homSpace f f')} (r r' : η ⟶ θ), R r r' →
      R ((compRight (isCompleteNFoldSegal_homSpace hX x z) f k).map r)
        ((compRight (isCompleteNFoldSegal_homSpace hX x z) f k).map r'))
    (h : ∀ {x z z' : X.Obj} {t t' : (X.compSpace x z z').Obj}
      {g g' : (X.homSpace x z).Obj} {f f' : (X.homSpace z z').Obj}
      {k k' : (X.homSpace x z').Obj}
      (e₁ : objMap (X.compFirst x z z') t = g) (e₁' : objMap (X.compFirst x z z') t' = g')
      (e₂ : objMap (X.compSecond x z z') t = f) (e₂' : objMap (X.compSecond x z z') t' = f')
      (e₃ : objMap (X.compComposite x z z') t = k) (e₃' : objMap (X.compComposite x z z') t' = k')
      {P Q : hoCat ((X.compSpace x z z').homSpace t t')} (w w' : P ⟶ Q),
      (hoCat.map (homSpaceMapOfEq (X.compFirst x z z') e₁ e₁')).map w =
          (hoCat.map (homSpaceMapOfEq (X.compFirst x z z') e₁ e₁')).map w' →
        R ((hoCat.map (homSpaceMapOfEq (X.compSecond x z z') e₂ e₂')).map w)
          ((hoCat.map (homSpaceMapOfEq (X.compSecond x z z') e₂ e₂')).map w') →
        R ((hoCat.map (homSpaceMapOfEq (X.compComposite x z z') e₃ e₃')).map w)
          ((hoCat.map (homSpaceMapOfEq (X.compComposite x z z') e₃ e₃')).map w')) :
    RespectsComposition hX R where
  left := hl
  right := hr
  whisker τ τ' l _ _ r r' H :=
    whiskerFst_map_related (n := m) _ τ τ' l (fun u u' => R u u') (fun u u' => R u u')
      (fun ξ χ K => hR ξ χ K) (fun e₁ e₁' e₂ e₂' e₃ e₃' _ _ w w' => h e₁ e₁' e₂ e₂' e₃ e₃' w w')
      r r' H

end Abstract

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)

include hC

/-- Compositions with fixed 2-morphisms and whiskering respect products. -/
theorem respectsComposition_isUnitMultiple :
    RespectsComposition (hC.2 (1 : ℕ)) (fun {_ _ _ _ _ _} r r' => IsUnitMultiple φ r r') := by
  refine respectsComposition_of_related (m := 0) (X := C.obj (1 : ℕ)) (hC.2 (1 : ℕ))
    (fun {_ _ _ _ _ _} r r' => IsUnitMultiple φ r r') ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ ξ χ K
    exact K.comp hC ξ χ
  · intro _ _ _ _ _ k _ _ r r' H
    dsimp only [Nat.reduceAdd] at k r r' H ⊢
    exact compLeft_related _ (fun u u' => IsUnitMultiple φ u u') k r r'
      (H.compositionFunctor_left hC (𝟙 k))
  · intro _ _ _ _ _ k _ _ r r' H
    dsimp only [Nat.reduceAdd] at k r r' H ⊢
    exact compRight_related _ (fun u u' => IsUnitMultiple φ u u') k r r'
      (H.compositionFunctor hC (𝟙 k))
  · intro _ _ _ t t' _ _ _ _ _ _ e₁ e₁' e₂ e₂' e₃ e₃' _ _ w w'
    dsimp only [Nat.reduceAdd] at t t' e₁ e₁' e₂ e₂' e₃ e₃' w w' ⊢
    intro h₁ h₂
    exact (isUnitMultiple_horizontal hC e₁ e₁' e₂ e₂' e₃ e₃' w w' φ).2 h₁ h₂

/-- A full and faithful functor that keeps products reflects them. -/
theorem IsUnitMultiple.of_faithful {x y x' y' : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {k k' : ((C.obj (1 : ℕ)).homSpace x' y').Obj}
    (F : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤
      hoCat (((C.obj (1 : ℕ)).homSpace x' y').homSpace k k')) [F.Faithful]
    (hF : ∀ {g h} (η θ : g ⟶ h), IsUnitMultiple φ η θ → IsUnitMultiple φ (F.map η) (F.map θ))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ (F.map η) (F.map θ)) : IsUnitMultiple φ η θ := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨θ', hθ'⟩ := exists_isUnitMultiple hC φ η
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero
        _ _).some ≪≫ i)
  rwa [← F.map_injective ((hF η θ' hθ').unique hC H)]

end HigherFusion

end
