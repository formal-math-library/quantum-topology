/-
Transpositions take products to products.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Horizontal
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Arrows
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose

/-!
# Transposition takes products to products

Products with an endomorphism of the unit are kept by the whiskerings and compositions with fixed
cells that make up transposition, and by the inverse of an equivalence that keeps them.

* `HigherFusion.IsUnitMultiple.whiskerFst_swap`, `IsUnitMultiple.compLeft`,
  `IsUnitMultiple.compRight`: the parts.
* `HigherFusion.IsUnitMultiple.inv_map`: inverses.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

/-- A relation that a composition keeps on pairs is kept with one variable fixed. -/
theorem rel_map_pair {W A B D : Type*} [Category W] [Category A] [Category B] [Category D]
    (α : W ⥤ A) (β : W ⥤ B) (γ : W ⥤ D) [(α.prod' β).IsEquivalence] {Φ : A × B ⥤ D}
    (e : α.prod' β ⋙ Φ ≅ γ) (RB : ∀ ⦃b b' : B⦄, (b ⟶ b') → (b ⟶ b') → Prop)
    (RD : ∀ ⦃d d' : D⦄, (d ⟶ d') → (d ⟶ d') → Prop)
    (hB : ∀ {b b' c c' : B} {η θ : b ⟶ b'} (ξ : c ⟶ b) (χ : b' ⟶ c'),
      RB η θ → RB (ξ ≫ η ≫ χ) (ξ ≫ θ ≫ χ))
    (hD : ∀ {d d' c c' : D} {η θ : d ⟶ d'} (ξ : c ⟶ d) (χ : d' ⟶ c'),
      RD η θ → RD (ξ ≫ η ≫ χ) (ξ ≫ θ ≫ χ))
    (h : ∀ {P Q : W} (w w' : P ⟶ Q), α.map w = α.map w' → RB (β.map w) (β.map w') →
      RD (γ.map w) (γ.map w'))
    (a : A) {b b' : B} {η θ : b ⟶ b'} (H : RB η θ) :
    RD (Φ.map (Prod.mkHom (𝟙 a) η)) (Φ.map (Prod.mkHom (𝟙 a) θ)) := by
  let F := α.prod' β
  let i := F.objObjPreimageIso (a, b)
  let j := F.objObjPreimageIso (a, b')
  obtain ⟨t, ht⟩ := F.map_surjective (i.hom ≫ Prod.mkHom (𝟙 a) η ≫ j.inv)
  obtain ⟨t', ht'⟩ := F.map_surjective (i.hom ≫ Prod.mkHom (𝟙 a) θ ≫ j.inv)
  have h₀ : α.map t = α.map t' := (congrArg Prod.fst ht).trans (congrArg Prod.fst ht').symm
  have h₁ := h t t' h₀ (by
    rw [show β.map t = _ from congrArg Prod.snd ht, show β.map t' = _ from congrArg Prod.snd ht']
    exact hB _ _ H)
  have key : ∀ {v : b ⟶ b'} {s}, F.map s = i.hom ≫ Prod.mkHom (𝟙 a) v ≫ j.inv →
      Φ.map (Prod.mkHom (𝟙 a) v) =
        (Φ.map i.inv ≫ e.hom.app _) ≫ γ.map s ≫ (e.inv.app _ ≫ Φ.map j.hom) := by
    intro v s hs
    have n := e.hom.naturality s
    simp only [Functor.comp_map] at n
    rw [Category.assoc, reassoc_of% n.symm, Iso.hom_inv_id_app_assoc, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (by
      rw [show (α.prod' β).map s = _ from hs]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc])
  rw [key ht, key ht']
  exact hD _ _ h₁

/-- A relation that a composition keeps on pairs is kept with the other variable fixed. -/
theorem rel_map_pair_swap {W A B D : Type*} [Category W] [Category A] [Category B] [Category D]
    (α : W ⥤ A) (β : W ⥤ B) (γ : W ⥤ D) [(α.prod' β).IsEquivalence] {Φ : A × B ⥤ D}
    (e : α.prod' β ⋙ Φ ≅ γ) (RA : ∀ ⦃a a' : A⦄, (a ⟶ a') → (a ⟶ a') → Prop)
    (RD : ∀ ⦃d d' : D⦄, (d ⟶ d') → (d ⟶ d') → Prop)
    (hA : ∀ {a a' c c' : A} {η θ : a ⟶ a'} (ξ : c ⟶ a) (χ : a' ⟶ c'),
      RA η θ → RA (ξ ≫ η ≫ χ) (ξ ≫ θ ≫ χ))
    (hD : ∀ {d d' c c' : D} {η θ : d ⟶ d'} (ξ : c ⟶ d) (χ : d' ⟶ c'),
      RD η θ → RD (ξ ≫ η ≫ χ) (ξ ≫ θ ≫ χ))
    (h : ∀ {P Q : W} (w w' : P ⟶ Q), β.map w = β.map w' → RA (α.map w) (α.map w') →
      RD (γ.map w) (γ.map w'))
    (b : B) {a a' : A} {η θ : a ⟶ a'} (H : RA η θ) :
    RD (Φ.map (Prod.mkHom η (𝟙 b))) (Φ.map (Prod.mkHom θ (𝟙 b))) := by
  let S := CategoryTheory.Prod.swap B A
  let ι : β.prod' α ⋙ S ≅ α.prod' β := NatIso.ofComponents (fun _ => Iso.refl _)
    fun f => (Category.comp_id _).trans (Category.id_comp _).symm
  have : (β.prod' α).IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (β.prod' α) S
      (CategoryTheory.Prod.braiding B A).isEquivalence_functor
      (@Functor.isEquivalence_of_iso _ _ _ _ _ _ ι.symm inferInstance)
  exact rel_map_pair β α γ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ι Φ ≪≫ e)
    RA RD hA hD h b H

section Whiskering

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {x y z : (C.obj (1 : ℕ)).Obj} {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
  {φ : a ⟶ a}

include hC

/-- Composition along witnesses with the second side fixed takes products to products. -/
theorem IsUnitMultiple.spanComp_horizontal_swap {W W' : ((C.obj (1 : ℕ)).compSpace x y z).Obj}
    {k k' : ((C.obj (1 : ℕ)).homSpace y z).Obj} {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {m m' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (hf : objMap ((C.obj (1 : ℕ)).compSecond x y z) W = k)
    (hf' : objMap ((C.obj (1 : ℕ)).compSecond x y z) W' = k')
    (hg : objMap ((C.obj (1 : ℕ)).compFirst x y z) W = l)
    (hg' : objMap ((C.obj (1 : ℕ)).compFirst x y z) W' = l')
    (hm : objMap ((C.obj (1 : ℕ)).compComposite x y z) W = m)
    (hm' : objMap ((C.obj (1 : ℕ)).compComposite x y z) W' = m')
    (hp : IsPairSpan (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hf hf')
      (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hg hg'))
    (j : hoCat (((C.obj (1 : ℕ)).homSpace y z).homSpace k k'))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace l l')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ
      ((spanComp hp (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hm hm')).map
        (Prod.mkHom (𝟙 j) η))
      ((spanComp hp (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hm hm')).map
        (Prod.mkHom (𝟙 j) θ)) := by
  have := hp.isEquivalence
  refine rel_map_pair (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hf hf'))
    (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hg hg'))
    (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hm hm'))
    (spanCompIso hp _) (fun _ _ η θ => IsUnitMultiple φ η θ) (fun _ _ η θ => IsUnitMultiple φ η θ)
    (fun ξ χ H => H.comp hC ξ χ) (fun ξ χ H => H.comp hC ξ χ) (fun w w' => ?_) j H
  exact (isUnitMultiple_horizontal hC hg hg' hf hf' hm hm' w w' φ).1

/-- Composition of cells along composable pairs, with the second side fixed, takes products to
products. -/
theorem IsUnitMultiple.arrowComp_fst {k k' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {m m' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (hs : IsPairSpan ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z))
    (τ : SpanPoint ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z)
      ((C.obj (1 : ℕ)).compComposite x y z) k l m)
    (τ' : SpanPoint ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z)
      ((C.obj (1 : ℕ)).compComposite x y z) k' l' m')
    (j : hoCat (((C.obj (1 : ℕ)).homSpace y z).homSpace k k'))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace l l')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((arrowComp hs τ τ').map (Prod.mkHom (𝟙 j) η))
      ((arrowComp hs τ τ').map (Prod.mkHom (𝟙 j) θ)) := by
  unfold arrowComp
  have key := IsUnitMultiple.spanComp_horizontal_swap hC τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq
    τ.third_eq τ'.third_eq (isPairSpan_homSpaceMapOfEq hs τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq) j H
  dsimp only [Nat.reduceAdd] at key ⊢
  exact key

/-- Whiskering along witnesses by a fixed cell on the second side takes products to products. -/
theorem IsUnitMultiple.whiskerFst_swap_mk
    (hs : IsPairSpan ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z))
    {k k' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {m m' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (τ : (CompSpan.mk (n := 0) ((C.obj (1 : ℕ)).compSpace x y z)
      ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z)
      ((C.obj (1 : ℕ)).compComposite x y z) hs).Point k l m)
    (τ' : (CompSpan.mk (n := 0) ((C.obj (1 : ℕ)).compSpace x y z)
      ((C.obj (1 : ℕ)).compSecond x y z) ((C.obj (1 : ℕ)).compFirst x y z)
      ((C.obj (1 : ℕ)).compComposite x y z) hs).Point k' l' m')
    (j : hoCat (((C.obj (1 : ℕ)).homSpace y z).homSpace k k'))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace l l')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((CompSpan.whiskerFst _ τ τ' j).map η)
      ((CompSpan.whiskerFst _ τ τ' j).map θ) := by
  unfold CompSpan.whiskerFst CompSpan.comp
  simp only [Functor.comp_map]
  have key := IsUnitMultiple.arrowComp_fst hC (φ := φ) hs τ τ' j H
  exact key

/-- In the spaces of arrows whiskering by a fixed cell on the second side takes products to
products. -/
theorem IsUnitMultiple.whiskerFst_swap {k k' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {m m' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (τ : (arrowSpan (hC.2 (1 : ℕ)) x y z).swap.Point k l m)
    (τ' : (arrowSpan (hC.2 (1 : ℕ)) x y z).swap.Point k' l' m')
    (j : hoCat (((C.obj (1 : ℕ)).homSpace y z).homSpace k k'))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace l l')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ (((arrowSpan (hC.2 (1 : ℕ)) x y z).swap.whiskerFst τ τ' j).map η)
      (((arrowSpan (hC.2 (1 : ℕ)) x y z).swap.whiskerFst τ τ' j).map θ) := by
  have key := fun hs => @IsUnitMultiple.whiskerFst_swap_mk C hC x y z a φ hs k k' l l' m m'
  revert τ τ'
  dsimp +instances only [Nat.reduceAdd, CompSpan.swap, arrowSpan] at key ⊢
  exact fun τ τ' => key _ τ τ' j H

/-- Composition with a fixed 2-morphism first takes products to products. -/
theorem IsUnitMultiple.compLeft {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hY : IsCompleteNFoldSegal ((C.obj (1 : ℕ)).homSpace x y))
    (k : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f'))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((HigherFusion.compLeft hY f'' k).map η)
      ((HigherFusion.compLeft hY f'' k).map θ) := by
  have := isEquivalence_sidesFunctor hY f f' f''
  have key := rel_map_pair (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f''))
    (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f''))
    (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f''))
    (compFunctorIso hY f f' f'') (fun _ _ η θ => IsUnitMultiple φ η θ)
    (fun _ _ η θ => IsUnitMultiple φ η θ) (fun ξ χ H => H.comp hC ξ χ)
    (fun ξ χ H => H.comp hC ξ χ) (fun w w' => (isUnitMultiple_compComposite hC w w' φ).2) k H
  exact key

/-- Composition with a fixed 2-morphism last takes products to products. -/
theorem IsUnitMultiple.compRight {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hY : IsCompleteNFoldSegal ((C.obj (1 : ℕ)).homSpace x y))
    (k : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f''))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((HigherFusion.compRight hY f k).map η)
      ((HigherFusion.compRight hY f k).map θ) := by
  have := isEquivalence_sidesFunctor hY f f' f''
  have key := rel_map_pair_swap (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f''))
    (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f''))
    (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f''))
    (compFunctorIso hY f f' f'') (fun _ _ η θ => IsUnitMultiple φ η θ)
    (fun _ _ η θ => IsUnitMultiple φ η θ) (fun ξ χ H => H.comp hC ξ χ)
    (fun ξ χ H => H.comp hC ξ χ) (fun w w' => (isUnitMultiple_compComposite hC w w' φ).1) k H
  exact key

/-- An equivalence that keeps products has an inverse that keeps them. -/
theorem IsUnitMultiple.inv_map {x' y' : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {k k' : ((C.obj (1 : ℕ)).homSpace x' y').Obj}
    (Q : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤
      hoCat (((C.obj (1 : ℕ)).homSpace x' y').homSpace k k')) [Q.IsEquivalence]
    (hQ : ∀ {p q} {η θ : p ⟶ q}, IsUnitMultiple φ η θ → IsUnitMultiple φ (Q.map η) (Q.map θ))
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x' y').homSpace k k')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) : IsUnitMultiple φ (Q.inv.map η) (Q.inv.map θ) := by
  let e := Q.asEquivalence
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨θ₀, h₀⟩ := exists_isUnitMultiple hC φ (e.inverse.map η)
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero _
        _).some ≪≫ i)
  have h₁ := H.comp hC (e.counit.app g) (e.counitInv.app h)
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₁
  have h₂ : θ₀ = e.inverse.map θ := e.functor.map_injective ((hQ h₀).unique hC h₁)
  exact h₂ ▸ h₀

end Whiskering

end HigherFusion

end
