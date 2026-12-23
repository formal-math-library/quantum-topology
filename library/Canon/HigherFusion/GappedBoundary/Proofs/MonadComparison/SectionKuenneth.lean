/-
Composition with a pair whose second member is a split inclusion.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethArrows

/-!
# Composition with a pair along a span with a section

Let a span of arrows have a section of its first and third legs whose second leg goes through a
contractible space. Composing with the image of an invertible arrow and a split inclusion out of
an object of the section is fully faithful.

## Main results

* `HigherFusion.CompSpan.full_faithful_compRight_pair`
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {U V L : NUpleSimplicialSpace.{v} (n + 2)}

/-- **Composition with a pair of an invertible arrow and a split inclusion is fully faithful**
along a span with a section of its first and third legs. -/
theorem CompSpan.full_faithful_compRight_pair (S : CompSpan U V U) (hU : IsCompleteNFoldSegal U)
    {hV : IsCompleteNFoldSegal V}
    (w : U ⟶ S.apex) (l : U ⟶ L) (r : L ⟶ V) (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) (hβ : w ≫ S.second = l ≫ r)
    (hα : w ≫ S.first = 𝟙 U) (hγ : w ≫ S.third = 𝟙 U) {t t₁ d₁ : U.Obj} {o b₁ : V.Obj}
    (τ : S.Point t o t) (hτ : τ.pt = objMap w t) (τ₁ : S.Point t₁ b₁ d₁)
    (c : hoCat (U.homSpace t t₁)) [IsIso (hoCat.homMk c.as)] {η : hoCat (V.homSpace o b₁)}
    (hη : IsSplitInclusion hV η) (s : U.Obj) :
    (compRight hU s ((S.comp τ τ₁).obj (c, η))).Full ∧
      (compRight hU s ((S.comp τ τ₁).obj (c, η))).Faithful := by
  let σ : S.Point s (objMap (l ≫ r) s) s := ⟨objMap w s, congrArg (fun φ => objMap φ s) hα,
    congrArg (fun φ => objMap φ s) hβ, congrArg (fun φ => objMap φ s) hγ⟩
  obtain ⟨k₀, hk, ⟨i⟩⟩ := exists_arrowComp_unit S.swap.isPairSpan w l r hL hw hβ hα hγ σ.swap
    τ.swap rfl hτ
  let k := hoCat.mk k₀
  have : IsIso (hoCat.homMk k.as) := hk
  obtain ⟨sw⟩ := S.nonempty_comp_swap σ τ
  let E := Prod.sectL (hoCat (U.homSpace s t)) k ⋙ S.comp σ τ
  have hE : E.IsEquivalence := Functor.isEquivalence_of_iso (i.symm ≪≫
    Functor.isoWhiskerLeft _ sw ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨I⟩ := nonempty_arrowComp_interchange S.isPairSpan hU σ τ τ₁
  let C := (compFunctor S.isPairSpan.snd_complete _ o b₁).obj (k, η)
  have hC : IsSplitInclusion hV C := hη.comp_left k
  obtain ⟨hF, hG⟩ := S.full_faithful_comp_splitInclusion σ τ₁
    (S.exists_isEquivalence_sectL w l r hL hw hβ hα hγ σ rfl t₁) hC
  let R := compRight S.isPairSpan.fst_complete s c
  have hR : R.IsEquivalence := isEquivalence_compRight S.isPairSpan.fst_complete c.as
  let F : hoCat (U.homSpace s t) ⥤ (hoCat (U.homSpace s t) × hoCat (V.homSpace _ o)) ×
      (hoCat (U.homSpace t t₁) × hoCat (V.homSpace o b₁)) :=
    Prod.sectL _ k ⋙ Prod.sectL _ (c, η)
  let e : E ⋙ compRight hU s ((S.comp τ τ₁).obj (c, η)) ≅ R ⋙ Prod.sectL _ C ⋙ S.comp σ τ₁ :=
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hU s t d₁).map
        (Prod.ext rfl ((S.comp τ τ₁).map_id (c, η)).symm)) :
      E ⋙ compRight hU s ((S.comp τ τ₁).obj (c, η)) ≅
        F ⋙ (S.comp σ τ).prod (S.comp τ τ₁) ⋙ compFunctor hU s t d₁) ≪≫
      Functor.isoWhiskerLeft F I ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (S.comp σ τ₁).map (Prod.ext rfl
        ((compFunctor S.isPairSpan.snd_complete _ o b₁).map_id (k, η)))))
  have : (E ⋙ compRight hU s ((S.comp τ τ₁).obj (c, η))).Full :=
    Functor.Full.of_iso e.symm
  have : (E ⋙ compRight hU s ((S.comp τ τ₁).obj (c, η))).Faithful :=
    Functor.Faithful.of_iso e.symm
  let j : E.inv ⋙ E ⋙ compRight hU s ((S.comp τ τ₁).obj (c, η)) ≅
      compRight hU s ((S.comp τ τ₁).obj (c, η)) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  exact ⟨Functor.Full.of_iso j, Functor.Faithful.of_iso j⟩

end HigherFusion

end
