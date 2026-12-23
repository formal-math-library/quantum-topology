/-
2-morphisms with chosen partners.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Partners

/-!
# Pairs of partners

Two opposite 2-morphisms are partners when they read a pair of adjoint classes. A 2-morphism with
a partner belongs to such a pair, and whiskering on the left keeps these pairs.

* `HigherFusion.ArePartners`
* `HigherFusion.ArePartners.whiskerLeft`
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {x y z : X.Obj} {F G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z}

/-- Two opposite 2-morphisms read, up to isomorphisms of their ends, from adjoint classes. -/
def ArePartners (hX : IsCompleteNFoldSegal X) {y z : X.Obj}
    {F G : markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z}
    (θ : F ⟶ G) (θ' : G ⟶ F) : Prop :=
  ∃ (p q : (X.homSpace y z).Obj) (i : F ≅ (arrowHom hX y z).obj (hoCat.mk p))
    (j : G ≅ (arrowHom hX y z).obj (hoCat.mk q)) (φ : hoCat.mk p ⟶ hoCat.mk q)
    (ψ : hoCat.mk q ⟶ hoCat.mk p), θ = i.hom ≫ (arrowHom hX y z).map φ ≫ j.inv ∧
      θ' = j.hom ≫ (arrowHom hX y z).map ψ ≫ i.inv ∧
      IsAdjointPair (isCompleteNFoldSegal_homSpace hX y z) φ ψ

/-- A 2-morphism with a partner is one of a pair. -/
theorem HasPartner.exists_arePartners {θ : F ⟶ G} (h : HasPartner hX θ) :
    ∃ θ' : G ⟶ F, ArePartners hX θ θ' := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := h
  exact ⟨_, p, q, i, j, φ, ψ, rfl, rfl, hφ⟩

/-- The classes of a pair at chosen arrows. -/
theorem ArePartners.exists_classes {θ : F ⟶ G} {θ' : G ⟶ F} (h : ArePartners hX θ θ')
    {p q : (X.homSpace y z).Obj} (i : F ≅ (arrowHom hX y z).obj (hoCat.mk p))
    (j : G ≅ (arrowHom hX y z).obj (hoCat.mk q)) :
    ∃ (φ : hoCat.mk p ⟶ hoCat.mk q) (ψ : hoCat.mk q ⟶ hoCat.mk p),
      θ = i.hom ≫ (arrowHom hX y z).map φ ≫ j.inv ∧
        θ' = j.hom ≫ (arrowHom hX y z).map ψ ≫ i.inv ∧
        IsAdjointPair (isCompleteNFoldSegal_homSpace hX y z) φ ψ := by
  obtain ⟨p₀, q₀, i₀, j₀, φ, ψ, rfl, rfl, hφ⟩ := h
  let a := (arrowHom hX y z).preimageIso (i.symm ≪≫ i₀)
  let b := (arrowHom hX y z).preimageIso (j.symm ≪≫ j₀)
  exact ⟨a.hom ≫ φ ≫ b.inv, b.hom ≫ ψ ≫ a.inv, by simp [a, b], by simp [a, b], hφ.conj a b⟩

/-- Whiskering on the left keeps pairs of partners. -/
theorem ArePartners.whiskerLeft {θ : F ⟶ G} {θ' : G ⟶ F} (h : ArePartners hX θ θ')
    (H : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y) :
    ArePartners hX (H ◁ θ) (H ◁ θ') := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, rfl, hφ⟩ := h
  obtain ⟨a, ⟨iH⟩⟩ := exists_arrowHom_iso hX H
  let s := arrowSpan hX x y z
  have hA := isCompleteNFoldSegal_homSpace hX x y
  have hB := isCompleteNFoldSegal_homSpace hX y z
  obtain ⟨a₁, p₁, d, τ, ⟨ia⟩, ⟨ip⟩⟩ := s.exists_point a p
  obtain ⟨a₂, q₁, d', τ', ⟨ia'⟩, ⟨iq⟩⟩ := s.exists_point a q
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia' ≪≫ ia.symm).hom
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (ip.hom ≫ φ ≫ iq.inv)
  obtain ⟨l', hl'⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice (iq.hom ≫ ψ ≫ ip.inv)
  have hk₀ : IsIso (hoCat.homMk (hoCat.mk k).as) := hk.symm ▸ Iso.isIso_hom _
  have hc := CompSpan.isAdjointPair_comp (isCompleteNFoldSegal_homSpace hX x z) τ τ'
    (k := hoCat.mk k) (l := hoCat.mk l) (k' := hoCat.mk k') (l' := hoCat.mk l')
    (by
      refine IsIso.eq_inv_of_hom_inv_id ?_
      change hoCat.homMk k ≫ hoCat.homMk k' = _
      simp [hk, hk'])
    (isAdjointPair_congr hl hl' (hφ.conj ip iq))
  let J := (arrowHom hX x y).mapIso ia
  let J' := (arrowHom hX x y).mapIso ia'
  refine ⟨d, d', Bicategory.whiskerRightIso (iH ≪≫ J.symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (i ≪≫ ((arrowHom hX y z).mapIso ip).symm) ≪≫
        ((arrowFrame hX x y z).iso τ).symm,
    Bicategory.whiskerRightIso (iH ≪≫ J'.symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (j ≪≫ ((arrowHom hX y z).mapIso iq).symm) ≪≫
        ((arrowFrame hX x y z).iso τ').symm, _, _, ?_, ?_, hc⟩
  · have e := (arrowFrame hX x y z).map_comp τ τ' (hoCat.mk k) (hoCat.mk l)
    change _ = _ ≫ ((arrowHom hX x y).map (hoCat.homMk k) ▷ _ ≫
      _ ◁ (arrowHom hX y z).map (hoCat.homMk l)) ≫ _ at e
    rw [hk, hl] at e
    rw [e]
    simp [J, J', ← Bicategory.whisker_exchange_assoc]
  · have e := (arrowFrame hX x y z).map_comp τ' τ (hoCat.mk k') (hoCat.mk l')
    change _ = _ ≫ ((arrowHom hX x y).map (hoCat.homMk k') ▷ _ ≫
      _ ◁ (arrowHom hX y z).map (hoCat.homMk l')) ≫ _ at e
    rw [hk', hl'] at e
    rw [e]
    simp [J, J', ← Bicategory.whisker_exchange_assoc]

end HigherFusion

end
