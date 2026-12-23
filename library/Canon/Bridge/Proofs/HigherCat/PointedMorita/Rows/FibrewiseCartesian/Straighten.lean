/-
Maps over the base through slice sections, and lifts of isomorphisms of the base.
-/
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.Bridge.Proofs.InfinityCat.Rectification.Functoriality
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreMaps

/-!
# Slice sections of maps over the base, and lifts of equivalences

The evaluation of slice sections and their comparison with relative nerves are natural in maps
over the base keeping coCartesian edges. Along a coCartesian fibration over the nerve of a
category equivalences lift with given starts.

## Main results

* `InfinityCat.Rectification.elementsMap`
* `InfinityCat.IsCoCartesianFibration.exists_lift_equivalence`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C C' : SSet.{u}} {p : C ⟶ nerve I} {p' : C' ⟶ nerve I}
  (φ : C ⟶ C') (hw : φ ≫ p' = p)
  (hφ : ∀ e : C _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p' (φ.app _ e))

include hw hφ

/-- The map of simplices with slice sections given by a map keeping coCartesian edges. -/
def elementsMap : elements p ⟶ elements p' where
  app _ := ↾fun s =>
    { base := s.base
      sect := s.sect ≫ φ
      isSection := s.isSection.comp φ hw hφ }
  naturality _ _ _ := rfl

/-- It commutes with the values at the identities. -/
theorem elementsMap_elementsToTotal :
    elementsMap φ hw hφ ≫ elementsToTotal p' = elementsToTotal p ≫ φ :=
  rfl

/-- It commutes with the comparisons with relative nerves. -/
theorem elementsMap_elementsToRelativeNerve :
    elementsMap φ hw hφ ≫ elementsToRelativeNerve p' =
      elementsToRelativeNerve p ≫ Canon.RelativeNerve.mapNat (straightenMap φ hw hφ) := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => rfl))

/-- The rectified maps restrict to the maps of fibres. -/
theorem straightenMap_evalFibre_fibreOverMap (i : I) :
    (straightenMap φ hw hφ).app i ≫ evalFibre p' i =
      evalFibre p i ≫ SSet.fibreOverMap φ hw (nerveEquiv.symm i) := by
  refine (cancel_mono (fibre p' _).ι).1 ?_
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end

end InfinityCat.Rectification

namespace InfinityCat

/-- Along a coCartesian fibration over the nerve of a category equivalences lift with given
starts. -/
theorem IsCoCartesianFibration.exists_lift_equivalence {D : Type u} [Category.{0} D]
    {X : SSet.{u}} {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) (x : X _⦋0⦌)
    (e : (nerve D) _⦋1⦌) (h : (nerve D).δ 1 e = p.app _ x)
    (he : IsEquivalenceEdge_o (Edge.mk' e)) :
    ∃ s : X _⦋1⦌, X.δ 1 s = x ∧ p.app _ s = e ∧ IsEquivalenceEdge_o (Edge.mk' s) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨s, hs₁, hse, hs⟩ := hp.2 x e h
  -- a coCartesian edge over the first arrow of a triangle extends over it
  have key : ∀ (s : X _⦋1⦌), IsCoCartesianEdge p s → ∀ (b : (nerve D) _⦋2⦌),
      (nerve D).δ 2 b = p.app _ s → (∃ v, (nerve D).δ 1 b = (nerve D).σ 0 v) →
      ∃ t : X _⦋2⦌, X.δ 2 t = s ∧ IsCoCartesianEdge p (X.δ 0 t) ∧
        p.app _ (X.δ 0 t) = (nerve D).δ 0 b ∧ IsEquivalenceEdge_o (Edge.mk' (X.δ 1 t)) := by
    intro s hs b hb ⟨v, hv⟩
    obtain ⟨s', hs'₁, hs'e, hs'⟩ := hp.2 (X.δ 0 s) ((nerve D).δ 0 b) (by
      rw [δ_naturality_apply, ← hb]
      exact ((nerve D).δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) b).symm)
    have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm s =
        stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm s' := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hs'₁]
    have sq : CommSq (horn₂₁.isPushout.desc _ _ w) Λ[2, 1].ι p (yonedaEquiv.symm b) := ⟨by
      refine horn₂₁.isPushout.hom_ext ?_ ?_
      · rw [horn₂₁.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
          hb, yonedaEquiv_symm_comp]
      · rw [horn₂₁.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
          yonedaEquiv_symm_comp, hs'e]⟩
    have : HasLiftingProperty Λ[2, 1].ι p :=
      (‹InnerFibration p›).mem _ (horn_ι_mem_innerHornInclusions (i := (1 : Fin 3))
        (by decide) (by decide))
    let t : X _⦋2⦌ := yonedaEquiv sq.lift
    have ht₂ : X.δ 2 t = s := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
        ← horn.ι_ι (1 : Fin 3) 2 (by simp), Category.assoc, sq.fac_left]
      exact horn₂₁.isPushout.inl_desc _ _ _
    have ht₀ : X.δ 0 t = s' := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
        ← horn.ι_ι (1 : Fin 3) 0 (by simp), Category.assoc, sq.fac_left]
      exact horn₂₁.isPushout.inr_desc _ _ _
    have ht : p.app _ t = b := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply, sq.fac_right]
    refine ⟨t, ht₂, ht₀ ▸ hs', ht₀ ▸ hs'e,
      (IsCoCartesianEdge.comp_triangle ‹_› t (ht₂ ▸ hs)
        (ht₀ ▸ hs')).isEquivalenceEdge_of_degenerate ‹_› (s := v) ?_⟩
    rw [δ_naturality_apply, ht, hv]
  obtain ⟨J⟩ := he
  obtain ⟨t, ht₂, ht₀, ht₀e, ht₁⟩ := key s hs J.homInvId.simplex (J.homInvId.d₂.trans hse.symm)
    ⟨_, J.homInvId.d₁.trans (Edge.id_edge _)⟩
  obtain ⟨t', ht'₂, -, -, ht'₁⟩ := key (X.δ 0 t) ht₀ J.invHomId.simplex
    (J.invHomId.d₂.trans (J.homInvId.d₀.symm.trans ht₀e.symm))
    ⟨_, J.invHomId.d₁.trans (Edge.id_edge _)⟩
  have h₆ := Canon.isEquivalenceEdge_twoOutOfSix t t' ht'₂.symm ht₁ ht'₁
  have hd : IsEquivalenceEdge_o (Edge.mk' (X.δ 0 t)) :=
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ht'₂
      ((Canon.isEquivalenceEdge_triangle t' h₆).2 ht'₁)
  exact ⟨s, hs₁, hse, isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ht₂
    ((Canon.isEquivalenceEdge_triangle t hd).2 ht₁)⟩

end InfinityCat
