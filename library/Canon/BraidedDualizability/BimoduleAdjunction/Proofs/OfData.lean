/-
Adjunctions of 2-morphisms of a sub-4-category from their cells and their zigzags.
-/
import Canon.BraidedDualizability.Base.Proofs.Associator
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.BimoduleData
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.InducedFunctorExistence

/-!
# Adjunctions of 2-morphisms from cells

The cells that an adjunction of centered bimodule categories needs besides composites, unit
and counit exist in every sub-4-category that contains the equivalences between its
2-morphisms: composites, unit constraints, associativity equivalences and induced functors.

* `BraidedDualizability.exists_bimoduleAdjunction_of_data`: cells whose zigzags are isomorphic
  to identities, for any such choice, form an adjunction.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition 2.12.
-/

universe u

namespace BraidedDualizability

open CategoryTheory PrTensor BimoduleAdjoints

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- Cells of an adjunction in a sub-4-category containing the equivalences between its
2-morphisms form an adjunction of it as soon as both zigzags are isomorphic to identities. -/
theorem exists_bimoduleAdjunction_of_data {X Y : S.Obj} {C D : S.One X Y} {M : S.Two C D}
    {N : S.Two D C} (d : Data M.1 N.1) (hd : d.IsIn S)
    (hequiv : ∀ {X Y : S.Obj} {C D : S.One X Y} {P Q : S.Two C D}
      (e : Bicategory.Equivalence P.1 Q.1), S.three e.hom ∧ S.three e.inv)
    (hleft : ∀ (P Q : CenteredBimod C.1 D.1) (cP : CenteredBimod.Composite d.MN M.1 P)
      (cQ : CenteredBimod.Composite M.1 d.NM Q) (h₁ : M.1 ⟶ P) (a : Bicategory.Equivalence P Q)
      (h₂ : Q ⟶ M.1),
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofLeftAction M.1) cP d.unit
          (𝟙 M.1) h₁ →
      TensorCat.IsAssociator d.compMN.toComposite.functor cP.toComposite.functor
          d.compNM.toComposite.functor cQ.toComposite.functor a.hom.toHom.toBimoduleFunctor →
      CenteredBimod.IsInducedFunctor cQ (CenteredBimod.Composite.ofRightAction M.1)
          (𝟙 M.1) d.counit h₂ →
      Nonempty (h₁ ≫ a.hom ≫ h₂ ≅ 𝟙 M.1))
    (hright : ∀ (P Q : CenteredBimod D.1 C.1) (cP : CenteredBimod.Composite N.1 d.MN P)
      (cQ : CenteredBimod.Composite d.NM N.1 Q) (h₁ : N.1 ⟶ P) (a : Bicategory.Equivalence Q P)
      (h₂ : Q ⟶ N.1),
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction N.1) cP (𝟙 N.1)
          d.unit h₁ →
      TensorCat.IsAssociator d.compNM.toComposite.functor cQ.toComposite.functor
          d.compMN.toComposite.functor cP.toComposite.functor a.hom.toHom.toBimoduleFunctor →
      CenteredBimod.IsInducedFunctor cQ (CenteredBimod.Composite.ofLeftAction N.1)
          d.counit (𝟙 N.1) h₂ →
      Nonempty (h₁ ≫ a.inv ≫ h₂ ≅ 𝟙 N.1)) :
    Nonempty (BimoduleAdjunction S M N) := by
  obtain ⟨hMN, hNM, hη, hε⟩ := hd
  refine ⟨{ MN := ⟨d.MN, hMN⟩, compMN := d.compMN, NM := ⟨d.NM, hNM⟩, compNM := d.compNM,
            unit := ⟨d.unit, hη⟩, counit := ⟨d.counit, hε⟩, left_zigzag := ?_,
            right_zigzag := ?_ }⟩
  · obtain ⟨P, hP, ⟨cP⟩⟩ := Closure.exists_two_composite S d.MN M.1 hMN M.2
    obtain ⟨Q, hQ, ⟨cQ⟩⟩ := Closure.exists_two_composite S M.1 d.NM M.2 hNM
    obtain ⟨a, ha⟩ := exists_centeredAssociator d.compMN cP d.compNM cQ
    obtain ⟨h₁, hh₁⟩ := PrTensorLemmas.exists_isInducedFunctor
      (CenteredBimod.Composite.ofLeftAction M.1) cP d.unit (𝟙 M.1)
    obtain ⟨h₂, hh₂⟩ := PrTensorLemmas.exists_isInducedFunctor cQ
      (CenteredBimod.Composite.ofRightAction M.1) (𝟙 M.1) d.counit
    obtain ⟨hac, hai⟩ := hequiv (P := (⟨P, hP⟩ : S.Two C D)) (Q := (⟨Q, hQ⟩ : S.Two C D)) a
    exact ⟨_, _, ⟨P, hP⟩, ⟨Q, hQ⟩, cP, cQ,
      ⟨h₁, S.three_induced _ cP hh₁ hη (S.three_id M.2)⟩, a,
      ⟨h₂, S.three_induced cQ _ hh₂ (S.three_id M.2) hε⟩,
      isLeftUnitBimodComposite_ofLeftAction M.1.toBimodCatB,
      isRightUnitBimodComposite_ofRightAction M.1.toBimodCatB, hh₁, ha, hac, hai, hh₂,
      hleft P Q cP cQ h₁ a h₂ hh₁ ha hh₂⟩
  · obtain ⟨P, hP, ⟨cP⟩⟩ := Closure.exists_two_composite S N.1 d.MN N.2 hMN
    obtain ⟨Q, hQ, ⟨cQ⟩⟩ := Closure.exists_two_composite S d.NM N.1 hNM N.2
    obtain ⟨a, ha⟩ := exists_centeredAssociator d.compNM cQ d.compMN cP
    obtain ⟨h₁, hh₁⟩ := PrTensorLemmas.exists_isInducedFunctor
      (CenteredBimod.Composite.ofRightAction N.1) cP (𝟙 N.1) d.unit
    obtain ⟨h₂, hh₂⟩ := PrTensorLemmas.exists_isInducedFunctor cQ
      (CenteredBimod.Composite.ofLeftAction N.1) d.counit (𝟙 N.1)
    obtain ⟨hac, hai⟩ := hequiv (P := (⟨Q, hQ⟩ : S.Two D C)) (Q := (⟨P, hP⟩ : S.Two D C)) a
    exact ⟨_, _, ⟨P, hP⟩, ⟨Q, hQ⟩, cP, cQ,
      ⟨h₁, S.three_induced _ cP hh₁ (S.three_id N.2) hη⟩, a,
      ⟨h₂, S.three_induced cQ _ hh₂ hε (S.three_id N.2)⟩,
      isRightUnitBimodComposite_ofRightAction N.1.toBimodCatB,
      isLeftUnitBimodComposite_ofLeftAction N.1.toBimodCatB, hh₁, ha, hac, hai, hh₂,
      hright P Q cP cQ h₁ a h₂ hh₁ ha hh₂⟩

end BraidedDualizability
