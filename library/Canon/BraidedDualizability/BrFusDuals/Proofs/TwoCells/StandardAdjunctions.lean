/-
Adjunctions of centred bimodule categories give split pairs of labelled 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.TwoMorphisms
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.StandardConstraints

/-!
# Split pairs of labelled 2-morphisms

An adjunction of centred bimodule categories, read in the bicategory of labelled 2-morphisms at
the chosen composites, has the zigzag identities for the standard constraints, hence gives a
split pair. So every labelled 2-morphism of a presented `BrFus` is both members of split pairs.

* `BraidedDualizability.Reading.standard_left_zigzag_eq`,
  `BraidedDualizability.Reading.standard_right_zigzag_eq`: the two zigzag identities.
* `BraidedDualizability.Reading.exists_isSplitPair_of_bimoduleAdjunction`: an adjunction gives a
  split pair.
* `BraidedDualizability.Reading.exists_isSplitPair`: the split pairs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor

namespace BraidedDualizability.Reading

section Transport

universe a b c

variable {T : Type c} [Bicategory.{a, b} T] {x x' y y' p q : T}

/-- A zigzag that is an identity stays one when it is read along comparisons. -/
theorem nonempty_zigzag_transport {H₁ : x ⟶ y} {a' : y ⟶ y'} {H₂ : y' ⟶ x'} {s : x ⟶ q}
    {r : q ⟶ x'} {h₁ : q ⟶ p} {t : p ⟶ y} {z : T} {a : p ⟶ z} {t' : z ⟶ y'} {h₂ : z ⟶ q}
    (i₁ : H₁ ≅ s ≫ h₁ ≫ t) (i₂ : t ≫ a' ≅ a ≫ t') (i₃ : t' ≫ H₂ ≅ h₂ ≫ r)
    (i₄ : h₁ ≫ a ≫ h₂ ≅ 𝟙 q) : Nonempty (H₁ ≫ a' ≫ H₂ ≅ s ≫ r) :=
  ⟨whiskerRightIso i₁ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s (α_ _ _ _ ≪≫
    whiskerLeftIso h₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso i₂ H₂ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso a i₃) ≪≫
    whiskerLeftIso h₁ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso i₄ r ≪≫ λ_ r)⟩

/-- A square of equivalences commutes with the inverses as well. -/
def inverseSquare (e : Bicategory.Equivalence x y) (e' : Bicategory.Equivalence x' y')
    {t : x ⟶ x'} {t' : y ⟶ y'} (i : t ≫ e'.hom ≅ e.hom ≫ t') : t' ≫ e'.inv ≅ e.inv ≫ t :=
  whiskerRightIso ((λ_ t').symm ≪≫ whiskerRightIso e.counit.symm t' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso e.inv i.symm) e'.inv ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso e.inv (α_ _ _ _ ≪≫ whiskerLeftIso t e'.unit.symm ≪≫ ρ_ t)

end Transport

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison (isComplete_oneHom P X Y) B)

variable {i j : (twoLabels P X Y).Bicat C₀}

variable {f : i ⟶ j} {g : j ⟶ i} (adj : BimoduleAdjunction S (twoOf P C₀ f) (twoOf P C₀ g))
  {e : Bicategory.Equivalence adj.MN.1 (twoOf P C₀ (f ≫ g)).1}
  {d : Bicategory.Equivalence adj.NM.1 (twoOf P C₀ (g ≫ f)).1}
  {η : S.Three (twoOf P C₀ (𝟙 i)) (twoOf P C₀ (f ≫ g))}
  {ε : S.Three (twoOf P C₀ (g ≫ f)) (twoOf P C₀ (𝟙 j))}

/-- The zigzag at the left member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_left_zigzag_eq (hS : S.IsBrFus)
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η.1 = adj.unit.1 ≫ e.hom) (hε : ε.1 = d.inv ≫ adj.counit.1) :
    threeMor P C₀ η ▷ f ≫ ((standardConstraints P C₀ hS).associator f g f).hom ≫
        f ◁ threeMor P C₀ ε =
      ((standardConstraints P C₀ hS).leftUnitor f).hom ≫
        ((standardConstraints P C₀ hS).rightUnitor f).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := TwoCells.exists_whiskerRight η f
  obtain ⟨H₂, eH₂, hH₂⟩ := TwoCells.exists_whiskerLeft f ε
  simp only [standardConstraints, threeIso]
  rw [← eH₁, ← eH₂]
  simp only [TwoCells.threeMor_comp]
  apply (TwoCells.threeMor_eq_iff _ _).2
  obtain ⟨l, r, R, Q, cR, cQ, h₁, a, h₂, hl, hr, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.left_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ (f ≫ g) f)
    e.hom (𝟙 _)
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ f (g ≫ f))
    (𝟙 _) d.hom
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ f g f) he ht hd ht'
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ (𝟙 i) f) (chosen P C₀ (f ≫ g) f)
        (𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ adj.unit.1 ≫ e.hom)
        (𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1)
        ((leftUnitEquivalence P C₀ f).hom ≫ 𝟙 (twoOf P C₀ f).1 ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_leftUnitEquivalence P C₀ f).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit (isLeftUnitBimodComposite_ofLeftAction _) hl (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ f (𝟙 j))
        (𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1)
        (adj.counit.1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1)
        (h₂.1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ (rightUnitEquivalence P C₀ f).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit hr (isRightUnitBimodComposite_ofRightAction _) (𝟙 _))
        (isInducedFunctor_rightUnitEquivalence P C₀ f).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _)) i₂
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

/-- The zigzag at the right member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_right_zigzag_eq (hS : S.IsBrFus)
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η.1 = adj.unit.1 ≫ e.hom) (hε : ε.1 = d.inv ≫ adj.counit.1) :
    g ◁ threeMor P C₀ η ≫ ((standardConstraints P C₀ hS).associator g f g).inv ≫
        threeMor P C₀ ε ▷ g =
      ((standardConstraints P C₀ hS).rightUnitor g).hom ≫
        ((standardConstraints P C₀ hS).leftUnitor g).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := TwoCells.exists_whiskerLeft g η
  obtain ⟨H₂, eH₂, hH₂⟩ := TwoCells.exists_whiskerRight ε g
  simp only [standardConstraints, threeIso]
  rw [← eH₁, ← eH₂]
  simp only [TwoCells.threeMor_comp]
  apply (TwoCells.threeMor_eq_iff _ _).2
  obtain ⟨r, l, R, Q, cR, cQ, h₁, a, h₂, hr, hl, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.right_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ g (f ≫ g))
    (𝟙 _) e.hom
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ (g ≫ f) g)
    d.hom (𝟙 _)
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ g f g) hd ht' he ht
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ g (𝟙 i)) (chosen P C₀ g (f ≫ g))
        (𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1)
        (𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ adj.unit.1 ≫ e.hom)
        ((rightUnitEquivalence P C₀ g).hom ≫ 𝟙 (twoOf P C₀ g).1 ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_rightUnitEquivalence P C₀ g).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit (isRightUnitBimodComposite_ofRightAction _) hr (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ (𝟙 j) g)
        (adj.counit.1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1)
        (𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1)
        (h₂.1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ (leftUnitEquivalence P C₀ g).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit hl (isLeftUnitBimodComposite_ofLeftAction _) (𝟙 _))
        (isInducedFunctor_leftUnitEquivalence P C₀ g).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _))
    (inverseSquare a (associatorEquivalence P C₀ g f g) i₂)
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

include adj in
/-- An adjunction of centred bimodule categories gives a split pair of labelled 2-morphisms. -/
theorem exists_isSplitPair_of_bimoduleAdjunction (hS : S.IsBrFus) :
    ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j), TwoCells.IsSplitPair η ε := by
  obtain ⟨e, he, -⟩ := exists_equivalence_of_composites adj.compMN (chosen P C₀ f g)
  obtain ⟨d, hd, -⟩ := exists_equivalence_of_composites adj.compNM (chosen P C₀ g f)
  let η : S.Three (twoOf P C₀ (𝟙 i)) (twoOf P C₀ (f ≫ g)) :=
    ⟨adj.unit.1 ≫ e.hom, S.three_comp adj.unit.2 (three_of_equivalence hS e).1⟩
  let ε : S.Three (twoOf P C₀ (g ≫ f)) (twoOf P C₀ (𝟙 j)) :=
    ⟨d.inv ≫ adj.counit.1, S.three_comp (three_of_equivalence hS d).2 adj.counit.2⟩
  exact ⟨threeMor P C₀ η, threeMor P C₀ ε, (standardConstraints P C₀ hS).isSplitPair
    (standard_left_zigzag_eq P C₀ adj hS he hd (η := η) (ε := ε) rfl rfl)
    (standard_right_zigzag_eq P C₀ adj hS he hd (η := η) (ε := ε) rfl rfl)⟩

/-- In characteristic zero every labelled 2-morphism of a presented `BrFus` is the left and the
right member of a split pair. -/
theorem exists_isSplitPair [CharZero k] (hS : S.IsBrFus) (f : i ⟶ j) :
    (∃ (g : j ⟶ i) (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j), TwoCells.IsSplitPair η ε) ∧
      ∃ (g : j ⟶ i) (η : 𝟙 j ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 i), TwoCells.IsSplitPair η ε := by
  obtain ⟨⟨L, ⟨adjL⟩⟩, R, ⟨adjR⟩⟩ := exists_bimoduleAdjunctions_of_isBrFus hS (twoOf P C₀ f)
  exact ⟨⟨R, exists_isSplitPair_of_bimoduleAdjunction P C₀ (f := f) (g := R) adjR hS⟩,
    L, exists_isSplitPair_of_bimoduleAdjunction P C₀ (f := L) (g := f) adjL hS⟩

end BraidedDualizability.Reading

end
