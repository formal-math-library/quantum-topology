/-
Natural endomorphisms of graded vector spaces in a reading of bimodule categories are identities.
-/
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect
import Canon.Lemmas.FusionFieldTheory.Pivotal.NaturalRegular

/-!
# Natural endomorphisms in a reading

In a reading of finite tensor categories in a bicategory every endomorphism of the object of a
finite tensor category is assumed to be read from a bimodule category. An endomorphism of each
`Vec_H` that commutes, up to isomorphism, with the graphs of all changes of group, and with the
two regular module categories against the identity of `Vect`, is then isomorphic to the identity.

* `FusionFieldTheory.Dualizable.TCReading.nonempty_iso_id_of_natural`: the statement for all
  `Vec_G`.
* `FusionFieldTheory.Dualizable.TCReading.nonempty_iso_id_of_detects`: the identity descends
  along a bimodule category that only the regular one fixes.
-/

namespace FusionFieldTheory.Dualizable.TCReading

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat
open MonoidalCategory.MonoidalRightAction (actionLeft)
open MonoidalCategory.MonoidalLeftAction (actionRight)

universe w w₁ v₁ u₁

section Read

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {A C : FinTensorCat.{w, w, w + 1} k}

/-- If the readings of two pairs of bimodule categories compose to isomorphic arrows, the two
composites are equivalent. -/
theorem exists_composites_equivalent {A' C' : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A A'} {N : FinBimodCat k A' C} {M' : FinBimodCat k A C'}
    {N' : FinBimodCat k C' C} (i : R.one M ≫ R.one N ≅ R.one M' ≫ R.one N') :
    ∃ P P' : FinBimodCat k A C, Nonempty (Composite M N P) ∧ Nonempty (Composite M' N' P') ∧
      Nonempty (Bicategory.Equivalence P P') := by
  obtain ⟨P', ⟨c'⟩⟩ := exists_composite M' N'
  obtain ⟨P, hP, e⟩ := R.exists_composite_equivalence (i ≪≫ R.comp c')
  exact ⟨P, P', hP, ⟨c'⟩, e⟩

/-- An endomorphism of `C` that is fixed by a bimodule category detecting the regular one is
isomorphic to the identity, when the endomorphism of the source is. -/
theorem nonempty_iso_id_of_detects (M : FinBimodCat k A C)
    (hM : ∀ (Z : FinBimodCat k C C) (P : FinBimodCat k A C),
      Composite M Z P → Bicategory.Equivalence P M →
        Nonempty (Bicategory.Equivalence (regular C) Z))
    (hsurj : ∀ S : R.pt C ⟶ R.pt C, ∃ Z, Nonempty (R.one Z ≅ S))
    {SA : R.pt A ⟶ R.pt A} {SC : R.pt C ⟶ R.pt C} (hA : Nonempty (SA ≅ 𝟙 (R.pt A)))
    (h : Nonempty (SA ≫ R.one M ≅ R.one M ≫ SC)) : Nonempty (SC ≅ 𝟙 (R.pt C)) := by
  obtain ⟨Z, ⟨z⟩⟩ := hsurj SC
  obtain ⟨a⟩ := hA
  obtain ⟨i⟩ := h
  obtain ⟨P, ⟨c⟩, ⟨e⟩⟩ := R.exists_composite_equivalence (M := M) (N := Z) (Q := M)
    (whiskerLeftIso (R.one M) z ≪≫ i.symm ≪≫ whiskerRightIso a (R.one M) ≪≫ λ_ _)
  obtain ⟨j⟩ := R.nonempty_iso_iff.2 (hM Z P c e)
  exact ⟨z.symm ≪≫ j.symm ≪≫ R.unit C⟩

end Read

section GradedVect

variable {k : Type} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)

/-- Endomorphisms of all `Vec_H` that commute with the graphs of the changes of group, and with
the regular module categories against the identity of `Vect`, are isomorphic to the identities. -/
theorem nonempty_iso_id_of_natural
    (hsurj : ∀ (H : Type) [Group H] [Finite H]
      (T : R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H)), ∃ Z, Nonempty (R.one Z ≅ T))
    (S : ∀ (H : Type) [Group H] [Finite H], R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H))
    (hgraph : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      Nonempty (S H ≫ R.one (homGraph f) ≅ R.one (homGraph f) ≫ S K))
    (hright : ∀ (H : Type) [Group H] [Finite H],
      Nonempty (𝟙 (R.pt (FinTensorCat.vect k)) ≫ R.one (vectRegular (gradedVect k H)) ≅
        R.one (vectRegular (gradedVect k H)) ≫ S H))
    (hleft : ∀ (H : Type) [Group H] [Finite H],
      Nonempty (S H ≫ R.one (regularVect (gradedVect k H)) ≅
        R.one (regularVect (gradedVect k H)) ≫ 𝟙 (R.pt (FinTensorCat.vect k))))
    (G : Type) [Group G] [Finite G] : Nonempty (S G ≅ 𝟙 (R.pt (gradedVect k G))) := by
  choose Z hZ using fun (H : Type) [Group H] [Finite H] => hsurj H (S H)
  have hR : ∀ (H : Type) [Group H] [Finite H], ∃ z : (Z H).carrier,
      (actionLeft (gradedVect k H).carrier z).IsEquivalence := by
    intro H _ _
    obtain ⟨z⟩ := hZ H
    obtain ⟨i⟩ := hright H
    obtain ⟨P, ⟨c⟩, ⟨e⟩⟩ := R.exists_composite_equivalence
      (M := vectRegular (gradedVect k H)) (N := Z H) (Q := vectRegular (gradedVect k H))
      (whiskerLeftIso _ z ≪≫ i.symm ≪≫ λ_ _)
    let o : (vectRegular (gradedVect k H)).carrier :=
      MonoidalCategoryStruct.tensorUnit (gradedVect k H).carrier
    have : (actionLeft (gradedVect k H).carrier o).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ _ _
        (MonoidalCategory.leftUnitorNatIso (gradedVect k H).carrier).symm
        (Functor.isEquivalence_refl (C := (gradedVect k H).carrier))
    obtain ⟨f, hf⟩ : ∃ f : vectRegular (gradedVect k H) ⟶ P, f.toFunctor.IsEquivalence :=
      ⟨_, isEquivalence_of_equivalence
        (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm)⟩
    have : (actionLeft (gradedVect k H).carrier
        (f.toFunctor.obj o)).IsEquivalence :=
      Functor.isEquivalence_of_iso (actionLeftImageIso f.toFunctor o).symm
    exact exists_free_right_of_composite c (f.toFunctor.obj o)
  have hL : ∀ (H : Type) [Group H] [Finite H], ∃ z : (Z H).carrier,
      (actionRight (gradedVect k H).carrier z).IsEquivalence := by
    intro H _ _
    obtain ⟨z⟩ := hZ H
    obtain ⟨i⟩ := hleft H
    obtain ⟨P, ⟨c⟩, ⟨e⟩⟩ := R.exists_composite_equivalence
      (M := Z H) (N := regularVect (gradedVect k H)) (Q := regularVect (gradedVect k H))
      (whiskerRightIso z _ ≪≫ i ≪≫ ρ_ _)
    let o : (regularVect (gradedVect k H)).carrier :=
      MonoidalCategoryStruct.tensorUnit (gradedVect k H).carrier
    have : (actionRight (gradedVect k H).carrier o).IsEquivalence :=
      FusionFieldTheory.isEquivalence_actionRight_regularVect (gradedVect k H)
    obtain ⟨f, hf⟩ : ∃ f : regularVect (gradedVect k H) ⟶ P, f.toFunctor.IsEquivalence :=
      ⟨_, isEquivalence_of_equivalence
        (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm)⟩
    have : (actionRight (gradedVect k H).carrier
        (f.toFunctor.obj o)).IsEquivalence :=
      Functor.isEquivalence_of_iso (actionRightImageIso f.toFunctor o).symm
    exact exists_free_left_of_composite c (f.toFunctor.obj o)
  obtain ⟨z⟩ := hZ G
  obtain ⟨j⟩ := R.nonempty_iso_iff.2 (nonempty_equivalence_regular_of_natural Z hR hL
    (fun {H K} _ _ _ _ f => by
      obtain ⟨zH⟩ := hZ H
      obtain ⟨zK⟩ := hZ K
      obtain ⟨i⟩ := hgraph f
      exact R.exists_composites_equivalent (M := homGraph f) (N := Z K) (M' := Z H)
        (N' := homGraph f)
        (whiskerLeftIso _ zK ≪≫ i.symm ≪≫ (whiskerRightIso zH _).symm)) G)
  exact ⟨z.symm ≪≫ j.symm ≪≫ R.unit (gradedVect k G)⟩

end GradedVect

end FusionFieldTheory.Dualizable.TCReading
