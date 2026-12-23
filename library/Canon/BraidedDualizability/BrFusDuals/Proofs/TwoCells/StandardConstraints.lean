/-
The associators and unitors of relative tensor products, read as classes in a presented space.
-/
import Canon.BraidedDualizability.Base.Proofs.Associator
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.Membership
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Detection
import Canon.Lemmas.BraidedDualizability.TwoCells.AssociatorNaturality
import Canon.Lemmas.BraidedDualizability.TwoCells.Constraints
import Canon.Lemmas.BraidedDualizability.TwoCells.InducedCongr
import Canon.Lemmas.BraidedDualizability.TwoCells.Pentagon
import Canon.Lemmas.BraidedDualizability.TwoCells.Triangle
import Canon.Lemmas.BraidedDualizability.TwoCells.Unitors
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.PrTensor.CenteredComposite

/-!
# The standard constraints on labelled 2-morphisms

On the bicategory of labelled 2-morphisms of a space presented as `BrFus`, the associativity
equivalences of relative tensor products and the unit constraints given by the actions are a
second system of constraints: natural, with the pentagon and the triangle.

* `BraidedDualizability.Reading.standardConstraints`: the second system.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Section 3.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison (isComplete_oneHom P X Y) B)

variable {i j l m n : (twoLabels P X Y).Bicat C₀}

/-- The centred bimodule category of a 1-morphism of the bicategory of labels. -/
abbrev twoOf (f : i ⟶ j) : S.Two i.val j.val :=
  (twoLabels P X Y).label C₀ f

/-- The chosen composite of two 1-morphisms of the bicategory of labels. -/
abbrev chosen (f : i ⟶ j) (g : j ⟶ l) :
    CenteredBimod.Composite (twoOf P C₀ f).1 (twoOf P C₀ g).1 (twoOf P C₀ (f ≫ g)).1 :=
  (twoComposite (twoOf P C₀ f) (twoOf P C₀ g)).2

variable (hS : S.IsBrFus)

/-- The invertible 2-morphism of an equivalence of centred bimodule categories. -/
def threeIso {f g : i ⟶ j} (e : Bicategory.Equivalence (twoOf P C₀ f).1 (twoOf P C₀ g).1) :
    f ≅ g where
  hom := threeMor P C₀ ⟨e.hom, (three_of_equivalence hS e).1⟩
  inv := threeMor P C₀ ⟨e.inv, (three_of_equivalence hS e).2⟩
  hom_inv_id := by
    rw [TwoCells.threeMor_comp, ← TwoCells.threeMor_id f]
    exact (TwoCells.threeMor_eq_iff _ _).2 ⟨e.unit.symm⟩
  inv_hom_id := by
    rw [TwoCells.threeMor_comp, ← TwoCells.threeMor_id g]
    exact (TwoCells.threeMor_eq_iff _ _).2 ⟨e.counit⟩

/-- An associativity equivalence between chosen composites. -/
def associatorEquivalence (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    Bicategory.Equivalence (twoOf P C₀ ((f ≫ g) ≫ h)).1 (twoOf P C₀ (f ≫ g ≫ h)).1 :=
  (exists_centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h)
    (chosen P C₀ f (g ≫ h))).choose

/-- It is an associator of the chosen composites. -/
theorem isAssociator_associatorEquivalence (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    TensorCat.IsAssociator (chosen P C₀ f g).toComposite.functor
      (chosen P C₀ (f ≫ g) h).toComposite.functor (chosen P C₀ g h).toComposite.functor
      (chosen P C₀ f (g ≫ h)).toComposite.functor
      (associatorEquivalence P C₀ f g h).hom.toHom.toBimoduleFunctor :=
  (exists_centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h)
    (chosen P C₀ f (g ≫ h))).choose_spec

/-- The equivalence between the chosen composite with an identity and the left action. -/
def leftUnitEquivalence (f : i ⟶ j) :
    Bicategory.Equivalence (twoOf P C₀ (𝟙 i ≫ f)).1 (twoOf P C₀ f).1 :=
  (exists_equivalence_of_composites (chosen P C₀ (𝟙 i) f)
    (CenteredBimod.Composite.ofLeftAction (twoOf P C₀ f).1)).choose

/-- It is induced by the identities. -/
theorem isInducedFunctor_leftUnitEquivalence (f : i ⟶ j) :
    CenteredBimod.IsInducedFunctor (chosen P C₀ (𝟙 i) f)
        (CenteredBimod.Composite.ofLeftAction (twoOf P C₀ f).1) (𝟙 _) (𝟙 _)
        (leftUnitEquivalence P C₀ f).hom ∧
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofLeftAction (twoOf P C₀ f).1)
        (chosen P C₀ (𝟙 i) f) (𝟙 _) (𝟙 _) (leftUnitEquivalence P C₀ f).inv :=
  (exists_equivalence_of_composites (chosen P C₀ (𝟙 i) f)
    (CenteredBimod.Composite.ofLeftAction (twoOf P C₀ f).1)).choose_spec

/-- The equivalence between the chosen composite with an identity and the right action. -/
def rightUnitEquivalence (f : i ⟶ j) :
    Bicategory.Equivalence (twoOf P C₀ (f ≫ 𝟙 j)).1 (twoOf P C₀ f).1 :=
  (exists_equivalence_of_composites (chosen P C₀ f (𝟙 j))
    (CenteredBimod.Composite.ofRightAction (twoOf P C₀ f).1)).choose

/-- It is induced by the identities. -/
theorem isInducedFunctor_rightUnitEquivalence (f : i ⟶ j) :
    CenteredBimod.IsInducedFunctor (chosen P C₀ f (𝟙 j))
        (CenteredBimod.Composite.ofRightAction (twoOf P C₀ f).1) (𝟙 _) (𝟙 _)
        (rightUnitEquivalence P C₀ f).hom ∧
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction (twoOf P C₀ f).1)
        (chosen P C₀ f (𝟙 j)) (𝟙 _) (𝟙 _) (rightUnitEquivalence P C₀ f).inv :=
  (exists_equivalence_of_composites (chosen P C₀ f (𝟙 j))
    (CenteredBimod.Composite.ofRightAction (twoOf P C₀ f).1)).choose_spec

/-- The associativity equivalences and the unit constraints of relative tensor products, as
constraints on the bicategory of labels. -/
def standardConstraints : TwoCells.Constraints ((twoLabels P X Y).Bicat C₀) where
  associator f g h := threeIso P C₀ hS (associatorEquivalence P C₀ f g h)
  leftUnitor f := threeIso P C₀ hS (leftUnitEquivalence P C₀ f)
  rightUnitor f := threeIso P C₀ hS (rightUnitEquivalence P C₀ f)
  associator_naturality_left {a b c d f f'} η g h := by
    obtain ⟨F, rfl⟩ := TwoCells.exists_threeMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := TwoCells.exists_whiskerRight F g
    obtain ⟨F₂, eF₂, h₂⟩ := TwoCells.exists_whiskerRight F₁ h
    obtain ⟨F₄, eF₄, h₄⟩ := TwoCells.exists_whiskerRight F (g ≫ h)
    rw [← eF₁, ← eF₂, ← eF₄]
    simp only [threeIso, TwoCells.threeMor_comp]
    exact (TwoCells.threeMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f' g h)
      h₁ h₂ (isInducedFunctor_id_centered _) h₄)
  associator_naturality_middle {a b c d} f {g g'} η h := by
    obtain ⟨G, rfl⟩ := TwoCells.exists_threeMor_eq η
    obtain ⟨G₁, eG₁, h₁⟩ := TwoCells.exists_whiskerLeft f G
    obtain ⟨G₂, eG₂, h₂⟩ := TwoCells.exists_whiskerRight G₁ h
    obtain ⟨G₃, eG₃, h₃⟩ := TwoCells.exists_whiskerRight G h
    obtain ⟨G₄, eG₄, h₄⟩ := TwoCells.exists_whiskerLeft f G₃
    rw [← eG₁, ← eG₂, ← eG₃, ← eG₄]
    simp only [threeIso, TwoCells.threeMor_comp]
    exact (TwoCells.threeMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f g' h) h₁ h₂ h₃ h₄)
  associator_naturality_right {a b c d} f g {h h'} η := by
    obtain ⟨H, rfl⟩ := TwoCells.exists_threeMor_eq η
    obtain ⟨H₂, eH₂, h₂⟩ := TwoCells.exists_whiskerLeft (f ≫ g) H
    obtain ⟨H₃, eH₃, h₃⟩ := TwoCells.exists_whiskerLeft g H
    obtain ⟨H₄, eH₄, h₄⟩ := TwoCells.exists_whiskerLeft f H₃
    rw [← eH₂, ← eH₃, ← eH₄]
    simp only [threeIso, TwoCells.threeMor_comp]
    exact (TwoCells.threeMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f g h')
      (isInducedFunctor_id_centered _) h₂ h₃ h₄)
  leftUnitor_naturality {a b f g} η := by
    obtain ⟨F, rfl⟩ := TwoCells.exists_threeMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := TwoCells.exists_whiskerLeft (𝟙 a) F
    rw [← eF₁]
    simp only [threeIso, TwoCells.threeMor_comp]
    refine (TwoCells.threeMor_eq_iff _ _).2 ?_
    exact nonempty_comp_iso_comp_of_isInducedFunctor h₁
      (isInducedFunctor_leftUnitEquivalence P C₀ g).1
      (isInducedFunctor_leftUnitEquivalence P C₀ f).1
      (F₂ := 𝟙 _) (G₂ := F.1) (H₂ := F.1)
      (isInducedFunctor_of_isLeftUnit (isLeftUnitBimodComposite_ofLeftAction _)
        (isLeftUnitBimodComposite_ofLeftAction _) F.1.toHom)
      (Iso.refl _) (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm)
  rightUnitor_naturality {a b f g} η := by
    obtain ⟨F, rfl⟩ := TwoCells.exists_threeMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := TwoCells.exists_whiskerRight F (𝟙 b)
    rw [← eF₁]
    simp only [threeIso, TwoCells.threeMor_comp]
    refine (TwoCells.threeMor_eq_iff _ _).2 ?_
    exact nonempty_comp_iso_comp_of_isInducedFunctor h₁
      (isInducedFunctor_rightUnitEquivalence P C₀ g).1
      (isInducedFunctor_rightUnitEquivalence P C₀ f).1
      (F₂ := F.1) (G₂ := 𝟙 _) (H₂ := F.1)
      (isInducedFunctor_of_isRightUnit (isRightUnitBimodComposite_ofRightAction _)
        (isRightUnitBimodComposite_ofRightAction _) F.1.toHom)
      (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm) (Iso.refl _)
  pentagon f g h i := by
    obtain ⟨b₁, eb₁, hb₁⟩ := TwoCells.exists_whiskerRight
      (f := (f ≫ g) ≫ h) (f' := f ≫ g ≫ h)
      ⟨(associatorEquivalence P C₀ f g h).hom, (three_of_equivalence hS _).1⟩ i
    obtain ⟨b₃, eb₃, hb₃⟩ := TwoCells.exists_whiskerLeft f
      (g := (g ≫ h) ≫ i) (g' := g ≫ h ≫ i)
      ⟨(associatorEquivalence P C₀ g h i).hom, (three_of_equivalence hS _).1⟩
    simp only [threeIso]
    rw [← eb₁, ← eb₃]
    simp only [TwoCells.threeMor_comp]
    refine (TwoCells.threeMor_eq_iff _ _).2 ⟨Iso.symm ?_⟩
    exact (TwoCells.nonempty_iso_associator_pentagon _ _ _ _ _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ (f ≫ g) h i)
      (isAssociator_associatorEquivalence P C₀ f g (h ≫ i))
      (isAssociator_associatorEquivalence P C₀ f g h) hb₁
      (isAssociator_associatorEquivalence P C₀ f (g ≫ h) i)
      (isAssociator_associatorEquivalence P C₀ g h i) hb₃).some
  triangle {a b c} f g := by
    obtain ⟨L₁, eL₁, hL₁⟩ := TwoCells.exists_whiskerLeft f (g := 𝟙 b ≫ g) (g' := g)
      ⟨(leftUnitEquivalence P C₀ g).hom, (three_of_equivalence hS _).1⟩
    obtain ⟨R₁, eR₁, hR₁⟩ := TwoCells.exists_whiskerRight (f := f ≫ 𝟙 b) (f' := f)
      ⟨(rightUnitEquivalence P C₀ f).hom, (three_of_equivalence hS _).1⟩ g
    simp only [threeIso]
    rw [← eL₁, ← eR₁]
    simp only [TwoCells.threeMor_comp]
    exact (TwoCells.threeMor_eq_iff _ _).2 (TwoCells.nonempty_iso_associator_triangle
      _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f (𝟙 b) g)
      (isRightUnitBimodComposite_ofRightAction _) (isLeftUnitBimodComposite_ofLeftAction _)
      (isInducedFunctor_rightUnitEquivalence P C₀ f).1
      (isInducedFunctor_leftUnitEquivalence P C₀ g).1 hR₁ hL₁)

end BraidedDualizability.Reading

end
