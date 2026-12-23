/-
The exchange of two closed sentences is realised.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Marked

/-!
# Exchanging closed sentences

Closed sentences commute under composition by realised isomorphisms which exchange the two values.
This is the Eckmann-Hilton argument: a sentence moved by the left unitor into the right factor of
the product of two units commutes with one moved into the left factor, and the braiding carries the
one to the other.

## Main results

* `IsMarkedIso.swap`: two closed sentences commute, exchanging their marks.
-/

universe u v

open CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.Generation

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {A : Type v}

/-- A sentence on the product of two units, moved to the unit along the left unitor. -/
abbrev conjUnitor
    (X : BinarySentence G₁ (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
      (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)) :
    BinarySentence G₁ .unit .unit :=
  (BinarySentence.word (.sym (.leftUnitor .unit))).comp
    (X.comp (.word (.symInv (.leftUnitor .unit))))

/-- The mark of a sentence moved to the unit along the left unitor. -/
abbrev conjUnitorMark
    {X : BinarySentence G₁ (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
      (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)}
    (μ : A → (valueBordism o m X).carrier → Prop) :
    A → (valueBordism o m (conjUnitor X)).carrier → Prop :=
  markComp (markComp (noMark _) μ) (noMark _)

namespace IsMarkedIso

section

variable {X Y : BinarySentence G₁ (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
  (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)}
  {μ : A → (valueBordism o m X).carrier → Prop} {ν : A → (valueBordism o m Y).carrier → Prop}

/-- Isomorphic sentences stay isomorphic when moved to the unit. -/
theorem conjUnitor_congr (h : IsMarkedIso o m t X Y μ ν) :
    IsMarkedIso o m t (conjUnitor X) (conjUnitor Y) (conjUnitorMark μ) (conjUnitorMark ν) :=
  ((refl _ _).glue h).glue (refl _ _)

/-- A composite of two sentences moved to the unit is the moved composite. -/
theorem conjUnitor_comp (μ : A → (valueBordism o m X).carrier → Prop)
    (ν : A → (valueBordism o m Y).carrier → Prop) :
    IsMarkedIso o m t ((conjUnitor X).comp (conjUnitor Y)) (conjUnitor (X.comp Y))
      (markComp (conjUnitorMark ν) (conjUnitorMark μ)) (conjUnitorMark (markComp ν μ)) := by
  refine (assoc _ _ _ _ _ _).trans ?_
  refine ((refl _ _).glue ((assoc _ _ _ _ _ _).symm.trans
    (((assoc _ _ _ _ _ _).symm.trans
      (((leftUnitorUnit _).symm.glue (refl _ _)).trans (leftUnit _ _))).glue (refl _ _)))).trans ?_
  exact (assoc _ _ _ _ _ _).symm.trans ((assoc _ _ _ _ _ _).glue (refl _ _))

/-- An identity moved to the unit is an identity. -/
theorem conjUnitor_id :
    IsMarkedIso (A := A) o m t
      (conjUnitor (BinarySentence.id (G₁ := G₁)
        (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)))
      (BinarySentence.id .unit) (conjUnitorMark (noMark _)) (noMark _) :=
  ((rightUnit _ _).glue (refl _ _)).trans (leftUnitorCounit _)

end

variable (f g : BinarySentence G₁ .unit .unit) (μ : A → (valueBordism o m f).carrier → Prop)
  (ν : A → (valueBordism o m g).carrier → Prop)

/-- A closed sentence is the sentence in the right factor, moved to the unit. -/
theorem conjUnitor_right :
    IsMarkedIso o m t (conjUnitor ((BinarySentence.id .unit).tensor g)) g
      (conjUnitorMark (markTensor (noMark _) ν)) ν := by
  refine (assoc _ _ _ _ _ _).trans (((refl _ _).glue (leftUnitNat g ν)).trans ?_)
  exact (assoc _ _ _ _ _ _).symm.trans
    (((leftUnitorCounit _).glue (refl _ _)).trans (leftUnit _ _))

/-- Sentences in different factors commute. -/
theorem tensor_comm :
    IsMarkedIso o m t
      ((f.tensor (BinarySentence.id .unit)).comp ((BinarySentence.id .unit).tensor g))
      (((BinarySentence.id .unit).tensor g).comp (f.tensor (BinarySentence.id .unit)))
      (markComp (markTensor (noMark _) ν) (markTensor μ (noMark _)))
      (markComp (markTensor μ (noMark _)) (markTensor (noMark _) ν)) :=
  ((tensorator _ _ _ _ _ _ _ _).symm.trans ((leftUnit _ _).sum (rightUnit _ _))).trans
    ((tensorator _ _ _ _ _ _ _ _).symm.trans ((rightUnit _ _).sum (leftUnit _ _))).symm

/-- The sentence in the left factor, moved to the unit, commutes with every closed sentence. -/
theorem conjUnitor_left_comm :
    IsMarkedIso o m t ((conjUnitor (f.tensor (BinarySentence.id .unit))).comp g)
      (g.comp (conjUnitor (f.tensor (BinarySentence.id .unit))))
      (markComp ν (conjUnitorMark (markTensor μ (noMark _))))
      (markComp (conjUnitorMark (markTensor μ (noMark _))) ν) :=
  (((conjUnitor_right g ν).symm.glue (refl _ _)).trans (conjUnitor_comp _ _)).trans
    ((tensor_comm f g μ ν).conjUnitor_congr.trans
      ((conjUnitor_comp _ _).symm.trans ((refl _ _).glue (conjUnitor_right g ν))))

/-- The braiding carries the sentence in the left factor to the sentence itself. -/
theorem conjUnitor_left :
    IsMarkedIso o m t f (conjUnitor (f.tensor (BinarySentence.id .unit))) μ
      (conjUnitorMark (markTensor μ (noMark _))) := by
  have hb : IsMarkedIso o m t
      ((conjUnitor (BinarySentence.word (.sym (.braid .unit .unit)))).comp f)
      ((conjUnitor (f.tensor (BinarySentence.id .unit))).comp
        (conjUnitor (BinarySentence.word (.sym (.braid .unit .unit)))))
      (markComp μ (conjUnitorMark (noMark _)))
      (markComp (conjUnitorMark (noMark _)) (conjUnitorMark (markTensor μ (noMark _)))) :=
    (((conjUnitor_right f μ).symm.glue (refl _ _)).trans (conjUnitor_comp _ _)).trans
      ((braidNat (BinarySentence.id .unit) f (noMark _) μ).conjUnitor_congr.trans
        (conjUnitor_comp _ _).symm)
  have hy : IsMarkedIso (A := A) o m t (BinarySentence.id .unit)
      ((conjUnitor (BinarySentence.word (.symInv (.braid .unit .unit)))).comp
        (conjUnitor (BinarySentence.word (.sym (.braid .unit .unit)))))
      (noMark _) (markComp (conjUnitorMark (noMark _)) (conjUnitorMark (noMark _))) :=
    (((conjUnitor_comp _ _).trans (braidUnit _ _).symm.conjUnitor_congr).trans
      conjUnitor_id).symm
  refine (((rightUnit f μ).symm.trans ((refl _ _).glue hy)).trans
    (assoc _ _ _ _ _ _).symm).trans ?_
  refine ((hb.trans (conjUnitor_left_comm f _ μ _)).glue (refl _ _)).trans ?_
  exact ((assoc _ _ _ _ _ _).trans ((refl _ _).glue hy.symm)).trans (rightUnit _ _)

/-- **Closed sentences commute.**  A realised isomorphism exchanges the two marks. -/
theorem swap :
    IsMarkedIso o m t (g.comp f) (f.comp g) (markComp μ ν) (markComp ν μ) :=
  ((((conjUnitor_left f μ).glue (refl g ν)).trans
    (conjUnitor_left_comm f g μ ν).symm).trans
    ((refl g ν).glue (conjUnitor_left f μ).symm))

end IsMarkedIso

end BordismPresentation.Generation
