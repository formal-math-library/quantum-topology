/-
Whiskerings of labelled 2-morphisms as centred bimodule categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus

/-!
# Whiskerings of labelled 2-morphisms

In the bicategory of labelled 1-morphisms of a presented space a horizontal composite with a
regular bimodule category gives the whiskering.

* `BraidedDualizability.LevelOne.exists_whiskerLeft`, `exists_whiskerRight`
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison P.complete B)
  {i j l : (oneLabels P).Bicat C₀}

/-- The regular bimodule category of the label of `f`. -/
abbrev regularTwo (f : i ⟶ j) :
    S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f) :=
  ⟨CenteredBimod.regular ((oneLabels P).label C₀ f).1, S.two_regular ((oneLabels P).label C₀ f).2⟩

/-- Whiskering on the left is a horizontal composite with the regular bimodule category. -/
theorem exists_whiskerLeft (f : i ⟶ j) {g g' : j ⟶ l}
    (N : S.Two (X := j.val) (Y := l.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g')) :
    ∃ Q, Nonempty (CenteredBimod.HComposite (regularTwo P C₀ f).1 N.1
        (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
        (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g')).2 Q.1) ∧
      f ◁ twoMor P C₀ N = twoMor P C₀ (f := f ≫ g) (g := f ≫ g') Q := by
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_hcomposite S
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g')).2
    (regularTwo P C₀ f).1 N.1 (regularTwo P C₀ f).2 N.2
  refine ⟨⟨Q, hQ⟩, ⟨c⟩, ?_⟩
  have h := twoMor_hcomp P C₀ (regularTwo P C₀ f) N ⟨Q, hQ⟩ c
  rwa [twoMor_regular P, id_whiskerRight, Category.id_comp] at h

/-- Whiskering on the right is a horizontal composite with the regular bimodule category. -/
theorem exists_whiskerRight {f f' : i ⟶ j}
    (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f'))
    (g : j ⟶ l) :
    ∃ Q, Nonempty (CenteredBimod.HComposite M.1 (regularTwo P C₀ g).1
        (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
        (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g)).2 Q.1) ∧
      twoMor P C₀ M ▷ g = twoMor P C₀ (f := f ≫ g) (g := f' ≫ g) Q := by
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_hcomposite S
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
    (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g)).2
    M.1 (regularTwo P C₀ g).1 M.2 (regularTwo P C₀ g).2
  refine ⟨⟨Q, hQ⟩, ⟨c⟩, ?_⟩
  have h := twoMor_hcomp P C₀ M (regularTwo P C₀ g) ⟨Q, hQ⟩ c
  rwa [twoMor_regular P, whiskerLeft_id, Category.comp_id] at h

end BraidedDualizability.LevelOne

end
