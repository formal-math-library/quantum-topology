/-
Sentences whose normalisation is an equality.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Normal
import Canon.Lemmas.BordismPresentation.Universal.Carries

/-!
# Sentences normalised by equalities

Where the normalised values of the generating 1-morphisms are the values themselves, the
normalisation of a sentence may be an equality of 1-morphisms.  This is so for composites and
tensor products of such sentences, and a cell between two of them is its normalisation.

## Main definitions

* `BordismPresentation.Classification.IsEqNorm`: the normalisation of a sentence is an equality.

## Main results

* `BordismPresentation.Classification.IsEqNorm.comp`,
  `BordismPresentation.Classification.IsEqNorm.tensor`.
* `BordismPresentation.Classification.heq_normCell`: cells are their normalisations.
-/

universe w v t u

open CategoryTheory Bicategory

namespace BordismPresentation

namespace Classification

open BordismPresentation.Universal

variable {N : SymMonBicat.{w, v, t}} {G₀ : Type u}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {o : G₀ → N.carrier} {val : ∀ {a b}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}

/-- The normalisation of the value of the sentence `f` is an equality. -/
abbrev IsEqNorm {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) : Prop :=
  ∃ h : N.evalSentenceWith o (fun _ => 𝟙 _) (@val) f = N.normHom o (@val) f,
    N.normIso o (fun _ => 𝟙 _) (fun _ => Iso.refl _) (@val) f = eqToIso h

/-- The normalisation at a composite is an equality if it is so at the factors. -/
theorem IsEqNorm.comp {a b d : FreeMonoidalCategory G₀} {f : BinarySentence G₁ b d}
    {f' : BinarySentence G₁ a b} (hf : IsEqNorm (val := @val) f)
    (hf' : IsEqNorm (val := @val) f') : IsEqNorm (val := @val) (f.comp f') := by
  obtain ⟨h, e⟩ := hf
  obtain ⟨h', e'⟩ := hf'
  refine ⟨congrArg₂ (fun r s => r ≫ s) h' h, ?_⟩
  simp only [SymMonBicat.normIso, e, e']
  exact whiskerIso_eqToIso h' h

/-- The normalisation at a tensor product is an equality if it is so at the factors. -/
theorem IsEqNorm.tensor {a b a' b' : FreeMonoidalCategory G₀} {f : BinarySentence G₁ a b}
    {f' : BinarySentence G₁ a' b'} (hf : IsEqNorm (val := @val) f)
    (hf' : IsEqNorm (val := @val) f') : IsEqNorm (val := @val) (f.tensor f') := by
  obtain ⟨h, e⟩ := hf
  obtain ⟨h', e'⟩ := hf'
  refine ⟨congrArg₂ N.monoidal.tensorHom h h', ?_⟩
  simp only [SymMonBicat.normIso, e, e']
  exact tensorHomIso_eqToIso N.monoidal.toTensorAssociator h h'

/-- A cell between sentences normalised by equalities is its normalisation. -/
theorem heq_normCell {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (hf : IsEqNorm (val := @val) f) (hg : IsEqNorm (val := @val) g)
    (x : N.evalSentenceWith o (fun _ => 𝟙 _) (@val) f ⟶
      N.evalSentenceWith o (fun _ => 𝟙 _) (@val) g) :
    HEq x (N.normCell o (fun _ => 𝟙 _) (fun _ => Iso.refl _) (@val) x) := by
  obtain ⟨h, e⟩ := hf
  obtain ⟨h', e'⟩ := hg
  simp only [SymMonBicat.normCell, e, e']
  exact (eqToHom_conj_heq h.symm h' x).symm

end Classification

end BordismPresentation
