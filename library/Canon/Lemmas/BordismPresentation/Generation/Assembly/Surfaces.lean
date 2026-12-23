/-
From handles between standard closed surfaces to all classes of 3-bordisms.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Closed
import Canon.Lemmas.BordismPresentation.Generation.Assembly.DiffeoClasses
import Canon.Lemmas.BordismPresentation.Generation.Assembly.HandleClasses
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Transported
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedForm
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueTransport

/-!
# The assembly on standard surfaces

For a model of the anomaly-free modular presentation in bordisms the standard closed sentences
give closed oriented surfaces.  Every closed sentence is a retract of a standard one and every
bordism of closed surfaces is a composite of diffeomorphisms and of pieces with one critical
point, so every class between values of sentences is the value of a paragraph as soon as, on the
standard surfaces, the diffeomorphisms and the handles of index zero and one are.

## Main definitions

* `BordismPresentation.Generation.standardSurface`: the surface of a standard closed sentence.

## Main results

* `BordismPresentation.Generation.isParagraphValue_of_surfaces`: the assembly.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.Generation

/-- The incoming boundary of a bordism. -/
private abbrev incoming {n : ℕ} {L M : ClosedOrientedManifold n} (_ : BordismB L M) :
    ClosedOrientedManifold n := L

variable (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- The value of the empty word is the empty manifold. -/
private instance isEmpty_incoming_closedStandard :
    IsEmpty (incoming (valueBordism φ.obj φ.hom (closedStandard []))).carrier := by
  first
    | exact ⟨fun x => nomatch x⟩
    | exact ⟨fun x => Empty.elim x⟩
    | exact ⟨fun x => PEmpty.elim x⟩
    | exact ⟨fun x => Fin.elim0 x⟩
    | ((conv => arg 1; whnf)
       infer_instance)

/-- The closed oriented surface which the model gives to the standard closed sentence of a list
of numbers of handles. -/
abbrev standardSurface (hs : List ℕ) : ClosedOrientedManifold 2 :=
  toSurface (valueBordism φ.obj φ.hom (closedStandard hs))

variable {φ}

/-- If every closed surface is identified with a standard one, every diffeomorphism between
standard values is realised, a bordism with one critical point is a handle of index zero or one
or the reverse of one, these handles between standard surfaces are values of paragraphs and these
values are closed under time reversal, then every class between values of sentences is the value
of a paragraph. -/
theorem isParagraphValue_of_surfaces
    (hcover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ) (e : L ≅ standardSurface φ hs),
      diffeoClasses 2 e.hom ∧ diffeoClasses 2 e.inv)
    (htime : ∀ {hs hs' : List ℕ}
      {c : (BordismBicat 1).evalSentence φ.obj φ.hom (closedStandard hs) ⟶
        (BordismBicat 1).evalSentence φ.obj φ.hom (closedStandard hs')},
      IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _ c →
        IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ (closedStandard hs')
          (closedStandard hs) (classTimeReverse c))
    (hone : ∀ ⦃L L' : ClosedOrientedManifold 2⦄ (W : BordismB L L') (f : W.carrier → ℝ) (a b : ℝ)
      (x₀ : W.carrier), IsMorseFunctionOn W f a b →
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {x₀} →
      handleClasses (Hom.mk W : L ⟶ L') ∨ handleClasses (Hom.mk W.reverse : L' ⟶ L))
    (hdiffeo : ∀ (hs hs' : List ℕ)
      (p : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
        (valueBordism φ.obj φ.hom (closedStandard hs'))),
      IsRealised φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs') p)
    (helem : ∀ {hs hs' : List ℕ} {x : standardSurface φ hs ⟶ standardSurface φ hs'},
      handleClasses x → IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ (closedStandard hs)
        (closedStandard hs') (toClass x))
    {a b : FreeMonoidalCategory PUnit.{1}} (f g : BinarySentence RibbonGen₁.{0} a b)
    (c : (BordismBicat 1).evalSentence φ.obj φ.hom f ⟶
      (BordismBicat 1).evalSentence φ.obj φ.hom g) :
    IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ f g c := by
  refine isParagraphValue_of_standard (exists_retract_closedStandard φ) (fun hs hs' z => ?_) f g c
  obtain ⟨x, rfl⟩ := toClass_surjective z
  refine property_of_handles (Z := standardSurface φ) (D := diffeoClasses 2)
    (P := fun i j x => IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ (closedStandard i)
      (closedStandard j) (toClass x))
    hcover (fun {i j k u v} hu hv => ?_)
    (fun x => Hom.reverse x) (fun x => Hom.reverse_reverse x)
    (fun x y => Hom.reverse_comp x y) (fun _ hx => diffeoClasses.reverse hx)
    (fun {i j u} hu => ?_) (fun _ _ ha hb hx => hx.translate ha hb)
    (fun G hG hDG hHG hRG {L L'} y => ?_) (fun {i j u} hu => ?_) helem x
  · exact (congrArg (IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _)
      (toClass_comp u v)).mpr (hu.comp hv)
  · exact (congrArg (IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _)
      (toClass_reverse u)).mpr (htime hu)
  · have := morphismProperty_eq_top_of_one_critical_point G hDG
      fun _ _ W f a b x₀ hf hx₀ => (hone W f a b x₀ hf hx₀).elim (hHG _)
        (fun h => hRG _ ((Hom.reverse_mk W).symm ▸ h))
    exact this ▸ trivial
  · obtain ⟨f, hf, rfl⟩ := hu
    exact (congrArg (IsParagraphValue (BordismBicat 1) φ.obj φ.hom φ.hom₂ _ _)
      (toClass_ofDiffeo f hf)).mpr (hdiffeo i j _).1

end BordismPresentation.Generation
