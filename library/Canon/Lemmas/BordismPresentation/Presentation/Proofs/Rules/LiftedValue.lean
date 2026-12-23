/-
Cells of a model whose classes in the bordism bicategory are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Marked
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Component

/-!
# Lifted cells

A 2-cell between the values of two sentences in a model `φ` lifts an isomorphism of their values
in the bordism bicategory when some paragraph has the cell as its value in `φ` and the class of
the mapping cylinder in `φ₀`.  If `φ` identifies only what `φ₀` identifies, a cell lifts only
isomorphisms of one class.

## Main definitions

* `BordismPresentation.IsLifted φ₀ φ f g x q`: the cell `x` lifts `q`.

## Main results

* `IsLifted.refl`, `IsLifted.comp`, `IsLifted.glue`, `IsLifted.assoc`: the operations.
* `IsLifted.class_eq`: uniqueness of the class.
* `IsLift.isLifted`: lifts of automorphisms are lifted cells.
-/

open CategoryTheory Bicategory BordismB
open BordismB.BordismBicat (monoidalCells)

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation
open TwoBordism (Class)

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)
  {a b c d : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}

/-- Some paragraph has the value `x` under `φ` and the class of the mapping cylinder of `q`
under `φ₀`. -/
def IsLifted (f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b)
    (x : φ.sentence f ⟶ φ.sentence g)
    (q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g)) : Prop :=
  ∃ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g,
    φ.paragraph p = x ∧ φ₀.paragraph p = Class.ofDiffeo q

variable {φ₀ φ}

/-- The identity lifts the identity. -/
theorem IsLifted.refl (f : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b) :
    IsLifted φ₀ φ f f (𝟙 _) (CollarDiffeo.refl _) :=
  ⟨.idCell f, ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ f,
    (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ f).trans (Class.ofDiffeo_refl _).symm⟩

/-- Composites of lifted cells. -/
theorem IsLifted.comp {f g h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    {x : φ.sentence f ⟶ φ.sentence g} {y : φ.sentence g ⟶ φ.sentence h} {q q'}
    (hx : IsLifted φ₀ φ f g x q) (hy : IsLifted φ₀ φ g h y q') :
    IsLifted φ₀ φ f h (x ≫ y) (q.trans q') := by
  obtain ⟨p, hp, hp₀⟩ := hx
  obtain ⟨p', hp', hp₀'⟩ := hy
  exact ⟨p'.append p,
    (N.evalParagraph_append φ.obj φ.hom φ.hom₂ p' p).trans (congrArg₂ (· ≫ ·) hp hp'),
    ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ p' p).trans
      ((congrArg₂ Class.vcomp hp₀ hp₀').trans (Class.vcomp_ofDiffeo q q'))⟩

/-- Lifted cells beside each other. -/
theorem IsLifted.glue {f f' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    {g g' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ b c}
    {x : φ.sentence f ⟶ φ.sentence f'} {y : φ.sentence g ⟶ φ.sentence g'} {q q'}
    (hx : IsLifted φ₀ φ f f' x q) (hy : IsLifted φ₀ φ g g' y q') :
    IsLifted φ₀ φ (g.comp f) (g'.comp f') (x ▷ φ.sentence g ≫ φ.sentence f' ◁ y)
      (glueDiffeo q q') := by
  obtain ⟨p, rfl, hp₀⟩ := hx
  obtain ⟨p', rfl, hp₀'⟩ := hy
  refine ⟨.single (.hcomp p' p), ?_, ?_⟩
  · simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]
  · refine Eq.trans (b := (φ₀.paragraph p) ▷ (BordismBicat 1).evalSentence φ₀.obj φ₀.hom g ≫
      (BordismBicat 1).evalSentence φ₀.obj φ₀.hom f' ◁ φ₀.paragraph p') ?_ ?_
    · simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf]
      rfl
    · exact (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans
        ((congrArg₂ Class.hglue hp₀ hp₀').trans (Class.hglue_ofDiffeo q q'))

/-- The inverse of a mapping cylinder is that of the inverse. -/
theorem inv_eq_ofDiffeo_symm {M N : ClosedOrientedManifold 1}
    {S T : BordismB M N} {c : Class S T} {c' : Class T S} {q : CollarDiffeo S T}
    (hc : c = Class.ofDiffeo q) (h : Class.vcomp c' c = Class.id _) :
    c' = Class.ofDiffeo q.symm := by
  subst hc
  exact (Class.vcomp_id _).symm.trans ((congrArg (Class.vcomp _)
    (Class.vcomp_ofDiffeo_symm q).symm).trans ((Class.vcomp_assoc _ _ _).symm.trans
      ((congrArg (fun c => Class.vcomp c (Class.ofDiffeo q.symm)) h).trans (Class.id_vcomp _))))

/-- The associator lifts the change of brackets. -/
theorem IsLifted.assoc (f : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b)
    (g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ b c)
    (h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ c d) :
    ∃ q, IsLifted φ₀ φ (h.comp (g.comp f)) ((h.comp g).comp f)
        (α_ (φ.sentence f) (φ.sentence g) (φ.sentence h)).hom q ∧
      IsLifted φ₀ φ ((h.comp g).comp f) (h.comp (g.comp f))
        (α_ (φ.sentence f) (φ.sentence g) (φ.sentence h)).inv q.symm ∧
      (∀ w, q (glueL _ _ (glueL _ _ w)) = glueL _ _ w) ∧
      (∀ w, q (glueL _ _ (glueR _ _ w)) = glueR _ _ (glueL _ _ w)) ∧
      ∀ w, q (glueR _ _ w) = glueR _ _ (glueR _ _ w) := by
  obtain ⟨Θ, hΘ, hl, hm, hr⟩ := (monoidalCells 1).associator
    ((BordismBicat 1).evalSentence φ₀.obj φ₀.hom f) ((BordismBicat 1).evalSentence φ₀.obj φ₀.hom g)
    ((BordismBicat 1).evalSentence φ₀.obj φ₀.hom h)
  obtain ⟨q, hq, hqΘ⟩ := exists_collarDiffeo_of_isMappingCylinder hΘ
  refine ⟨q, ⟨.ofSymInv (.assocComp h g f), ?_, ?_⟩, ⟨.ofSym (.assocComp h g f), ?_, ?_⟩,
    fun w => (hqΘ _).trans (hl w), fun w => (hqΘ _).trans (hm w),
    fun w => (hqΘ _).trans (hr w)⟩
  · simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    rfl
  · refine Eq.trans ?_ hq
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    rfl
  · simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    rfl
  · refine Eq.trans ?_ (inv_eq_ofDiffeo_symm hq
      (((BordismBicat 1).evalSymbol₂ φ₀.obj φ₀.hom (.assocComp h g f)).hom_inv_id))
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    rfl

/-- A cell lifts isomorphisms of one class. -/
theorem IsLifted.class_eq {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g,
      φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p')
    {x : φ.sentence f ⟶ φ.sentence g} {q q'}
    (h : IsLifted φ₀ φ f g x q) (h' : IsLifted φ₀ φ f g x q') :
    Class.ofDiffeo q = Class.ofDiffeo q' := by
  obtain ⟨p, hp, hp₀⟩ := h
  obtain ⟨p', hp', hp₀'⟩ := h'
  exact hp₀.symm.trans ((hle p p' (hp.trans hp'.symm)).trans hp₀')

/-- A lift of an automorphism is a lifted cell. -/
theorem IsLift.isLifted {k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}
    (hsurj : Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
    {u : Aut (φ.sentence k)} {q} (h : IsLift φ₀ φ u q) : IsLifted φ₀ φ k k u.hom q :=
  let ⟨p, hp⟩ := hsurj u.hom
  ⟨p, hp, h p hp⟩

end BordismPresentation
