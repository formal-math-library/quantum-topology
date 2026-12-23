/-
Standard cells which cancel: their values and their classes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Head
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Standard cells which cancel

A new component joined to the following one, and a component split off and removed, have trivial
values in every model.  A pair of cells with trivial product of values, with a diffeomorphism
between them, has trivial product of classes.

## Main results

* `BordismPresentation.StandardPiece.paragraph_birth_join`,
  `BordismPresentation.StandardPiece.paragraph_split_death`: the trivial values.
* `BordismPresentation.StandardPiece.comp_eq_id_of_value`: the classes.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass
open TwoBordism (Class)
open StandardAction (IsComponentAction componentMod)

/-- Composable cells which are, up to equalities of their 1-cells, cells with trivial composite
have trivial composite. -/
theorem comp_eq_id_of_heq {C : Type*} [Category C] {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : Y ⟶ X} {f' : X' ⟶ Y'} {g' : Y' ⟶ X'} (hf : HEq f f') (hg : HEq g g')
    (e : f' ≫ g' = 𝟙 X') : f ≫ g = 𝟙 X := by
  subst hX hY
  rw [eq_of_heq hf, eq_of_heq hg, e]

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- **A new component joined to the following one is nothing.** -/
theorem paragraph_birth_join (b : ℕ) (hs : List ℕ) :
    φ.paragraph (birthPara (b :: hs)) ≫ φ.paragraph (joinPara 0 b hs) =
      𝟙 (φ.sentence (closedStandard (b :: hs))) :=
  comp_eq_id_of_heq (f' := StandardHandle.birth (dataOfModel φ) (b :: hs))
    (sentence_closedStandard_model φ _) (sentence_closedStandard_model φ _)
    ((paragraph_heq_dataValue φ _).trans (dataValue_birthPara_heq _ _).1)
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ 0 b hs).1)
    (StandardHandle.birth_join_first _ (biadjointLaw_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1)
        b hs)

/-- **A component split off at the start and removed is nothing.** -/
theorem paragraph_split_death (b : ℕ) (hs : List ℕ) :
    φ.paragraph (splitPara 0 b hs) ≫ φ.paragraph (deathPara (b :: hs)) =
      𝟙 (φ.sentence (closedStandard (b :: hs))) :=
  comp_eq_id_of_heq (f' := StandardHandle.splitFirst (dataOfModel φ) 0 b hs)
    (sentence_closedStandard_model φ _) (sentence_closedStandard_model φ _)
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq _ 0 b hs).2)
    ((paragraph_heq_dataValue φ _).trans (dataValue_birthPara_heq _ _).2)
    (StandardHandle.split_death_first _ (biadjointLaw_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1)
        b hs)

variable {φ} {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)

include H in
/-- **A trivial product of values gives a trivial product of classes.** -/
theorem comp_eq_id_of_value {A B B' : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    {y : standardSurface φ₀ B' ⟶ standardSurface φ₀ A}
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard A) (closedStandard B)}
    {q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard B') (closedStandard A)}
    (hx : toClass x = φ₀.paragraph p) (hy : toClass y = φ₀.paragraph q)
    (w : (standardSurface φ₀ B).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B').carrier)
    (hw : (standardSurface φ₀ B).orientation.Preserves (standardSurface φ₀ B').orientation w)
    (h : φ.paragraph p ≫ mapValue H w hw ≫ φ.paragraph q = 𝟙 _) :
    x ≫ Hom.ofDiffeo w hw ≫ y = 𝟙 _ := by
  obtain ⟨r, hr, hr₀⟩ := StandardAction.isLifted_map_ofDiffeo H w hw
  have key := H.le ((q.append r).append p) (.idCell (closedStandard A))
    (((N.evalParagraph_append φ.obj φ.hom φ.hom₂ (q.append r) p).trans
      ((congrArg (φ.paragraph p ≫ ·) ((N.evalParagraph_append φ.obj φ.hom φ.hom₂ q r).trans
        (congrArg (· ≫ φ.paragraph q) hr))).trans h)).trans
          rfl)
  refine toClass_injective ?_
  refine (toClass_comp x (Hom.ofDiffeo w hw ≫ y)).trans (Eq.trans ?_
    (toClass_id (S := closedValue φ₀ A)).symm)
  refine (congrArg₂ Class.vcomp hx ((toClass_comp (Hom.ofDiffeo w hw) y).trans
    (congrArg₂ Class.vcomp ((toClass_ofDiffeo w hw).trans hr₀.symm) hy))).trans ?_
  exact (((congrArg (φ₀.paragraph p ≫ ·)
    ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ q r).symm).trans
      ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ (q.append r) p).symm).trans
        key).trans rfl

end BordismPresentation.StandardPiece
