/-
Births and deaths are natural for the values of diffeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.BirthKernel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Laws

/-!
# Naturality of births and deaths

A birth commutes with every cell placed on the other components, in every model.  Hence the values
of diffeomorphisms commute with births and deaths: another diffeomorphism on the side of the new
component differs by one in the kernel of the birth, which is homotopic to the identity.

## Main results

* `BordismPresentation.StandardPiece.paragraph_birthPara_natural`,
  `paragraph_deathPara_natural`: interchange.
* `BordismPresentation.StandardPiece.natural_birth`, `natural_death`: naturality of the values.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)
  {hs hs' : List ℕ}

/-- The value of a cell whiskered into the unit, past another cell. -/
theorem unitCell_natural {B : Type u₁} [Bicategory.{w, v} B] {a : B} {S C C' : a ⟶ a}
    (K : 𝟙 a ⟶ S) (c : C ⟶ C') :
    ((λ_ C).inv ≫ K ▷ C) ≫ S ◁ c = c ≫ (λ_ C').inv ≫ K ▷ C' := by
  rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- The value of a cell whiskered out of the unit, past another cell. -/
theorem unitCell_natural' {B : Type u₁} [Bicategory.{w, v} B] {a : B} {S C C' : a ⟶ a}
    (K : S ⟶ 𝟙 a) (c : C ⟶ C') :
    (K ▷ C ≫ (λ_ C).hom) ≫ c = S ◁ c ≫ K ▷ C' ≫ (λ_ C').hom := by
  rw [Category.assoc, ← leftUnitor_naturality, whisker_exchange_assoc]

/-- The value of a birth is one cell out of the unit beside the identity. -/
theorem exists_birthPara_value :
    ∃ K, ∀ hs, φ.paragraph (birthPara hs) =
      (λ_ (φ.sentence (closedStandard hs))).inv ≫ K ▷ φ.sentence (closedStandard hs) := by
  refine ⟨N.evalParagraph φ.obj φ.hom φ.hom₂ (.ofGen .nu) ≫
    φ.sentence RibbonGen₁.u ◁ (λ_ (φ.sentence RibbonGen₁.e)).inv, fun hs => ?_⟩
  refine (evalParagraph_seq _ _ _ _ _ _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp _) (evalParagraph_seq _ _ _ _ _ _ _ _)).trans ?_
  erw [evalParagraph_whiskerLeft, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    comp_whiskerRight]
  rfl

/-- The value of a death is one cell into the unit beside the identity. -/
theorem exists_deathPara_value :
    ∃ K, ∀ hs, φ.paragraph (deathPara hs) =
      K ▷ φ.sentence (closedStandard hs) ≫ (λ_ (φ.sentence (closedStandard hs))).hom := by
  refine ⟨φ.sentence RibbonGen₁.u ◁ (λ_ (φ.sentence RibbonGen₁.e)).hom ≫
    N.evalParagraph φ.obj φ.hom φ.hom₂ (.ofGen .nuDagger), fun hs => ?_⟩
  refine (evalParagraph_seq _ _ _ _ _ _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp _) (evalParagraph_seq _ _ _ _ _ _ _ _)).trans ?_
  erw [evalParagraph_whiskerLeft, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    comp_whiskerRight, Category.assoc]
  rfl

/-- **A birth commutes with every cell on the other components.** -/
theorem paragraph_birthPara_natural
    (c : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (birthPara hs) ≫ φ.sentence (closedComponentSentence 0) ◁ c =
      c ≫ φ.paragraph (birthPara hs') := by
  obtain ⟨K, hK⟩ := exists_birthPara_value φ
  rw [hK hs, hK hs']
  exact unitCell_natural K c

/-- **A death commutes with every cell on the other components.** -/
theorem paragraph_deathPara_natural
    (c : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')) :
    φ.paragraph (deathPara hs) ≫ c =
      φ.sentence (closedComponentSentence 0) ◁ c ≫ φ.paragraph (deathPara hs') := by
  obtain ⟨K, hK⟩ := exists_deathPara_value φ
  exact ((congrArg (· ≫ c) (hK hs)).trans (unitCell_natural' K c)).trans
    (congrArg (CategoryStruct.comp _) (hK hs').symm)

section Values

open scoped Manifold ContDiff
open Surgery StandardAction
open TwoBordism (Class)

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}

/-- A diffeomorphism of standard surfaces beside a new sphere. -/
theorem exists_keep (f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ hs').carrier)
    (hf : (standardSurface φ₀ hs).orientation.Preserves (standardSurface φ₀ hs').orientation f) :
    ∃ (g₀ : (standardSurface φ₀ (0 :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (0 :: hs')).carrier)
      (hg₀ : (standardSurface φ₀ (0 :: hs)).orientation.Preserves
        (standardSurface φ₀ (0 :: hs')).orientation g₀),
      toClass (Hom.ofDiffeo g₀ hg₀) = Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl
        (valueBordism φ₀.obj φ₀.hom (closedComponentSentence 0))) (collarDiffeo f hf)) ∧
      toClass (Hom.ofDiffeo g₀ hg₀) = φ₀.sentence (closedComponentSentence 0) ◁
        (toClass (Hom.ofDiffeo f hf) :
          φ₀.sentence (closedStandard hs) ⟶ φ₀.sentence (closedStandard hs')) := by
  let q := glueDiffeo (CollarDiffeo.refl
    (valueBordism φ₀.obj φ₀.hom (closedComponentSentence 0))) (collarDiffeo f hf)
  have hc : collarDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q) = q :=
    CollarDiffeo.ext fun x => by
      show (surfaceEquiv _).symm (surfaceDiffeo q (surfaceEquiv _ x)) = q x
      simp [surfaceDiffeo]
  have h₁ : toClass (Hom.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)) =
      Class.ofDiffeo q := (toClass_ofDiffeo _ _).trans (congrArg _ hc)
  refine ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, h₁, h₁.trans (Eq.symm ?_)⟩
  refine ((Category.id_comp _).symm.trans
    (congrArg (CategoryStruct.comp · _) (id_whiskerRight _ _).symm)).trans
    ((Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans ?_)
  exact (congrArg₂ Class.hglue (Class.ofDiffeo_refl _).symm (toClass_ofDiffeo f hf)).trans
    (Class.hglue_ofDiffeo _ _)

/-- Isomorphisms homotopic as diffeomorphisms of surfaces are homotopic. -/
theorem homotopic_collarDiffeo {A B : List ℕ}
    {g g' : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier}
    {hg : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation g}
    {hg' : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation g'}
    (h : (g.toHomeomorph : C((standardSurface φ₀ A).carrier,
      (standardSurface φ₀ B).carrier)).Homotopic g'.toHomeomorph) :
    ((collarDiffeo g hg).toDiffeomorph.toHomeomorph :
      C((standardBordism φ₀ A).carrier, (standardBordism φ₀ B).carrier)).Homotopic
        (collarDiffeo g' hg').toDiffeomorph.toHomeomorph :=
  ((ContinuousMap.Homotopic.refl ((surfaceEquiv (standardBordism φ₀ B)).symm.toHomeomorph :
      C((standardSurface φ₀ B).carrier, (standardBordism φ₀ B).carrier))).comp h).comp
    (ContinuousMap.Homotopic.refl ((surfaceEquiv (standardBordism φ₀ A)).toHomeomorph :
      C((standardBordism φ₀ A).carrier, (standardSurface φ₀ A).carrier)))

variable {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)
  (f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ hs').carrier)
  (hf : (standardSurface φ₀ hs).orientation.Preserves (standardSurface φ₀ hs').orientation f)
  (g : (standardSurface φ₀ (0 :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (standardSurface φ₀ (0 :: hs')).carrier)
  (hg : (standardSurface φ₀ (0 :: hs)).orientation.Preserves
    (standardSurface φ₀ (0 :: hs')).orientation g)
include H

/-- The value of a diffeomorphism beside a new sphere is the whiskered value. -/
theorem map_keep {g₀ hg₀}
    (h : toClass (Hom.ofDiffeo g₀ hg₀) = Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl
      (valueBordism φ₀.obj φ₀.hom (closedComponentSentence 0))) (collarDiffeo f hf))) :
    map H (A := 0 :: hs) (B := 0 :: hs') _ (diffeoClasses.ofDiffeo g₀ hg₀) =
      φ.sentence (closedComponentSentence 0) ◁ map H _ (diffeoClasses.ofDiffeo f hf) := by
  refine (map_glue H (h := 0) (A := hs) (B := hs') (diffeoClasses.ofDiffeo g₀ hg₀)
    (diffeoClasses.ofDiffeo f hf) _ h (toClass_ofDiffeo f hf)).trans ?_
  rw [toMember_refl, QuotientGroup.mk_one, map_one]
  exact (congrArg (CategoryStruct.comp · _) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- **The values commute with births.** -/
theorem natural_birth (hb : IsBirth (Cell.cls φ₀ (.birth hs)))
    (hcomm : CategoryStruct.comp (Cell.cls φ₀ (.birth hs)) (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := standardSurface φ₀ hs) (Hom.ofDiffeo f hf)
        (Cell.cls φ₀ (.birth hs'))) :
    φ.paragraph (birthPara hs) ≫ map H (A := 0 :: hs) (B := 0 :: hs') _
        (diffeoClasses.ofDiffeo g hg) =
      map H _ (diffeoClasses.ofDiffeo f hf) ≫ φ.paragraph (birthPara hs') := by
  obtain ⟨g₀, hg₀, hq, hyc⟩ := exists_keep f hf
  have h₀ : CategoryStruct.comp (Cell.cls φ₀ (.birth hs)) (Hom.ofDiffeo g₀ hg₀) =
      CategoryStruct.comp (X := standardSurface φ₀ hs) (Hom.ofDiffeo f hf)
        (Cell.cls φ₀ (.birth hs')) := by
    refine toClass_injective ?_
    refine (toClass_comp _ _).trans (Eq.trans ?_ (toClass_comp _ _).symm)
    refine (congrArg₂ Class.vcomp (Cell.toClass_cls φ₀ (.birth hs)) hyc).trans
      (Eq.trans ?_ (congrArg (Class.vcomp _) (Cell.toClass_cls φ₀ (.birth hs')).symm))
    exact paragraph_birthPara_natural φ₀ _
  have hh : (g.toHomeomorph : C((standardSurface φ₀ (0 :: hs)).carrier,
      (standardSurface φ₀ (0 :: hs')).carrier)).Homotopic g₀.toHomeomorph := by
    have hu := hb.homotopic_id_of_comp_eq (u := g.trans g₀.symm)
      (hu := preserves_trans hg (preserves_symm g₀ hg₀)) (by
        refine (congrArg (CategoryStruct.comp _)
          (ofDiffeo_comp g hg g₀.symm (preserves_symm g₀ hg₀)).symm).trans
          ((Category.assoc _ _ _).symm.trans
          ((congrArg (CategoryStruct.comp · _) (hcomm.trans h₀.symm)).trans
            ((Category.assoc _ _ _).trans ?_)))
        refine Eq.trans (congrArg _ ((ofDiffeo_comp g₀ hg₀ _ _).trans ?_)) (Category.comp_id _)
        refine Eq.trans ?_ (Hom.ofDiffeo_refl _)
        congr 1
        exact Diffeomorph.ext g₀.symm_apply_apply)
    have := (ContinuousMap.Homotopic.refl (g₀.toHomeomorph :
      C((standardSurface φ₀ (0 :: hs)).carrier,
        (standardSurface φ₀ (0 :: hs')).carrier))).comp hu
    convert this using 1 <;> ext z <;> simp
  refine Eq.trans (congrArg _ ((map_eq_of_homotopic H _ _ (toClass_ofDiffeo g hg)
    (toClass_ofDiffeo g₀ hg₀) (homotopic_collarDiffeo hh)).trans (map_keep φ H f hf hq))) ?_
  exact paragraph_birthPara_natural φ _

/-- **The values commute with deaths.** -/
theorem natural_death (hb : IsBirth (Hom.reverse (Cell.cls φ₀ (.death hs')) :
      standardSurface φ₀ hs' ⟶ standardSurface φ₀ (0 :: hs')))
    (hcomm : CategoryStruct.comp (Cell.cls φ₀ (.death hs)) (Hom.ofDiffeo f hf) =
      CategoryStruct.comp (X := standardSurface φ₀ (0 :: hs)) (Hom.ofDiffeo g hg)
        (Cell.cls φ₀ (.death hs'))) :
    φ.paragraph (deathPara hs) ≫ map H _ (diffeoClasses.ofDiffeo f hf) =
      map H (A := 0 :: hs) (B := 0 :: hs') _ (diffeoClasses.ofDiffeo g hg) ≫
        φ.paragraph (deathPara hs') := by
  obtain ⟨g₀, hg₀, hq, hyc⟩ := exists_keep f hf
  have h₀ : CategoryStruct.comp (Cell.cls φ₀ (.death hs)) (Hom.ofDiffeo f hf) =
      CategoryStruct.comp (X := standardSurface φ₀ (0 :: hs)) (Hom.ofDiffeo g₀ hg₀)
        (Cell.cls φ₀ (.death hs')) := by
    refine toClass_injective ?_
    refine (toClass_comp _ _).trans (Eq.trans ?_ (toClass_comp _ _).symm)
    refine (congrArg (Class.vcomp · _) (Cell.toClass_cls φ₀ (.death hs))).trans
      (Eq.trans ?_ (congrArg₂ Class.vcomp hyc (Cell.toClass_cls φ₀ (.death hs'))).symm)
    exact paragraph_deathPara_natural φ₀ _
  have hh : (g.toHomeomorph : C((standardSurface φ₀ (0 :: hs)).carrier,
      (standardSurface φ₀ (0 :: hs')).carrier)).Homotopic g₀.toHomeomorph := by
    have hu := hb.homotopic_id_of_reverse_comp_eq (u := g₀.symm.trans g)
      (hu := preserves_trans (preserves_symm g₀ hg₀) hg) (by
        refine (congrArg (CategoryStruct.comp · _)
          (ofDiffeo_comp g₀.symm (preserves_symm g₀ hg₀) g hg).symm).trans
          ((Category.assoc _ _ _).trans
          ((congrArg (CategoryStruct.comp _) (hcomm.symm.trans h₀)).trans
            ((Category.assoc _ _ _).symm.trans ?_)))
        refine Eq.trans (congrArg (CategoryStruct.comp · _)
          ((ofDiffeo_comp g₀.symm (preserves_symm g₀ hg₀) _ _).trans ?_)) (Category.id_comp _)
        refine Eq.trans ?_ (Hom.ofDiffeo_refl _)
        congr 1
        exact Diffeomorph.ext g₀.apply_symm_apply)
    have := hu.comp (ContinuousMap.Homotopic.refl (g₀.toHomeomorph :
      C((standardSurface φ₀ (0 :: hs)).carrier,
        (standardSurface φ₀ (0 :: hs')).carrier)))
    convert this using 1 <;> ext z <;> simp
  refine Eq.trans ?_ (congrArg (CategoryStruct.comp · _) ((map_eq_of_homotopic H _ _
    (toClass_ofDiffeo g hg) (toClass_ofDiffeo g₀ hg₀) (homotopic_collarDiffeo hh)).trans
      (map_keep φ H f hf hq))).symm
  exact paragraph_deathPara_natural φ _

end Values

end BordismPresentation.StandardPiece
