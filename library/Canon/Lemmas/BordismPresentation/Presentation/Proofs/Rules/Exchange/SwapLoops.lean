/-
The exchange of two components and a diffeomorphism behind a component, point by point.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereMotions
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Squares

/-!
# Exchanges point by point

The exchange of the first two components of a standard surface is the value of a diffeomorphism
which takes each of the two components to the other and keeps the later ones, point by point; a
diffeomorphism beside a further component keeps that component point by point.

## Main results

* `BordismPresentation.StandardPiece.exists_swap_points`: the exchange.
* `BordismPresentation.StandardPiece.exists_behind_points`: the diffeomorphism behind a component.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass
open TwoBordism (Class)
open StandardAction (IsComponentAction componentMod)

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)

attribute [local instance] Canon.Bridge.symMon

/-- Exchanges of equal 1-cells, read between equal composites, are equal. -/
theorem braidingHead_eq {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    {X X' Y Y' C C' : (Canon.SymmetricMonoidalBicategoryData.unit : B) ⟶
      Canon.SymmetricMonoidalBicategoryData.unit} (hX : X = X') (hY : Y = Y') (hC : C = C')
    (e : X ≫ Y ≫ C = X' ≫ Y' ≫ C') (e' : Y' ≫ X' ≫ C' = Y ≫ X ≫ C) :
    (α_ _ _ _).inv ≫ ((Canon.SymmetricMonoidalBicategory.endUnitBraiding X Y).hom ▷ C) ≫
        (α_ _ _ _).hom =
      eqToHom e ≫ ((α_ _ _ _).inv ≫
        ((Canon.SymmetricMonoidalBicategory.endUnitBraiding X' Y').hom ▷ C') ≫ (α_ _ _ _).hom) ≫
          (eqToHom e') := by
  subst hX hY hC
  simp

include H in
/-- **The exchange of the first two components is the value of a diffeomorphism** which
exchanges their points and keeps those of the later ones. -/
theorem exists_swap_points (a b : ℕ) (hs : List ℕ) :
    ∃ (σ : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (b :: a :: hs)).carrier)
      (hσ : (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves
        (standardSurface φ₀ (b :: a :: hs)).orientation σ),
      mapValue H σ hσ = ofClosed φ (Push.swapCell (dataOfModel φ) a b hs) ∧
      (∀ w, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) w)) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w))) ∧
      (∀ w, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
            (glueL (componentValue φ₀ b) (closedValue φ₀ hs) w))) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueL (componentValue φ₀ b) (closedValue φ₀ (a :: hs)) w)) ∧
      ∀ z, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
            (glueR (componentValue φ₀ b) (closedValue φ₀ hs) z))) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueR (componentValue φ₀ a) (closedValue φ₀ hs) z)) := by
  obtain ⟨σ₀, hσ₀, hv, -⟩ := exists_swap H a b hs
  obtain ⟨p, hp, qβ, hp₀, hl, hr⟩ := exists_paragraph_endUnitBraiding (φ₀ := φ₀) (φ := φ)
    (closedComponentSentence a) (closedComponentSentence b)
  have hβ : IsLifted φ₀ φ ((closedComponentSentence b).comp (closedComponentSentence a))
      ((closedComponentSentence a).comp (closedComponentSentence b)) _ qβ := ⟨p, hp, hp₀⟩
  obtain ⟨q₁, -, h₁, ha, hb, hc⟩ := IsLifted.assoc (φ₀ := φ₀) (φ := φ) (closedComponentSentence a)
    (closedComponentSentence b) (closedStandard hs)
  obtain ⟨q₂, h₂, -, ha', hb', hc'⟩ := IsLifted.assoc (φ₀ := φ₀) (φ := φ)
    (closedComponentSentence b) (closedComponentSentence a) (closedStandard hs)
  have e₁ := hβ.glue (IsLifted.refl (closedStandard hs))
  have e₂ := IsLifted.comp (g := (closedStandard hs).comp
    ((closedComponentSentence b).comp (closedComponentSentence a))) h₁ e₁
  have e₃ := IsLifted.comp e₂ h₂
  rw [whiskerLeft_id] at e₃
  erw [Category.comp_id, Category.assoc] at e₃
  have hq : IsLifted φ₀ φ (closedStandard (a :: b :: hs)) (closedStandard (b :: a :: hs))
      (mapValue H σ₀ hσ₀) ((q₁.symm.trans (glueDiffeo qβ (CollarDiffeo.refl _))).trans q₂) :=
    hv.symm ▸ e₃
  let q := (q₁.symm.trans (glueDiffeo qβ (CollarDiffeo.refl (closedValue φ₀ hs)))).trans q₂
  have hclass : (Hom.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q) :
      standardSurface φ₀ (a :: b :: hs) ⟶ standardSurface φ₀ (b :: a :: hs)) =
      Hom.ofDiffeo σ₀ hσ₀ := by
    refine toClass_injective (((toClass_ofDiffeo _ _).trans (congrArg Class.ofDiffeo
      (collarDiffeo_surfaceDiffeo q))).trans (Eq.trans ?_ (toClass_ofDiffeo σ₀ hσ₀).symm))
    exact IsLifted.class_eq (fun p p' => H.le p p') hq
      (StandardAction.isLifted_map_ofDiffeo H σ₀ hσ₀)
  refine ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, ?_, fun w => ?_, fun w => ?_, fun z => ?_⟩
  · refine Eq.trans ?_ ((hv.trans (braidingHead_eq (sentence_closedComponent_model φ a).symm
      (sentence_closedComponent_model φ b).symm (sentence_closedStandard_model φ hs) _ _)))
    show StandardAction.map H _ _ = StandardAction.map H _ _
    congr 1
  all_goals
    refine congrArg (surfaceEquiv _) ((congrArg q (Diffeomorph.symm_apply_apply _ _)).trans ?_)
  · refine (congrArg (fun x => q₂ (glueDiffeo qβ (CollarDiffeo.refl (closedValue φ₀ hs)) x))
      ((congrArg q₁.symm (ha w).symm).trans (q₁.toDiffeomorph.symm_apply_apply _))).trans ?_
    exact (congrArg q₂ ((glueDiffeo_glueL _ _ _).trans (congrArg (glueL _ _) (hl w)))).trans (hb' w)
  · refine (congrArg (fun x => q₂ (glueDiffeo qβ (CollarDiffeo.refl (closedValue φ₀ hs)) x))
      ((congrArg q₁.symm (hb w).symm).trans (q₁.toDiffeomorph.symm_apply_apply _))).trans ?_
    exact (congrArg q₂ ((glueDiffeo_glueL _ _ _).trans (congrArg (glueL _ _) (hr w)))).trans (ha' w)
  · refine (congrArg (fun x => q₂ (glueDiffeo qβ (CollarDiffeo.refl (closedValue φ₀ hs)) x))
      ((congrArg q₁.symm (hc z).symm).trans (q₁.toDiffeomorph.symm_apply_apply _))).trans ?_
    exact (congrArg q₂ (glueDiffeo_glueR _ _ _)).trans (hc' z)

include H in
/-- **A diffeomorphism behind a further component** keeps it point by point and moves the others
as it does. -/
theorem exists_behind_points (a : ℕ) {A B : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f) :
    ∃ (g : (standardSurface φ₀ (a :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (a :: B)).carrier)
      (hg : (standardSurface φ₀ (a :: A)).orientation.Preserves
        (standardSurface φ₀ (a :: B)).orientation g),
      mapValue H g hg = φ.sentence (closedComponentSentence a) ◁ mapValue H f hf ∧
      (∀ w, g (surfaceEquiv (closedValue φ₀ (a :: A))
          (glueL (componentValue φ₀ a) (closedValue φ₀ A) w)) =
        surfaceEquiv (closedValue φ₀ (a :: B))
          (glueL (componentValue φ₀ a) (closedValue φ₀ B) w)) ∧
      ∀ z, g (surfaceEquiv (closedValue φ₀ (a :: A))
          (glueR (componentValue φ₀ a) (closedValue φ₀ A) z)) =
        surfaceEquiv (closedValue φ₀ (a :: B))
          (glueR (componentValue φ₀ a) (closedValue φ₀ B)
            (collarDiffeo f hf z)) := by
  let b : CollarDiffeo (closedValue φ₀ A) (closedValue φ₀ B) := collarDiffeo f hf
  refine ⟨surfaceDiffeo (glueDiffeo (CollarDiffeo.refl (componentValue φ₀ a)) b),
    preserves_surfaceDiffeo _, ?_, fun w => ?_, fun z => ?_⟩
  · rw [mapValue_glue H _ b (collarDiffeo_surfaceDiffeo _), toMember_refl, QuotientGroup.mk_one,
      map_one]
    refine ((congrArg (CategoryStruct.comp · _) (id_whiskerRight _ _)).trans
      (Category.id_comp _)).trans ?_
    refine congrArg (φ.sentence (closedComponentSentence a) ◁ ·) ?_
    exact StandardAction.map_eq_of_homotopic H _ _ ((toClass_ofDiffeo _ _).trans
      (congrArg Class.ofDiffeo (collarDiffeo_surfaceDiffeo b))) (toClass_ofDiffeo f hf) (.refl _)
  · show surfaceEquiv _ (glueDiffeo _ b ((surfaceEquiv _).symm (surfaceEquiv _ _))) = _
    erw [Diffeomorph.symm_apply_apply, glueDiffeo_glueL]
    rfl
  · show surfaceEquiv _ (glueDiffeo _ b ((surfaceEquiv _).symm (surfaceEquiv _ _))) = _
    exact congrArg (surfaceEquiv _) ((congrArg (glueDiffeo _ b)
      (Diffeomorph.symm_apply_apply _ _)).trans (glueDiffeo_glueR _ _ _))

end BordismPresentation.StandardPiece
