/-
A comparison of models preserves loops and their operations.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Functional

/-!
# Comparisons and loops

Where every 2-cell between values of sentences is the value of a paragraph, a comparison of models
takes identities, inverses and loops at the ends of sentences and of words to the same.

* `BordismPresentation.Signature.ModelComparison.map_id`, `map_inLoop`, `map_outLoop`,
  `map_pairLoop`.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {B : SymMonBicat.{w', v', u₁'}} {φ : P.Model N} {ψ : P.Model B}

namespace ModelComparison

variable (π : ModelComparison φ ψ) (hφ : IsParagraphFull φ)

/-- A comparison takes the value of a structure symbol to its value. -/
theorem map_symbol {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (x : BinaryWord₂.Symbol P.gen₁ f g) :
    π.map (N.evalSymbol₂ φ.obj φ.hom x).hom = (B.evalSymbol₂ ψ.obj ψ.hom x).hom ∧
      π.map (N.evalSymbol₂ φ.obj φ.hom x).inv = (B.evalSymbol₂ ψ.obj ψ.hom x).inv :=
  ⟨π.map_paragraph (.single (.word (.sym x))), π.map_paragraph (.single (.word (.symInv x)))⟩

/-- A comparison takes identities to identities. -/
theorem map_id {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) :
    π.map (𝟙 (φ.sentence f)) = 𝟙 _ :=
  (π.map_symbol (.id f)).1

include hφ

/-- A comparison takes a loop at the incoming end to a loop at that end. -/
theorem map_inLoop {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b)
    (x : φ.sentence (.word (.sym (.id a))) ⟶ φ.sentence (.word (.sym (.id a)))) :
    π.map (inLoop x (φ.sentence f)) = inLoop (π.map x) (ψ.sentence f) := by
  obtain ⟨h₁, h₂⟩ := π.map_symbol (.rightUnitComp f)
  have h : π.map (f := f.comp (.word (.sym (.id a)))) (g := f.comp (.word (.sym (.id a))))
      (x ▷ φ.sentence f) = π.map x ▷ ψ.sentence f := by
    have h := π.map_hcomp hφ (𝟙 (φ.sentence f)) x
    simp only [π.map_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
    erw [Category.comp_id] at h
    exact h
  exact (π.map_comp hφ (g := f.comp (.word (.sym (.id a)))) _ _).trans (congrArg₂ (· ≫ ·) h₂
    ((π.map_comp hφ (g := f.comp (.word (.sym (.id a)))) _ _).trans (congrArg₂ (· ≫ ·) h h₁)))

/-- A comparison takes a loop at the outgoing end to a loop at that end. -/
theorem map_outLoop {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b)
    (y : φ.sentence (.word (.sym (.id b))) ⟶ φ.sentence (.word (.sym (.id b)))) :
    π.map (outLoop (φ.sentence f) y) = outLoop (ψ.sentence f) (π.map y) := by
  obtain ⟨h₁, h₂⟩ := π.map_symbol (.leftUnitComp f)
  have h : π.map (f := BinarySentence.comp (.word (.sym (.id b))) f)
      (g := BinarySentence.comp (.word (.sym (.id b))) f) (φ.sentence f ◁ y) =
        ψ.sentence f ◁ π.map y := by
    have h := π.map_hcomp hφ y (𝟙 (φ.sentence f))
    simp only [π.map_id, Bicategory.id_whiskerRight, Category.id_comp] at h
    erw [Category.id_comp] at h
    exact h
  exact (π.map_comp hφ (g := BinarySentence.comp (.word (.sym (.id b))) f) _ _).trans
    (congrArg₂ (· ≫ ·) h₂
      ((π.map_comp hφ (g := BinarySentence.comp (.word (.sym (.id b))) f) _ _).trans
        (congrArg₂ (· ≫ ·) h h₁)))

/-- A comparison takes a pair of loops to the pair of their values. -/
theorem map_pairLoop {a a' : FreeMonoidalCategory P.gen₀}
    (x : φ.sentence (.word (.sym (.id a))) ⟶ φ.sentence (.word (.sym (.id a))))
    (y : φ.sentence (.word (.sym (.id a'))) ⟶ φ.sentence (.word (.sym (.id a')))) :
    π.map (f := .word (.sym (.id (a.tensor a')))) (g := .word (.sym (.id (a.tensor a'))))
        (pairLoop N.monoidal.toTensorAssociator x y) =
      pairLoop B.monoidal.toTensorAssociator (π.map x) (π.map y) := by
  obtain ⟨h₁, h₂⟩ := π.map_symbol (.tensorUnit a a')
  let t := BinarySentence.tensor (BinarySentence.word (G₁ := P.gen₁) (.sym (.id a)))
    (BinarySentence.word (G₁ := P.gen₁) (.sym (.id a')))
  exact (π.map_comp hφ (g := t) _ _).trans (congrArg₂ (· ≫ ·) h₁
    ((π.map_comp hφ (g := t) _ _).trans (congrArg₂ (· ≫ ·) (π.map_tensor hφ x y) h₂)))

end ModelComparison

end BordismPresentation.Signature
