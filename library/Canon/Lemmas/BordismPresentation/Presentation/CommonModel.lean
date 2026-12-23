/-
The comparison of two models reduced to one model in which both factor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.KernelBending
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Reduction to one exhausting model

* `BordismPresentation.paragraph_eq_of_exhausting`: to show that paragraphs identified by `φ₀` are
  identified by `φ`, it is enough to treat in their place models `κ` in small bicategories, whose
  sentences exhaust the 1-morphisms up to
  isomorphism and whose paragraphs exhaust the 2-morphisms, and which identify only what `φ₀`
  identifies; and closed paragraphs are enough.

Cells of such a model are values of paragraphs, so each has one value under `φ₀`, and what is
built from the data of `κ` need not be built for `φ₀` again.
-/

universe w v u₁ w' v' u' u

open CategoryTheory Bicategory

namespace BordismPresentation

variable {N₀ : SymMonBicat.{w', v', u'}} {N : SymMonBicat.{w, v, u₁}}
  (φ₀ : anomalyFreeModularPresentation.{u}.Model N₀)
  (φ : anomalyFreeModularPresentation.{u}.Model N)

/-- **Reduction to one exhausting model.** -/
theorem paragraph_eq_of_exhausting 
    (hcore : ∀ (M : SymMonBicat.{u, u, u}) (κ : anomalyFreeModularPresentation.{u}.Model M),
      (∀ (a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀)
        (x : κ.word a ⟶ κ.word b),
        ∃ s : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b,
          Nonempty (κ.sentence s ≅ x)) →
      (∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀}
        (s t : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b),
        Function.Surjective fun p : Paragraph anomalyFreeModularPresentation.{u}.gen₂ s t =>
          κ.paragraph p) →
      (∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀}
        {s t : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b}
        (p q : Paragraph anomalyFreeModularPresentation.{u}.gen₂ s t),
        κ.paragraph p = κ.paragraph q → φ₀.paragraph p = φ₀.paragraph q) →
      ∀ {f g : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ .unit .unit}
        (p q : Paragraph anomalyFreeModularPresentation.{u}.gen₂ f g),
        φ₀.paragraph p = φ₀.paragraph q → κ.paragraph p = κ.paragraph q)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀}
    {f g : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b}
    (p q : Paragraph anomalyFreeModularPresentation.{u}.gen₂ f g)
    (hpq : φ₀.paragraph p = φ₀.paragraph q) : φ.paragraph p = φ.paragraph q := by
  refine paragraph_eq_of_closed φ₀ φ (fun {s t} r r' hr => ?_) p q hpq
  let P := commonPresentation φ₀ φ
  let ψ₀ : P.Model N₀ :=
    { obj := φ₀.obj, hom := φ₀.hom, hom₂ := φ₀.hom₂, rel_eq := fun _ _ hr => hr.1 }
  let ψ : P.Model N := { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂, rel_eq := fun _ _ hr => hr.2 }
  obtain ⟨F, hF⟩ := P.exists_isFree
  obtain ⟨κ, -, hs, hp, hiff⟩ := hF.exists_model
  let κ' : anomalyFreeModularPresentation.{u}.Model F :=
    { obj := κ.obj, hom := κ.hom, hom₂ := κ.hom₂,
      rel_eq := fun x y hxy => κ.rel_eq x y ⟨φ₀.rel_eq x y hxy, φ.rel_eq x y hxy⟩ }
  have e : κ.paragraph r = κ.paragraph r' :=
    hcore F κ' hs hp
      (fun x y hxy => Universal.paragraph_eq_of_forall ψ₀ ((hiff x y).1 hxy)) r r' hr
  exact Universal.paragraph_eq_of_forall ψ ((hiff r r').1 e)

end BordismPresentation
