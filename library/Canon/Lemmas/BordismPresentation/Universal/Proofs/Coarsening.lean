/-
Evaluations of a presentation and of one with more relations.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.EvaluationEquivalence

/-!
# Presentations with other relations on the same computad

If two models of a presentation satisfy more relations, a homomorphism restricted along the first
over the larger relations and compared with evaluation in the second is so compared over the
smaller ones.

* `BordismPresentation.Universal.withRelations`: the presentation with other relations.
* `BordismPresentation.Universal.coarsenTransformation`: the comparison over the smaller relations.
-/

universe w₂ w₃ v₂ v₃ u₂ u₃ u

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

open Canon Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation.Free

variable (P : Canon.SymmetricMonoidalPresentation.{u})
  (R : ∀ {a b : Word P.Obj} {f g : Sentence P.Hom a b},
    P.toSymmetricMonoidalComputad.Paragraph f g → P.toSymmetricMonoidalComputad.Paragraph f g →
      Prop)

/-- The generators of a presentation with other relations. -/
abbrev withRelations : Canon.SymmetricMonoidalPresentation.{u} :=
  { P with Rel := @R }

variable {P R} {M : Type u₂} [Bicategory.{w₂, v₂} M] [SymmetricMonoidalBicategory M]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [SymmetricMonoidalBicategory C]
  {J₀ : P.Model M} {J : P.Model C} {Z : Canon.SymmetricMonoidalHomomorphism M C}

/-- A transformation from a restricted homomorphism to evaluation over other relations, read over
the given ones. -/
def coarsenTransformation {h₀ : ∀ {a b : Word P.Obj} {f g : Sentence P.Hom a b}
      {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}, R η θ →
        J₀.toInterpretation.eval₂ η = J₀.toInterpretation.eval₂ θ}
    {h : ∀ {a b : Word P.Obj} {f g : Sentence P.Hom a b}
      {η θ : P.toSymmetricMonoidalComputad.Paragraph f g}, R η θ →
        J.toInterpretation.eval₂ η = J.toInterpretation.eval₂ θ}
    (θ : SymmetricMonoidalTransformation
      (restrict (P := withRelations P R) ⟨J₀.toInterpretation, @h₀⟩ Z)
      (evalHomomorphism (P := withRelations P R) ⟨J.toInterpretation, @h⟩)) :
    SymmetricMonoidalTransformation (restrict J₀ Z) (evalHomomorphism J) where
  app a := θ.app ⟨a.word⟩
  naturality {a b} f := θ.naturality (a := ⟨a.word⟩) (b := ⟨b.word⟩) f
  naturality_naturality {a b f g} η := Quotient.inductionOn η fun x =>
    θ.naturality_naturality (a := ⟨a.word⟩) (b := ⟨b.word⟩) (f := f) (g := g)
      (cellMk (P := withRelations P R) (a := ⟨a.word⟩) (b := ⟨b.word⟩) x)
  naturality_id a := θ.naturality_id ⟨a.word⟩
  naturality_comp {a b c} f g :=
    θ.naturality_comp (a := ⟨a.word⟩) (b := ⟨b.word⟩) (c := ⟨c.word⟩) f g
  tensorCell a b := θ.tensorCell ⟨a.word⟩ ⟨b.word⟩
  unitCell := θ.unitCell
  tensorCell_natural {a a' b b'} f g :=
    θ.tensorCell_natural (a := ⟨a.word⟩) (a' := ⟨a'.word⟩) (b := ⟨b.word⟩) (b' := ⟨b'.word⟩) f g
  mbta1 a b c := θ.mbta1 ⟨a.word⟩ ⟨b.word⟩ ⟨c.word⟩
  mbta2 a := θ.mbta2 ⟨a.word⟩
  mbta3 a := θ.mbta3 ⟨a.word⟩
  bta1 a b := θ.bta1 ⟨a.word⟩ ⟨b.word⟩

end BordismPresentation.Universal
