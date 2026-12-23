/-
Values of the generators of the ribbon presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Values of the generators of the ribbon presentation

The ribbon, modular and anomaly-free modular presentations have the same generators.  Values for
them in a symmetric monoidal bicategory `N` are an object `A`, a 1-cell for each generating
1-morphism and a 2-cell for each generating 2-morphism.  When the values of the formal inverses are
inverse, they are the object, the four 1-cells, the five invertible and the eight further 2-cells
of exactly one `ModularObjectData N`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

open RibbonGen₁ RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}}

/-- Values for the generators of the ribbon presentation: an object of `N`, and cells of `N`
between the values of the sources and the targets of the generators. -/
abbrev GeneratorValues (N : SymMonBicat.{w, v, u₁}) :=
  Σ (A : N.carrier) (h : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
      (N.evalWord (fun _ => A) a ⟶ N.evalWord (fun _ => A) b)),
    ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → (N.evalSentence (fun _ => A) h f ⟶ N.evalSentence (fun _ => A) h g)

/-- Values of the generators which are those of the data, one by one, are those of the data. -/
private theorem generatorValues_eq (D : ModularObjectData N)
    (h : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
      (N.evalWord (fun _ => D.obj) a ⟶ N.evalWord (fun _ => D.obj) b))
    (h₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g →
        (N.evalSentence (fun _ => D.obj) h f ⟶ N.evalSentence (fun _ => D.obj) h g))
    (e : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} (x : RibbonGen₁.{u} a b),
      h x = dataHom D x)
    (e₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      (x : RibbonGen₂ f g), HEq (h₂ x) (dataHom₂ D x)) :
    (⟨D.obj, dataHom D, dataHom₂ D⟩ : GeneratorValues N) = ⟨D.obj, h, h₂⟩ := by
  obtain rfl : @h = @dataHom _ D := by
    funext a b x
    exact e x
  obtain rfl : @h₂ = @dataHom₂ _ D := by
    funext a b f g x
    exact eq_of_heq (e₂ x)
  rfl

/-- Values for the generators in which the formal inverses of the associator, the unitors, the
braiding and the twist are inverse come from exactly one family of data of `N`. -/
theorem existsUnique_modularObjectData (V : GeneratorValues.{w, v, u₁, u} N)
    (hα : V.2.2 alpha ≫ V.2.2 alphaInv = 𝟙 _ ∧ V.2.2 alphaInv ≫ V.2.2 alpha = 𝟙 _)
    (hl : V.2.2 lam ≫ V.2.2 lamInv = 𝟙 _ ∧ V.2.2 lamInv ≫ V.2.2 lam = 𝟙 _)
    (hr : V.2.2 rho ≫ V.2.2 rhoInv = 𝟙 _ ∧ V.2.2 rhoInv ≫ V.2.2 rho = 𝟙 _)
    (hβ : V.2.2 beta ≫ V.2.2 betaInv = 𝟙 _ ∧ V.2.2 betaInv ≫ V.2.2 beta = 𝟙 _)
    (hθ : V.2.2 theta ≫ V.2.2 thetaInv = 𝟙 _ ∧ V.2.2 thetaInv ≫ V.2.2 theta = 𝟙 _) :
    ∃! D : ModularObjectData N, (⟨D.obj, dataHom D, dataHom₂ D⟩ : GeneratorValues N) = V := by
  let D : ModularObjectData N :=
    { obj := V.1, mul := V.2.1 pants, comul := V.2.1 copants, unit := V.2.1 cup
      counit := V.2.1 cap, assoc := ⟨V.2.2 alpha, V.2.2 alphaInv, hα.1, hα.2⟩
      leftUnit := ⟨V.2.2 lam, V.2.2 lamInv, hl.1, hl.2⟩
      rightUnit := ⟨V.2.2 rho, V.2.2 rhoInv, hr.1, hr.2⟩
      braid := ⟨V.2.2 beta, V.2.2 betaInv, hβ.1, hβ.2⟩
      twist := ⟨V.2.2 theta, V.2.2 thetaInv, hθ.1, hθ.2⟩
      eta := V.2.2 eta, epsilon := V.2.2 epsilon, etaDagger := V.2.2 etaDagger
      epsilonDagger := V.2.2 epsilonDagger, nu := V.2.2 nu, mu := V.2.2 mu
      nuDagger := V.2.2 nuDagger, muDagger := V.2.2 muDagger }
  refine ⟨D, generatorValues_eq D V.2.1 V.2.2 (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl), ?_⟩
  rintro D' rfl
  rfl

end BordismPresentation
