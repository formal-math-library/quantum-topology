/-
Closed paragraphs decide whether one model identifies at least what another identifies.
-/
import Canon.Lemmas.BordismPresentation.Presentation.BendingFree
import Canon.Lemmas.BordismPresentation.Universal.Homomorphism

/-!
# Kernels of models are decided on closed paragraphs

* `BordismPresentation.paragraph_eq_of_closed`: for two models `φ₀` and `φ` of the anomaly-free
  modular presentation, if closed paragraphs with one value under `φ₀` have one value under `φ`,
  then all parallel paragraphs with one value under `φ₀` have one value under `φ`.

The proof bends in a bicategory free on the presentation whose relations are the pairs of
paragraphs identified by both models.
-/

universe w v u₁ w' v' u' u

open CategoryTheory Bicategory

namespace BordismPresentation

variable {N₀ : SymMonBicat.{w', v', u'}} {N : SymMonBicat.{w, v, u₁}}
  (φ₀ : anomalyFreeModularPresentation.{u}.Model N₀)
  (φ : anomalyFreeModularPresentation.{u}.Model N)

/-- The generators of `O` with the pairs of paragraphs which `φ₀` and `φ` both identify. -/
def commonPresentation : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := anomalyFreeModularPresentation.{u}.toSymmetricMonoidalComputad
  rel p q := φ₀.paragraph p = φ₀.paragraph q ∧ φ.paragraph p = φ.paragraph q

/-- **Closed paragraphs decide the comparison of kernels.** -/
theorem paragraph_eq_of_closed
    (h : ∀ {f g : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ .unit .unit}
      (p q : Paragraph anomalyFreeModularPresentation.{u}.gen₂ f g),
      φ₀.paragraph p = φ₀.paragraph q → φ.paragraph p = φ.paragraph q)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀}
    {f g : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b}
    (p q : Paragraph anomalyFreeModularPresentation.{u}.gen₂ f g)
    (hpq : φ₀.paragraph p = φ₀.paragraph q) : φ.paragraph p = φ.paragraph q := by
  let P := commonPresentation φ₀ φ
  let ψ₀ : P.Model N₀ :=
    { obj := φ₀.obj, hom := φ₀.hom, hom₂ := φ₀.hom₂, rel_eq := fun _ _ hr => hr.1 }
  let ψ : P.Model N := { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂, rel_eq := fun _ _ hr => hr.2 }
  obtain ⟨F, hF⟩ := P.exists_isFree
  obtain ⟨o, j, θ, m, t, h₀, h₁, h₂, h₃⟩ := hF.exists_values
  let c : Universal.Coordinates P F :=
    let L := fun x => Classical.indefiniteDescription _ (h₀.2 x)
    ⟨o, j, θ, m, t, h₀, h₁, h₂, L,
      fun g => Classical.indefiniteDescription _ (Universal.exists_sentence o j m h₁ (L _) (L _) g),
      fun p q => (h₃ p q).1⟩
  obtain ⟨κ, hw, hs, -⟩ := hF.exists_model
  let κ' : anomalyFreeModularPresentation.{u}.Model F :=
    { obj := κ.obj, hom := κ.hom, hom₂ := κ.hom₂,
      rel_eq := fun r s hr => κ.rel_eq r s ⟨φ₀.rel_eq r s hr, φ.rel_eq r s hr⟩ }
  have hinj : ∀ {X Y : F.carrier} (f g : X ⟶ Y),
      Function.Injective ((c.homomorphism ψ₀).map₂ : (f ⟶ g) → _) := by
    refine fun {X Y} f g => map₂_injective_of_model κ' hw.2 hs (c.homomorphism ψ₀) (fun k => ?_) f g
    obtain ⟨s, rfl⟩ := (c.sentence_bijective .unit .unit).2 k
    intro x y hxy
    obtain ⟨r, rfl⟩ := c.paragraph_surjective (.word (.sym (.id .unit))) s x
    obtain ⟨r', rfl⟩ := c.paragraph_surjective (.word (.sym (.id .unit))) s y
    have e : φ₀.paragraph r = φ₀.paragraph r' :=
      eq_of_heq ((c.homomorphism_map₂_paragraph ψ₀ r).symm.trans
        ((heq_of_eq hxy).trans (c.homomorphism_map₂_paragraph ψ₀ r')))
    exact (h₃ r r').2 fun _ χ => χ.rel_eq r r' ⟨e, h r r' e⟩
  have e : c.paragraph p = c.paragraph q :=
    hinj _ _ (eq_of_heq ((c.homomorphism_map₂_paragraph ψ₀ p).trans
      ((heq_of_eq hpq).trans (c.homomorphism_map₂_paragraph ψ₀ q).symm)))
  exact Universal.paragraph_eq_of_forall ψ (c.paragraph_eq p q e)

end BordismPresentation
