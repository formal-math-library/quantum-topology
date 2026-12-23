/-
Equivalent homomorphisms identify the same 2-cells.
-/
import Canon.Lemmas.BordismPresentation.CarriesComposites
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.SymmetricPointwiseEquivalence
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Values of paragraphs under equivalent homomorphisms

* `Classification.map₂_eq_of_isEquivalentTo`: 2-cells with equal images under a homomorphism have
  equal images under every equivalent one.
* `Classification.paragraph_eq_of_isEquivalentTo`: so relations pass along such homomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ u

open CategoryTheory Bicategory

namespace BordismPresentation.Classification

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

/-- The components of an equivalence of homomorphisms are equivalences. -/
theorem isEquivalence_app {G G' : SymmetricMonoidalHomomorphism M N}
    {θ : SymmetricMonoidalTransformation G G'} (hθ : θ.IsEquivalence) (x : M.carrier) :
    Bicategory.IsEquivalence (θ.app x) := by
  obtain ⟨e, he⟩ :=
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 hθ x
  exact he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- Two 2-cells with equal images under a homomorphism have equal images under an equivalent
one. -/
theorem map₂_eq_of_isEquivalentTo {G G' : SymmetricMonoidalHomomorphism M N}
    (h : G.IsEquivalentTo G') {x y : M.carrier} {f g : x ⟶ y} (η η' : f ⟶ g)
    (e : G.map₂ η = G.map₂ η') : G'.map₂ η = G'.map₂ η' := by
  obtain ⟨θ, hθ⟩ := h
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence (isEquivalence_app hθ x) _ _
    ((cancel_epi (θ.naturality f).hom).1 ?_)
  rw [← θ.naturality_naturality η, ← θ.naturality_naturality η', e]

variable {B : SymMonBicat.{w₃, v₃, u₃}} {P : SymmetricMonoidalPresentation.{u}}

/-- Paragraphs with equal values in the model to which `W` carries `κ` have equal values in a
model to which a homomorphism equivalent to a composite of `W` carries it. -/
theorem paragraph_eq_of_isEquivalentTo {κ : P.Model M} {φ₀ : P.Model B} {φ : P.Model N}
    {W : SymmetricMonoidalHomomorphism M B} {G : SymmetricMonoidalHomomorphism M N}
    (hW : CarriesComposites W κ φ₀) (hG : CarriesComposites G κ φ) {Z : SymmetricMonoidalHomomorphism B N}
    (h : (W.comp Z).IsEquivalentTo G) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} {p q : Paragraph P.gen₂ f g}
    (e : φ₀.paragraph p = φ₀.paragraph q) : φ.paragraph p = φ.paragraph q := by
  refine eq_of_heq ((hG.paragraph _).symm.trans ((heq_of_eq
    (map₂_eq_of_isEquivalentTo h _ _ ?_)).trans (hG.paragraph _)))
  exact congrArg Z.map₂ (eq_of_heq ((hW.paragraph _).trans
    ((heq_of_eq e).trans (hW.paragraph _).symm)))

end BordismPresentation.Classification
