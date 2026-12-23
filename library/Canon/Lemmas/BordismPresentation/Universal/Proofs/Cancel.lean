/-
Generating homomorphisms cancel.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.HomBicategory
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Factor

/-!
# Cancellation of a generating homomorphism

Let `W : F → M` be a homomorphism out of a small symmetric monoidal bicategory which is
essentially surjective on objects and on 1-morphisms and surjective on 2-morphisms.  Then `M` is
presented by the cells of `F` and the equations that hold in `M`, and a transformation between two
homomorphisms restricted to the presented bicategory of `F` is one over that of `M`.  So
homomorphisms out of `M` with equivalent composites with `W` are equivalent.

* `BordismPresentation.Universal.isEquivalentTo_of_comp_isEquivalentTo`: the cancellation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace BordismPresentation.Universal

section Lift

variable {P : Canon.SymmetricMonoidalPresentation.{u}}
  {M : Type u₁} [Bicategory.{w₁, v₁} M] [Canon.SymmetricMonoidalBicategory M]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Canon.SymmetricMonoidalBicategory C]
  {J₀ : P.Model M} {H H' : Canon.SymmetricMonoidalHomomorphism M C}

/-- A transformation between restrictions along evaluation in a model, read over the equations
that hold in the model. -/
def kernelTransformation
    (θ : Canon.SymmetricMonoidalTransformation (restrict J₀ H) (restrict J₀ H')) :
    Canon.SymmetricMonoidalTransformation
      (restrict (P := kernelPresentation J₀) ⟨J₀.toInterpretation, fun h => h⟩ H)
      (restrict (P := kernelPresentation J₀) ⟨J₀.toInterpretation, fun h => h⟩ H') where
  app a := θ.app ⟨a.word⟩
  naturality {a b} f := θ.naturality (a := ⟨a.word⟩) (b := ⟨b.word⟩) f
  naturality_naturality {a b f g} η := Quotient.inductionOn η fun x =>
    θ.naturality_naturality (a := ⟨a.word⟩) (b := ⟨b.word⟩) (f := f) (g := g)
      (cellMk (P := P) (a := ⟨a.word⟩) (b := ⟨b.word⟩) x)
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

/-- Homomorphisms with equivalent restrictions along a model are equivalent, if evaluation over
the equations that hold in the model is a biequivalence. -/
theorem areEquivalentObjects_of_restrict
    (hJ₀ : Canon.IsBiequivalence (evalPseudofunctor
      (P := kernelPresentation J₀) ⟨J₀.toInterpretation, fun h => h⟩))
    (h : Canon.AreEquivalentObjects (restrict J₀ H) (restrict J₀ H')) :
    Canon.AreEquivalentObjects H H' := by
  obtain ⟨θ, hθ⟩ := h
  exact areEquivalentObjects_of_map
    (isBiequivalence_restrictionPseudofunctor C hJ₀)
    ⟨kernelTransformation θ, (kernelTransformation θ).isInternalEquivalence_of_components
      fun a => isInternalEquivalence_app hθ ⟨a.word⟩⟩

end Lift

attribute [local instance] Canon.Bridge.symMon

variable {F : SymMonBicat.{u, u, u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- An equivalence of bundled homomorphisms is one of unbundled homomorphisms. -/
theorem areEquivalentObjects_hom {H K : SymmetricMonoidalHomomorphism M N}
    (h : H.IsEquivalentTo K) :
    Canon.AreEquivalentObjects (Canon.Bridge.Hom.hom H) (Canon.Bridge.Hom.hom K) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨_, SymBicatGeneral.isEquivalence_pseudofunctor_map
    (Canon.Bridge.Hom.toHomBicategory M N) hθ⟩

/-- **A generating homomorphism cancels.**  If a homomorphism out of a small symmetric monoidal
bicategory is essentially surjective on objects and 1-morphisms and surjective on 2-morphisms,
homomorphisms with equivalent composites with it are equivalent. -/
theorem isEquivalentTo_of_comp_isEquivalentTo {W : SymmetricMonoidalHomomorphism F M}
    (hobj : ∀ c : M.carrier, ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (W.obj x) c))
    (hhom : ∀ (x y : F.carrier) (g : W.obj x ⟶ W.obj y), ∃ f : x ⟶ y, Nonempty (W.map f ≅ g))
    (hfull : ∀ (x y : F.carrier) (f g : x ⟶ y) (c : W.map f ⟶ W.map g),
      ∃ η : f ⟶ g, W.map₂ η = c)
    {Z Z' : SymmetricMonoidalHomomorphism M N}
    (h : (W.comp Z).IsEquivalentTo (W.comp Z')) : Z.IsEquivalentTo Z' := by
  obtain ⟨P, I, hI⟩ := exists_presentation_of_small F
  obtain ⟨J₀, θ₀, hθ₀⟩ := exists_model_areEquivalentObjects (restrict I (Canon.Bridge.Hom.hom W))
  have hJ₀ := isBiequivalence_withRelations hθ₀ hI
    (fun c => let ⟨x, ⟨e⟩⟩ := hobj c; ⟨x, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) hhom hfull
  obtain ⟨J, hJ⟩ := exists_model_areEquivalentObjects (restrict J₀ (Canon.Bridge.Hom.hom Z))
  obtain ⟨J', hJ'⟩ := exists_model_areEquivalentObjects (restrict J₀ (Canon.Bridge.Hom.hom Z'))
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo (M := F) (M' := N)
  have hev := areEquivalentObjects_hom (e.trans
    (e.symm (comp_isEquivalentTo_evaluate hI ⟨θ₀, hθ₀⟩ Z hJ))
    (e.trans h (comp_isEquivalentTo_evaluate hI ⟨θ₀, hθ₀⟩ Z' hJ')))
  rw [Canon.Bridge.Hom.hom_ofHom, Canon.Bridge.Hom.hom_ofHom] at hev
  obtain ⟨α, hα⟩ := hev
  have hmap := SymBicatGeneral.isEquivalence_pseudofunctor_map
    (restrictionPseudofunctor I N.carrier) hα
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨a', a'', ⟨u'⟩, ⟨c'⟩⟩ := hJ'
  obtain ⟨b, ⟨b', ⟨u⟩, ⟨c⟩⟩⟩ := areEquivalentObjects_restrict_evaluate hI J
  obtain ⟨d, hd⟩ := areEquivalentObjects_restrict_evaluate hI J'
  have hK := areEquivalentObjects_of_restrict hJ₀
    ⟨a ≫ b' ≫ (restrictionPseudofunctor I N.carrier).map α ≫ d ≫ a'',
      Bicategory.IsEquivalence.comp ha (Bicategory.IsEquivalence.comp ⟨b, ⟨c.symm⟩, ⟨u.symm⟩⟩
        (Bicategory.IsEquivalence.comp hmap
          (Bicategory.IsEquivalence.comp hd ⟨a', ⟨c'.symm⟩, ⟨u'.symm⟩⟩)))⟩
  have e' := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo (M := M) (M' := N)
  exact e'.trans (e'.symm (isEquivalentTo_ofHom ⟨_, Bicategory.IsEquivalence.id _⟩))
    (isEquivalentTo_ofHom hK)

end BordismPresentation.Universal
