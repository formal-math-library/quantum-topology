/-
Composites of homomorphisms with identities.
-/
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Factor

/-!
# Composites with the identity homomorphism

A homomorphism followed by the identity is equivalent to itself. The identity followed by a
homomorphism is equivalent to the latter when the source is presented: both are then evaluations
in models of the presentation, for which composition is strict enough.

* `BordismPresentation.Universal.exists_presentation_of_reaches`: the target of a homomorphism
  out of a small bicategory that reaches all objects, 1-morphisms and 2-morphisms is presented.
* `BordismPresentation.Universal.comp_idHom_isEquivalentTo`,
  `BordismPresentation.Universal.idHom_comp_isEquivalentTo`: the two unit laws.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace BordismPresentation.Universal

attribute [local instance] Canon.Bridge.symMon

variable {F : SymMonBicat.{u, u, u}} {M : SymMonBicat.{w₁, v₁, u₁}}
  {N : SymMonBicat.{w₂, v₂, u₂}}

/-- A homomorphism followed by the identity is equivalent to itself. -/
theorem comp_idHom_isEquivalentTo (H : SymmetricMonoidalHomomorphism M N) :
    (H.comp (SymMonBicat.idHom N)).IsEquivalentTo H := by
  refine Canon.Bridge.Hom.isEquivalentTo_of_homData ?_
  rw [Canon.Bridge.Hom.homData_comp, Canon.Bridge.Hom.homData_idHom]
  exact Canon.SymmetricMonoidalTransformation.isEquivalentTo_compId
    (Canon.SymmetricMonoidalTransformation.id (Canon.Bridge.Hom.hom H))
    fun a => ⟨Bicategory.Equivalence.id _, rfl⟩

/-- The target of a homomorphism out of a small bicategory that is essentially surjective on
objects and 1-morphisms and surjective on 2-morphisms has a presentation. -/
theorem exists_presentation_of_reaches {W : SymmetricMonoidalHomomorphism F M}
    (hobj : ∀ c : M.carrier, ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (W.obj x) c))
    (hhom : ∀ (x y : F.carrier) (g : W.obj x ⟶ W.obj y), ∃ f : x ⟶ y, Nonempty (W.map f ≅ g))
    (hfull : ∀ (x y : F.carrier) (f g : x ⟶ y) (c : W.map f ⟶ W.map g),
      ∃ η : f ⟶ g, W.map₂ η = c) :
    ∃ (P : Canon.SymmetricMonoidalPresentation.{u}) (I : P.Model M.carrier),
      Canon.IsBiequivalence (evalPseudofunctor I) :=
  let ⟨_, I, hI⟩ := exists_presentation_of_small F
  let ⟨_, _, hθ⟩ := exists_model_areEquivalentObjects (restrict I (Canon.Bridge.Hom.hom W))
  ⟨_, _, isBiequivalence_withRelations hθ hI
    (fun c => let ⟨x, ⟨e⟩⟩ := hobj c; ⟨x, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) hhom hfull⟩

/-- The identity followed by a homomorphism out of a presented bicategory is equivalent to the
latter. -/
theorem idHom_comp_isEquivalentTo {P : Canon.SymmetricMonoidalPresentation.{u}}
    {I : P.Model M.carrier} (hI : Canon.IsBiequivalence (evalPseudofunctor I))
    (H : SymmetricMonoidalHomomorphism M N) :
    ((SymMonBicat.idHom M).comp H).IsEquivalentTo H := by
  obtain ⟨J, hJ⟩ := exists_model_areEquivalentObjects (restrict I (Canon.Bridge.Hom.hom H))
  have hid : Canon.Bridge.Hom.hom (SymMonBicat.idHom M) =
      Canon.SymmetricMonoidalHomomorphism.id M.carrier :=
    Canon.SymmetricMonoidalHomomorphism.eq_of_data Canon.Bridge.Hom.homData_idHom
  refine SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo.trans
    (comp_isEquivalentTo_evaluate hI (J₀ := I) ?_ H hJ)
    (isEquivalentTo_ofHom (areEquivalentObjects_evaluate hI hJ))
  rw [hid, restrict_id]
  exact ⟨_, Bicategory.IsEquivalence.id _⟩

end BordismPresentation.Universal
