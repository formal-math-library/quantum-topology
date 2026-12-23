import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence

/-!
# The partner of a slide is unique

An endomorphism of the dual which slides off the evaluation beside a given left invertible
endomorphism of the object is unique up to isomorphism, as the evaluation induces an equivalence.

## Main results

* `CobordismLow.nonempty_iso_of_slide`: uniqueness of the partner.
* `CobordismLow.nonempty_tensorHom_iso_of_slide`: two such pairs of endomorphisms agree.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {X : M}

/-- The partner of a left invertible endomorphism in a slide is unique. -/
theorem nonempty_iso_of_slide (d : DualData X) {f f' : X ⟶ X}
    (c : Nonempty (f' ≫ f ≅ 𝟙 X)) {g h : d.dual ⟶ d.dual}
    (eg : Nonempty (tensorHom f g ≫ d.ev ≅ d.ev)) (eh : Nonempty (tensorHom f h ≫ d.ev ≅ d.ev)) :
    Nonempty (g ≅ h) := by
  obtain ⟨c⟩ := c
  obtain ⟨eg⟩ := eg
  obtain ⟨eh⟩ := eh
  have := d.isEquivalence_evFunctor d.dual
  let key : ∀ {k : d.dual ⟶ d.dual}, (tensorHom f k ≫ d.ev ≅ d.ev) →
      (tensorHom (𝟙 X) k ≫ d.ev ≅ tensorHom f' (𝟙 d.dual) ≫ d.ev) := fun {k} e =>
    whiskerRightIso (tensorIso c.symm (λ_ k).symm ≪≫ (tensorComp f' (𝟙 d.dual) f k).symm) d.ev ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ e
  exact ⟨(d.evFunctor d.dual).preimageIso (key eg ≪≫ (key eh).symm)⟩

/-- Two pairs of endomorphisms with isomorphic first members which slide off the evaluation are
isomorphic. -/
theorem nonempty_tensorHom_iso_of_slide (d : DualData X) {P : tensorObj X d.dual ⟶
      tensorObj X d.dual} {a f f' : X ⟶ X} {g h : d.dual ⟶ d.dual}
    (eP : P ≅ tensorHom a g) (ea : a ≅ f) (c : Nonempty (f' ≫ f ≅ 𝟙 X))
    (slide : P ≫ d.ev ≅ d.ev) (eh : Nonempty (tensorHom f h ≫ d.ev ≅ d.ev)) :
    Nonempty (P ≅ tensorHom f h) := by
  obtain ⟨i⟩ := nonempty_iso_of_slide d c
    ⟨whiskerRightIso (eP ≪≫ tensorIso ea (Iso.refl g)).symm d.ev ≪≫ slide⟩ eh
  exact ⟨eP ≪≫ tensorIso ea i⟩

end CobordismLow
