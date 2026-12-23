/-
Sections of spectra over a base ring composed with the morphisms of algebra maps.
-/
import Canon.Lemmas.AlgebraicGeometry.SpecOver

/-!
# Points of spectra over `Spec k` and morphisms

For `k`-algebras `A`, `B`, a section of `Spec A ⟶ Spec k` is a `k`-algebra map `A → k`, and a
morphism `Spec A ⟶ Spec B` over `Spec k` is a `k`-algebra map `B → A`.

* `AlgebraicGeometry.SpecOver.sectionEquiv_symm_comp_homOfAlgHom`: composing the section of
  `f : A → k` with the morphism of `g : B → A` gives the section of `f ∘ g`.
* `AlgebraicGeometry.SpecOver.homOfAlgHom_injective`: different algebra maps give different
  morphisms.
* `AlgebraicGeometry.SpecOver.bijective_of_isIso_homOfAlgHom`: an algebra map whose morphism is
  an isomorphism is bijective.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.SpecOver

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Different algebra maps give different morphisms of spectra. -/
theorem homOfAlgHom_injective :
    Function.Injective (homOfAlgHom : (B →ₐ[k] A) → _) :=
  (homEquiv (k := k) (A := A) (B := B)).symm.injective

/-- The section of `f : A → k` followed by the morphism of `g : B → A` is the section of
`f ∘ g`. -/
theorem sectionEquiv_symm_comp_homOfAlgHom (f : A →ₐ[k] k) (g : B →ₐ[k] A) :
    sectionEquiv.symm f ≫ homOfAlgHom g = sectionEquiv.symm (f.comp g) := by
  ext1
  show Spec.map (CommRingCat.ofHom (f : A →+* k)) ≫ Spec.map (CommRingCat.ofHom (g : B →+* A)) =
    Spec.map (CommRingCat.ofHom ((f.comp g : B →ₐ[k] k) : B →+* k))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- An algebra map whose morphism of spectra is an isomorphism is bijective. -/
theorem bijective_of_isIso_homOfAlgHom (f : B →ₐ[k] A) (h : IsIso (homOfAlgHom f)) :
    Function.Bijective f := by
  obtain ⟨g, hg⟩ := (homEquiv (k := k) (A := B) (B := A)).symm.surjective (inv (homOfAlgHom f))
  have hg' : homOfAlgHom g = inv (homOfAlgHom f) := hg
  have h1 : homOfAlgHom f ≫ homOfAlgHom g = 𝟙 _ := by
    rw [hg']
    exact IsIso.hom_inv_id _
  have h2 : homOfAlgHom g ≫ homOfAlgHom f = 𝟙 _ := by
    rw [hg']
    exact IsIso.inv_hom_id _
  have h3 : g.comp f = AlgHom.id k B := by
    apply homOfAlgHom_injective
    rw [homOfAlgHom_comp, homOfAlgHom_id]
    exact h2
  have h4 : f.comp g = AlgHom.id k A := by
    apply homOfAlgHom_injective
    rw [homOfAlgHom_comp, homOfAlgHom_id]
    exact h1
  refine ⟨Function.LeftInverse.injective (g := g) fun x => ?_,
    Function.RightInverse.surjective (g := g) fun x => ?_⟩
  · exact congrArg (fun φ : B →ₐ[k] B => φ x) h3
  · exact congrArg (fun φ : A →ₐ[k] A => φ x) h4

end AlgebraicGeometry.SpecOver
