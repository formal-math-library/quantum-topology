import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedNerve
import Canon.Lemmas.InfinityCat.LocalizationAdjunctionOfAdjoint
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# Initial objects of the infinity-category of a category with equivalences

Initial objects of a category `C` stay initial when a class `W` of morphisms is inverted.

## Main results

* `ComplementaryLemmas.isStronglyInitial_toLocalizedNerve`: initial objects stay initial.
* `ComplementaryLemmas.isStronglyInitial_localizedNerve_of_isTerminal`: if the morphisms to a terminal
  object are equivalences, then every object becomes initial.
* `ComplementaryLemmas.nonempty_hom_of_edge_localizedNerve`: a morphism in the infinity-category gives one
  in every category to which the equivalences are sent as isomorphisms.
-/

universe v

open CategoryTheory CartesianMonoidalCategory InfinityCat Limits MonoidalCategory Simplicial SSet
  Opposite

namespace ComplementaryLemmas

variable {C D : Type v} [Category.{v} C] [Category.{v} D] {W : MorphismProperty C}

/-- A morphism between two objects in the infinity-category gives a morphism between their images
under a functor that takes `W` to isomorphisms. -/
theorem nonempty_hom_of_edge_localizedNerve (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C}
    (e : Edge ((toLocalizedNerve W).app _ (nerveEquiv.symm X))
      ((toLocalizedNerve W).app _ (nerveEquiv.symm Y))) : Nonempty (G.obj X ⟶ G.obj Y) := by
  obtain ⟨F, H, h₀, h₁, hH⟩ := exists_extension_localizedNerve G hG
  have hi (Z : C) : IsIso (nerve.homEquiv (componentEdge H h₀ h₁ (nerveEquiv.symm Z))) := by
    refine (isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq ?_ (hH (nerveEquiv.symm Z)))
    exact component_eq_app_σ H (nerveEquiv.symm Z)
  exact ⟨(@asIso _ _ _ _ _ (hi X)).inv ≫ nerve.homEquiv (e.map F) ≫ (@asIso _ _ _ _ _ (hi Y)).hom⟩

/-- The nerve of the category with one morphism is its own localisation. -/
theorem isLocalizationAt_id_punit : IsLocalizationAt
    (nerveEdges (⊤ : MorphismProperty (Discrete PUnit.{v + 1}))) (𝟙 (nerve _)) :=
  isLocalizationAt_id_of_invertible fun e _ => by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact isInvertibleEdge_nerve_mk₁ f

/-- The object of the category with one morphism is initial. -/
def isInitialPUnit (a : Discrete PUnit.{v + 1}) : IsInitial a :=
  IsInitial.ofUniqueHom (fun _ => Discrete.eqToHom (Subsingleton.elim _ _))
    fun _ _ => Subsingleton.elim _ _

/-- If the morphisms to a terminal object lie in `W`, then every object becomes initial. -/
theorem isStronglyInitial_localizedNerve_of_isTerminal {Z : C} (hZ : IsTerminal Z)
    (hW : ∀ X, W (hZ.from X)) (x : (localizedNerve W) _⦋0⦌) : IsStronglyInitial x := by
  have h := isLocalization_toLocalizedNerve W
  have := h.1
  have hid : W (𝟙 Z) := hZ.hom_ext (hZ.from Z) (𝟙 Z) ▸ hW Z
  obtain ⟨T, hT, -⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_mem_of_isLocalization h)
    (isLocalizationAt_nerveMap_comp_of_deformation.{v, v} isLocalizationAt_id_punit.{v}
      (Functor.star.{v, v} C) (Functor.fromPUnit Z) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => hid) { app := hZ.from, naturality := fun _ _ _ => hZ.hom_ext _ _ } hW
      (𝟙 _) fun _ => trivial)
  refine hT.isStronglyInitial_of_app ?_
  obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (T.app _ x)
  rw [← ha]
  exact fun n σ hσ => nerve_boundary_extension_of_isInitial (isInitialPUnit a) n σ hσ

/-- An initial object stays initial: the functor from the point to it stays a left adjoint. -/
theorem isStronglyInitial_toLocalizedNerve {X : C} (hX : IsInitial X) :
    IsStronglyInitial ((toLocalizedNerve W).app _ (nerveEquiv.symm X)) := by
  have h := isLocalization_toLocalizedNerve W
  have := h.1
  let j : nerveQCat C ⟶ ⟨localizedNerve W, h.1⟩ := ObjectProperty.homMk (toLocalizedNerve W)
  let adj : Functor.fromPUnit.{v} X ⊣ Functor.star.{v, v} C := Adjunction.mkOfHomEquiv
    { homEquiv := fun a Y =>
        { toFun := fun _ => (isInitialPUnit a).to _
          invFun := fun _ => hX.to Y
          left_inv := fun _ => hX.hom_ext _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }
  have hi : IsLocalizationAt (nerveEdges (⊥ : MorphismProperty (Discrete PUnit.{v + 1})))
    (nerveQCatMap (𝟭 (Discrete PUnit.{v + 1}))).hom :=
    isLocalizationAt_id_of_invertible fun _ he => False.elim he
  obtain ⟨L, R, ⟨H, h₀, h₁, hH⟩, -, ⟨adj'⟩⟩ := exists_adjunction_of_adjoint (j := j) hi
    (isLocalizationAt_mem_of_isLocalization h) adj (fun _ _ _ hf => False.elim hf)
    fun _ _ f _ => isInvertibleEdge_nerve_mk₁ ((Functor.star C).map f)
  let p : (nerve (Discrete PUnit.{v + 1})) _⦋0⦌ := nerveEquiv.symm ⟨⟨⟩⟩
  have hp : IsStronglyInitial p :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial (isInitialPUnit _) n σ hσ
  let K : SSet.{v} := (∂Δ[0] : (Δ[0] : SSet.{v}).Subcomplex)
  have : IsEmpty (K _⦋0⦌) := ⟨fun b => by simpa [boundary_zero] using b.2⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{v}) _⦋0⦌))
  obtain ⟨k⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (nerve (Discrete PUnit.{v + 1}))
  have hLp := (isColimitCocone_iff_isStronglyInitial_of_isEmpty (k ≫ L.hom) _).1
    (adj'.isColimitCocone_comp ((isColimitCocone_iff_isStronglyInitial_of_isEmpty k _).2 hp))
  have he : IsInvertibleEdge (componentEdge H h₀ h₁ p) := by
    refine isInvertibleEdge_of_edge_eq ?_ (hH p)
    exact component_eq_app_σ H p
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hLp.of_invStruct I

end ComplementaryLemmas
