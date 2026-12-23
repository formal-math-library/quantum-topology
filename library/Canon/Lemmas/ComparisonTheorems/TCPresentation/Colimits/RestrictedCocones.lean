/-
Universal cocones are detected on final subcategories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ValueCocone

/-!
# Restriction of cocones to a final subcategory

Let `Ψ : J' ⥤ J` be a functor such that every object of `J` has a map to an object `Ψ a` through
which all its maps to the image of `Ψ` factor; for instance a right adjoint.  The modifications of
cocones under a diagram on `J` are those of their restrictions along `Ψ`, so a cocone is universal
if its restriction is.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Diagrams.HasReflections Ψ`: the condition on `Ψ`.
* `ComparisonTheorems.TCPresentation.Diagrams.bijective_restrictFunctor_map`: the modifications.
* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversalWithin P F`: the cocone `F` is universal among
  the cocones with 1-cells in the class `P`.
* `ComparisonTheorems.TCPresentation.Diagrams.IsUniversalWithin.of_restrict`: universal cocones.
-/

universe u u' v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams

variable {J J' : Type u} [Category.{u'} J] [Category.{u'} J'] {B : Type v} [Bicategory.{w, w'} B]
  {Ψ : J' ⥤ J}

/-- The morphism of the image of an edge under the map of nerves of a functor. -/
theorem homEquiv_map_nerveMap {x y : (nerve J') _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (nerveMap Ψ)) = Ψ.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap e Ψ

/-- Every object has a map to the image of the functor through which all its maps to the image
factor. -/
def HasReflections (Ψ : J' ⥤ J) : Prop :=
  ∀ c : J, ∃ (a : J') (η : c ⟶ Ψ.obj a), ∀ {a' : J'} (f : c ⟶ Ψ.obj a'),
    ∃ g : a ⟶ a', η ≫ Ψ.map g = f

/-- The modifications of cocones are those of their restrictions. -/
theorem bijective_restrictFunctor_map (hΨ : HasReflections Ψ) {X : Diagrams (nerve J) B} {Z : B}
    (F G : X ⟶ const (nerve J) Z) : Function.Bijective
      ((restrictFunctor (nerveMap Ψ) X (const (nerve J) Z)).map : (F ⟶ G) → _) := by
  choose a η h using hΨ
  let E (x : (nerve J) _⦋0⦌) :
      Edge x ((nerveMap Ψ).app _ (nerveEquiv.symm (a (nerveEquiv x)))) :=
    nerve.homEquiv.symm (η (nerveEquiv x))
  have hE {x : (nerve J) _⦋0⦌} {y : (nerve J') _⦋0⦌} (f : Edge x ((nerveMap Ψ).app _ y)) :
      ∃ g : Edge (nerveEquiv.symm (a (nerveEquiv x))) y,
        Nonempty (Edge.CompStruct (E x) (g.map (nerveMap Ψ)) f) := by
    obtain ⟨g, hg⟩ := h (nerveEquiv x) (nerve.homEquiv f)
    refine ⟨nerve.homEquiv.symm g, nonempty_compStruct (Eq.trans ?_ hg)⟩
    exact congrArg₂ (· ≫ ·) (nerve.homEquiv.apply_symm_apply _)
      ((homEquiv_map_nerveMap _).trans (congrArg Ψ.map (nerve.homEquiv.apply_symm_apply _)))
  refine ⟨fun α β hαβ => ?_, fun β => ?_⟩
  · ext x
    have h' : α.app ((nerveMap Ψ).app _ (nerveEquiv.symm (a (nerveEquiv x)))) =
        β.app ((nerveMap Ψ).app _ (nerveEquiv.symm (a (nerveEquiv x)))) :=
      congrArg (fun γ => Modification.app γ (nerveEquiv.symm (a (nerveEquiv x)))) hαβ
    exact (transport_app α (E x)).symm.trans ((congrArg (transport F G (E x)) h').trans
      (transport_app β (E x)))
  · let β' (y : (nerve J') _⦋0⦌) : leg F ((nerveMap Ψ).app _ y) ⟶ leg G ((nerveMap Ψ).app _ y) :=
      β.app y
    have hβ {y y' : (nerve J') _⦋0⦌} (e : Edge y y') :
        transport F G (e.map (nerveMap Ψ)) (β' y') = β' y :=
      transport_app β e
    have key {x : (nerve J) _⦋0⦌} {y : (nerve J') _⦋0⦌} (f : Edge x ((nerveMap Ψ).app _ y)) :
        transport F G f (β' y) = transport F G (E x) (β' _) := by
      obtain ⟨g, ⟨t⟩⟩ := hE f
      exact (transport_transport t _).symm.trans (congrArg (transport F G (E x)) (hβ g))
    refine ⟨cellMod (fun x => transport F G (E x) (β' _)) fun {x y} e => ?_, ?_⟩
    · obtain ⟨f, ⟨t⟩⟩ : ∃ f, Nonempty (Edge.CompStruct e (E y) f) :=
        ⟨nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv (E y)), nonempty_compStruct
          (nerve.homEquiv.apply_symm_apply _).symm⟩
      exact (Iso.inv_comp_eq _).1 ((transport_transport t _).trans (key f))
    · ext y
      exact (key (.id _)).symm.trans (transport_id _ _)

/-- A cocone is *universal for a class* `P` of 1-cells if the cocones with 1-cells in `P` factor
through it by a 1-cell in `P`, and the isomorphisms between 1-cells in `P` are the isomorphisms of
the cocones. -/
structure IsUniversalWithin (P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop) {K : SSet.{u}} {X : Diagrams K B}
    {Z : B} (F : X ⟶ const K Z) : Prop where
  /-- Every cocone with 1-cells in the class factors through it. -/
  exists_iso {W : B} (G : X ⟶ const K W) : (∀ x, P (leg G x)) →
    ∃ g : Z ⟶ W, P g ∧ Nonempty (F ≫ constMap K g ≅ G)
  /-- The isomorphisms between 1-cells in the class are the isomorphisms of the composites. -/
  bijective {W : B} {g g' : Z ⟶ W} : P g → P g' → Function.Bijective fun θ : g ≅ g' =>
    whiskerLeftIso F ((constPseudofunctor K B).map₂Iso θ)

/-- A cocone is universal for a class of 1-cells if its restriction is. -/
theorem IsUniversalWithin.of_restrict (hΨ : HasReflections Ψ) {P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop}
    {X : Diagrams (nerve J) B} {Z : B} {F : X ⟶ const (nerve J) Z}
    (h : IsUniversalWithin P (restrictMap (nerveMap Ψ) F : _ ⟶ const (nerve J') Z)) :
    IsUniversalWithin P F := by
  let R (W : B) := restrictFunctor (nerveMap Ψ) X (const (nerve J) W)
  have (W : B) : (R W).Faithful := ⟨fun {F G} => (bijective_restrictFunctor_map hΨ F G).1⟩
  have (W : B) : (R W).Full := ⟨fun {F G} => (bijective_restrictFunctor_map hΨ F G).2⟩
  refine ⟨fun {W} G hG => ?_, fun {W g g'} hg hg' => ?_⟩
  · obtain ⟨g, hg, ⟨i⟩⟩ := h.exists_iso (restrictMap (nerveMap Ψ) G) fun x => hG _
    exact ⟨g, hg, ⟨(R W).preimageIso i⟩⟩
  · refine (Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.ofFullyFaithful (R W)).isoEquiv.bijective _).1 ?_
    exact h.bijective hg hg'

end ComparisonTheorems.TCPresentation.Diagrams
