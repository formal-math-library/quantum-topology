import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# The subcategory of local objects is the localization

Let `W` be a class of morphisms of a category such that every object has a morphism of `W` to a
`W`-local object. Then the full subcategory of the `W`-local objects is equivalent to the
localization of the category at `W`.

## Main results

* `ComplementaryLemmas.exists_adjunction_ι_isLocal`: the local objects form a reflective subcategory.
* `ComplementaryLemmas.isEquivalence_ι_isLocal_comp`: the equivalence with the localization.
-/

open CategoryTheory

namespace ComplementaryLemmas

variable {C D : Type*} [Category C] [Category D] (W : MorphismProperty C)

/-- The local objects form a reflective subcategory when every object has a morphism of `W` to a
local object, and the reflection is by morphisms of `W`. -/
theorem exists_adjunction_ι_isLocal
    (h : ∀ X : C, ∃ (X' : C) (l : X ⟶ X'), W l ∧ W.isLocal X') :
    ∃ (R : C ⥤ W.isLocal.FullSubcategory) (adj : R ⊣ W.isLocal.ι), ∀ X, W (adj.unit.app X) := by
  choose X' l hl hX' using h
  let e (X : C) (Z : W.isLocal.FullSubcategory) :
      ((⟨X' X, hX' X⟩ : W.isLocal.FullSubcategory) ⟶ Z) ≃ (X ⟶ W.isLocal.ι.obj Z) :=
    W.isLocal.fullyFaithfulι.homEquiv.trans (Equiv.ofBijective _ (Z.property (l X) (hl X)))
  have he (X : C) (Y Y' : W.isLocal.FullSubcategory) (g : Y ⟶ Y') (h) :
      e X Y' (h ≫ g) = e X Y h ≫ W.isLocal.ι.map g := (Category.assoc _ _ _).symm
  refine ⟨_, Adjunction.adjunctionOfEquivLeft e he, fun X => ?_⟩
  have hu : (Adjunction.adjunctionOfEquivLeft e he).unit.app X = l X := Category.comp_id (l X)
  exact hu ▸ hl X

/-- If every object has a morphism of `W` to a `W`-local object, then every localization at `W` is
equivalent to the full subcategory of the `W`-local objects. -/
theorem isEquivalence_ι_isLocal_comp (L : C ⥤ D) [L.IsLocalization W]
    (h : ∀ X : C, ∃ (X' : C) (l : X ⟶ X'), W l ∧ W.isLocal X') :
    (W.isLocal.ι ⋙ L).IsEquivalence := by
  obtain ⟨R, adj, hadj⟩ := exists_adjunction_ι_isLocal W h
  have hR : W.IsInvertedBy R := fun X Y f hf => by
    rw [← ObjectProperty.isLocal_iff_isIso_map adj]
    rintro _ ⟨Z, rfl⟩
    exact Z.property f hf
  have (X : C) : IsIso ((Functor.whiskerRight adj.unit L).app X) :=
    Localization.inverts L W _ (hadj X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight adj.unit L)
  exact (CategoryTheory.Equivalence.mk (W.isLocal.ι ⋙ L) (Localization.lift R hR L)
    ((asIso adj.counit).symm ≪≫ (Functor.isoWhiskerLeft W.isLocal.ι (Localization.fac R hR L)).symm)
    (Localization.liftNatIso L W (R ⋙ W.isLocal.ι ⋙ L) L _ (𝟭 D)
      (asIso (Functor.whiskerRight adj.unit L)).symm)).isEquivalence_functor

end ComplementaryLemmas
