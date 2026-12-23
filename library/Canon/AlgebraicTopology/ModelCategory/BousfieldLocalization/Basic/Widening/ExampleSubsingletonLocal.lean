import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace BousfieldLocalExamples

/-- The weak equivalences of the minimal model structure on `Type`: the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩

/-- The fibrations of the minimal model structure on `Type`: all maps. -/
abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

/-- The cofibrations of the minimal model structure on `Type`: all maps. -/
abbrev topCofibrations : CategoryWithCofibrations Type := ⟨⊤⟩

attribute [local instance] isoWeakEquivalences topFibrations topCofibrations

/-- The minimal model structure on `Type`: the weak equivalences are the isomorphisms, and every
map is both a fibration and a cofibration. -/
abbrev isoModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := topCofibrations
  categoryWithWeakEquivalences := isoWeakEquivalences
  cm2 := inferInstanceAs (isomorphisms Type).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_weakEquivalences i
    infer_instance
  cm4b _ p _ _ _ := by
    have : IsIso p := mem_weakEquivalences p
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, Category.comp_id f, trivial,
    ⟨trivial, isomorphisms.infer_property (𝟙 _)⟩⟩⟩⟩

attribute [local instance] isoModelCategory

/-- The identity functor of `Type` is a localization of the minimal model structure at its weak
equivalences: they are already isomorphisms. So `[X, Z]` is the set of maps `X ⟶ Z`. -/
theorem id_isLocalization : (𝟭 Type).IsLocalization (weakEquivalences Type) :=
  Functor.IsLocalization.for_id _ (fun _ _ _ h ↦ h)

attribute [local instance] id_isLocalization

/-- The `(−1)`-truncation equivalences: the maps `f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
def truncEquivalences : MorphismProperty Type := fun X Y _ ↦ (Nonempty X ↔ Nonempty Y)

/-- The map `Bool ⟶ Unit` that collapses the two booleans. -/
abbrev boolToUnit : Bool ⟶ Unit := TypeCat.ofHom fun _ ↦ ()

/-- The map `Bool ⟶ Unit` is a `(−1)`-truncation equivalence: both sets are nonempty. -/
theorem truncEquivalences_boolToUnit : truncEquivalences boolToUnit :=
  ⟨fun _ ↦ ⟨()⟩, fun _ ↦ ⟨true⟩⟩

/-- The map `Empty ⟶ Unit` is not a `(−1)`-truncation equivalence. -/
theorem not_truncEquivalences_emptyToUnit :
    ¬ truncEquivalences (TypeCat.ofHom fun e : Empty ↦ e.elim : Empty ⟶ Unit) :=
  fun h ↦ (h.2 ⟨()⟩).elim fun e ↦ e.elim

/-- Every set is fibrant in the minimal model structure: every map is a fibration. -/
theorem isFibrant (Z : Type) : IsFibrant Z := ⟨trivial⟩

/-- If `Z` is local for a class containing `Bool ⟶ Unit`, then `Z` has at most one element: two
elements `a`, `b` give a map `Bool ⟶ Z`, which extends along `Bool ⟶ Unit`, so `a = b`. -/
theorem subsingleton_of_isLocalObject {K : MorphismProperty Type} (hK : K boolToUnit)
    {Z : Type} (hZ : IsLocalObject K (𝟭 Type) Z) : Subsingleton Z := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨h, hh⟩ := (hZ.2 boolToUnit hK).2 (TypeCat.ofHom fun t ↦ cond t a b)
  dsimp only at hh
  have e : ((𝟭 Type).map boolToUnit ≫ h) true = ((𝟭 Type).map boolToUnit ≫ h) false := rfl
  rw [hh] at e
  exact e

/-- The `(−1)`-truncation local objects are the subsingletons: a set `Z` is local for the
`(−1)`-truncation equivalences iff it has at most one element. -/
theorem isLocalObject_iff_subsingleton (Z : Type) :
    IsLocalObject truncEquivalences (𝟭 Type) Z ↔ Subsingleton Z := by
  refine ⟨subsingleton_of_isLocalObject truncEquivalences_boolToUnit, fun hZ ↦ ?_⟩
  refine ⟨isFibrant Z, fun X Y ξ hξ ↦ ⟨fun g₁ g₂ _ ↦ ?_, fun f ↦ ?_⟩⟩
  · ext y
    exact hZ.allEq _ _
  · by_cases hX : Nonempty X
    · obtain ⟨x⟩ := hX
      refine ⟨TypeCat.ofHom fun _ ↦ f x, ?_⟩
      ext x'
      exact hZ.allEq _ _
    · refine ⟨TypeCat.ofHom fun y ↦ (hX (hξ.2 ⟨y⟩)).elim, ?_⟩
      ext x'
      exact (hX ⟨x'⟩).elim

/-- Positive instance: `Unit` is local for the `(−1)`-truncation equivalences. -/
theorem isLocalObject_unit : IsLocalObject truncEquivalences (𝟭 Type) Unit :=
  (isLocalObject_iff_subsingleton Unit).2 inferInstance

/-- Positive instance: `Empty` is local for the `(−1)`-truncation equivalences. -/
theorem isLocalObject_empty : IsLocalObject truncEquivalences (𝟭 Type) Empty :=
  (isLocalObject_iff_subsingleton Empty).2 inferInstance

/-- Near miss: `Bool` is not local for the `(−1)`-truncation equivalences, though it is fibrant,
that is, local for the weak equivalences: `Hom(Unit, Bool) ⟶ Hom(Bool, Bool)`, precomposition
with `Bool ⟶ Unit`, misses the identity. -/
theorem not_isLocalObject_bool :
    ¬ IsLocalObject truncEquivalences (𝟭 Type) Bool ∧
      IsLocalObject (weakEquivalences Type) (𝟭 Type) Bool := by
  refine ⟨fun h ↦ ?_, isFibrant Bool, fun X Y ξ hξ ↦ ?_⟩
  · have := (isLocalObject_iff_subsingleton Bool).1 h
    exact Bool.noConfusion (Subsingleton.elim true false)
  · have : IsIso ((𝟭 Type).map ξ) := hξ
    exact ⟨fun a b hab ↦ (cancel_epi ((𝟭 Type).map ξ)).1 hab,
      fun b ↦ ⟨inv ((𝟭 Type).map ξ) ≫ b, by simp only [IsIso.hom_inv_id_assoc]⟩⟩

/-- Non-degeneracy on the other side: `Empty` is local for the `(−1)`-truncation equivalences but
not for the class of all maps, since no map `Unit ⟶ Empty` restricts along `Empty ⟶ Unit` to the
identity of `Empty`. -/
theorem isLocalObject_empty_not_top :
    IsLocalObject truncEquivalences (𝟭 Type) Empty ∧
      ¬ IsLocalObject (⊤ : MorphismProperty Type) (𝟭 Type) Empty := by
  refine ⟨isLocalObject_empty, fun h ↦ ?_⟩
  obtain ⟨s, -⟩ := (h.2 (TypeCat.ofHom fun e : Empty ↦ e.elim : Empty ⟶ Unit) trivial).2 (𝟙 _)
  exact (s ()).elim

/-- The propositional truncation `X ⟶ PLift (Nonempty X)`, `x ↦ ⟨⟨x⟩⟩`, of a set `X`. -/
abbrev truncation (X : Type) : X ⟶ PLift (Nonempty X) := TypeCat.ofHom fun x ↦ ⟨⟨x⟩⟩

/-- The localization of `Bool` computed: its target `PLift (Nonempty Bool)` has exactly one
element, while `Bool` has two; the localization of `Empty` has an empty target. -/
theorem truncation_values :
    (∀ a b : PLift (Nonempty Bool), a = b) ∧ Nonempty (PLift (Nonempty Bool)) ∧
      (true ≠ false) ∧ IsEmpty (PLift (Nonempty Empty)) :=
  ⟨fun a b ↦ Subsingleton.elim a b, ⟨⟨⟨true⟩⟩⟩, by decide, ⟨fun ⟨⟨e⟩⟩ ↦ e.elim⟩⟩

/-- The `f`-local objects for the single map `f = Bool ⟶ Unit` (the class
`ofHoms (fun _ : Unit ↦ f)`) are again the subsingletons. -/
theorem isLocalObject_ofHoms_iff_subsingleton (Z : Type) :
    IsLocalObject (ofHoms fun _ : Unit ↦ boolToUnit) (𝟭 Type) Z ↔ Subsingleton Z := by
  refine ⟨subsingleton_of_isLocalObject (ofHoms.mk ()), fun hZ ↦ ?_⟩
  have h := (isLocalObject_iff_subsingleton Z).2 hZ
  refine ⟨h.1, fun X Y ξ hξ ↦ ?_⟩
  cases hξ
  exact h.2 boolToUnit truncEquivalences_boolToUnit

end BousfieldLocalExamples
