import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe u

open CategoryTheory MonoidalCategory MonoidalClosed
open MonoidalLeftAction Opposite Limits HomotopicalAlgebra

namespace VEquivalenceWidening

/-- The class of weak equivalences used throughout this file: a map `S ⟶ T` belongs to it when `T`
has at most one element and, if `T` is inhabited, so is `S`. The identity of a two-element set is
not in the class.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
def unitMaps : MorphismProperty (Type u) :=
  fun S T _ => Subsingleton T ∧ (Nonempty T → Nonempty S)

/-- The structure on `Set` whose weak equivalences are `unitMaps`; it is made an instance only
locally, further down.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
abbrev unitWeakEquivalences :
    CategoryWithWeakEquivalences (Type u) :=
  ⟨unitMaps⟩

/-- There is a function from `P` to `Q` exactly when `Q` is inhabited as soon as `P` is.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
lemma nonempty_ihom {P Q : Type u} :
    Nonempty ((ihom P).obj Q) ↔ (Nonempty P → Nonempty Q) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨k⟩ ⟨p⟩
    have k' : P ⟶ Q := k
    exact ⟨k' p⟩
  · rcases isEmpty_or_nonempty P with hP | hP
    · have c : P ⟶ Q := TypeCat.ofHom fun p : P => (hP.false p).elim
      exact ⟨c⟩
    · obtain ⟨q⟩ := h hP
      have c : P ⟶ Q := TypeCat.ofHom fun _ : P => q
      exact ⟨c⟩

/-- Product and function sets form a two-variable adjunction on `Set`: maps `A × B ⟶ C` correspond
to maps `B ⟶ C^A` and to maps `A ⟶ C^B`. The latter correspondence comes from the former by
swapping the factors.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
noncomputable def typeTwoVariableAdjunction : TwoVariableAdjunction
    (curriedTensor (Type u)) internalHom internalHom where
  adj₁ := internalHomAdjunction₂
  adj₂ := ParametrizedAdjunction.mk'
    (fun A => (ihom.adjunction A).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight A))
    (by
      intro A B k C D g
      have hA := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction A)
        (BraidedCategory.tensorLeftIsoTensorRight A) (((curriedTensor _).flip.map k).app C ≫ g)
      have hB := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction B)
        (BraidedCategory.tensorLeftIsoTensorRight B) g
      refine hA.trans (Eq.trans ?_ (congrArg (· ≫ (pre k).app D) hB).symm)
      iterate 2 rewrite [homEquiv_apply_eq]
      rewrite [curry_pre_app]
      congr 1)

/-- The closed module structure of `Set` over itself. It acts by cartesian product, and function
sets serve both as cotensors and as the `Set`-valued hom.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
noncomputable def typeClosedModule :
    ClosedModule (Type u) (Type u) where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction :=
    typeTwoVariableAdjunction

/-- The functor `γ` from `Set` to the poset `{∅ ⟶ *}` of propositions, which records whether a set
is inhabited.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
def nonemptyFunctor :
    Type u ⥤ Prop where
  obj S := Nonempty S
  map k := homOfLE fun ⟨s⟩ => ⟨k s⟩

/-- The functor `{∅ ⟶ *} ⥤ Set` taking a proposition `p` to its set of proofs `{x | p}`.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
def propToType :
    Prop ⥤ Type u where
  obj p := ULift.{u} (PLift p)
  map i := TypeCat.ofHom fun t => ⟨⟨leOfHom i t.down.down⟩⟩

/-- Every function between sets of proofs comes from an implication: `propToType` is full.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
instance propToType_full :
    propToType.{u}.Full where
  map_surjective {q _} k := ⟨homOfLE fun hq => (k ⟨⟨hq⟩⟩).down.down, by ext; rfl⟩

/-- Parallel arrows of a poset agree, so `propToType` is faithful.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
instance propToType_faithful :
    propToType.{u}.Faithful where
  map_injective _ := Subsingleton.allEq _ _

/-- The reflection of `Set` onto `{∅ ⟶ *}`: `nonemptyFunctor` is left adjoint to `propToType`.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
def nonemptyAdjunction :
    nonemptyFunctor.{u} ⊣ propToType.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S q =>
        { toFun := fun i => TypeCat.ofHom fun s => ⟨⟨leOfHom i ⟨s⟩⟩⟩
          invFun := fun k => homOfLE fun ⟨s⟩ => (k s).down.down
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := by ext; rfl }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := by ext; rfl }

attribute [local instance]
  unitWeakEquivalences

/-- The functor `γ = Nonempty` exhibits `Prop` as the localization of `Set` at `unitMaps`. Indeed
`γ` inverts these maps, and each reflection unit `X ⟶ {x | X nonempty}` is one of them.

Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
theorem nonemptyFunctor_isLocalization : nonemptyFunctor.{u}.IsLocalization
    (weakEquivalences (Type u)) := by
  refine nonemptyAdjunction.isLocalization_leftAdjoint _ (fun _ _ _ hk => ?_) (fun _ => ?_)
  · exact ⟨⟨homOfLE hk.2, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · exact ⟨⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩, fun ⟨⟨⟨hS⟩⟩⟩ => hS⟩

attribute [local instance]
  nonemptyFunctor_isLocalization

/-- The hypothesis that fails here: in a homotopical category all identities are weak equivalences,
whereas `unitMaps` omits the identity of `ULift Bool`, whose target has two elements.
Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
theorem not_containsIdentities : ¬ (weakEquivalences (Type u)).ContainsIdentities := by
  intro h
  have hs := (h.id_mem (ULift.{u} Bool)).1
  have e := congrArg ULift.down (hs.elim (ULift.up true) (ULift.up false))
  have e' : true = false := e
  cases e'

/-- The same failure phrased against Riehl's standing hypothesis, by which `V` is a closed symmetric
monoidal homotopical category: `unitMaps` is not the class of weak equivalences of any homotopical
structure on `Set`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
theorem not_exists_homotopicalCategory : ¬ ∃ H : HomotopicalCategory (Type u),
    H.toCategoryWithWeakEquivalences = unitWeakEquivalences := by
  rintro ⟨H, hH⟩
  have hm := H.isMultiplicative
  rw [hH] at hm
  exact not_containsIdentities hm.toContainsIdentities

/-- An example of the definition for this `V`: with `Set` as a closed module over itself and
`γ = Nonempty`, the map `Bool ⟶ *` is a `V`-equivalence.
Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
theorem isEnrichedEquivalence_bool_toUnit : typeClosedModule.{0}.IsEnrichedEquivalence
    nonemptyFunctor.{0} (TypeCat.ofHom fun _ : Bool => PUnit.unit) := by
  intro _
  refine ⟨⟨homOfLE fun _ => nonempty_ihom.2 fun _ => ⟨false⟩, ?_, ?_⟩⟩
  all_goals exact Subsingleton.elim _ _

/-- A counterexample for this `V`: the map `∅ ⟶ *` is not a `V`-equivalence. Testing against
`m = *` gives `γ hom(*, ∅) = ∅` on one side and `γ hom(*, *) = *` on the other.
Original citation: Riehl, Categorical Homotopy Theory, Definition 10.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 17.2.
Catalogue: ht-def-v-equivalence. -/
theorem not_isEnrichedEquivalence_empty_toUnit : ¬ typeClosedModule.{0}.IsEnrichedEquivalence
    nonemptyFunctor.{0} (TypeCat.ofHom fun x : PEmpty => x.elim : PEmpty ⟶ PUnit) := by
  intro h
  obtain ⟨⟨r, _⟩⟩ := h PUnit
  have back := leOfHom r
  have hne := back (nonempty_ihom.2 fun _ => ⟨PUnit.unit⟩)
  obtain ⟨z⟩ := nonempty_ihom.1 hne ⟨PUnit.unit⟩
  exact z.elim

end VEquivalenceWidening
