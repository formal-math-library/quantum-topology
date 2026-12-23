import Canon.AlgebraicTopology.HomotopyColimit.Cube
import Canon.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.PuncturedCube

/-- `iP0` is empty: the only subset of the empty set is the whole set. -/
theorem isEmpty_fin_zero : IsEmpty (PuncturedCube (Fin 0)) :=
  ⟨fun ⟨_, hT⟩ ↦ hT (Finset.ext fun i ↦ i.elim0)⟩

/-- `iP3` has seven objects: the eight subsets of a 3-element set minus the whole set. -/
theorem card_fin_three : Fintype.card (PuncturedCube (Fin 3)) = 7 := by decide

/-- For nonempty `S`, the empty subset is an initial object of `iP(S)` (the ⸢i⸣ of `iP`). -/
def isInitialEmpty (S : Type*) [Fintype S] [Nonempty S] :
    IsInitial (⟨∅, (Finset.univ_nonempty (α := S)).ne_empty.symm⟩ : PuncturedCube S) :=
  IsInitial.ofUniqueHom (fun _ ↦ homOfLE (Finset.empty_subset _)) fun _ _ ↦ Subsingleton.elim _ _

/-- The cardinality Reedy structure on `iP(S)` is upwards-directed. -/
theorem cardReedyStructure_isUpwardsDirected (S : Type*) [Fintype S] :
    (cardReedyStructure S).IsUpwardsDirected :=
  le_rfl

/-- The latching category of the cardinality Reedy structure at `∅` is empty, so the latching
object `L_∅ A` is initial. -/
theorem cardReedyStructure_isEmpty_latchingCategory_empty (S : Type*) [Fintype S]
    (h : (∅ : Finset S) ≠ Finset.univ) :
    IsEmpty ((cardReedyStructure S).LatchingCategory ⟨∅, h⟩) := by
  refine ⟨fun ⟨⟨⟨Y⟩, _, ⟨g, _⟩⟩, hne⟩ ↦ ?_⟩
  obtain rfl : Y = ⟨∅, h⟩ := Subtype.ext (Finset.subset_empty.1 (leOfHom g))
  obtain rfl := Subsingleton.elim g (𝟙 _)
  exact hne ⟨_⟩

/-- Every matching category of the cardinality Reedy structure is empty: there are no
non-identity degree-lowering maps. -/
theorem cardReedyStructure_isEmpty_matchingCategory (S : Type*) [Fintype S]
    (X : PuncturedCube S) : IsEmpty ((cardReedyStructure S).MatchingCategory X) := by
  refine ⟨fun ⟨⟨_, ⟨Y⟩, ⟨g, hg⟩⟩, hne⟩ ↦ ?_⟩
  cases hg
  exact hne ⟨_⟩

/-- In the cardinality Reedy structure every map `f : X ⟶ Y` factors as the identity of `X`
followed by `f`, so its degree is the cardinality of its source. -/
theorem cardReedyStructure_degHom (S : Type*) [Fintype S] {X Y : PuncturedCube S} (f : X ⟶ Y) :
    (cardReedyStructure S).degHom f = X.1.card :=
  (cardReedyStructure S).degHom_eq ⟨X, 𝟙 X, f, Category.id_comp f, ⟨X⟩,
    MorphismProperty.top_apply _⟩

/-- In the cardinality Reedy structure the empty subset has degree `0`. -/
theorem cardReedyStructure_deg_empty (S : Type*) [Fintype S]
    (h : (∅ : Finset S) ≠ Finset.univ) : (cardReedyStructure S).deg ⟨∅, h⟩ = 0 :=
  Finset.card_empty (α := S)

/-- In the cardinality Reedy structure on `iP3` the two-element subset `{1,2}` (label `{0,1}`)
has degree `2`. -/
theorem cardReedyStructure_deg_pair :
    (cardReedyStructure (Fin 3)).deg ⟨{0, 1}, by decide⟩ = 2 :=
  rfl

/-- The object `{1}` of `iP3` (label `{0}`). -/
abbrev x1 : PuncturedCube (Fin 3) := ⟨{0}, by decide⟩

/-- The object `{3}` of `iP3` (label `{2}`). -/
abbrev x3 : PuncturedCube (Fin 3) := ⟨{2}, by decide⟩

/-- The object `{1,3}` of `iP3` (label `{0,2}`). -/
abbrev x13 : PuncturedCube (Fin 3) := ⟨{0, 2}, by decide⟩

/-- The object `∅` of `iP3`. -/
abbrev x0 : PuncturedCube (Fin 3) := ⟨∅, by decide⟩

/-- In the alternative structure the map `∅ → {1,3}` factors as the down-map `∅ → {3}` followed
by the up-map `{3} → {1,3}`, so its degree is that of `{3}`, namely `1`. -/
theorem altReedyStructure_degHom :
    altReedyStructure.degHom (homOfLE (Finset.empty_subset _) : x0 ⟶ x13) = 1 := by
  rw [altReedyStructure.degHom_eq ⟨x3, (homOfLE (Finset.empty_subset _) : x0 ⟶ x3),
    (homOfLE (show ({2} : Finset (Fin 3)) ⊆ {0, 2} by decide) : x3 ⟶ x13),
    Subsingleton.elim _ _, (show AltDown ∅ {2} by decide), (show AltUp {2} {0, 2} by decide)⟩]
  decide

/-- In the alternative structure the map `{1} → {1,3}` is not degree-raising (it lowers degree). -/
theorem not_altUp_x1_x13 : ¬ altUp (homOfLE (by decide) : x1 ⟶ x13) :=
  show ¬ AltUp {0} {0, 2} by decide

/-- The alternative Reedy structure on `iP3` is not upwards-directed: `∅ → {3}` lowers degree. -/
theorem altReedyStructure_not_isUpwardsDirected : ¬ altReedyStructure.IsUpwardsDirected := by
  intro h
  have key : ∀ {X Y : PuncturedCube (Fin 3)} (f : X ⟶ Y),
      MorphismProperty.identities _ f → X = Y := by
    rintro _ _ _ ⟨_⟩
    rfl
  exact absurd (congrArg Subtype.val (key _ (h _ (show AltDown ∅ {2} by decide) :
    MorphismProperty.identities _ (homOfLE (Finset.empty_subset _) : x0 ⟶ x3)))) (by decide)

/-- In the alternative structure the latching category at `{1,3}` consists of `{3} → {1,3}`
only, so the latching object at `{1,3}` is `A_{3}` (condition (2) of Proposition 14.18). -/
theorem altReedyStructure_latchingCategory_x13 (f : altReedyStructure.LatchingCategory x13) :
    f.obj.left.obj = x3 := by
  obtain ⟨⟨⟨Y⟩, _, ⟨g, hg⟩⟩, hne⟩ := f
  rcases (by decide : ∀ A : Finset (Fin 3), AltUp A {0, 2} → A = {0, 2} ∨ A = {2}) Y.1 hg
    with h | h
  · obtain rfl : Y = x13 := Subtype.ext h
    obtain rfl := Subsingleton.elim g (𝟙 _)
    exact absurd ⟨_⟩ hne
  · exact Subtype.ext h

end CategoryTheory.PuncturedCube
