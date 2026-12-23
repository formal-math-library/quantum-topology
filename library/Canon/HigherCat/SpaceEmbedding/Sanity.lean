import Canon.HigherCat.SpaceEmbedding
import Canon.Lemmas.HigherCat.EmbeddingFibre

/-!
# Tests of embeddings of spaces

* Isomorphisms and weak homotopy equivalences of Kan complexes are embeddings, and so is every
  map out of the empty space: the nerve of a function between codiscrete categories on
  nonempty types is an embedding.
* A map between discrete spaces is an embedding exactly when it is injective.
* The map from a space to the point is an embedding exactly when the space is empty or
  contractible: it is one for the nerve of a codiscrete category on a nonempty set, and it is
  none for the nerve of a nontrivial group, which is connected.
* An embedding is injective on path components, and a map is an embedding exactly when its
  fibres over the images of the points of its source are contractible.
* Being an embedding is invariant under weak homotopy equivalences of maps; a map to a
  contractible space is an embedding exactly when its source is empty or contractible.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial CartesianMonoidalCategory MonoidalCategory

variable {X Y X' Y' : SSet.{u}}

/-! ### Examples -/

/-- An isomorphism of spaces is an embedding. -/
theorem isSpaceEmbedding_of_isIso [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    [IsIso f] : IsSpaceEmbedding f :=
  fun y => Or.inr (isWeakEquivalence_toUnit_hoFiber_of_isIso f y)

/-- A weak homotopy equivalence of spaces is an embedding. -/
theorem isSpaceEmbedding_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) : IsSpaceEmbedding f :=
  fun y => Or.inr (isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence hf y)

/-- A map out of the empty space is an embedding. -/
theorem isSpaceEmbedding_of_isEmpty [SSet.KanComplex X] [SSet.KanComplex Y]
    [IsEmpty (X _⦋0⦌)] (f : X ⟶ Y) : IsSpaceEmbedding f :=
  fun y => Or.inl (isEmpty_hoFiber_of_isEmpty f y)

attribute [local instance] kanComplex_nerve_codiscrete in
/-- A function between nonempty sets induces an embedding between the nerves of the codiscrete
categories on them, which are contractible spaces. -/
theorem isSpaceEmbedding_nerveMap_functorOfFun {S T : Type u} [Nonempty S] (φ : S → T) :
    IsSpaceEmbedding (nerveMap (Codiscrete.functorOfFun φ)) :=
  isSpaceEmbedding_of_isWeakEquivalence (isWeakEquivalence_nerveMap_functorOfFun φ)

/-! ### Discrete spaces -/

/-- A map between discrete spaces is an embedding exactly when it is injective. -/
theorem isSpaceEmbedding_discrete_map_iff {S T : Type u} (φ : S → T) :
    IsSpaceEmbedding (discrete.map (↾φ)) ↔ Function.Injective φ := by
  constructor
  · intro h s s' hs
    exact (isEmpty_or_isWeakEquivalence_toUnit_hoFiber_discrete_iff φ (φ s')).1 (h (φ s')) s s'
      hs rfl
  · intro h t
    exact (isEmpty_or_isWeakEquivalence_toUnit_hoFiber_discrete_iff φ t).2
      fun s s' hs hs' => h (hs.trans hs'.symm)

/-- The inclusion of one of the two points of a two-point discrete space is an embedding, and
the map from the two-point discrete space to the one-point discrete space is not. -/
theorem isSpaceEmbedding_discrete_map_bool :
    IsSpaceEmbedding (discrete.map (↾fun _ : Unit => true)) ∧
      ¬ IsSpaceEmbedding (discrete.map (↾fun _ : Bool => ())) := by
  rw [isSpaceEmbedding_discrete_map_iff, isSpaceEmbedding_discrete_map_iff]
  exact ⟨fun _ _ _ => rfl, fun h => Bool.false_ne_true (h rfl)⟩

/-! ### Maps to the point -/

/-- The map from a space to the point is an embedding exactly when the space is empty or
contractible. -/
theorem isSpaceEmbedding_toUnit_iff (K : SSet.{u}) [SSet.KanComplex K] :
    IsSpaceEmbedding (toUnit K) ↔ IsEmpty (K _⦋0⦌) ∨ IsWeakEquivalence (toUnit K) := by
  have key : ∀ y : (𝟙_ SSet.{u}) _⦋0⦌,
      (IsEmpty ((hoFiber (toUnit K) y) _⦋0⦌) ∨
        IsWeakEquivalence (toUnit (hoFiber (toUnit K) y))) ↔
      (IsEmpty (K _⦋0⦌) ∨ IsWeakEquivalence (toUnit K)) := fun y =>
    isEmpty_or_isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_hoFiber_ι_of_isTerminal isTerminalTensorUnit (toUnit K) y)
  constructor
  · intro h
    exact (key _).1 (h ((toUnit (Δ[0] : SSet.{u})).app _ pointVertex))
  · intro h y
    exact (key y).2 h

attribute [local instance] kanComplex_nerve_codiscrete in
/-- The nerve of the codiscrete category on a nonempty set is a contractible space: its map to
the point is an embedding. -/
theorem isSpaceEmbedding_toUnit_nerve_codiscrete (T : Type u) [Nonempty T] :
    IsSpaceEmbedding (toUnit (nerve (Codiscrete T))) :=
  (isSpaceEmbedding_toUnit_iff _).2 (Or.inr (isWeakEquivalence_toUnit_nerve_codiscrete T))

/-- The nerve of a nontrivial group is a connected space that is not contractible: its map to
the point is not an embedding. -/
theorem not_isSpaceEmbedding_toUnit_nerve_singleObj (H : Type) [Group H] [Nontrivial H] :
    ¬ IsSpaceEmbedding (toUnit (nerve (SingleObj H))) := by
  rw [isSpaceEmbedding_toUnit_iff, isWeakEquivalence_toUnit_nerve_singleObj_iff]
  rintro (h | h)
  · exact h.false (nerveEquiv.symm (SingleObj.star H))
  · exact not_subsingleton H h

/-! ### Path components -/

/-- An embedding of spaces is injective on path components. -/
theorem injective_mapπ₀_of_isSpaceEmbedding [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (hf : IsSpaceEmbedding f) : Function.Injective (SSet.mapπ₀ f) := by
  intro c c' h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  rcases hf (f.app _ x') with he | hc
  · obtain ⟨p, -⟩ := exists_vertex_hoFiber_of_edge f (SSet.Edge.id (f.app _ x'))
    exact (he.false p).elim
  · exact π₀_mk_eq_of_isWeakEquivalence_toUnit_hoFiber f h hc

/-- A map of spaces is an embedding exactly when its fibres over the images of the points of
its source are contractible. -/
theorem isSpaceEmbedding_iff_forall_isWeakEquivalence_toUnit_hoFiber [SSet.KanComplex X]
    [SSet.KanComplex Y] (f : X ⟶ Y) :
    IsSpaceEmbedding f ↔
      ∀ x : X _⦋0⦌, IsWeakEquivalence (toUnit (hoFiber f (f.app _ x))) := by
  constructor
  · intro h x
    rcases h (f.app _ x) with he | hc
    · obtain ⟨p, -⟩ := exists_vertex_hoFiber_of_edge f (SSet.Edge.id (f.app _ x))
      exact (he.false p).elim
    · exact hc
  · intro h y
    by_cases he : IsEmpty ((hoFiber f y) _⦋0⦌)
    · exact Or.inl he
    · obtain ⟨p⟩ := not_isEmpty_iff.1 he
      obtain ⟨e⟩ := nonempty_edge_of_vertex_hoFiber f p
      exact (isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff_of_edge f e).1 (Or.inr (h _))

/-! ### Invariance -/

/-- Being an embedding is invariant under weak homotopy equivalences of maps: in a commutative
square of spaces whose two other sides are weak homotopy equivalences, one side is an embedding
exactly when the opposite side is. -/
theorem isSpaceEmbedding_iff_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'} {α : X ⟶ X'}
    {γ : Y ⟶ Y'} (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f') :
    IsSpaceEmbedding f ↔ IsSpaceEmbedding f' :=
  forall_isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff hα hγ hf

/-- A map to a contractible space is an embedding exactly when its source is empty or
contractible. -/
theorem isSpaceEmbedding_iff_of_isWeakEquivalence_toUnit [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (hY : IsWeakEquivalence (toUnit Y)) :
    IsSpaceEmbedding f ↔ IsEmpty (X _⦋0⦌) ∨ IsWeakEquivalence (toUnit X) :=
  (isSpaceEmbedding_iff_of_isWeakEquivalence (f' := toUnit X) (isWeakEquivalence_id X) hY
    (toUnit_unique _ _)).trans (isSpaceEmbedding_toUnit_iff X)

end HigherCat
