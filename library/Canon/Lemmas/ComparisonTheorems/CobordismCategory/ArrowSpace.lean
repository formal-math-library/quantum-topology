import Canon.CobordismProgram.CobordismCategory.ArrowTopology

/-!
# The space of morphisms of the cobordism category

A set of morphisms of the cobordism category is open when its preimages in the spaces of parameters
are.  So the times of the ends are continuous, and the identities are an open set.

## Main results

* `ComparisonTheorems.CobordismCategory.isOpen_arrow_iff`
* `ComparisonTheorems.CobordismCategory.continuous_arrow`
* `ComparisonTheorems.CobordismCategory.isOpen_identities`
-/

open CategoryTheory Manifold Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- A morphism whose ends have the same time is an identity. -/
theorem eq_mk_id (f : Arrow (Obj θ)) (h : f.left.time = f.right.time) :
    f = Arrow.mk (𝟙 f.left) := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => rfl
  | cobordism f => exact absurd h f.time_lt.ne

/-- A morphism whose ends have different times is a cobordism. -/
theorem exists_eq_mk_cobordism (f : Arrow (Obj θ)) (h : f.left.time ≠ f.right.time) :
    ∃ g : Cobordism f.left f.right, f = Arrow.mk (Hom.cobordism g : f.left ⟶ f.right) := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => exact absurd rfl h
  | cobordism f => exact ⟨f, rfl⟩

/-! ### Parameters -/

section Parameters

variable {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]

section Objects

variable [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M]
  (q : ObjectParam θ N M)

/-- The object of a parameter. -/
abbrev ObjectParam.object : Obj θ := q.1

/-- The embedding of a parameter of an object. -/
abbrev ObjectParam.embedding : Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 (d - 1)) M := q.2.1

/-- The lift of a parameter of an object. -/
abbrev ObjectParam.lift : C(M, B) := q.2.2.1

/-- The graph of the object of a parameter. -/
theorem ObjectParam.range_eq :
    (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (q.embedding.1 m), q.lift m)) =
      q.object.graph :=
  q.2.2.2

/-- The time, the embedding and the lift of the parameters of an object are continuous. -/
theorem continuous_objectParam :
    Continuous fun q : ObjectParam θ N M ↦ (q.object.time, q.embedding, q.lift) :=
  continuous_induced_dom

end Objects

variable [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M]
  (q : CobordismParam θ N ε M)

/-- The source of the cobordism of a parameter. -/
abbrev CobordismParam.source : Obj θ := q.1

/-- The target of the cobordism of a parameter. -/
abbrev CobordismParam.target : Obj θ := q.2.1

/-- The cobordism of a parameter. -/
abbrev CobordismParam.cobordism : Cobordism q.source q.target := q.2.2.1

/-- The embedding of a parameter of a cobordism. -/
abbrev CobordismParam.embedding : Emb (EuclideanSpace ℝ (Fin (N + 1))) (boundaryModel d) M :=
  q.2.2.2.1

/-- The lift of a parameter of a cobordism. -/
abbrev CobordismParam.lift : C(M, B) := q.2.2.2.2.1

/-- The graph of the cobordism of a parameter. -/
theorem CobordismParam.range_eq :
    (range fun m ↦ (TopCat.finiteCoordinates (N + 1) (q.embedding.1 m), q.lift m)) =
      q.cobordism.graph :=
  q.2.2.2.2.2.1

/-- The times, the embedding and the lift of the parameters of a cobordism are continuous. -/
theorem continuous_cobordismParam : Continuous fun q : CobordismParam θ N ε M ↦
    ((q.source.time, q.target.time), q.embedding, q.lift) :=
  continuous_induced_dom

end Parameters

/-! ### The topology -/

/-- Open sets of morphisms are tested on the parameters. -/
theorem isOpen_arrow_iff {U : Set (Arrow (Obj θ))} : IsOpen[arrowTopology θ] U ↔
    (∀ (N : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M]
      [IsManifold (𝓡 (d - 1)) ∞ M] [CompactSpace M],
        IsOpen {q : ObjectParam θ N M | Arrow.mk (𝟙 q.object) ∈ U}) ∧
    ∀ (N : ℕ) (ε : ℝ) (_ : 0 < ε) (M : Type) [TopologicalSpace M] [ChartedSpace (BoundaryModel d) M]
      [IsManifold (boundaryModel d) ∞ M] [CompactSpace M],
        IsOpen {q : CobordismParam θ N ε M |
          Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) ∈ U} := by
  unfold arrowTopology
  simp only [isOpen_sup, isOpen_iSup_iff, isOpen_coinduced, Subtype.forall]
  rfl

/-- The identity of the object of a parameter depends continuously on it. -/
theorem continuous_mk_id {N : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M] :
    Continuous[_, arrowTopology θ] fun q : ObjectParam θ N M ↦ Arrow.mk (𝟙 q.object) :=
  @Continuous.mk _ _ _ (arrowTopology θ) _ fun _ hU ↦ (isOpen_arrow_iff.1 hU).1 N M

/-- The cobordism of a parameter depends continuously on it. -/
theorem continuous_mk_cobordism {N : ℕ} {ε : ℝ} (hε : 0 < ε) {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] :
    Continuous[_, arrowTopology θ] fun q : CobordismParam θ N ε M ↦
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) :=
  @Continuous.mk _ _ _ (arrowTopology θ) _ fun _ hU ↦ (isOpen_arrow_iff.1 hU).2 N ε hε M

/-- Functions on the morphisms are continuous when they are so on the parameters. -/
theorem continuous_arrow {Z : Type*} [TopologicalSpace Z] {g : Arrow (Obj θ) → Z}
    (h₁ : ∀ (N : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M] [IsManifold (𝓡 (d - 1)) ∞ M]
      [CompactSpace M], Continuous fun q : ObjectParam θ N M ↦ g (Arrow.mk (𝟙 q.object)))
    (h₂ : ∀ (N : ℕ) (ε : ℝ) (_ : 0 < ε) (M : Type) [TopologicalSpace M]
      [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] [CompactSpace M],
        Continuous fun q : CobordismParam θ N ε M ↦
          g (Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target))) :
    Continuous[arrowTopology θ, _] g :=
  @Continuous.mk _ _ (arrowTopology θ) _ _ fun _ hU ↦ isOpen_arrow_iff.2
    ⟨fun N M _ _ _ _ ↦ hU.preimage (h₁ N M), fun N ε hε M _ _ _ _ ↦ hU.preimage (h₂ N ε hε M)⟩

/-- The time of the source is continuous. -/
theorem continuous_time_left :
    Continuous[arrowTopology θ, _] fun f : Arrow (Obj θ) ↦ f.left.time :=
  continuous_arrow (fun _ _ _ _ _ _ ↦ continuous_objectParam.fst)
    fun _ _ _ _ _ _ _ _ ↦ continuous_cobordismParam.fst.fst

/-- The time of the target is continuous. -/
theorem continuous_time_right :
    Continuous[arrowTopology θ, _] fun f : Arrow (Obj θ) ↦ f.right.time :=
  continuous_arrow (fun _ _ _ _ _ _ ↦ continuous_objectParam.fst)
    fun _ _ _ _ _ _ _ _ ↦ continuous_cobordismParam.fst.snd

/-- The identities, which are the morphisms whose ends have the same time, are an open set. -/
theorem isOpen_identities :
    IsOpen[arrowTopology θ] {f : Arrow (Obj θ) | f.left.time = f.right.time} := by
  refine isOpen_arrow_iff.2 ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ _ ↦ ?_⟩
  · convert isOpen_univ
    exact eq_univ_of_forall fun _ ↦ rfl
  · convert isOpen_empty
    ext q
    exact iff_of_false q.cobordism.time_lt.ne id

end ComparisonTheorems.CobordismCategory
