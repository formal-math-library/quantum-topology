/-
Boundary-sector curves of an open-closed surface that are whole circles.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Circles
import Canon.Lemmas.OpenClosedTFT.LabelSum

/-!
# Boundary-sector curves that are circles

A circle of the boundary is the image of an embedded circle. It does not fit into a segment. So,
if a surface lies in another one, with boundary-sector curves in boundary-sector curves, and has a
boundary-sector curve that is a circle, then so has the other one.

## Main definitions and results

* `ComplementaryLemmas.Clifford.HasLoop`: some boundary-sector curve is a circle.
* `ComplementaryLemmas.Clifford.exists_circle`: a boundary circle is an embedded circle.
* `ComplementaryLemmas.Clifford.HasLoop.of_map`: the circle in the other surface.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

/-- A connected set in a finite union of disjoint closed sets lies in one of them. -/
theorem subset_of_mem {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : ι → Set X}
    (hA : ∀ i, IsClosed (A i)) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) {C : Set X}
    (hC : IsPreconnected C) (hs : C ⊆ ⋃ i, A i) {i : ι} {x : X} (hx : x ∈ C) (hxi : x ∈ A i) :
    C ⊆ A i := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC (A i) (⋃ j : {j // j ≠ i}, A j) (hA i)
    (isClosed_iUnion_of_finite fun j => hA j) (fun y hy => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hs hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  · refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2.2
    exact (hd i j j.2.symm).le_bot ⟨hy.2.1, hj⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    exact (hd i j j.2.symm).le_bot ⟨hxi, hj⟩

section Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A circle of the boundary of an oriented surface is an embedded circle. -/
theorem exists_circle (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : ∃ x ∈ (𝓡∂ 2).boundary S, connectedComponentIn ((𝓡∂ 2).boundary S) x = C) :
    ∃ g : Circle → S, Continuous g ∧ Function.Injective g ∧ range g = C := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨D⟩ := nonempty_circleCovers o
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) :=
    StatementNotions.OpenModuli.finite_connectedComponents_boundary
  obtain ⟨i, z, hz⟩ := D.exists_circle_eq x hx
  have hpre : IsPreconnected (univ : Set Circle) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact isPreconnected_univ
  have hb : ∀ w, D.circle i w ∈ (𝓡∂ 2).boundary S := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [← D.cover_bpt, D.cover_mem_boundary_iff]
    exact Skein.HalfPlaneBoundary.bpt_val_zero t
  refine ⟨D.circle i, D.continuous_circle i, fun w w' h => (D.eq_of_circle_eq i w i w' h).2,
    Subset.antisymm ?_ ?_⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨z, hz⟩ (range_subset_iff.2 hb)
    rw [← image_univ]
    exact hpre.image _ (D.continuous_circle i).continuousOn
  · refine subset_of_mem (A := fun j => range (D.circle j))
      (fun j => (isCompact_range (D.continuous_circle j)).isClosed) (fun j k hjk => ?_)
      isPreconnected_connectedComponentIn (fun y hy => ?_) (mem_connectedComponentIn hx) ⟨z, hz⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨w, rfl⟩ ⟨w', h⟩
      exact hjk (D.eq_of_circle_eq _ _ _ _ h).1.symm
    · obtain ⟨j, w, hw⟩ := D.exists_circle_eq y (connectedComponentIn_subset _ _ hy)
      exact mem_iUnion.2 ⟨j, w, hw⟩

end Surface

/-- A circle does not embed in a segment. -/
theorem not_range_subset {X : Type*} [TopologicalSpace X] {γ : unitInterval → X}
    (hγ : IsEmbedding γ) {g : Circle → X} (hg : Continuous g) (hi : Function.Injective g) :
    ¬ range g ⊆ range γ := by
  intro h
  have h1 : ∀ z, g z ∈ range γ := fun z => h (mem_range_self z)
  refine not_injective_circle_real (g := fun z => (hγ.toHomeomorph.symm ⟨g z, h1 z⟩ : ℝ)) ?_ ?_
  · exact continuous_subtype_val.comp (hγ.toHomeomorph.symm.continuous.comp (hg.subtype_mk h1))
  · intro z w hzw
    exact hi (congrArg Subtype.val (hγ.toHomeomorph.symm.injective (Subtype.ext hzw)))

variable {L : Type*}

/-- Some boundary-sector curve of the surface is a circle. -/
def HasLoop (S : OpenClosedBorderedSurface.{0} L) : Prop :=
  ∃ k, S.label k ≠ none ∧ (S.piece k).ends = ∅

/-- A piece without ends is an embedded circle. -/
theorem exists_circle_of_ends (S : OpenClosedBorderedSurface.{0} L) {k : Fin S.n}
    (hk : (S.piece k).ends = ∅) :
    ∃ g : Circle → S.W, Continuous g ∧ Function.Injective g ∧ range g = (S.piece k).carrier := by
  have h := S.isPieceOf k
  revert hk h
  rcases S.piece k with ⟨C, δ | ⟨x, y⟩⟩
  · exact fun _ h => exists_circle S.orientation h
  · exact fun hk => absurd hk (insert_nonempty x {y}).ne_empty

/-- A piece with ends is an embedded interval. -/
theorem exists_segment_of_ends (S : OpenClosedBorderedSurface.{0} L) {k : Fin S.n}
    (hk : (S.piece k).ends ≠ ∅) :
    ∃ γ : unitInterval → S.W, IsEmbedding γ ∧ range γ = (S.piece k).carrier := by
  have h := S.isPieceOf k
  revert hk h
  rcases S.piece k with ⟨C, δ | ⟨x, y⟩⟩
  · exact fun hk => absurd rfl hk
  · rintro - ⟨-, γ, hγ, h, -, -⟩
    exact ⟨γ, hγ, h⟩

/-- A piece lies in the boundary. -/
theorem carrier_subset_boundary (S : OpenClosedBorderedSurface.{0} L) (k : Fin S.n) :
    (S.piece k).carrier ⊆ (𝓡∂ 2).boundary S.W := by
  have h := S.isPieceOf k
  revert h
  rcases S.piece k with ⟨I, δ | ⟨x, y⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact connectedComponentIn_subset _ _
  · exact fun h => h.1

/-- A piece is a compact set. -/
theorem isCompact_carrier (S : OpenClosedBorderedSurface.{0} L) (k : Fin S.n) :
    IsCompact (S.piece k).carrier := by
  by_cases hk : (S.piece k).ends = ∅
  · obtain ⟨g, hg, -, h⟩ := exists_circle_of_ends S hk
    exact h ▸ isCompact_range hg
  · obtain ⟨γ, hγ, h⟩ := exists_segment_of_ends S hk
    exact h ▸ isCompact_range hγ.continuous

/-- A circle that lies in an embedded circle is the whole circle. -/
theorem range_eq_of_subset {X : Type*} [TopologicalSpace X] [T2Space X] {e g : Circle → X}
    (he : Continuous e) (hei : Function.Injective e) (hg : Continuous g) (hi : Function.Injective g)
    (h : range g ⊆ range e) : range e ⊆ range g := by
  have hem : IsEmbedding e := (he.isClosedEmbedding hei).isEmbedding
  have h1 : ∀ z, g z ∈ range e := fun z => h (mem_range_self z)
  have h2 : ∀ z, e (hem.toHomeomorph.symm ⟨g z, h1 z⟩) = g z := fun z =>
    congrArg Subtype.val (hem.toHomeomorph.apply_symm_apply ⟨g z, h1 z⟩)
  have h3 := surjective_of_injective_circle (g := fun z => hem.toHomeomorph.symm ⟨g z, h1 z⟩)
    (hem.toHomeomorph.symm.continuous.comp (hg.subtype_mk h1)) fun z w hzw =>
      hi (congrArg Subtype.val (hem.toHomeomorph.symm.injective hzw))
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, rfl⟩ := h3 w
  exact ⟨z, (h2 z).symm⟩

/-- A surface that contains a surface with a boundary-sector curve that is a circle has such a
curve. -/
theorem HasLoop.of_map {S₁ S : OpenClosedBorderedSurface.{0} L} {j : S₁.W → S.W}
    (hj : Continuous j) (hi : Function.Injective j)
    (hl : ∀ i c, S₁.label i = some c →
      ∃ k, S.label k = some c ∧ j '' (S₁.piece i).carrier ⊆ (S.piece k).carrier)
    (h : HasLoop S₁) : HasLoop S := by
  obtain ⟨i, hi', he⟩ := h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hi'
  obtain ⟨k, hk, hs⟩ := hl i c hc
  refine ⟨k, by rw [hk]; exact Option.some_ne_none c, by_contra fun hne => ?_⟩
  obtain ⟨g, hg, hgi, hgr⟩ := exists_circle_of_ends S₁ he
  obtain ⟨γ, hγ, hγr⟩ := exists_segment_of_ends S hne
  refine not_range_subset hγ (hj.comp hg) (hi.comp hgi) ?_
  rwa [range_comp, hgr, hγr]

end ComplementaryLemmas.Clifford
