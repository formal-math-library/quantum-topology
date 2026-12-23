/-
Gluing and disjoint union of decorated cobordisms without graph.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Gluing and disjoint union of decorated cobordisms without graph

When three decorated cobordisms have no point of a graph, no figure and the zero class, and the
manifold of the third is a gluing of the manifolds of the first two, the conditions of a gluing
of decorated cobordisms on the graphs and on the classes hold; what remains is the formula for
the weights.  Likewise for a disjoint union, where the manifold of the third is the disjoint
union of the manifolds of the first two.

## Main results

* `CGP.DecoratedCobordism.support_eq_of_support_eq_empty`,
  `CGP.DecoratedCobordism.figure_eq_of_figure_eq_empty`: the conditions on the graphs.
* `CGP.DecoratedCobordism.exists_class_of_isGluing`: the condition on the classes.
* `CGP.DecoratedSurface.sum_marks_eq_empty`, `CGP.DecoratedSurface.sum_cohomologyClass_eq_zero`:
  a disjoint union of decorated surfaces without marked points and with the zero class is such
  a surface.
* `CGP.isBordismEquiv_refl`, `CGP.DecoratedCobordism.figure_eq_union_of_figure_eq_empty`,
  `CGP.DecoratedCobordism.isPullbackOn_of_support_eq_empty`,
  `CGP.DecoratedCobordism.inl_mem_basePoints_sum`: the conditions of a disjoint union.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}
  {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}

/-- Three graphs without points: the points of the third are the images of the points of the
first two. -/
theorem support_eq_of_support_eq_empty (h₁ : M₁.graph.support = ∅) (h₂ : M₂.graph.support = ∅)
    (hX : X.graph.support = ∅) :
    X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support := by
  rw [h₁, h₂, hX, image_empty, image_empty, union_empty]

/-- Three graphs without figure: the figure of the third is the union of the images of the
figures of the first two. -/
theorem figure_eq_of_figure_eq_empty (h₁ : M₁.graph.figure = (∅, ∅))
    (h₂ : M₂.graph.figure = (∅, ∅)) (hX : X.graph.figure = (∅, ∅)) :
    {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
        (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 ∧
      X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2 := by
  rw [h₁, h₂, hX]
  constructor
  · ext z
    simp [ManifoldFigure.map]
  · ext z
    simp [ManifoldFigure.map]

/-- Three decorated cobordisms with the zero class, the third without points of a graph and its
manifold a gluing of the manifolds of the first two: the zero class, relative to the base points
of the three surfaces, restricts to the three classes. -/
theorem exists_class_of_isGluing
    (h : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂)
    (hX : X.graph.support = ∅) (c₁ : M₁.cohomologyClass = 0) (c₂ : M₂.cohomologyClass = 0)
    (cX : X.cohomologyClass = 0) :
    ∃ c : relativeCohomology ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (X.graph.basePoints ∪
          Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M₁.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 j₂ M₂.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 id X.cohomologyClass c := by
  have hmem : ∀ x : X.toBordismB.carrier, x ∈ (X.graph.support)ᶜ := fun x hx => by
    rw [hX] at hx
    exact hx
  obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hout⟩ := h.exists_outCollar
  have hz : ∀ ε : ℝ, 0 < ε → (Manifold.halfLineMk 0).1 0 < ε := fun ε hε => by
    simpa [Manifold.halfLineMk] using hε
  refine ⟨0, ?_, ?_, ?_⟩
  · refine ⟨⟨fun x => ⟨j₁ x.1, hmem _⟩,
      (h.continuous_left.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl, ?_⟩
    · rintro x (⟨b, hb, hbx⟩ | ⟨b, hb, hbx⟩)
      · refine Or.inl (Or.inl ⟨b, hb, ?_⟩)
        show X.toBordismB.inEnd b = j₁ x.1
        rw [← hbx]
        exact (hin (Manifold.halfLineMk 0, b) (hz ε hε)).symm
      · refine Or.inr ⟨b, hb, ?_⟩
        show j₁ (M₁.toBordismB.outEnd b) = j₁ x.1
        rw [← hbx]
    · rw [map_zero, c₁]
  · refine ⟨⟨fun x => ⟨j₂ x.1, hmem _⟩,
      (h.continuous_right.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ => rfl, ?_⟩
    · rintro x (⟨b, hb, hbx⟩ | ⟨b, hb, hbx⟩)
      · refine Or.inr ⟨b, hb, ?_⟩
        show j₁ (M₁.toBordismB.outEnd b) = j₂ x.1
        rw [← hbx]
        exact (h.eq_iff _ _).2 ⟨b, rfl, rfl⟩
      · refine Or.inl (Or.inr ⟨b, hb, ?_⟩)
        show X.toBordismB.outEnd b = j₂ x.1
        rw [← hbx]
        exact (hout (Manifold.halfLineMk 0, b) (hz ε' hε')).symm
    · rw [map_zero, c₂]
  · refine ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, ?_⟩
    rw [map_zero, cX]

end DecoratedCobordism

section DisjointUnion

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The identity map identifies a collared bordism with itself. -/
theorem isBordismEquiv_refl {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    IsBordismEquiv W W (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞) :=
  ⟨Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Every connected component of a disjoint union of two bordisms meets the incoming end when
every component of each of the two bordisms does. -/
theorem _root_.BordismB.not_disjoint_connectedComponent_sum {m : ℕ}
    {M N M' N' : ClosedOrientedManifold m} {W : BordismB M N} {W' : BordismB M' N'}
    (h : ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (range W.inEnd))
    (h' : ∀ x : W'.carrier, ¬ Disjoint (connectedComponent x) (range W'.inEnd))
    (x : (W.sum W').carrier) :
    ¬ Disjoint (connectedComponent x) (range (W.sum W').inEnd) := by
  rcases x with a | a
  · obtain ⟨y, hy, b, hb⟩ := Set.not_disjoint_iff.1 (h a)
    refine Set.not_disjoint_iff.2 ⟨Sum.inl y, ?_, Sum.inl b, ?_⟩
    · exact (isPreconnected_connectedComponent.image _
        continuous_inl.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hy)
    · rw [← hb]
      rfl
  · obtain ⟨y, hy, b, hb⟩ := Set.not_disjoint_iff.1 (h' a)
    refine Set.not_disjoint_iff.2 ⟨Sum.inr y, ?_, Sum.inr b, ?_⟩
    · exact (isPreconnected_connectedComponent.image _
        continuous_inr.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hy)
    · rw [← hb]
      rfl

namespace DecoratedSurface

variable {S S' : DecoratedSurface r}

omit [NeZero r] in
/-- A disjoint union of two decorated surfaces without marked points has no marked point. -/
theorem sum_marks_eq_empty (h : S.marks = ∅) (h' : S'.marks = ∅) : (S.sum S').marks = ∅ := by
  show S.sumMarks S' = ∅
  rw [sumMarks, h, h', image_empty, image_empty, union_empty]

omit [NeZero r] in
/-- The class of a disjoint union of two decorated surfaces with the zero class is zero. -/
theorem sum_cohomologyClass_eq_zero (h : S.cohomologyClass = 0)
    (h' : S'.cohomologyClass = 0) : (S.sum S').cohomologyClass = 0 := by
  show S.sumClass S' = 0
  rw [sumClass, h, h', map_zero, map_zero, add_zero]

end DecoratedSurface

namespace DecoratedCobordism

variable {S₁ S₁' S₂ S₂' T T' : DecoratedSurface r} {M₁ : DecoratedCobordism S₁ S₁'}
  {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism T T'}

/-- Three graphs without figure: the figure of the third is the union of the images of the
figures of the first two, under any two maps. -/
theorem figure_eq_union_of_figure_eq_empty {f₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
    {f₂ : M₂.toBordismB.carrier → X.toBordismB.carrier} (h₁ : M₁.graph.figure = (∅, ∅))
    (h₂ : M₂.graph.figure = (∅, ∅)) (hX : X.graph.figure = (∅, ∅)) :
    X.graph.figure.1 = (M₁.graph.figure.map f₁).1 ∪ (M₂.graph.figure.map f₂).1 ∧
      X.graph.figure.2 = (M₁.graph.figure.map f₁).2 ∪ (M₂.graph.figure.map f₂).2 := by
  rw [h₁, h₂, hX]
  constructor
  · ext z
    simp [ManifoldFigure.map]
  · ext z
    simp [ManifoldFigure.map]

omit [NeZero r] in
/-- A base point of the ends of the first of two bordisms is a base point of the ends of their
disjoint union. -/
theorem inl_mem_basePoints_sum {W₁ : BordismB S₁.surface S₁'.surface}
    {W₂ : BordismB S₂.surface S₂'.surface} {x : W₁.carrier}
    (hx : x ∈ W₁.inEnd '' range S₁.base ∪ W₁.outEnd '' range S₁'.base) :
    (Sum.inl x : (W₁.sum W₂).carrier) ∈ (W₁.sum W₂).inEnd '' range (S₁.sum S₂).base ∪
      (W₁.sum W₂).outEnd '' range (S₁'.sum S₂').base := by
  rcases hx with ⟨b, ⟨i, rfl⟩, rfl⟩ | ⟨b, ⟨i, rfl⟩, rfl⟩
  · exact Or.inl ⟨Sum.inl (S₁.base i), ⟨Fin.castAdd _ i, S₁.sumBase_castAdd S₂ i⟩, rfl⟩
  · exact Or.inr ⟨Sum.inl (S₁'.base i), ⟨Fin.castAdd _ i, S₁'.sumBase_castAdd S₂' i⟩, rfl⟩

omit [NeZero r] in
/-- A base point of the ends of the second of two bordisms is a base point of the ends of their
disjoint union. -/
theorem inr_mem_basePoints_sum {W₁ : BordismB S₁.surface S₁'.surface}
    {W₂ : BordismB S₂.surface S₂'.surface} {x : W₂.carrier}
    (hx : x ∈ W₂.inEnd '' range S₂.base ∪ W₂.outEnd '' range S₂'.base) :
    (Sum.inr x : (W₁.sum W₂).carrier) ∈ (W₁.sum W₂).inEnd '' range (S₁.sum S₂).base ∪
      (W₁.sum W₂).outEnd '' range (S₁'.sum S₂').base := by
  rcases hx with ⟨b, ⟨i, rfl⟩, rfl⟩ | ⟨b, ⟨i, rfl⟩, rfl⟩
  · exact Or.inl ⟨Sum.inr (S₂.base i), ⟨Fin.natAdd _ i, S₁.sumBase_natAdd S₂ i⟩, rfl⟩
  · exact Or.inr ⟨Sum.inr (S₂'.base i), ⟨Fin.natAdd _ i, S₁'.sumBase_natAdd S₂' i⟩, rfl⟩

/-- Between two decorated cobordisms with the zero class, the second without points of a graph,
the class of the second pulls back to the class of the first along every continuous map which
carries base points to base points. -/
theorem isPullbackOn_of_support_eq_empty {f : M₁.toBordismB.carrier → X.toBordismB.carrier}
    (hf : Continuous f) (hX : X.graph.support = ∅)
    (hbase : ∀ x : ↥(M₁.graph.support)ᶜ, x ∈ M₁.graph.basePoints →
      f x.1 ∈ X.toBordismB.inEnd '' range T.base ∪ X.toBordismB.outEnd '' range T'.base)
    (c₁ : M₁.cohomologyClass = 0) (cX : X.cohomologyClass = 0) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      M₁.cohomologyClass X.cohomologyClass := by
  have hmem : ∀ x : X.toBordismB.carrier, x ∈ (X.graph.support)ᶜ := fun x hx => by
    rw [hX] at hx
    exact hx
  refine ⟨⟨fun x => ⟨f x.1, hmem _⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩,
    fun x hx => hbase x hx, fun _ => rfl, ?_⟩
  rw [cX, map_zero, c₁]

end DecoratedCobordism

end DisjointUnion

end CGP
