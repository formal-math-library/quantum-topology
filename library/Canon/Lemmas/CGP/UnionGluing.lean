/-
The graph of a disjoint union is the union of the images of the two graphs.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.DegreeShiftKernel
import Canon.Lemmas.CGP.EmptySumGluing
import Canon.Lemmas.CGP.GluingTarget
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.DegreeShiftGluing
import Canon.Lemmas.CGP.UnionGluing.Core
import Canon.Lemmas.CGP.ValueDisjointUnion
import Canon.Lemmas.CGP.VectorNonzero
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# Gluings of disjoint unions

Two gluings side by side are a gluing of the disjoint unions: the weights add up, as the Maslov
index is additive under direct sums.  So two gluings with nonzero values of `Z` give a nonzero
vector of the disjoint union, and this vector is fixed by every degree shift if each of the two
fillings has only one component of the surface at its end.

## Main results

* `CGP.DecoratedCobordism.IsGluing.disjointUnion`: the gluing of disjoint unions.
* `CGP.StateSpace.mk_ne_zero_of_isDisjointUnion`: a nonzero vector of a disjoint union.
* `CGP.DecoratedCobordism.IsDisjointUnion.degreeShift_eq_self`: a disjoint union of two fillings
  of connected surfaces is fixed by the degree shifts.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {S₁ S₁' S₂ S₂' : DecoratedSurface r} {M₁ : DecoratedCobordism S₁ S₁'}
  {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
  {ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    X.toBordismB.carrier}

/-- The graph of a disjoint union is the union of the images of the two graphs. -/
theorem support_eq_of_figure_eq
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    (hf₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (hf₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2) :
    X.graph.support = (ψ ∘ Sum.inl) '' M₁.graph.support ∪ (ψ ∘ Sum.inr) '' M₂.graph.support := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro x ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂] at hx
      rcases hx with ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩ | hx
      · refine Or.inl ⟨z.1, Or.inl (Or.inl ?_), rfl⟩
        rw [M₁.graph.iUnion_chart_image_support_eq]
        exact Or.inl ⟨z, hz, rfl⟩
      · refine Or.inr ⟨z.1, Or.inl (Or.inl ?_), rfl⟩
        rw [M₂.graph.iUnion_chart_image_support_eq]
        exact Or.inl ⟨z, hz, rfl⟩
      · obtain ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hx
        · refine Or.inl ⟨_, Or.inl (Or.inl ?_), rfl⟩
          rw [M₁.graph.iUnion_chart_image_support_eq]
          exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
        · refine Or.inr ⟨_, Or.inl (Or.inl ?_), rfl⟩
          rw [M₂.graph.iUnion_chart_image_support_eq]
          exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
    · rcases y with y | y
      · exact Or.inl ⟨_, Or.inl (Or.inr ⟨y, (S₁.inl_mem_pt_sumMarks S₂ y).1 hy, rfl⟩),
          hψ.apply_inEnd (Sum.inl y)⟩
      · exact Or.inr ⟨_, Or.inl (Or.inr ⟨y, (S₁.inr_mem_pt_sumMarks S₂ y).1 hy, rfl⟩),
          hψ.apply_inEnd (Sum.inr y)⟩
    · rcases y with y | y
      · exact Or.inl ⟨_, Or.inr ⟨y, (S₁'.inl_mem_pt_sumMarks S₂' y).1 hy, rfl⟩,
          hψ.apply_outEnd (Sum.inl y)⟩
      · exact Or.inr ⟨_, Or.inr ⟨y, (S₁'.inr_mem_pt_sumMarks S₂' y).1 hy, rfl⟩,
          hψ.apply_outEnd (Sum.inr y)⟩
  · rintro _ ⟨x, (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₁.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inl ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inl y, (S₁.inl_mem_pt_sumMarks S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inl y)).symm⟩)
    · exact Or.inr ⟨Sum.inl y, (S₁'.inl_mem_pt_sumMarks S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inl y)).symm⟩
  · rintro _ ⟨x, (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, rfl⟩
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₂.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inr ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inr y, (S₁.inr_mem_pt_sumMarks S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inr y)).symm⟩)
    · exact Or.inr ⟨Sum.inr y, (S₁'.inr_mem_pt_sumMarks S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inr y)).symm⟩

/-- A point of a piece which is a base point of a disjoint union is a base point of the piece. -/
theorem mem_basePoints_of_inl_mem
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    {u : ↥(M₁.graph.support)ᶜ} {v : ↥(X.graph.support)ᶜ}
    (huv : (v : X.toBordismB.carrier) = ψ (Sum.inl u.1)) (hv : v ∈ X.graph.basePoints) :
    u ∈ M₁.graph.basePoints := by
  rcases hv with ⟨y | y, hy, he⟩ | ⟨y | y, hy, he⟩
  · exact Or.inl ⟨y, (S₁.inl_mem_range_sumBase S₂ y).1 hy,
      Sum.inl_injective (ψ.injective ((hψ.apply_inEnd (Sum.inl y)).trans (he.trans huv)))⟩
  · exact (Sum.inr_ne_inl
      (ψ.injective ((hψ.apply_inEnd (Sum.inr y)).trans (he.trans huv)))).elim
  · exact Or.inr ⟨y, (S₁'.inl_mem_range_sumBase S₂' y).1 hy,
      Sum.inl_injective (ψ.injective ((hψ.apply_outEnd (Sum.inl y)).trans (he.trans huv)))⟩
  · exact (Sum.inr_ne_inl
      (ψ.injective ((hψ.apply_outEnd (Sum.inr y)).trans (he.trans huv)))).elim

/-- A point of a piece which is a base point of a disjoint union is a base point of the piece. -/
theorem mem_basePoints_of_inr_mem
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    {u : ↥(M₂.graph.support)ᶜ} {v : ↥(X.graph.support)ᶜ}
    (huv : (v : X.toBordismB.carrier) = ψ (Sum.inr u.1)) (hv : v ∈ X.graph.basePoints) :
    u ∈ M₂.graph.basePoints := by
  rcases hv with ⟨y | y, hy, he⟩ | ⟨y | y, hy, he⟩
  · exact (Sum.inl_ne_inr
      (ψ.injective ((hψ.apply_inEnd (Sum.inl y)).trans (he.trans huv)))).elim
  · exact Or.inl ⟨y, (S₁.inr_mem_range_sumBase S₂ y).1 hy,
      Sum.inr_injective (ψ.injective ((hψ.apply_inEnd (Sum.inr y)).trans (he.trans huv)))⟩
  · exact (Sum.inl_ne_inr
      (ψ.injective ((hψ.apply_outEnd (Sum.inl y)).trans (he.trans huv)))).elim
  · exact Or.inr ⟨y, (S₁'.inr_mem_range_sumBase S₂' y).1 hy,
      Sum.inr_injective (ψ.injective ((hψ.apply_outEnd (Sum.inr y)).trans (he.trans huv)))⟩

/-- The inclusions of the complements of the two graphs into the complement of the graph of a
disjoint union are embeddings onto open and closed subsets. -/
theorem exists_complement_inclusions
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    (hf₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (hf₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2) :
    ∃ (A : C(↥(M₁.graph.support)ᶜ, ↥(X.graph.support)ᶜ))
      (B : C(↥(M₂.graph.support)ᶜ, ↥(X.graph.support)ᶜ)),
      (∀ x, (A x : X.toBordismB.carrier) = ψ (Sum.inl x.1)) ∧
      (∀ x, (B x : X.toBordismB.carrier) = ψ (Sum.inr x.1)) ∧
      Topology.IsEmbedding A ∧ Topology.IsEmbedding B ∧
      IsClopen (range A) ∧ IsClopen (range B) := by
  have hs := support_eq_of_figure_eq hψ hf₁ hf₂
  have hl : ∀ x : ↥(M₁.graph.support)ᶜ, ψ (Sum.inl x.1) ∈ (X.graph.support)ᶜ := by
    intro x hx
    rw [hs] at hx
    rcases hx with ⟨w, hw, he⟩ | ⟨w, -, he⟩
    · exact x.2 (Sum.inl_injective (ψ.injective he) ▸ hw)
    · exact Sum.inr_ne_inl (ψ.injective he)
  have hr : ∀ x : ↥(M₂.graph.support)ᶜ, ψ (Sum.inr x.1) ∈ (X.graph.support)ᶜ := by
    intro x hx
    rw [hs] at hx
    rcases hx with ⟨w, -, he⟩ | ⟨w, hw, he⟩
    · exact Sum.inl_ne_inr (ψ.injective he)
    · exact x.2 (Sum.inr_injective (ψ.injective he) ▸ hw)
  let A : C(↥(M₁.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    ⟨fun x => ⟨ψ (Sum.inl x.1), hl x⟩,
      (ψ.continuous.comp (continuous_inl.comp continuous_subtype_val)).subtype_mk _⟩
  let B : C(↥(M₂.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    ⟨fun x => ⟨ψ (Sum.inr x.1), hr x⟩,
      (ψ.continuous.comp (continuous_inr.comp continuous_subtype_val)).subtype_mk _⟩
  have hA : range A = Subtype.val ⁻¹' (ψ '' range Sum.inl) := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, ⟨w.1, rfl⟩, rfl⟩) ?_
    rintro u ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨⟨w, fun h => u.2 (hs.superset (Or.inl ⟨w, h, hw⟩))⟩, Subtype.ext hw⟩
  have hB : range B = Subtype.val ⁻¹' (ψ '' range Sum.inr) := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, ⟨w.1, rfl⟩, rfl⟩) ?_
    rintro u ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨⟨w, fun h => u.2 (hs.superset (Or.inr ⟨w, h, hw⟩))⟩, Subtype.ext hw⟩
  refine ⟨A, B, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · refine Topology.IsEmbedding.of_comp A.continuous continuous_subtype_val ?_
    exact (ψ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inl).comp
      Topology.IsEmbedding.subtypeVal
  · refine Topology.IsEmbedding.of_comp B.continuous continuous_subtype_val ?_
    exact (ψ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inr).comp
      Topology.IsEmbedding.subtypeVal
  · rw [hA]
    exact ⟨(ψ.toHomeomorph.isClosedMap _ isClosed_range_inl).preimage continuous_subtype_val,
      (ψ.toHomeomorph.isOpenMap _ isOpen_range_inl).preimage continuous_subtype_val⟩
  · rw [hB]
    exact ⟨(ψ.toHomeomorph.isClosedMap _ isClosed_range_inr).preimage continuous_subtype_val,
      (ψ.toHomeomorph.isOpenMap _ isOpen_range_inr).preimage continuous_subtype_val⟩

end DecoratedCobordism

namespace DecoratedCobordism

variable {R₁ R₂ S₁ S₂ T₁ T₂ : DecoratedSurface r}

omit [NeZero r] in
/-- The first real cohomology of a disjoint union of two surfaces without first real cohomology
is zero. -/
theorem subsingleton_singularCohomology_sum_of_subsingleton (F G : DecoratedSurface r)
    [Subsingleton (singularCohomologyB ℝ F.surface.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ G.surface.carrier ℝ 1)] :
    Subsingleton (singularCohomologyB ℝ (F.sum G).surface.carrier ℝ 1) :=
  (bijective_prod_map_sumInl_map_sumInr F.surface G.surface).1.subsingleton

set_option maxHeartbeats 1600000 in
/-- **Gluings side by side**: the gluings `X₁` of `M₁` and `N₁` and `X₂` of `M₂` and `N₂` give a
gluing of a disjoint union of `M₁` and `M₂` with one of `N₁` and `N₂`, namely every disjoint union
of `X₁` and `X₂`, whatever the genus of the surfaces. -/
theorem IsGluing.disjointUnion
    {M₁ : DecoratedCobordism R₁ S₁} {N₁ : DecoratedCobordism S₁ T₁}
    {X₁ : DecoratedCobordism R₁ T₁} {M₂ : DecoratedCobordism R₂ S₂}
    {N₂ : DecoratedCobordism S₂ T₂} {X₂ : DecoratedCobordism R₂ T₂}
    (h₁ : M₁.IsGluing N₁ X₁) (h₂ : M₂.IsGluing N₂ X₂)
    {Y : DecoratedCobordism (R₁.sum R₂) (S₁.sum S₂)}
    {Y' : DecoratedCobordism (S₁.sum S₂) (T₁.sum T₂)}
    {Z : DecoratedCobordism (R₁.sum R₂) (T₁.sum T₂)} (hY : M₁.IsDisjointUnion M₂ Y)
    (hY' : N₁.IsDisjointUnion N₂ Y') (hZ : X₁.IsDisjointUnion X₂ Z) : Y.IsGluing Y' Z := by
  obtain ⟨i₁, i₂, hi, hs₁, hfa₁, hfb₁,
    ⟨c₁, ⟨κ₁, hκ₁, hκv₁, hκc₁⟩, ⟨μ₁, hμ₁, hμv₁, hμc₁⟩, ⟨ν₁, hν₁, hνv₁, hνc₁⟩⟩, β₁, hβ₁, hw₁⟩ := h₁
  obtain ⟨k₁, k₂, hk, hs₂, hfa₂, hfb₂,
    ⟨c₂, ⟨κ₂, hκ₂, hκv₂, hκc₂⟩, ⟨μ₂, hμ₂, hμv₂, hμc₂⟩, ⟨ν₂, hν₂, hνv₂, hνc₂⟩⟩, β₂, hβ₂, hw₂⟩ := h₂
  obtain ⟨ψ, hψ, hp₁, hp₂, ⟨a₁, ha₁, hav₁, hac₁⟩, ⟨b₁, hb₁, hbv₁, hbc₁⟩, hwY⟩ := hY
  obtain ⟨φ, hφ, hq₁, hq₂, ⟨a₂, ha₂, hav₂, hac₂⟩, ⟨b₂, hb₂, hbv₂, hbc₂⟩, hwY'⟩ := hY'
  obtain ⟨χ, hχ, hr₁, hr₂, ⟨a₀, ha₀, hav₀, hac₀⟩, ⟨b₀, hb₀, hbv₀, hbc₀⟩, hwZ⟩ := hZ
  have hJ := (((hi.sum hk).congr_target hχ).congr_left hψ.symm).congr_right hφ.symm
  let J₁ : Y.toBordismB.carrier → Z.toBordismB.carrier := (χ ∘ Sum.map i₁ k₁) ∘ ψ.symm
  let J₂ : Y'.toBordismB.carrier → Z.toBordismB.carrier := (χ ∘ Sum.map i₂ k₂) ∘ φ.symm
  have el₁ : ∀ x, J₁ (ψ (Sum.inl x)) = χ (Sum.inl (i₁ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₁ k₁) (ψ.symm_apply_apply _)
  have er₁ : ∀ x, J₁ (ψ (Sum.inr x)) = χ (Sum.inr (k₁ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₁ k₁) (ψ.symm_apply_apply _)
  have el₂ : ∀ x, J₂ (φ (Sum.inl x)) = χ (Sum.inl (i₂ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₂ k₂) (φ.symm_apply_apply _)
  have er₂ : ∀ x, J₂ (φ (Sum.inr x)) = χ (Sum.inr (k₂ x)) := fun x =>
    congrArg (χ ∘ Sum.map i₂ k₂) (φ.symm_apply_apply _)
  have hout : ∀ y, J₁ (Y.toBordismB.outEnd (Sum.inl y)) =
      χ (Sum.inl (i₁ (M₁.toBordismB.outEnd y))) := fun y =>
    (congrArg J₁ (hψ.apply_outEnd (Sum.inl y)).symm).trans (el₁ _)
  have hout' : ∀ y, J₁ (Y.toBordismB.outEnd (Sum.inr y)) =
      χ (Sum.inr (k₁ (M₂.toBordismB.outEnd y))) := fun y =>
    (congrArg J₁ (hψ.apply_outEnd (Sum.inr y)).symm).trans (er₁ _)
  -- the figures of the two pieces in the glued bordism
  have hseam : ∀ w, χ (Sum.inl w) ∈ range (J₁ ∘ Y.toBordismB.outEnd) ↔
      w ∈ range (i₁ ∘ M₁.toBordismB.outEnd) := by
    intro w
    constructor
    · rintro ⟨y | y, he⟩
      · exact ⟨y, Sum.inl_injective (χ.injective ((hout y).symm.trans he))⟩
      · exact (Sum.inr_ne_inl (χ.injective ((hout' y).symm.trans he))).elim
    · rintro ⟨y, rfl⟩
      exact ⟨Sum.inl y, hout y⟩
  have hseam' : ∀ w, χ (Sum.inr w) ∈ range (J₁ ∘ Y.toBordismB.outEnd) ↔
      w ∈ range (k₁ ∘ M₂.toBordismB.outEnd) := by
    intro w
    constructor
    · rintro ⟨y | y, he⟩
      · exact (Sum.inl_ne_inr (χ.injective ((hout y).symm.trans he))).elim
      · exact ⟨y, Sum.inr_injective (χ.injective ((hout' y).symm.trans he))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Sum.inr y, hout' y⟩
  have hχl : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (χ ∘ Sum.inl) w := fun w =>
    (Manifold.mdifferentiableAt_comp_inl χ _).2 (χ.mdifferentiable (by simp) _)
  have hχr : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (χ ∘ Sum.inr) w := fun w =>
    (Manifold.mdifferentiableAt_comp_inr χ _).2 (χ.mdifferentiable (by simp) _)
  have hJl : ∀ z : Σ x : Y.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r, z ∈ Y.graph.figure.1 →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J₁ z.1 := fun z hz =>
    (hJ.isLocalDiffeomorphAt_left _
      (Y.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)
  have hJr : ∀ z : Σ x : Y'.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r, z ∈ Y'.graph.figure.1 →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J₂ z.1 := fun z hz =>
    (hJ.isLocalDiffeomorphAt_right _
      (Y'.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)
  have e₁ : (M₁.graph.figure.map (ψ ∘ Sum.inl)).map J₁ =
      (M₁.graph.figure.map i₁).map (χ ∘ Sum.inl) :=
    (ManifoldFigure.map_map (ψ ∘ Sum.inl) J₁ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z hz => hJl _ (hp₁.superset (Or.inl ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => M₁.graph.figure.map j) (funext el₁)).trans
        (ManifoldFigure.map_map i₁ (χ ∘ Sum.inl) _ (fun z hz => (hi.isLocalDiffeomorphAt_left _
          (M₁.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
          fun z _ => hχl _).symm)
  have e₂ : (M₂.graph.figure.map (ψ ∘ Sum.inr)).map J₁ =
      (M₂.graph.figure.map k₁).map (χ ∘ Sum.inr) :=
    (ManifoldFigure.map_map (ψ ∘ Sum.inr) J₁ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
      fun z hz => hJl _ (hp₁.superset (Or.inr ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => M₂.graph.figure.map j) (funext er₁)).trans
        (ManifoldFigure.map_map k₁ (χ ∘ Sum.inr) _ (fun z hz => (hk.isLocalDiffeomorphAt_left _
          (M₂.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp))
          fun z _ => hχr _).symm)
  have e₃ : (N₁.graph.figure.map (φ ∘ Sum.inl)).map J₂ =
      (N₁.graph.figure.map i₂).map (χ ∘ Sum.inl) :=
    (ManifoldFigure.map_map (φ ∘ Sum.inl) J₂ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inl φ _).2 (φ.mdifferentiable (by simp) _))
      fun z hz => hJr _ (hq₁.superset (Or.inl ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => N₁.graph.figure.map j) (funext el₂)).trans
        (ManifoldFigure.map_map i₂ (χ ∘ Sum.inl) _ (fun z hz => (hi.isLocalDiffeomorphAt_right _
          (N₁.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
          fun z _ => hχl _).symm)
  have e₄ : (N₂.graph.figure.map (φ ∘ Sum.inr)).map J₂ =
      (N₂.graph.figure.map k₂).map (χ ∘ Sum.inr) :=
    (ManifoldFigure.map_map (φ ∘ Sum.inr) J₂ _
      (fun z _ => (Manifold.mdifferentiableAt_comp_inr φ _).2 (φ.mdifferentiable (by simp) _))
      fun z hz => hJr _ (hq₁.superset (Or.inr ⟨z, hz, rfl⟩))).trans
      ((congrArg (fun j => N₂.graph.figure.map j) (funext er₂)).trans
        (ManifoldFigure.map_map k₂ (χ ∘ Sum.inr) _ (fun z hz => (hk.isLocalDiffeomorphAt_right _
          (N₂.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp))
          fun z _ => hχr _).symm)
  -- the complements and the class
  obtain ⟨A, B, hAv, hBv, hA, hB, hAc, hBc⟩ := exists_complement_inclusions hχ hr₁ hr₂
  let T : Set ↥(Z.graph.support)ᶜ :=
    Z.graph.basePoints ∪ Subtype.val ⁻¹' ((J₁ ∘ Y.toBordismB.outEnd) '' range (S₁.sum S₂).base)
  have hAT : A ⁻¹' T ⊆ X₁.graph.basePoints ∪
      Subtype.val ⁻¹' ((i₁ ∘ M₁.toBordismB.outEnd) '' range S₁.base) := by
    rintro w (hw | ⟨y | y, hy, he⟩)
    · exact Or.inl (mem_basePoints_of_inl_mem hχ (hAv w) hw)
    · exact Or.inr ⟨y, (S₁.inl_mem_range_sumBase S₂ y).1 hy,
        Sum.inl_injective (χ.injective ((hout y).symm.trans (he.trans (hAv w))))⟩
    · exact (Sum.inr_ne_inl (χ.injective ((hout' y).symm.trans (he.trans (hAv w))))).elim
  have hBT : B ⁻¹' T ⊆ X₂.graph.basePoints ∪
      Subtype.val ⁻¹' ((k₁ ∘ M₂.toBordismB.outEnd) '' range S₂.base) := by
    rintro w (hw | ⟨y | y, hy, he⟩)
    · exact Or.inl (mem_basePoints_of_inr_mem hχ (hBv w) hw)
    · exact (Sum.inl_ne_inr (χ.injective ((hout y).symm.trans (he.trans (hBv w))))).elim
    · exact Or.inr ⟨y, (S₁.inr_mem_range_sumBase S₂ y).1 hy,
        Sum.inr_injective (χ.injective ((hout' y).symm.trans (he.trans (hBv w))))⟩
  have hTA : MapsTo A (X₁.graph.basePoints ∪
      Subtype.val ⁻¹' ((i₁ ∘ M₁.toBordismB.outEnd) '' range S₁.base)) T := by
    rintro w ((⟨y, hy, he⟩ | ⟨y, hy, he⟩) | ⟨y, hy, he⟩)
    · exact Or.inl (Or.inl ⟨Sum.inl y, (R₁.inl_mem_range_sumBase R₂ y).2 hy,
        ((hχ.apply_inEnd (Sum.inl y)).symm.trans
          (congrArg (χ ∘ Sum.inl) he)).trans (hAv w).symm⟩)
    · exact Or.inl (Or.inr ⟨Sum.inl y, (T₁.inl_mem_range_sumBase T₂ y).2 hy,
        ((hχ.apply_outEnd (Sum.inl y)).symm.trans
          (congrArg (χ ∘ Sum.inl) he)).trans (hAv w).symm⟩)
    · exact Or.inr ⟨Sum.inl y, (S₁.inl_mem_range_sumBase S₂ y).2 hy,
        ((hout y).trans (congrArg (χ ∘ Sum.inl) he)).trans (hAv w).symm⟩
  have hTB : MapsTo B (X₂.graph.basePoints ∪
      Subtype.val ⁻¹' ((k₁ ∘ M₂.toBordismB.outEnd) '' range S₂.base)) T := by
    rintro w ((⟨y, hy, he⟩ | ⟨y, hy, he⟩) | ⟨y, hy, he⟩)
    · exact Or.inl (Or.inl ⟨Sum.inr y, (R₁.inr_mem_range_sumBase R₂ y).2 hy,
        ((hχ.apply_inEnd (Sum.inr y)).symm.trans
          (congrArg (χ ∘ Sum.inr) he)).trans (hBv w).symm⟩)
    · exact Or.inl (Or.inr ⟨Sum.inr y, (T₁.inr_mem_range_sumBase T₂ y).2 hy,
        ((hχ.apply_outEnd (Sum.inr y)).symm.trans
          (congrArg (χ ∘ Sum.inr) he)).trans (hBv w).symm⟩)
    · exact Or.inr ⟨Sum.inr y, (S₁.inr_mem_range_sumBase S₂ y).2 hy,
        ((hout' y).trans (congrArg (χ ∘ Sum.inr) he)).trans (hBv w).symm⟩
  let c : relativeCohomology ℤ ↥(Z.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T 1 :=
    relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 A hA hAc hAT c₁ +
      relativeCohomology.extend ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B hB hBc hBT c₂
  have hAB : ∀ v w, A v ≠ B w := fun v w h => Sum.inl_ne_inr (χ.injective
    ((hAv v).symm.trans ((congrArg Subtype.val h).trans (hBv w))))
  have hcA : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 A hTA c = c₁ := by
    simp only [c]
    rw [map_add, relativeCohomology.map_extend_self 1,
      relativeCohomology.map_extend_of_forall_notMem 1, add_zero]
    exact fun v ⟨w, hw⟩ => hAB v w hw.symm
  have hcB : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B hTB c = c₂ := by
    simp only [c]
    rw [map_add, relativeCohomology.map_extend_self 1,
      relativeCohomology.map_extend_of_forall_notMem 1, zero_add]
    exact fun v ⟨w, hw⟩ => hAB w v hw
  have hsY := support_eq_of_figure_eq hψ hp₁ hp₂
  have hsY' := support_eq_of_figure_eq hφ hq₁ hq₂
  have hsZ := support_eq_of_figure_eq hχ hr₁ hr₂
  have hcl : ∀ w : ↥(Y.graph.support)ᶜ, J₁ w.1 ∈ (Z.graph.support)ᶜ := by
    rintro ⟨w, hw⟩
    obtain ⟨x | x, rfl⟩ := ψ.surjective w
    · have hx : x ∈ (M₁.graph.support)ᶜ := fun h => hw (hsY.superset (Or.inl ⟨x, h, rfl⟩))
      have := (A (κ₁ ⟨x, hx⟩)).2
      rwa [hAv, hκv₁, ← el₁] at this
    · have hx : x ∈ (M₂.graph.support)ᶜ := fun h => hw (hsY.superset (Or.inr ⟨x, h, rfl⟩))
      have := (B (κ₂ ⟨x, hx⟩)).2
      rwa [hBv, hκv₂, ← er₁] at this
  have hcl' : ∀ w : ↥(Y'.graph.support)ᶜ, J₂ w.1 ∈ (Z.graph.support)ᶜ := by
    rintro ⟨w, hw⟩
    obtain ⟨x | x, rfl⟩ := φ.surjective w
    · have hx : x ∈ (N₁.graph.support)ᶜ := fun h => hw (hsY'.superset (Or.inl ⟨x, h, rfl⟩))
      have := (A (μ₁ ⟨x, hx⟩)).2
      rwa [hAv, hμv₁, ← el₂] at this
    · have hx : x ∈ (N₂.graph.support)ᶜ := fun h => hw (hsY'.superset (Or.inr ⟨x, h, rfl⟩))
      have := (B (μ₂ ⟨x, hx⟩)).2
      rwa [hBv, hμv₂, ← er₂] at this
  let ι₁ : C(↥(Y.graph.support)ᶜ, ↥(Z.graph.support)ᶜ) :=
    ⟨fun w => ⟨J₁ w.1, hcl w⟩, (hJ.continuous_left.comp continuous_subtype_val).subtype_mk _⟩
  let ι₂ : C(↥(Y'.graph.support)ᶜ, ↥(Z.graph.support)ᶜ) :=
    ⟨fun w => ⟨J₂ w.1, hcl' w⟩, (hJ.continuous_right.comp continuous_subtype_val).subtype_mk _⟩
  have hι₁ : MapsTo ι₁ Y.graph.basePoints T := by
    rintro w (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · exact Or.inl (Or.inl ⟨y, hy, (hJ.apply_inEnd y).symm.trans (congrArg J₁ he)⟩)
    · exact Or.inr ⟨y, hy, congrArg J₁ he⟩
  have hι₂ : MapsTo ι₂ Y'.graph.basePoints T := by
    rintro w (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · refine Or.inr ⟨y, hy, ?_⟩
      show J₁ (Y.toBordismB.outEnd y) = J₂ w.1
      rw [← he]
      exact (hJ.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨y, hy, (hJ.apply_outEnd y).symm.trans (congrArg J₂ he)⟩)
  have hid : MapsTo (ContinuousMap.id ↥(Z.graph.support)ᶜ) Z.graph.basePoints T :=
    fun _ hw => Or.inl hw
  have hm1 : MapsTo (A.comp κ₁) M₁.graph.basePoints T := hTA.comp hκ₁
  have hm2 : MapsTo (B.comp κ₂) M₂.graph.basePoints T := hTB.comp hκ₂
  have hm3 : MapsTo (A.comp μ₁) N₁.graph.basePoints T := hTA.comp hμ₁
  have hm4 : MapsTo (B.comp μ₂) N₂.graph.basePoints T := hTB.comp hμ₂
  have hm5 : MapsTo (A.comp ν₁) X₁.graph.basePoints T := hTA.comp hν₁
  have hm6 : MapsTo (B.comp ν₂) X₂.graph.basePoints T := hTB.comp hν₂
  have hm7 : MapsTo ((ContinuousMap.id ↥(Z.graph.support)ᶜ).comp a₀) X₁.graph.basePoints T :=
    hid.comp ha₀
  have hm8 : MapsTo ((ContinuousMap.id ↥(Z.graph.support)ᶜ).comp b₀) X₂.graph.basePoints T :=
    hid.comp hb₀
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₁.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₂.surface.carrier
  refine ⟨J₁, J₂, hJ, ?_, ?_, ?_,
    ⟨c, ⟨ι₁, hι₁, fun _ => rfl, ?_⟩, ⟨ι₂, hι₂, fun _ => rfl, ?_⟩,
      ⟨ContinuousMap.id _, hid, fun _ => rfl, ?_⟩⟩, _, hβ₁.sumForm hβ₂, ?_⟩
  · rw [hsY, hsY', hsZ, hs₁, hs₂, image_union, image_union, image_union, image_union]
    simp only [image_image]
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    exact congrArg₂ (· ∪ ·)
      (congrArg₂ (· ∪ ·) (image_congr fun x _ => (el₁ x).symm) (image_congr fun x _ => (el₂ x).symm))
      (congrArg₂ (· ∪ ·) (image_congr fun x _ => (er₁ x).symm) (image_congr fun x _ => (er₂ x).symm))
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (show ((M₁.graph.figure.map i₁).map (χ ∘ Sum.inl)).1 ∪
          ((M₂.graph.figure.map k₁).map (χ ∘ Sum.inr)).1 = (Y.graph.figure.map J₁).1 by
        rw [← e₁, ← e₂]
        exact ((congrArg (image _) hp₁).trans (image_union _ _ _)).symm)
      (show ((N₁.graph.figure.map i₂).map (χ ∘ Sum.inl)).1 ∪
          ((N₂.graph.figure.map k₂).map (χ ∘ Sum.inr)).1 = (Y'.graph.figure.map J₂).1 by
        rw [← e₃, ← e₄]
        exact ((congrArg (image _) hq₁).trans (image_union _ _ _)).symm))
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      ((congrArg (image _) hfa₁).trans (image_union _ _ _))
      ((congrArg (image _) hfa₂).trans (image_union _ _ _)))
    rw [hr₁]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hz⟩
      · exact Or.inl ⟨w, ⟨hw, fun h => hz ((hseam _).2 h)⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw, fun h => hz ((hseam' _).2 h)⟩, rfl⟩
    · rintro (⟨w, ⟨hw, hz⟩, rfl⟩ | ⟨w, ⟨hw, hz⟩, rfl⟩)
      · exact ⟨Or.inl ⟨w, hw, rfl⟩, fun h => hz ((hseam _).1 h)⟩
      · exact ⟨Or.inr ⟨w, hw, rfl⟩, fun h => hz ((hseam' _).1 h)⟩
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (show ((M₁.graph.figure.map i₁).map (χ ∘ Sum.inl)).2 ∪
          ((M₂.graph.figure.map k₁).map (χ ∘ Sum.inr)).2 = (Y.graph.figure.map J₁).2 by
        rw [← e₁, ← e₂]
        exact ((congrArg (image _) hp₂).trans (image_union _ _ _)).symm)
      (show ((N₁.graph.figure.map i₂).map (χ ∘ Sum.inl)).2 ∪
          ((N₂.graph.figure.map k₂).map (χ ∘ Sum.inr)).2 = (Y'.graph.figure.map J₂).2 by
        rw [← e₃, ← e₄]
        exact ((congrArg (image _) hq₂).trans (image_union _ _ _)).symm))
    refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    rw [hr₂]
    exact congrArg₂ (· ∪ ·) ((congrArg (image _) hfb₁).trans (image_union _ _ _))
      ((congrArg (image _) hfb₂).trans (image_union _ _ _))
  · refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hψ hp₁ hp₂ hav₁ hbv₁ ha₁ hb₁ _ ?_ ?_)
    · rw [map_sub, sub_eq_zero, hac₁,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁ a₁ hι₁ ha₁ _
          (hι₁.comp ha₁),
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm1
          (show ι₁.comp a₁ = A.comp κ₁ from ContinuousMap.ext fun x => Subtype.ext <| by
            show J₁ (a₁ x : Y.toBordismB.carrier) = A (κ₁ x)
            rw [hav₁, hAv, hκv₁]
            exact el₁ x.1),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 A κ₁ hTA hκ₁ _
          hm1, hcA, hκc₁]
    · rw [map_sub, sub_eq_zero, hbc₁,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁ b₁ hι₁ hb₁ _
          (hι₁.comp hb₁),
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm2
          (show ι₁.comp b₁ = B.comp κ₂ from ContinuousMap.ext fun x => Subtype.ext <| by
            show J₁ (b₁ x : Y.toBordismB.carrier) = B (κ₂ x)
            rw [hbv₁, hBv, hκv₂]
            exact er₁ x.1),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B κ₂ hTB hκ₂ _
          hm2, hcB, hκc₂]
  · refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hφ hq₁ hq₂ hav₂ hbv₂ ha₂ hb₂ _ ?_ ?_)
    · rw [map_sub, sub_eq_zero, hac₂,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ a₂ hι₂ ha₂ _
          (hι₂.comp ha₂),
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm3
          (show ι₂.comp a₂ = A.comp μ₁ from ContinuousMap.ext fun x => Subtype.ext <| by
            show J₂ (a₂ x : Y'.toBordismB.carrier) = A (μ₁ x)
            rw [hav₂, hAv, hμv₁]
            exact el₂ x.1),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 A μ₁ hTA hμ₁ _
          hm3, hcA, hμc₁]
    · rw [map_sub, sub_eq_zero, hbc₂,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ b₂ hι₂ hb₂ _
          (hι₂.comp hb₂),
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm4
          (show ι₂.comp b₂ = B.comp μ₂ from ContinuousMap.ext fun x => Subtype.ext <| by
            show J₂ (b₂ x : Y'.toBordismB.carrier) = B (μ₂ x)
            rw [hbv₂, hBv, hμv₂]
            exact er₂ x.1),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B μ₂ hTB hμ₂ _
          hm4, hcB, hμc₂]
  · refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hχ hr₁ hr₂ hav₀ hbv₀ ha₀ hb₀ _ ?_ ?_)
    · rw [map_sub, sub_eq_zero, hac₀,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          (ContinuousMap.id _) a₀ hid ha₀ _ hm7,
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm5
          (show (ContinuousMap.id _).comp a₀ = A.comp ν₁ from
            ContinuousMap.ext fun x => Subtype.ext <| by
              show (a₀ x : Z.toBordismB.carrier) = A (ν₁ x)
              rw [hav₀, hAv, hνv₁]
              rfl),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 A ν₁ hTA hν₁ _
          hm5, hcA, hνc₁]
    · rw [map_sub, sub_eq_zero, hbc₀,
        relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          (ContinuousMap.id _) b₀ hid hb₀ _ hm8,
        relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hm6
          (show (ContinuousMap.id _).comp b₀ = B.comp ν₂ from
            ContinuousMap.ext fun x => Subtype.ext <| by
              show (b₀ x : Z.toBordismB.carrier) = B (ν₂ x)
              rw [hbv₀, hBv, hνv₂]
              rfl),
        ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B ν₂ hTB hν₂ _
          hm6, hcB, hνc₂]
  · have hp : Y.toBordismB.pushLagrangian (R₁.sum R₂).lagrangian =
        sumLagrangian (M₁.toBordismB.pushLagrangian R₁.lagrangian)
          (M₂.toBordismB.pushLagrangian R₂.lagrangian) :=
      (hψ.pushLagrangian_eq _).symm.trans (map_comap_map_inEnd_sum _ _ _ _)
    have hq : Y'.toBordismB.pullLagrangian (T₁.sum T₂).lagrangian =
        sumLagrangian (N₁.toBordismB.pullLagrangian T₁.lagrangian)
          (N₂.toBordismB.pullLagrangian T₂.lagrangian) :=
      (hφ.pullLagrangian_eq _).symm.trans (map_comap_map_outEnd_sum _ _ _ _)
    rw [hp, hq]
    refine Eq.trans ?_ (congrArg _ (maslovIndex_sumForm_sumLagrangian β₁ β₂ _ _ _ _ _ _).symm)
    rw [hwZ, hw₁, hw₂, hwY, hwY']
    ring

end DecoratedCobordism

namespace StateSpace

variable {E₁ E₂ S₁ S₂ F₁ F₂ : DecoratedSurface r} [IsEmpty E₁.surface.carrier]
  [IsEmpty E₂.surface.carrier] [IsEmpty F₁.surface.carrier] [IsEmpty F₂.surface.carrier]

/-- **A nonzero vector of a disjoint union.**  Two gluings with nonzero values of `Z` give a
nonzero vector of the disjoint union of the two first pieces. -/
theorem mk_ne_zero_of_isDisjointUnion
    {M₁ : DecoratedCobordism E₁ S₁} {N₁ : DecoratedCobordism S₁ F₁}
    {X₁ : DecoratedCobordism E₁ F₁} {M₂ : DecoratedCobordism E₂ S₂}
    {N₂ : DecoratedCobordism S₂ F₂} {X₂ : DecoratedCobordism E₂ F₂} (h₁ : M₁.IsGluing N₁ X₁)
    (h₂ : M₂.IsGluing N₂ X₂) {v₁ v₂ : ℂ} (hv₁ : X₁.IsValue v₁) (hv₂ : X₂.IsValue v₂)
    (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0) {Y : DecoratedCobordism (E₁.sum E₂) (S₁.sum S₂)}
    (hY : M₁.IsDisjointUnion M₂ Y) : StateSpace.of Y ≠ 0 := by
  obtain ⟨Y', hY'⟩ := N₁.exists_isDisjointUnion N₂
  obtain ⟨Z, hZ⟩ := X₁.exists_isDisjointUnion X₂
  exact mk_ne_zero_of_isGluing (h₁.disjointUnion h₂ hY hY' hZ)
    (DecoratedCobordism.IsValue.disjointUnion hZ hv₁ hv₂) (mul_ne_zero hv₁0 hv₂0)

end StateSpace

namespace DecoratedCobordism

variable {E₁ E₂ S₁ S₂ : DecoratedSurface r} [IsEmpty E₁.surface.carrier]
  [IsEmpty E₂.surface.carrier]

/-- A disjoint union of two fillings, each of a surface with at most one component, is fixed by
every degree shift: the function of the shift is constant on the base points of either piece. -/
theorem IsDisjointUnion.degreeShift_eq_self {M₁ : DecoratedCobordism E₁ S₁}
    {M₂ : DecoratedCobordism E₂ S₂} {Y : DecoratedCobordism (E₁.sum E₂) (S₁.sum S₂)}
    (hY : M₁.IsDisjointUnion M₂ Y) (hS₁ : S₁.numComponentsB ≤ 1) (hS₂ : S₂.numComponentsB ≤ 1)
    (φ : Fin (S₁.sum S₂).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Y.degreeShift φ = Y := by
  obtain ⟨ψ, hψ, hf₁, hf₂, ⟨a, ha, hav, -⟩, ⟨b, hb, hbv, -⟩, -⟩ := hY
  have := Fin.subsingleton_iff_le_one.2 hS₁
  have := Fin.subsingleton_iff_le_one.2 hS₂
  refine Y.addClass_eq_self _ _ _ (eq_zero_of_map_inl_inr hψ hf₁ hf₂ hav hbv ha hb _ ?_ ?_)
  · rw [shiftClass, relativeCohomology.map_coboundaryClass ℤ M₁.graph.eq_of_joined_basePoints]
    rcases isEmpty_or_nonempty (Fin S₁.numComponentsB) with h | ⟨⟨i⟩⟩
    · refine (relativeCohomology.coboundaryClass_congr ℤ _ (g' := fun _ => 0) ?_).trans
        (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)
      rintro x (⟨y, -, -⟩ | ⟨_, ⟨j, rfl⟩, -⟩)
      · exact isEmptyElim y
      · exact h.elim j
    · refine (relativeCohomology.coboundaryClass_congr ℤ _
        (g' := fun _ => φ ((S₁.sum S₂).componentIndex (Sum.inl (S₁.base i)))) ?_).trans
        (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)
      rintro x (⟨y, -, -⟩ | ⟨_, ⟨j, rfl⟩, hx⟩)
      · exact isEmptyElim y
      · rw [Subsingleton.elim i j]
        refine Y.outFunction_outEnd φ ?_
        rw [hav, ← hx]
        exact (hψ.apply_outEnd (Sum.inl (S₁.base j))).symm
  · rw [shiftClass, relativeCohomology.map_coboundaryClass ℤ M₂.graph.eq_of_joined_basePoints]
    rcases isEmpty_or_nonempty (Fin S₂.numComponentsB) with h | ⟨⟨i⟩⟩
    · refine (relativeCohomology.coboundaryClass_congr ℤ _ (g' := fun _ => 0) ?_).trans
        (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)
      rintro x (⟨y, -, -⟩ | ⟨_, ⟨j, rfl⟩, -⟩)
      · exact isEmptyElim y
      · exact h.elim j
    · refine (relativeCohomology.coboundaryClass_congr ℤ _
        (g' := fun _ => φ ((S₁.sum S₂).componentIndex (Sum.inr (S₂.base i)))) ?_).trans
        (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)
      rintro x (⟨y, -, -⟩ | ⟨_, ⟨j, rfl⟩, hx⟩)
      · exact isEmptyElim y
      · rw [Subsingleton.elim i j]
        refine Y.outFunction_outEnd φ ?_
        rw [hbv, ← hx]
        exact (hψ.apply_outEnd (Sum.inr (S₂.base j))).symm

end DecoratedCobordism

end CGP
