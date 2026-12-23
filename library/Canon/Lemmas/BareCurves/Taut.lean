/-
Tame maps are taut.
-/
import Canon.Lemmas.BareCurves.SmallCircle
import Canon.Lemmas.BareCurves.SmallParts

/-!
# Tame maps are taut

The area of a tame map in a compact set controls its shape, without any derivative: on the double of
the domain the map is taut, with constants that depend only on the compact set and on the constant
of the map.

## Main results

* `BareCurves.exists_isTaut`: tame maps are taut.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A function on a surface with a real structure is continuous when it is on a half. -/
theorem IsHalf.continuous_of_comp {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {τ : D → D} {ι : S → D}
    (hι : IsHalf τ ι) (hτ : IsRealStructure τ) {Z : Type*} [TopologicalSpace Z] {g : D → Z}
    (hg : Continuous (g ∘ ι)) (hgτ : ∀ x, g (τ x) = g x) : Continuous g := by
  refine continuous_iff_isClosed.2 fun A hA => ?_
  have h1 := hι.isClosedEmbedding.isClosedMap _ (hA.preimage hg)
  convert h1.union (h1.preimage hτ.continuous) using 1
  ext x
  constructor
  · intro hx
    rcases hι.mem_or_mem x with ⟨s, rfl⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨s, hx, rfl⟩
    · exact Or.inr ⟨s, by rwa [mem_preimage, Function.comp_apply, hs, hgτ], hs⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, hx⟩)
    · exact hs
    · rwa [mem_preimage, ← hgτ, ← hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Tame maps are taut** on the doubles of their domains: parts with small area and small frontier
are small, and wide annuli contain small circles. -/
theorem exists_isTaut {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C : ℝ) :
    ∃ (ħ : ℕ → ℝ) (η : ℕ → ℝ → ℝ) (C' : ℝ), (∀ m, 0 < ħ m) ∧ (∀ m δ, 0 < δ → 0 < η m δ) ∧
      ∀ u : BareMap (range i), IsTameMap σ u w C → (∀ p, u.toFun p ∈ K) →
        ∀ μ, IsAreaMeasure u σ μ →
        ∀ {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] [MeasurableSpace D]
          [BorelSpace D] {τ : D → D} {ι : u.carrier → D}, IsRealStructure τ → IsHalf τ ι →
        ∀ g : D → V, (∀ s, g (ι s) = w (u.toFun s)) → (∀ x, g (τ x) = g x) →
          IsTaut ħ η C' (μ.map ι + μ.map (τ ∘ ι)) g := by
  classical
  obtain ⟨r, hr, C₁, hKr⟩ := exists_forall_hasPrimitiveNear hw hi hc hK
  obtain ⟨C₀, hC₀, hCC₀, hC₁⟩ : ∃ C₀, 1 ≤ C₀ ∧ C ≤ C₀ ∧ C₁ ≤ C₀ :=
    ⟨max 1 (max C C₁), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  choose! ħ hħ η hη h using fun m => exists_forall_norm_sub_le E X V hC₀ hr m
  obtain ⟨C', hC'⟩ := exists_forall_exists_circle V (zero_le_one.trans hC₀)
  refine ⟨ħ, η, C', hħ, hη, fun u hu huK μ hμ D _ _ _ _ _ τ ι hτ hι g hg hgτ => ?_⟩
  have hwu : Continuous fun s => w (u.toFun s) := hw.contMDiff.continuous.comp u.continuous_toFun
  have hgc : Continuous g := hι.continuous_of_comp hτ (hwu.congr fun s => (hg s).symm) hgτ
  have hu₀ := hu.mono hCC₀
  have := hμ.1
  refine ⟨hgc, fun m δ hδ O hO hOc F hF hFη hμO p hp q hq => ?_, fun r R hr hR φ hi hφ =>
    hC' hu₀ hw.contMDiff hμ hτ hι hgc hg hgτ hr hR hi hφ⟩
  have hιc := hι.isClosedEmbedding.continuous
  set O' := ι ⁻¹' O ∪ (τ ∘ ι) ⁻¹' O
  have h1 : ∀ x ∈ O, ∃ s ∈ O', w (u.toFun s) = g x := fun x hx => by
    rcases hι.mem_or_mem x with ⟨s, rfl⟩ | ⟨s, hs⟩
    · exact ⟨s, Or.inl hx, (hg s).symm⟩
    · exact ⟨s, Or.inr (by rwa [mem_preimage, Function.comp_apply, hs, hτ.involutive]),
        by rw [← hg, hs, hgτ]⟩
  obtain ⟨s, hs, hsp⟩ := h1 p hp
  obtain ⟨t, ht, htq⟩ := h1 q hq
  rw [← hsp, ← htq]
  refine h m δ hδ σ (range i) w u μ O' (fun i => if h : (F i).Nonempty then g h.some else 0)
    hw.contMDiff hw.isEmbedding.injective hu₀ hμ (fun p => (hKr _ (huK p)).of_near hC₁ (by simp))
    ((hO.preimage hιc).union (hO.preimage (hτ.continuous.comp hιc))) (fun s hs => ?_) ?_ ?_ s hs t
      ht
  · obtain ⟨x, hx, hxs⟩ : ∃ x ∈ frontier O, g x = w (u.toFun s) := by
      rcases frontier_union_subset _ _ hs with hs | hs
      · exact ⟨_, hιc.frontier_preimage_subset O hs.1, hg s⟩
      · exact ⟨_, (hτ.continuous.comp hιc).frontier_preimage_subset O hs.2, (hgτ _).trans (hg s)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hx)
    have h3 : (F i).Nonempty := ⟨x, hi⟩
    refine ⟨i, ?_⟩
    rw [dif_pos h3, ← hxs]
    exact hFη i x hi _ h3.some_mem
  · convert hOc.image g hgc.continuousOn using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs | hs, rfl⟩
      · exact ⟨_, hs, hg s⟩
      · exact ⟨_, hs, (hgτ _).trans (hg s)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h1 x hx
  · refine ENNReal.toReal_le_of_le_ofReal (hħ m).le ((measure_union_le _ _).trans ?_)
    rwa [← Measure.map_apply hιc.measurable hO.measurableSet,
      ← Measure.map_apply (hτ.continuous.comp hιc).measurable hO.measurableSet]

end BareCurves
