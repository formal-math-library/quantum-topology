/-
The scheme of curves at a wall.
-/
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Degeneration
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.SkeinCount.OpenCrossing
import Canon.Lemmas.SkeinCount.Walls.Sections
import Canon.Lemmas.SkeinCount.Walls.WallFamily

/-!
# The scheme of curves at a wall

If the crossing at a wall is hyperbolic or elliptic, the curves at the wall are an adequate scheme.

## Main results

* `SkeinsOnBranes.WallFamily.isGenericPath`: paths through the wall are generic.
* `SkeinsOnBranes.WallFamily.isAdequate`: the scheme is adequate.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WallFamily

open PerturbationScheme Wall
open SkeinsOnBranes.Cylinder (affinePath eq_of_affinePath_eq_zero)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M}
  {A : B.RelativeClass} (W : WallFamily B A)

/-- In a chart of a standing brane in which the maps are branches and smoothings, the member `0` of
the first family is a standard degeneration. -/
theorem isStandardDegeneration {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀)
    {U : Set X} {Φ : X → Fin 3 → ℂ}
    (hΦ : IsMovingChart B.toBraneFamily (fun _ : ℝ => 0) γ T (fun _ => U) fun _ => Φ)
    {node : Sym2 (W.curve (Sum.inl 0)).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hnode : (W.curve (half 0)).IsomorphicWithNodes (W.curve (Sum.inl 0)) {node})
    (hU : ∀ p ∈ node, (W.curve (Sum.inl 0)).toFun p ∈ U)
    (ha : ∀ t, (W.curve (Sum.inl t)).IsModelPiece U Φ D (f t))
    (hb : ∀ g, 0 < g → (W.curve (half g)).IsModelPiece U Φ (D' (Real.exp (-1 / g)))
      (h (Real.exp (-1 / g)))) :
    IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => 0) W.curve (moduli 1) (fun _ _ => (1 : ℤ))
    γ t₀
      (Sum.inl 0) node D f D' h := by
  simpa [AdditionalLemmas.Wall.weight_one] using
    AdditionalLemmas.Wall.isStandardDegeneration 1 hγ hΦ hnode hU ha hb

/-- Near a curve without nodes the curves over a path are a section. -/
theorem isWeightedArc {g : ℝ → ℝ} (hg : Continuous g) (q : W.family.scheme.over g)
    (h : (W.family.map q.1.2).nodes = ∅) : W.family.scheme.IsWeightedArc (fun _ _ => 1) g q ∧
      IsLocalHomeomorphOn (fun q : W.family.scheme.over g => q.1.1) {q} := by
  have hpt := W.family.isOpenEmbedding_point
  obtain ⟨⟨t₀, c⟩, hc⟩ := q
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ moduli 1 (g t₀), W.family.point q = c := hc
  have h' : (W.curve q).nodes = ∅ :=
    (congrArg (fun u : NodalMap _ _ => u.nodes = ∅) (W.map_point q)).mp h
  rcases eq_or_eq hq with rfl | ⟨rfl, h0⟩
  · have hO := hpt.isOpenMap _ isOpen_range_inl
    have ha : ContinuousOn (fun t => W.family.point (Sum.inl (g t))) univ :=
      (hpt.continuous.comp (continuous_inl.comp hg)).continuousOn
    have h (t : ℝ) (_ : t ∈ univ) := section_inl hpt.injective (g t)
    exact ⟨.of_section (S := W.family.scheme) isOpen_univ ha hO h trivial rfl fun _ _ _ => rfl,
      isLocalHomeomorphOn_of_section (m := fun t => W.family.scheme.moduli (g t)) isOpen_univ ha hO
        h trivial rfl⟩
  · have hpos : 0 < g t₀ := by
      refine lt_of_le_of_ne h0 fun h1 => (W.nodes_eq_empty_iff _).1 h' ?_
      rw [← show (0 : ℝ) = g t₀ from h1]
    have hT : IsOpen {t | 0 < g t} := isOpen_lt continuous_const hg
    have hO := hpt.isOpenMap _ isOpen_range_inr
    have ha : ContinuousOn (fun t => W.family.point (half (g t))) {t | 0 < g t} :=
      (hpt.continuous.comp (continuous_half.comp hg)).continuousOn
    have h (t : ℝ) (ht : 0 < g t) := section_inr hpt.injective ht.le
    exact ⟨.of_section (S := W.family.scheme) hT ha hO h hpos rfl fun _ _ _ => rfl,
      isLocalHomeomorphOn_of_section (m := fun t => W.family.scheme.moduli (g t)) hT ha hO h hpos
        rfl⟩

theorem criticalPoints_eq_empty {g : ℝ → ℝ} (hg : Continuous g) :
    W.family.scheme.criticalPoints g = ∅ :=
  eq_empty_of_forall_notMem fun q hq => hq.2 (W.isWeightedArc hg q hq.1).2

/-- The only crossing is the member `0` of the first family. -/
theorem eq_of_mem_crossings {g : ℝ → ℝ} {q : W.family.scheme.over g}
    (hq : q ∈ W.family.scheme.crossings g) :
    g q.1.1 = 0 ∧ q.1.2 = W.family.point (Sum.inl 0) := by
  obtain ⟨⟨t₀, c⟩, hc⟩ := q
  obtain ⟨q, hq', rfl⟩ : ∃ q ∈ moduli 1 (g t₀), W.family.point q = c := hc
  obtain ⟨h1, h2⟩ := hq
  have h1' : (W.curve q).nodes = ∅ :=
    (congrArg (fun u : NodalMap _ _ => u.nodes = ∅) (W.map_point q)).mp h1
  have h2' : ¬ ((W.curve q).IsEmbedded ∧ (W.curve q).IsTransverse B.toBraneFamily 0) :=
    (congrArg (fun u : NodalMap _ _ => ¬ (u.IsEmbedded ∧ u.IsTransverse B.toBraneFamily 0))
      (W.map_point q)).mp h2
  obtain rfl : q = Sum.inl 0 := by
    by_contra h
    exact h2' (W.isEmbedded q h ((W.nodes_eq_empty_iff q).1 h1'))
  exact ⟨hq'.symm, rfl⟩

theorem isCompactByType {a b : ℝ} (γ : Path a b) :
    IsCompactByType (W.family.scheme.over γ) fun q => W.family.map q.2 := by
  have hpt := W.family.isOpenEmbedding_point.continuous
  let Z₁ : Set (unitInterval × W.family.Point) := range fun t => (t, W.family.point (Sum.inl (γ t)))
  let Z₂ : Set (unitInterval × W.family.Point) :=
    (fun t => (t, W.family.point (half (γ t)))) '' {t | 0 ≤ γ t}
  have h1 : IsCompactByType Z₁ fun q => W.family.map q.2 := by
    refine isCompactByType_of_const (p₀ := (W.curve (Sum.inl 0)).topologicalType) ?_
      (isCompact_range (continuous_id.prodMk (hpt.comp (continuous_inl.comp γ.continuous))))
    rintro _ ⟨t, rfl⟩
    exact (congrArg NodalMap.topologicalType (W.map_point _)).trans (W.topologicalType_inl _)
  have h2 : IsCompactByType Z₂ fun q => W.family.map q.2 := by
    refine isCompactByType_of_const (p₀ := (W.curve (half 0)).topologicalType) ?_
      ((isClosed_le continuous_const γ.continuous).isCompact.image
        (continuous_id.prodMk (hpt.comp (continuous_half.comp γ.continuous))))
    rintro _ ⟨t, -, rfl⟩
    exact (congrArg NodalMap.topologicalType (W.map_point _)).trans (W.topologicalType_half _)
  have h : W.family.scheme.over γ = Z₁ ∪ Z₂ := by
    refine Set.ext fun q => ⟨?_, ?_⟩
    · obtain ⟨t, c⟩ := q
      intro hc
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ moduli 1 (γ t), W.family.point q = c := hc
      rcases eq_or_eq hq with rfl | ⟨rfl, h0⟩
      exacts [.inl ⟨t, rfl⟩, .inr ⟨t, h0, rfl⟩]
    · rintro (⟨t, rfl⟩ | ⟨t, h0, rfl⟩)
      · exact mem_image_of_mem _ ((moduli_eq _).symm.subset (.inl rfl))
      · exact mem_image_of_mem _ ((moduli_eq _).symm.subset (.inr ⟨rfl, h0⟩))
  exact fun p => h ▸ (sep_union ▸ (h1 p).union (h2 p))

/-- The member `0` of the first family is a crossing of one of the three kinds. -/
def IsCrossed : Prop :=
  ∀ {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ}, IsTimeChange γ T t₀ →
    IsHyperbolicCrossing B.toBraneFamily (fun _ : ℝ => 0) W.curve (moduli 1) (fun _ _ => (1 : ℤ))
    γ t₀
        (Sum.inl 0) ∨
      IsEllipticCrossing B.toBraneFamily (fun _ : ℝ => 0) W.curve (moduli 1) (fun _ _ => (1 : ℤ))
      γ t₀ (Sum.inl 0)

variable {W}

/-- **The path through the wall is generic.** -/
theorem isGenericPath (hW : W.IsCrossed) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    W.family.scheme.IsGenericPath (fun _ _ => 1) (affinePath a b) := by
  have hg : Continuous (affinePath a b).extend := (affinePath a b).continuous_extend
  have hcrit := W.criticalPoints_eq_empty hg
  refine ⟨W.isCompactByType _, fun q h => (W.isWeightedArc hg q h).1, ?_, ?_,
    fun p => ?_, fun q hq => ?_⟩
  · rw [hcrit, empty_union]
    exact fun q hq q' hq' h => Subtype.ext (Prod.ext h
      ((W.eq_of_mem_crossings hq).2.trans (W.eq_of_mem_crossings hq').2.symm))
  · rw [hcrit]
    exact disjoint_bot_left
  · rw [hcrit, empty_union]
    refine (finite_singleton (-a / (b - a))).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (eq_of_affinePath_eq_zero ha hb (W.eq_of_mem_crossings hq.1).1).2.2
  · obtain ⟨h0, h1⟩ := W.eq_of_mem_crossings hq
    have e : W.family.map ∘ W.family.point = W.curve := funext W.map_point
    have ht := isTimeChange_affinePath ha hb h0
    rw [h1]
    refine (hW ht).imp (fun h => ?_) fun h => .inl ?_
    · refine IsHyperbolicCrossing.of_isOpenEmbedding W.family.isOpenEmbedding_point ?_
      rwa [e]
    · refine IsEllipticCrossing.of_isOpenEmbedding W.family.isOpenEmbedding_point ?_
      rwa [e]

/-- **The scheme of a wall is adequate.** -/
theorem isAdequate (hW : W.IsCrossed) :
    W.family.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 := by
  have hfin (l : ℝ) : (W.family.point '' moduli 1 l).Finite := (finite_moduli l).image _
  refine ⟨W.coherence, fun l _ p => ((hfin l).subset (sep_subset _ _)).isCompact,
    fun l _ => (hfin l).isDiscrete, ?_,
    fun a b γ hγ => ⟨isCoveringMap W.family.isOpenEmbedding_point γ.continuous hγ, .const _⟩,
    fun a ha b hb => ⟨affinePath a b, isGenericPath hW ha hb⟩⟩
  rintro (l : ℝ) (hl : l ≠ 0) _ ⟨q, hq, rfl⟩
  have h1 : q ≠ Sum.inl 0 := by
    rintro rfl
    exact hl hq.symm
  have h2 : q ≠ half 0 := by
    rintro rfl
    exact hl (hq.symm.trans (show 1 * max (0 : ℝ) 0 = 0 by simp))
  exact (congrArg (fun u : NodalMap _ _ => u.IsEmbedded ∧ u.IsTransverse B.toBraneFamily 0)
    (W.map_point q)).mpr (W.isEmbedded q h1 h2)

end SkeinsOnBranes.WallFamily
