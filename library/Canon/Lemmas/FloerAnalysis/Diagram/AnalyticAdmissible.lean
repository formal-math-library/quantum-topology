/-
Admissibility of a diagram with analytic data as an area for the regions, and for every Spin^c
structure.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Mathlib.Tactic

/-!
# Admissible diagrams with analytic data

The finitely many marked points of a diagram with analytic data meet every region, so a periodic
domain is given by its values at them.  Lemma 4.12 of Ozsváth and Szabó becomes: the diagram is
admissible exactly when some positive areas at the marked points give every periodic domain area
zero.  An admissible diagram is weakly admissible for every `Spin^c` structure.

* `FloerAnalysis.AnalyticAdmissible.isAdmissible_iff_exists_area`
* `FloerAnalysis.AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible`
-/

open scoped Manifold ContDiff

namespace FloerAnalysis.AnalyticAdmissible

open HeegaardFloer Set

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- A point off the curves of the diagram goes to a point of the Heegaard surface off the
circles, and every such point comes from one. -/
theorem mem_offCircles_iff {y : M} :
    y ∈ (D.lowerBody ∩ D.upperBody) \ (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) ↔
      ∃ p, p ∉ (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k) ∧ D.inclusion p = y := by
  have hsc := D.isDiagram.complexStructure
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨p, rfl⟩ : y ∈ range D.inclusion := hsc.range_eq ▸ hy
    refine ⟨p, fun h => ?_, rfl⟩
    obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := mem_iUnion.1 h
    · exact hy' (Or.inl (mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
    · exact hy' (Or.inr (mem_iUnion_of_mem k ⟨u, congrArg D.inclusion hu⟩))
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hsc.range_eq ▸ mem_range_self p, ?_⟩
    rintro (h | h) <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
    · exact hp (mem_iUnion_of_mem k (Or.inl ⟨u, hsc.isEmbedding.injective hu⟩))
    · exact hp (mem_iUnion_of_mem k (Or.inr ⟨u, hsc.isEmbedding.injective hu⟩))

/-- The marked points of a diagram are finitely many points off the curves. -/
theorem marked_finite_and_off :
    D.marked.Finite ∧ ∀ m ∈ D.marked, m ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
  obtain ⟨J, ⟨hfin, hoff, -⟩, -⟩ := D.exists_isNearlySymmetric
  exact ⟨hfin, fun m hm => disjoint_left.1 hoff hm⟩

/-- **Lemma 4.12 of Ozsváth and Szabó.**  The diagram is admissible exactly when positive areas
at its marked points, one in every region at least, give every periodic domain total area zero. -/
theorem isAdmissible_iff_exists_area :
    D.IsAdmissible ↔ ∃ a : D.Surface → ℝ, (∀ m ∈ D.marked, 0 < a m) ∧ ∀ φ : M → ℤ,
      Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∑ m ∈ (marked_finite_and_off D).1.toFinset, a m * (φ (D.inclusion m) : ℝ) = 0 := by
  classical
  let _ : Fintype ↥D.marked := (marked_finite_and_off D).1.fintype
  have hp : ∀ m : ↥D.marked, D.inclusion m ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) :=
    fun m => (mem_offCircles_iff D).2 ⟨m, (marked_finite_and_off D).2 _ m.2, rfl⟩
  refine (SpinAdmissible.isAdmissibleDiagram_iff_exists_weights
    (fun m : ↥D.marked => D.inclusion m) hp fun y hy => ?_).trans ?_
  · obtain ⟨p, hp', rfl⟩ := (mem_offCircles_iff D).1 hy
    obtain ⟨m, hm, hmp⟩ := D.meetsEveryRegion p hp'
    refine ⟨⟨m, hm⟩, (isPreconnected_connectedComponentIn.image D.inclusion
      D.isDiagram.complexStructure.isEmbedding.continuous.continuousOn).subset_connectedComponentIn
        ⟨m, hmp, rfl⟩ ?_ ⟨p, mem_connectedComponentIn hp', rfl⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (mem_offCircles_iff D).2 ⟨q, connectedComponentIn_subset _ _ hq, rfl⟩
  have hsum : ∀ (a : D.Surface → ℝ) (φ : M → ℤ),
      ∑ m ∈ (marked_finite_and_off D).1.toFinset, a m * (φ (D.inclusion m) : ℝ) =
        ∑ m : ↥D.marked, a m * (φ (D.inclusion m) : ℝ) := fun a φ =>
    Finset.sum_subtype _ (fun _ => Set.Finite.mem_toFinset _) _
  constructor
  · rintro ⟨w, hw, hw0⟩
    refine ⟨fun q => if h : q ∈ D.marked then w ⟨q, h⟩ else 0, fun m hm => by simp [hm, hw],
      fun φ hφ => ?_⟩
    rw [hsum, ← hw0 φ hφ]
    exact Finset.sum_congr rfl fun m _ => by simp [m.2]
  · rintro ⟨a, ha, ha0⟩
    exact ⟨fun m => a m, fun m => ha m m.2, fun φ hφ => hsum a φ ▸ ha0 φ hφ⟩

/-- An admissible diagram is weakly admissible for every `Spin^c` structure. -/
theorem isWeaklyAdmissible_of_isAdmissible {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {D : AnalyticDiagram o} (h : D.IsAdmissible)
    (s : Manifold.VectorFieldClass (𝓡 3) N) :
    IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s :=
  SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram h s

end FloerAnalysis.AnalyticAdmissible
