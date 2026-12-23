import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Bands about the curves of a system and the regions beside them

Disjoint bands about the curves of a system meet it in their cores. A region which lies on one side
only of its curves holds one side of the band of each of them and misses the other.

## Main results

* `Canon.CurveSystem.exists_bands`: the bands;
* `Canon.CurveSystem.exists_sideBands`: bands whose upper sides are in a given region where they
  meet it.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The points of the curves form a compact set. -/
theorem isCompact_support (C : CurveSystem X) : IsCompact C.support :=
  isCompact_iUnion fun i => (C.curve i).isCompact_range

variable [T2Space X]

/-- The curves leave an open set. -/
theorem isOpen_compl_support (C : CurveSystem X) : IsOpen C.supportᶜ :=
  C.isCompact_support.isClosed.isOpen_compl

variable [IsManifold (𝓡 2) ∞ X]

/-- The curves have disjoint bands. -/
theorem exists_bands (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) :
    ∃ e : Fin C.numCurves → ℝ × ℝ → X,
      (∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t) ∧
      Pairwise (Disjoint on fun i => range (e i)) := by
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_open
    (K := fun i => (C.curve i).range) (fun i => (C.curve i).isCompact_range) C.disjoint
  choose e he hcore hsub using fun i => (C.curve i).exists_band_subset o (hO i).1 (hO i).2
  exact ⟨e, fun i => ⟨he i, hcore i⟩, fun i j hij => (hOd hij).mono (hsub i) (hsub j)⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- Disjoint bands meet the curves in their cores. -/
theorem band_mem_support_iff {C : CurveSystem X} {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) {i : Fin C.numCurves} {q : ℝ × ℝ} :
    e i q ∈ C.support ↔ q.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hd hne)
      ⟨(t, 0), (he j).2 t⟩ ⟨q, ht.symm⟩
    exact (((he j).1.injective_mod _ _ (((he j).2 t).trans ht)).1).symm
  · intro h
    refine mem_iUnion.2 ⟨i, q.1, ?_⟩
    rw [← (he i).2, ← h]

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A band meets another curve nowhere. -/
theorem band_notMem_range {C : CurveSystem X} {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) {i j : Fin C.numCurves} (hij : i ≠ j)
    (q : ℝ × ℝ) : e i q ∉ (C.curve j).range := by
  rintro ⟨t, ht⟩
  exact disjoint_left.1 (hd hij) ⟨q, rfl⟩ ⟨(t, 0), ((he j).2 t).trans ht⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- A region is open. -/
theorem isOpen_region {C : CurveSystem X} {P : Set X} (hP : P ∈ C.regions) : IsOpen P := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨x, -, rfl⟩ := hP
  exact C.isOpen_compl_support.connectedComponentIn

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A region is connected and misses the curves. -/
theorem isConnected_region {C : CurveSystem X} {P : Set X} (hP : P ∈ C.regions) :
    IsConnected P ∧ P ⊆ C.supportᶜ := by
  obtain ⟨x, hx, rfl⟩ := hP
  exact ⟨isConnected_connectedComponentIn_iff.2 hx, connectedComponentIn_subset _ _⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- A connected set off the curves which meets a region lies in it. -/
theorem subset_region {C : CurveSystem X} {P : Set X} (hP : P ∈ C.regions) {S : Set X}
    (hS : IsPreconnected S) (hSC : S ⊆ C.supportᶜ) {y : X} (hyS : y ∈ S) (hyP : y ∈ P) :
    S ⊆ P := by
  obtain ⟨x, -, rfl⟩ := hP
  rw [connectedComponentIn_eq hyP]
  exact hS.subset_connectedComponentIn hyS hSC

omit [IsManifold (𝓡 2) ∞ X] in
/-- The closure of a region adds points of the curves only. -/
theorem closure_region_subset {C : CurveSystem X} {P : Set X} (hP : P ∈ C.regions) :
    closure P ⊆ P ∪ C.support := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  refine fun y hy => or_iff_not_imp_right.2 fun hyC => ?_
  obtain ⟨z, hzy, hzP⟩ := mem_closure_iff.1 hy _ C.isOpen_compl_support.connectedComponentIn
    (mem_connectedComponentIn hyC)
  exact subset_region hP isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    hzy hzP (mem_connectedComponentIn hyC)

/-- A region on one side only of its curves holds the upper sides of suitable bands of the curves
that meet its closure, and misses the lower ones. -/
theorem exists_sideBands (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) {P : Set X}
    (hP : P ∈ C.regions)
    (hside : ∀ x ∈ closure P ∩ C.support, ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∉ P) :
    ∃ e : Fin C.numCurves → ℝ × ℝ → X,
      (∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t) ∧
      Pairwise (Disjoint on fun i => range (e i)) ∧
      ∀ i, ((C.curve i).range ∩ closure P).Nonempty →
        e i '' (univ ×ˢ Ioi 0) ⊆ P ∧ Disjoint P (e i '' (univ ×ˢ Iio 0)) := by
  classical
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  set p : Fin C.numCurves → Prop := fun i => e i '' (univ ×ˢ Ioi 0) ⊆ P
  have hside' : ∀ i (S : Set ℝ), IsConnected S → (0 : ℝ) ∉ S →
      e i '' (univ ×ˢ S) ⊆ P ∨ Disjoint P (e i '' (univ ×ˢ S)) := fun i S hS h0 => by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨y, hyP, hy⟩ := not_disjoint_iff.1 h
    refine subset_region hP ((he i).1.isConnected_image_prod hS).isPreconnected ?_ hy hyP
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hc
    exact h0 ((band_mem_support_iff he hd).1 hc ▸ hq)
  have hone : ∀ i, ((C.curve i).range ∩ closure P).Nonempty →
      (e i '' (univ ×ˢ Ioi 0) ⊆ P ∧ Disjoint P (e i '' (univ ×ˢ Iio 0))) ∨
      e i '' (univ ×ˢ Iio 0) ⊆ P ∧ Disjoint P (e i '' (univ ×ˢ Ioi 0)) := by
    rintro i ⟨x, hxi, hxP⟩
    have hxe : x ∈ range (e i) := by
      obtain ⟨t, rfl⟩ := hxi
      exact ⟨(t, 0), (he i).2 t⟩
    have hxC : x ∈ C.support := mem_iUnion.2 ⟨i, hxi⟩
    have hopen := (he i).1.isLocalDiffeomorph.isOpen_range
    rcases hside' i _ isConnected_Ioi self_notMem_Ioi with hp | hp <;>
      rcases hside' i _ isConnected_Iio self_notMem_Iio with hn | hn
    · obtain ⟨y, hyP, ⟨q, rfl⟩, hyC⟩ := ((hside x ⟨hxP, hxC⟩).and_eventually
        ((eventually_nhdsWithin_of_eventually_nhds (hopen.eventually_mem hxe)).and
          self_mem_nhdsWithin)).exists
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact absurd (hn ⟨q, ⟨trivial, h⟩, rfl⟩) hyP
      · exact absurd ((band_mem_support_iff he hd).2 h) hyC
      · exact absurd (hp ⟨q, ⟨trivial, h⟩, rfl⟩) hyP
    · exact .inl ⟨hp, hn⟩
    · exact .inr ⟨hn, hp⟩
    · obtain ⟨_, ⟨q, rfl⟩, hyP⟩ := mem_closure_iff.1 hxP _ hopen hxe
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact (disjoint_left.1 hn hyP ⟨q, ⟨trivial, h⟩, rfl⟩).elim
      · exact absurd ((band_mem_support_iff he hd).2 h) ((isConnected_region hP).2 hyP)
      · exact (disjoint_left.1 hp hyP ⟨q, ⟨trivial, h⟩, rfl⟩).elim
  have hflip : ∀ i (S : Set ℝ), (fun q : ℝ × ℝ => e i (q.1, -q.2)) '' (univ ×ˢ S) =
      e i '' (univ ×ˢ (Neg.neg '' S)) := fun i S => by
    ext y
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨(q.1, -q.2), ⟨trivial, _, hq, rfl⟩, rfl⟩
    · rintro ⟨⟨t, -⟩, ⟨-, s, hs, rfl⟩, rfl⟩
      exact ⟨(t, s), ⟨trivial, hs⟩, rfl⟩
  refine ⟨fun i => if p i then e i else fun q => e i (q.1, -q.2), fun i => ?_, fun i j hij => ?_,
    fun i hi => ?_⟩
  · dsimp only
    split_ifs
    · exact he i
    · exact ⟨(he i).1.flip, fun t => by simp [(he i).2]⟩
  · refine (hd hij).mono ?_ ?_ <;>
    · dsimp only
      split_ifs
      · exact subset_rfl
      · exact range_subset_iff.2 fun q => mem_range_self _
  · dsimp only
    split_ifs with h
    · rcases hone i hi with h' | ⟨-, h'⟩
      · exact h'
      · obtain ⟨y, hy⟩ := ((he i).1.isConnected_image_prod
        (isConnected_Ioi (a := (0 : ℝ)))).nonempty
        exact absurd hy (disjoint_left.1 h' (h hy))
    · rcases hone i hi with h' | ⟨h₁, h₂⟩
      · exact absurd h'.1 h
      · rw [hflip, hflip, image_neg_eq_neg, neg_Ioi, neg_zero, image_neg_eq_neg, neg_Iio, neg_zero]
        exact ⟨h₁, h₂⟩

end Canon.CurveSystem

end
