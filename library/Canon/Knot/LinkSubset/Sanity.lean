import Canon.Knot.LinkSubset
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Standard.Sanity
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Lemmas.Knot.BentCircle
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.Isotopy

/-!
# Tests for links of a manifold as subsets

* Examples: the image of every parametrized link, and of every knot, is a link; so are the empty
  set, the unit circle of a plane of 3-space, the union of `r` unlinked round circles, the
  trefoil as the torus knot `T(2, 3)` of the 3-sphere, given by its equations, and the
  figure-eight knot of the 3-sphere.
* Properties: a link is compact; it is a finite disjoint union of images of knots, and in a
  finite-dimensional Hausdorff manifold it is exactly a finite disjoint union of images of smooth
  embeddings of the circle; a connected link which is not empty is the image of one knot.
* Non-examples: no continuous real function is injective on a non-empty link, so a point and an
  arc are not links: the segment from `(0, 0, 0)` to `(1, 0, 0)` of 3-space is not a link; the
  whole of 3-space is not a link; a circle with a corner on the 3-sphere is not a link.
-/

namespace Knot

open scoped Manifold ContDiff Real
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Example (parametrized links). The image of a parametrized link is a link. -/
theorem isLinkSubset_carrier {n : ℕ} (K : Link I M n) : IsLinkSubset I K.carrier :=
  ⟨n, K, rfl⟩

/-- Example (knots). The image of a knot, a smoothly embedded closed curve, is a link: the link
with one component. -/
theorem isLinkSubset_range (K : Link I M 1) : IsLinkSubset I (range (K 0)) := by
  refine ⟨1, K, ?_⟩
  ext x
  rw [Link.mem_carrier]
  exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- Example (the empty link). The empty set is a link, without components. -/
theorem isLinkSubset_empty [IsManifold I ∞ M] [T2Space M] : IsLinkSubset I (∅ : Set M) :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, Link.carrier_eq_empty _⟩

/-- Property (compactness). A link is compact. -/
theorem IsLinkSubset.isCompact {L : Set M} (h : IsLinkSubset I L) : IsCompact L := by
  obtain ⟨n, K, rfl⟩ := h
  exact isCompact_iUnion fun i => K.isCompact_range i

/-- Property (components). A link is a finite union of images of knots which are pairwise
disjoint, and every such union is a link. -/
theorem isLinkSubset_iff_exists_knots [IsManifold I ∞ M] [T2Space M] {L : Set M} :
    IsLinkSubset I L ↔ ∃ (n : ℕ) (K : Fin n → Link I M 1),
      Pairwise (Function.onFun Disjoint fun i => range (K i 0)) ∧ L = ⋃ i, range (K i 0) := by
  constructor
  · rintro ⟨n, K, rfl⟩
    exact ⟨n, fun i => K.component i, K.pairwise_disjoint_range, rfl⟩
  · rintro ⟨n, K, hd, rfl⟩
    refine ⟨n, ⟨fun i => K i 0, fun i => (K i).contMDiff 0, fun i => (K i).periodic 0,
      fun i => (K i).mfderiv_ne_zero 0, fun i j s t hst => ?_⟩, rfl⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) ⟨s, rfl⟩ ⟨t, hst.symm⟩
    subst hij
    exact ⟨rfl, ((K i).injective hst).2⟩

/-- Non-example (arcs and points). No continuous real function is injective on a link which is
not empty: a closed curve cannot be projected injectively to a line. So a subset on which some
continuous function to the reals is injective, such as an arc or a point, is not a link. -/
theorem IsLinkSubset.not_injOn {L : Set M} (h : IsLinkSubset I L) (hne : L.Nonempty) {f : M → ℝ}
    (hf : Continuous f) : ¬ InjOn f L := by
  obtain ⟨n, K, rfl⟩ := h
  intro hinj
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -, -⟩ := (Link.mem_carrier).1 hx
  have hmem : ∀ t, K i t ∈ K.carrier := fun t => (Link.mem_carrier).2 ⟨i, t, rfl⟩
  have hg : Continuous fun t => f (K i t) := hf.comp (K.contMDiff i).continuous
  have hπ := Real.pi_pos
  -- the composite is injective on every interval shorter than a period
  have hinj' : ∀ a b : ℝ, b - a < 2 * π → InjOn (fun t => f (K i t)) (Icc a b) := by
    intro a b hab s hs t ht hst
    obtain ⟨-, k, hk⟩ := K.injective (hinj (hmem s) (hmem t) hst)
    have h1 : |s - t| < 2 * π :=
      abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    rw [hk, abs_mul, abs_of_pos (mul_pos two_pos hπ)] at h1
    have h2 : |(k : ℝ)| < 1 := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    have h3 : k = 0 := by
      rw [← Int.cast_abs] at h2
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [h3, Int.cast_zero, zero_mul] at hk
    linarith
  have hper : f (K i (2 * π)) = f (K i 0) := by
    have := K.periodic i 0
    rw [zero_add] at this
    rw [this]
  have m1 := hg.continuousOn.strictMonoOn_of_injOn_Icc' (a := 0) (b := 3 * π / 2)
    (by positivity) (hinj' 0 (3 * π / 2) (by linarith))
  have m2 := hg.continuousOn.strictMonoOn_of_injOn_Icc' (a := π) (b := 5 * π / 2)
    (by linarith) (hinj' π (5 * π / 2) (by linarith))
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 * π / 2) := ⟨le_rfl, by positivity⟩
  have e1 : π ∈ Icc (0 : ℝ) (3 * π / 2) := ⟨hπ.le, by linarith⟩
  have e2 : 3 * π / 2 ∈ Icc (0 : ℝ) (3 * π / 2) := ⟨by positivity, le_rfl⟩
  have e3 : π ∈ Icc π (5 * π / 2) := ⟨le_rfl, by linarith⟩
  have e4 : 3 * π / 2 ∈ Icc π (5 * π / 2) := ⟨by linarith, by linarith⟩
  have e5 : 2 * π ∈ Icc π (5 * π / 2) := ⟨by linarith, by linarith⟩
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
  · have a1 := m1 e0 e1 hπ
    have a2 := m1 e1 e2 (by linarith)
    have a3 := m2 e4 e5 (by linarith)
    simp only at a1 a2 a3
    linarith
  · have a2 := m1 e1 e2 (by linarith)
    have a3 := m2 e3 e4 (by linarith)
    simp only at a2 a3
    linarith
  · have a2 := m1 e1 e2 (by linarith)
    have a3 := m2 e3 e4 (by linarith)
    simp only at a2 a3
    linarith
  · have a1 := m1 e0 e1 hπ
    have a2 := m1 e1 e2 (by linarith)
    have a3 := m2 e4 e5 (by linarith)
    simp only at a1 a2 a3
    linarith

/-- Non-example (a point). A single point is not a link. -/
theorem not_isLinkSubset_singleton (x : M) : ¬ IsLinkSubset I ({x} : Set M) := fun h =>
  h.not_injOn (singleton_nonempty x) (f := fun _ => 0) continuous_const
    (injOn_singleton _ _)

/-- Property (knots among links). A link which is connected, in a Hausdorff manifold, is the
image of a knot. -/
theorem IsLinkSubset.exists_knot_of_isConnected [T2Space M] {L : Set M}
    (h : IsLinkSubset I L) (hc : IsConnected L) : ∃ K : Link I M 1, range (K 0) = L := by
  obtain ⟨n, K, rfl⟩ := h
  have h1 := K.card_connectedComponents_carrier
  have : ConnectedSpace ↥K.carrier := isConnected_iff_connectedSpace.1 hc
  have h2 : Nat.card (ConnectedComponents ↥K.carrier) = 1 := Nat.card_unique
  have hn : n = 1 := h1.symm.trans h2
  subst hn
  refine ⟨K, ?_⟩
  ext x
  rw [Link.mem_carrier]
  exact ⟨fun ⟨t, h⟩ => ⟨0, t, h⟩, fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩⟩

end General

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Property (the other form: embeddings of circles). In a finite-dimensional Hausdorff manifold
a link is exactly the union of the images of finitely many smooth embeddings of the circle, in
the sense of Mathlib, with pairwise disjoint images: the image of an embedding of a collection
of circles. -/
theorem isLinkSubset_iff_exists_isSmoothEmbedding {L : Set M} :
    IsLinkSubset 𝓘(ℝ, E) L ↔ ∃ (n : ℕ) (e : Fin n → Circle → M),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧ L = ⋃ i, range (e i) := by
  constructor
  · rintro ⟨n, K, rfl⟩
    exact ⟨n, K.toCircle, K.isSmoothEmbedding_toCircle, K.pairwise_disjoint_range_toCircle,
      K.carrier_eq_iUnion_range_toCircle⟩
  · rintro ⟨n, e, he, hd, rfl⟩
    exact ⟨n, Link.ofCircle e he hd, Link.carrier_ofCircle e he hd⟩

end Circles

section Examples

/-- Example (a round circle). The unit circle of the plane `z = 0` of 3-space is a link. -/
theorem isLinkSubset_unitCircle :
    IsLinkSubset 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} :=
  ⟨1, unknot, Standard.Sanity.carrier_unknot⟩

/-- Example (unlinked circles). The union of the `r` circles of radius `1/4` of the plane `z = 0`
of 3-space with centres `(0, 0, 0)`, …, `(r - 1, 0, 0)` is a link: the link of `r` unlinked
components. -/
theorem isLinkSubset_circles (r : ℕ) :
    IsLinkSubset 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | ∃ i : Fin r, (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 = 1 / 16 ∧
        p 2 = 0} :=
  ⟨r, trivialLink r, Standard.Sanity.carrier_trivialLink r⟩

/-- Example (the trefoil). The torus knot `T(2, 3)` of the 3-sphere, the set of the points
`(z₁, z₂)` of the unit sphere of `ℂ²` with `|z₁|² = |z₂|² = 1/2` and `(√2 z₁)² = (√2 z₂)³`, is a
link. -/
theorem isLinkSubset_trefoil :
    IsLinkSubset (𝓡 3)
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
          (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ (2 : ℤ) = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ (3 : ℤ)} :=
  ⟨1, torusKnot 2 3 (by decide), Set.ext fun x => mem_carrier_torusKnot_iff 2 3 (by decide) x⟩

/-- Example (the figure-eight knot). The image of the figure-eight knot in the 3-sphere is a
link. -/
theorem isLinkSubset_figureEight : IsLinkSubset (𝓡 3) figureEight.toSphere.carrier :=
  isLinkSubset_carrier _

/-- Non-example (an arc). The segment from `(0, 0, 0)` to `(1, 0, 0)` of 3-space, a compact
submanifold of dimension one which is an arc, is not a link: the first coordinate is injective
on it. -/
theorem not_isLinkSubset_segment :
    ¬ IsLinkSubset 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 0 ∧ p 2 = 0} := fun h => by
  refine h.not_injOn ⟨0, by simp⟩ (f := fun p => p 0)
    ((EuclideanSpace.proj (0 : Fin 3)).continuous) ?_
  rintro p ⟨-, -, hp1, hp2⟩ q ⟨-, -, hq1, hq2⟩ hpq
  ext j
  fin_cases j
  · exact hpq
  · exact hp1.trans hq1.symm
  · exact hp2.trans hq2.symm

/-- Non-example (a subset which is not compact). The whole of 3-space is not a link. -/
theorem not_isLinkSubset_univ :
    ¬ IsLinkSubset 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
  fun h => noncompact_univ _ h.isCompact

/-- Non-example (a curve which is not smooth). The bent circle of the 3-sphere, the image of a
great circle under a homeomorphism of the sphere which gives it a corner, is a closed curve but
not a link: it is not a smooth submanifold. -/
theorem not_isLinkSubset_bentCircle : ¬ IsLinkSubset (𝓡 3) bentCircle := fun h => by
  have hc : IsConnected bentCircle := by
    have h1 : IsConnected SphereTube.greatCircle.carrier := by
      have h2 : SphereTube.greatCircle.carrier = range (SphereTube.greatCircle 0) := by
        ext x
        rw [Link.mem_carrier]
        exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩,
          fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
      rw [h2]
      exact Link.isConnected_range _ 0
    exact h1.image _ bend.continuous.continuousOn
  obtain ⟨K, hK⟩ := h.exists_knot_of_isConnected hc
  refine not_exists_carrier_eq_bentCircle ⟨K, ?_⟩
  rw [← hK]
  ext x
  rw [Link.mem_carrier]
  exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

end Examples

end Knot
