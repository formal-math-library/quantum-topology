import Canon.Lemmas.ComplementaryLemmas.JanichSum
import Canon.Lemmas.ComplementaryLemmas.UnitCube.Points
import Canon.Lemmas.ComplementaryLemmas.UnitCube.Sides

/-!
# Two opposite sides of the unit cube together

The union of the sides `xᵢ = 0` and `xᵢ = 1` of the cube `[0,1]^k` is the image of a product as
well, with two copies of the cube of the coordinates before `i` as first factor.

## Main definitions

* `ComplementaryLemmas.UnitCube.insertEnds`: the product map onto the two opposite sides.

## Main results

* `ComplementaryLemmas.UnitCube.isSmoothEmbedding_insertEnds`: this map is a smooth embedding.
* `ComplementaryLemmas.UnitCube.range_insertEnds`: its image is the union of the two sides.
* `ComplementaryLemmas.UnitCube.exists_isSmoothEmbedding_ends`: two points as the same ends of two disjoint
  intervals.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

namespace UnitCube

variable {k : ℕ}

/-- The two copies of the cube of the coordinates before `i`, times the cube of the coordinates
after `i`, as the two sides `xᵢ = 0` and `xᵢ = 1`. -/
def insertEnds (i : Fin k)
    (p : (UnitCube i ⊕ UnitCube i) × (Fin (k - 1 - i) → unitInterval)) : UnitCube k :=
  p.1.elim (fun x => insertAt i 0 (x, p.2)) fun x => insertAt i 1 (x, p.2)

/-- The first copy goes to the side `xᵢ = 0`. -/
@[simp] theorem insertEnds_inl (i : Fin k) (x : UnitCube i)
    (q : Fin (k - 1 - i) → unitInterval) : insertEnds i (Sum.inl x, q) = insertAt i 0 (x, q) := rfl

/-- The second copy goes to the side `xᵢ = 1`. -/
@[simp] theorem insertEnds_inr (i : Fin k) (x : UnitCube i)
    (q : Fin (k - 1 - i) → unitInterval) : insertEnds i (Sum.inr x, q) = insertAt i 1 (x, q) := rfl

/-- The image of the product map is the union of the two sides. -/
theorem range_insertEnds (i : Fin k) : range (insertEnds i) = side i 0 ∪ side i 1 := by
  have h0 : range (insertAt i 0) = side i 0 := range_insertAt i 0
  have h1 : range (insertAt i 1) = side i 1 := range_insertAt i 1
  rw [← h0, ← h1]
  ext z
  constructor
  · rintro ⟨⟨x | x, q⟩, rfl⟩
    · exact Or.inl ⟨(x, q), rfl⟩
    · exact Or.inr ⟨(x, q), rfl⟩
  · rintro (⟨⟨x, q⟩, rfl⟩ | ⟨⟨x, q⟩, rfl⟩)
    · exact ⟨(Sum.inl x, q), rfl⟩
    · exact ⟨(Sum.inr x, q), rfl⟩

/-- The product map is continuous. -/
theorem continuous_insertEnds (i : Fin k) : Continuous (insertEnds i) := by
  have h : Continuous fun p : (UnitCube i × (Fin (k - 1 - i) → unitInterval)) ⊕
      (UnitCube i × (Fin (k - 1 - i) → unitInterval)) =>
        p.elim (insertAt i 0) (insertAt i 1) :=
    (continuous_insertAt i 0).sumElim (continuous_insertAt i 1)
  refine (h.comp (Homeomorph.sumProdDistrib (X := UnitCube i) (Y := UnitCube i)
    (Z := Fin (k - 1 - i) → unitInterval)).continuous).congr ?_
  rintro ⟨x | x, q⟩ <;> rfl

/-- The product map is injective. -/
theorem insertEnds_injective (i : Fin k) : Function.Injective (insertEnds i) := by
  have h01 : ∀ p q, insertAt i 0 p ≠ insertAt i 1 q := fun p q h => by
    have h' := congrArg (fun x : UnitCube k => x.coord i) h
    simp only [coord_insertAt_self] at h'
    exact zero_ne_one h'
  rintro ⟨x | x, q⟩ ⟨y | y, r⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (insertAt_injective i 0 h)
    rfl
  · exact absurd h (h01 _ _)
  · exact absurd h.symm (h01 _ _)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (insertAt_injective i 1 h)
    rfl

/-- The product map onto two opposite sides is a smooth embedding. -/
theorem isSmoothEmbedding_insertEnds (i : Fin k) :
    IsSmoothEmbedding ((modelWithCornersEuclideanQuadrant i).prod
        (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
      (modelWithCornersEuclideanQuadrant k) ∞ (insertEnds i) := by
  have : IsManifold ((modelWithCornersEuclideanQuadrant i).prod
      (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1)) ∞
      ((UnitCube i ⊕ UnitCube i) × (Fin (k - 1 - i) → unitInterval)) := inferInstance
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun p => ?_⟩,
    ((continuous_insertEnds i).isClosedEmbedding (insertEnds_injective i)).isEmbedding⟩
  have h0 : ((0 : unitInterval) : ℝ) = 0 ∨ ((0 : unitInterval) : ℝ) = 1 := Or.inl rfl
  have h1 : ((1 : unitInterval) : ℝ) = 0 ∨ ((1 : unitInterval) : ℝ) = 1 := Or.inr rfl
  refine IsImmersionAtOfComplement.mk_of_charts (insertLinear i)
    (chartAt _ p) (chartAt _ (insertEnds i p)) (mem_chart_source _ p)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
  · obtain ⟨x | x, r⟩ := p
    · rintro ⟨y, s⟩ ⟨hy, hs⟩
      have hy : y ∈ (chartAt (EuclideanQuadrant i) (Sum.inl x : UnitCube i ⊕ UnitCube i)).source :=
        hy
      rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
      obtain ⟨y, hy', rfl⟩ := hy
      exact insertAt_mem_source i h0 (x, r) (y, s) hy' fun l => hs l (mem_univ l)
    · rintro ⟨y, s⟩ ⟨hy, hs⟩
      have hy : y ∈ (chartAt (EuclideanQuadrant i) (Sum.inr x : UnitCube i ⊕ UnitCube i)).source :=
        hy
      rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
      obtain ⟨y, hy', rfl⟩ := hy
      exact insertAt_mem_source i h1 (x, r) (y, s) hy' fun l => hs l (mem_univ l)
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq]
    obtain ⟨x | x, r⟩ := p
    · obtain ⟨y, s⟩ := q
      have hy : y ∈ (chartAt (EuclideanQuadrant i) (Sum.inl x : UnitCube i ⊕ UnitCube i)).source :=
        hq.1
      rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
      obtain ⟨y, hy', rfl⟩ := hy
      refine (chartAt_insertAt i h0 (x, r) (y, s)).trans ?_
      rw [← sum_chartAt_inl_apply (M' := UnitCube i)]
      rfl
    · obtain ⟨y, s⟩ := q
      have hy : y ∈ (chartAt (EuclideanQuadrant i) (Sum.inr x : UnitCube i ⊕ UnitCube i)).source :=
        hq.1
      rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
      obtain ⟨y, hy', rfl⟩ := hy
      refine (chartAt_insertAt i h1 (x, r) (y, s)).trans ?_
      rw [← sum_chartAt_inr_apply (M := UnitCube i)]
      rfl

/-- Two points as the same ends of two disjoint intervals. -/
theorem exists_isSmoothEmbedding_ends (a : unitInterval) (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) :
    ∃ e : (UnitCube 0 ⊕ UnitCube 0) × (Fin 0 → unitInterval) → UnitCube 1 ⊕ UnitCube 1,
      IsSmoothEmbedding ((modelWithCornersEuclideanQuadrant 0).prod
          (ModelWithCorners.pi fun _ : Fin 0 => 𝓡∂ 1))
        (modelWithCornersEuclideanQuadrant 1) ∞ e ∧
        range e = Sum.inl '' side 0 (a : ℝ) ∪ Sum.inr '' side 0 (a : ℝ) := by
  have h0 : ∀ p, (chartAt (EuclideanQuadrant 1) (insertAt (k := 1) 0 a p)
      (insertAt (k := 1) 0 a p)).1 = 0 := fun p => by
    ext j
    obtain rfl := Subsingleton.elim j 0
    exact (vertexChart_self_eq_zero _ _).2 (mem_ends.2 (by rw [coord_insertAt_self]; exact ha))
  refine ⟨fun p => p.1.map (fun x => insertAt (k := 1) 0 a (x, p.2)) fun x =>
    insertAt (k := 1) 0 a (x, p.2), isSmoothEmbedding_of_vertices _ ?_ ?_, ?_⟩
  · rintro ⟨x | x, q⟩ ⟨y | y, r⟩ h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (insertAt_injective (k := 1) 0 a (Sum.inl_injective h))
      rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (insertAt_injective (k := 1) 0 a (Sum.inr_injective h))
      rfl
  · rintro ⟨x | x, q⟩
    · exact (congrArg Subtype.val
        (sum_chartAt_inl_apply (H := EuclideanQuadrant 1) (M' := UnitCube 1))).trans (h0 _)
    · exact (congrArg Subtype.val
        (sum_chartAt_inr_apply (H := EuclideanQuadrant 1) (M := UnitCube 1))).trans (h0 _)
  · rw [← show range (insertAt (k := 1) 0 a) = side 0 (a : ℝ) from range_insertAt (k := 1) 0 a]
    ext z
    constructor
    · rintro ⟨⟨x | x, q⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨(x, q), rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨(x, q), rfl⟩, rfl⟩
    · rintro (⟨_, ⟨⟨x, q⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨x, q⟩, rfl⟩, rfl⟩)
      · exact ⟨(Sum.inl x, q), rfl⟩
      · exact ⟨(Sum.inr x, q), rfl⟩

end UnitCube

end ComplementaryLemmas
