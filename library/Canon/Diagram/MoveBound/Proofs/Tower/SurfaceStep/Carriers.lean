/-
The vertices of positive weight of the points of placed simplices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Linear

/-!
# Carriers

A point of placed simplices has positive weights at the vertices of its carrier, which lies in
every simplex and every face that holds the point.  A map linear in the weights takes carrier
vertices to carrier vertices, and two points of one simplex lie in every simplex that holds their
middle.

## Main definitions

* `LowDimensionalTopology.Tower.IsCarrierVertex`: a vertex of positive weight.
-/

open Set Finset

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {S : Finset (Finset V)} {R : Finset (Finset W)} {s e : Finset V} {z x : V}

/-- The point `z` has a positive weight at `x` in one of the simplices. -/
def IsCarrierVertex (S : Finset (Finset V)) (z x : V) : Prop :=
  ∃ s ∈ S, ∃ u, IsWeight s u ∧ ∑ y ∈ s, u y • y = z ∧ 0 < u x

/-- A point has a carrier vertex in each simplex that holds it. -/
theorem exists_isCarrierVertex (hs : s ∈ S) (hz : z ∈ convexHull ℝ (s : Set V)) :
    ∃ x ∈ s, IsCarrierVertex S z x := by
  obtain ⟨u, hu, hsum⟩ := mem_convexHull_iff_exists_weight.1 hz
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.sum.trans_ne one_ne_zero)
  exact ⟨x, hx, s, hs, u, hu, hsum, (hu.nonneg x).lt_of_ne' hne⟩

/-- **Carriers lie in the faces** that hold the point. -/
theorem IsCarrierVertex.mem_of_mem_convexHull (hS : HasUniqueWeights S)
    (h : IsCarrierVertex S z x) (hs : s ∈ S) (he : e ⊆ s)
    (hz : z ∈ convexHull ℝ (e : Set V)) : x ∈ e := by
  obtain ⟨t, ht, u, hu, hsum, hpos⟩ := h
  obtain ⟨v, hv, hv'⟩ := mem_convexHull_iff_exists_weight.1 hz
  obtain ⟨hv₀, hsum₀⟩ := hv.mono he
  obtain rfl := hS ht hs hu hv₀ (by rw [hsum, hsum₀, hv'])
  exact by_contra fun hx => hpos.ne' (hv.support x hx)

/-- An affine map on a combination. -/
theorem affineMap_weight_sum (A : V →ᵃ[ℝ] W) {u : V → ℝ} (hu : IsWeight e u) :
    A (∑ y ∈ e, u y • y) = ∑ y ∈ e, u y • A y := by
  have hA : ∀ y, A y = A.linear y + A 0 := fun y => congrFun A.decomp y
  rw [hA, map_sum]
  simp only [map_smul]
  conv_rhs => enter [2, y]; rw [hA y, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hu.sum, one_smul]

/-- The linear extension is linear in the weights on a part of one of its simplices. -/
theorem linearExtend_sum_of_subset [FiniteDimensional ℝ V] (hS : HasUniqueWeights S) (hs : s ∈ S)
    (he : convexHull ℝ (e : Set V) ⊆ convexHull ℝ (s : Set V)) (g : V → W) {u : V → ℝ}
    (hu : IsWeight e u) :
    linearExtend S g (∑ y ∈ e, u y • y) = ∑ y ∈ e, u y • linearExtend S g y := by
  obtain ⟨A, hA⟩ := hS.exists_affineMap hs g
  rw [hA (he (mem_convexHull_iff_exists_weight.2 ⟨u, hu, rfl⟩)), affineMap_weight_sum A hu]
  exact Finset.sum_congr rfl fun y hy => by rw [hA (he (subset_convexHull ℝ _ hy))]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **Weights carried over**: the image of a point of positive weight is a carrier vertex. -/
theorem isCarrierVertex_map [DecidableEq W] {u : V → ℝ} (hu : IsWeight e u) (hx : 0 < u x)
    {g : V → W} {r : Finset W} (hr : r ∈ R) (hg : ∀ y ∈ e, g y ∈ r) :
    IsCarrierVertex R (∑ y ∈ e, u y • g y) (g x) := by
  have hxe : x ∈ e := by_contra fun h => hx.ne' (hu.support x h)
  refine ⟨r, hr, fun w => ∑ y ∈ e with g y = w, u y, ⟨fun w => Finset.sum_nonneg fun y _ =>
    hu.nonneg y, fun w hw => Finset.sum_eq_zero fun y hy => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨hye, rfl⟩ := Finset.mem_filter.1 hy
    exact absurd (hg y hye) hw
  · rw [Finset.sum_fiberwise_of_maps_to hg, hu.sum]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := g) hg fun y => u y • g y]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  · exact hx.trans_le (Finset.single_le_sum (f := u) (fun y _ => hu.nonneg y)
      (Finset.mem_filter.2 ⟨hxe, rfl⟩))

/-- **Middles.**  Two points of one simplex lie in every simplex that holds their middle. -/
theorem mem_convexHull_of_middle (hS : HasUniqueWeights S) {r r' : Finset V} (hr : r ∈ S)
    (hr' : r' ∈ S) {a b : V} (ha : a ∈ convexHull ℝ (r : Set V))
    (hb : b ∈ convexHull ℝ (r : Set V))
    (hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ convexHull ℝ (r' : Set V)) :
    a ∈ convexHull ℝ (r' : Set V) := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 ha
  obtain ⟨v, hv, rfl⟩ := mem_convexHull_iff_exists_weight.1 hb
  obtain ⟨w, hw, hw'⟩ := mem_convexHull_iff_exists_weight.1 hm
  have hmid : IsWeight r fun y => (1 / 2 : ℝ) * u y + (1 / 2 : ℝ) * v y :=
    ⟨fun y => by have := hu.nonneg y; have := hv.nonneg y; positivity,
      fun y hy => by simp [hu.support y hy, hv.support y hy],
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.sum, hv.sum]; norm_num⟩
  have heq := hS hr' hr hw hmid (by
    rw [hw']
    simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum])
  have hout : ∀ y ∈ r, y ∉ r ∩ r' → u y = 0 := fun y hy hyr => by
    have h0 : (1 / 2 : ℝ) * u y + (1 / 2 : ℝ) * v y = 0 :=
      (congrFun heq y).symm.trans (hw.support y fun h => hyr (Finset.mem_inter.2 ⟨hy, h⟩))
    have := hu.nonneg y
    have := hv.nonneg y
    linarith
  have hu' : IsWeight (r ∩ r') u :=
    ⟨hu.nonneg, fun y hy => if hyr : y ∈ r then hout y hyr hy else hu.support y hyr,
      (Finset.sum_subset Finset.inter_subset_left hout).trans hu.sum⟩
  refine convexHull_mono (by exact_mod_cast Finset.inter_subset_right (s₁ := r) (s₂ := r'))
    (mem_convexHull_iff_exists_weight.2 ⟨u, hu', ?_⟩)
  exact Finset.sum_subset Finset.inter_subset_left fun y hy hyr => by
    rw [hout y hy hyr, zero_smul]

end LowDimensionalTopology.Tower
