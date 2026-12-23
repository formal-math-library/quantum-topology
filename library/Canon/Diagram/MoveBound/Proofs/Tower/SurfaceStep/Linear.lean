/-
Maps linear in the weights of placed simplices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces

/-!
# Linear extensions

Values at the points of placed simplices extend to the union of their hulls, affinely on each of
them.  Two placed faces meet in the hull of their common points.

## Main definitions

* `LowDimensionalTopology.Tower.linearExtend`: the extension.

## Main results

* `LowDimensionalTopology.Tower.linearExtend_sum`, `LowDimensionalTopology.Tower.HasUniqueWeights.exists_affineMap`:
  its value and its affine pieces.
* `LowDimensionalTopology.Tower.HasUniqueWeights.mem_inter`: faces meet in common faces.
* `LowDimensionalTopology.Tower.HasUniqueWeights.of_faces`: faces are placed.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {T : Finset (Finset V)} {s t : Finset V} {u : V → ℝ} {h : V → W} {z : V}

open scoped Classical in
/-- The extension of values on the points of a family, linear in the weights. -/
def linearExtend (T : Finset (Finset V)) (h : V → W) (z : V) : W :=
  if hz : ∃ (t : Finset V) (u : V → ℝ), t ∈ T ∧ IsWeight t u ∧ ∑ x ∈ t, u x • x = z then
    ∑ x ∈ hz.choose, hz.choose_spec.choose x • h x
  else 0

/-- The value of the extension at given weights. -/
theorem linearExtend_sum (hT : HasUniqueWeights T) (ht : t ∈ T) (hu : IsWeight t u) :
    linearExtend T h (∑ x ∈ t, u x • x) = ∑ x ∈ t, u x • h x := by
  classical
  have hz : ∃ (s : Finset V) (v : V → ℝ), s ∈ T ∧ IsWeight s v ∧
      ∑ x ∈ s, v x • x = ∑ x ∈ t, u x • x := ⟨t, u, ht, hu, rfl⟩
  rw [linearExtend, dif_pos hz]
  have key : ∀ (s : Finset V) (v : V → ℝ), s ∈ T → IsWeight s v →
      ∑ x ∈ s, v x • x = ∑ x ∈ t, u x • x → ∑ x ∈ s, v x • h x = ∑ x ∈ t, u x • h x := by
    intro s v hs hv hsum
    obtain rfl := hT hs ht hv hu hsum
    refine (Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_).trans
      (Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_).symm
    · rw [hv.support x hx, zero_smul]
    · rw [hu.support x hx, zero_smul]
  obtain ⟨hs, hv, hsum⟩ := hz.choose_spec.choose_spec
  exact key _ _ hs hv hsum

/-- The extension has the given values at the points. -/
theorem linearExtend_apply (hT : HasUniqueWeights T) (ht : t ∈ T) (hz : z ∈ t) :
    linearExtend T h z = h z := by
  classical
  obtain ⟨hw, hsum⟩ := isWeight_single hz
  have := linearExtend_sum (h := h) hT ht hw
  rw [hsum] at this
  simpa [ite_smul, hz] using this

/-- **The pieces of the extension.** -/
theorem HasUniqueWeights.exists_affineMap [FiniteDimensional ℝ V] (hT : HasUniqueWeights T)
    (ht : t ∈ T) (h : V → W) :
    ∃ A : V →ᵃ[ℝ] W, EqOn (linearExtend T h) A (convexHull ℝ (t : Set V)) := by
  classical
  let A : (t → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ fun x : t => (x : V)
  let M : (t → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ fun x : t => h x
  have hext : ∀ w ∈ stdSimplex ℝ t, IsWeight t (fun x => if hx : x ∈ t then w ⟨x, hx⟩ else 0) := by
    rintro w ⟨hw0, hw1⟩
    refine ⟨fun x => ?_, fun x hx => dif_neg hx, ?_⟩
    · split_ifs
      exacts [hw0 _, le_rfl]
    · rw [← Finset.sum_coe_sort]
      simpa using hw1
  obtain ⟨B, hB⟩ := exists_affine_leftInverse (convex_stdSimplex ℝ t) A.toAffineMap
    fun w hw w' hw' e => by
      refine funext fun x => ?_
      have h := congrFun (hT ht ht (hext w hw) (hext w' hw') (by
        rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort t]
        simpa [A, Fintype.linearCombination_apply] using e)) x
      simpa [x.2] using h
  refine ⟨M.toAffineMap.comp B, fun z hz => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hz
  have hw : (fun x : t => u x) ∈ stdSimplex ℝ t :=
    ⟨fun x => hu.nonneg x, (Finset.sum_coe_sort t u).trans hu.sum⟩
  have hBu := hB _ hw
  rw [LinearMap.coe_toAffineMap, show A (fun x : t => u x) = ∑ x ∈ t, u x • x by
    simpa [A, Fintype.linearCombination_apply] using Finset.sum_coe_sort t fun x => u x • x] at hBu
  rw [linearExtend_sum hT ht hu, AffineMap.comp_apply, hBu, LinearMap.coe_toAffineMap]
  simpa [M, Fintype.linearCombination_apply] using
    (Finset.sum_coe_sort t fun x => u x • h x).symm

/-- Faces of placed simplices are placed. -/
theorem HasUniqueWeights.of_faces (hT : HasUniqueWeights T) {Z : Finset (Finset V)}
    (hZ : ∀ e ∈ Z, ∃ t ∈ T, e ⊆ t) : HasUniqueWeights Z := by
  intro s hs t ht u v hu hv huv
  obtain ⟨s', hs', hss⟩ := hZ s hs
  obtain ⟨t', ht', htt⟩ := hZ t ht
  exact hT hs' ht' (hu.mono hss).1 (hv.mono htt).1
    ((hu.mono hss).2.trans (huv.trans (hv.mono htt).2.symm))

/-- The boundary edges of placed triangles are placed. -/
theorem hasUniqueWeights_boundary [DecidableEq V] (hT : HasUniqueWeights T) :
    HasUniqueWeights (TriangleSurface.boundary T) :=
  hT.of_faces fun _ he => (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).2

/-- **Common faces.** -/
theorem HasUniqueWeights.mem_inter [DecidableEq V] (hT : HasUniqueWeights T) {s₀ t₀ : Finset V}
    (hs₀ : s₀ ∈ T) (ht₀ : t₀ ∈ T) (hs : s ⊆ s₀) (ht : t ⊆ t₀)
    (hzs : z ∈ convexHull ℝ (s : Set V)) (hzt : z ∈ convexHull ℝ (t : Set V)) :
    z ∈ convexHull ℝ ((s ∩ t : Finset V) : Set V) := by
  obtain ⟨u, hu, hu'⟩ := mem_convexHull_iff_exists_weight.1 hzs
  obtain ⟨v, hv, hv'⟩ := mem_convexHull_iff_exists_weight.1 hzt
  obtain ⟨hu₀, hsum₀⟩ := hu.mono hs
  obtain ⟨hv₀, hsum₁⟩ := hv.mono ht
  obtain rfl := hT hs₀ ht₀ hu₀ hv₀ (by rw [hsum₀, hu', hsum₁, hv'])
  have hout : ∀ x ∈ s, x ∉ s ∩ t → u x = 0 := fun x hx hxi =>
    hv.support x fun hxt => hxi (Finset.mem_inter.2 ⟨hx, hxt⟩)
  refine mem_convexHull_iff_exists_weight.2 ⟨u, ⟨hu.nonneg, fun x hx => ?_, ?_⟩, ?_⟩
  · by_cases hxs : x ∈ s
    exacts [hout x hxs hx, hu.support x hxs]
  · rw [← hu.sum]
    exact Finset.sum_subset Finset.inter_subset_left hout
  · rw [← hu']
    exact Finset.sum_subset Finset.inter_subset_left fun x hx hxi => by
      rw [hout x hx hxi, zero_smul]

end LowDimensionalTopology.Tower
