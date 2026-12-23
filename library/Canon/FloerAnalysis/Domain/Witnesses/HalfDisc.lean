/-
The half-plane cut by a ray orthogonal to its edge, and charts of a surface at the end of an arc on
its boundary.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The quarters at the end of an arc on the boundary

The half-plane `0 ≤ v 0` is cut by the ray `v 1 = 0` into two quarter-planes; a slit from its edge
does not cut it.  A chart onto its half disc of radius one, at a point of the boundary of a surface
where an arc ends, in which the arc is the ray, cuts a neighbourhood of the point into two quarters.
They do not depend on the chart.

## Main results

* `FloerAnalysis.HalfDisc.components_ray`: the quarter-planes are the components of the half-plane
  off the ray.
* `FloerAnalysis.HalfDisc.exists_perm`: the quarters of two such charts at one point correspond by
  a permutation.
-/

open Set Topology

namespace FloerAnalysis.HalfDisc

/-- The ray in the half-plane that is orthogonal to its edge. -/
def ray : Set (EuclideanHalfSpace 2) := {v | v.val 1 = 0}

/-- The quarter-plane `j`, on one side of the ray. -/
def side (j : Fin 2) : Set (EuclideanHalfSpace 2) := {v | 0 < (-1 : ℝ) ^ j.val * v.val 1}

/-- The quarter `j` of the half disc of radius `r`. -/
def quarter (r : ℝ) (j : Fin 2) : Set (EuclideanHalfSpace 2) := {v | ‖v.val‖ < r} ∩ side j

/-- A quarter-plane is convex. -/
theorem convex_image_side (j : Fin 2) : Convex ℝ (Subtype.val '' side j) := by
  have h : Subtype.val '' side j = (fun x : EuclideanSpace ℝ (Fin 2) =>
      (x 0, (-1 : ℝ) ^ j.val * x 1)) ⁻¹' (Ici 0 ×ˢ Ioi 0) :=
    ext fun x => ⟨fun ⟨v, hv, h⟩ => h ▸ ⟨v.2, hv⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  rw [h]
  refine ((convex_Ici 0).prod (convex_Ioi 0)).is_linear_preimage ⟨fun x y => ?_, fun c x => ?_⟩
  · simp [mul_add]
  · simp [mul_left_comm]

/-- The quarters are connected. -/
theorem isPreconnected_quarter (r : ℝ) (j : Fin 2) : IsPreconnected (quarter r j) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : Subtype.val '' quarter r j = Metric.ball 0 r ∩ Subtype.val '' side j := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by simpa using hv.1, v, hv.2, rfl⟩
    · rintro ⟨hr, v, hv, rfl⟩
      exact ⟨v, ⟨by simpa using hr, hv⟩, rfl⟩
  exact h ▸ ((convex_ball 0 r).inter (convex_image_side j)).isPreconnected

/-- A point of the half-plane off the ray lies in a quarter-plane. -/
theorem exists_mem_side {v : EuclideanHalfSpace 2} (h : v ∉ ray) : ∃ j, v ∈ side j := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨1, by simpa [side] using h⟩
  · exact ⟨0, by simpa [side] using h⟩

/-- The quarter-planes do not meet the ray. -/
theorem notMem_ray_of_mem_side {v : EuclideanHalfSpace 2} {j : Fin 2} (hv : v ∈ side j) :
    v ∉ ray := fun h => by
  rw [side, mem_ofPred_eq, show v.val 1 = 0 from h, mul_zero] at hv
  exact lt_irrefl _ hv

/-- The two quarter-planes are disjoint. -/
theorem eq_of_mem_side {i j : Fin 2} {v : EuclideanHalfSpace 2} (hi : v ∈ side i)
    (hj : v ∈ side j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [side] at hi hj; linarith)

/-- A quarter has points as near to the centre as one likes. -/
theorem exists_mem_quarter_norm_lt (j : Fin 2) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ quarter 1 j, ‖v.val‖ < r := by
  set t := min (r / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have hn : ‖(!₂[0, (-1) ^ j.val * t] : EuclideanSpace ℝ (Fin 2))‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [ht0.le]
  refine ⟨⟨!₂[0, (-1) ^ j.val * t], by simp⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hn.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  · simpa [side, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] using ht0
  · exact hn.trans_lt ((min_le_left _ _).trans_lt (by linarith))

/-- A quarter-plane is not empty. -/
theorem side_nonempty (j : Fin 2) : (side j).Nonempty :=
  let ⟨v, hv, _⟩ := exists_mem_quarter_norm_lt j one_pos
  ⟨v, hv.2⟩

/-- Different quarter-planes are different sets. -/
theorem side_injective : Function.Injective side := fun i _ h =>
  eq_of_mem_side (side_nonempty i).some_mem (h ▸ (side_nonempty i).some_mem)

/-- A quarter-plane is contractible. -/
theorem contractibleSpace_side (j : Fin 2) : ContractibleSpace ↥(side j) := by
  have h : ContractibleSpace ↥(Subtype.val '' side j) :=
    (convex_image_side j).contractibleSpace ((side_nonempty j).image _)
  exact (IsEmbedding.subtypeVal.homeomorphImage (side j)).contractibleSpace

/-- The component of a point off the ray is its quarter-plane. -/
theorem connectedComponentIn_ray {v : EuclideanHalfSpace 2} {j : Fin 2} (hv : v ∈ side j) :
    connectedComponentIn rayᶜ v = side j := by
  have hconn : IsPreconnected (side j) :=
    IsInducing.subtypeVal.isPreconnected_image.1 (convex_image_side j).isPreconnected
  refine Subset.antisymm (fun w hw => ?_)
    (hconn.subset_connectedComponentIn hv fun _ => notMem_ray_of_mem_side)
  by_contra hlt
  have hcont : Continuous fun w : EuclideanHalfSpace 2 => (-1 : ℝ) ^ j.val * w.val 1 :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
  obtain ⟨u, hu, h⟩ := isPreconnected_connectedComponentIn.intermediate_value hw
    (mem_connectedComponentIn (notMem_ray_of_mem_side hv)) hcont.continuousOn
    ⟨not_lt.1 hlt, le_of_lt hv⟩
  exact connectedComponentIn_subset _ _ hu (show u.val 1 = 0 by simpa using h)

/-- The quarter-planes are the components of the half-plane off the ray. -/
theorem components_ray : connectedComponentIn rayᶜ '' rayᶜ = range side := by
  ext R
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj⟩ := exists_mem_side hv
    exact ⟨j, (connectedComponentIn_ray hj).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := side_nonempty j
    exact ⟨v, notMem_ray_of_mem_side hv, connectedComponentIn_ray hv⟩

/-- A slit in the half-plane that starts at its edge. -/
def slit : Set (EuclideanHalfSpace 2) := {v | v.val 1 = 0 ∧ v.val 0 ≤ 1}

/-- The half-plane without the slit is contractible: it is star-shaped about a point behind the
slit. -/
theorem contractibleSpace_compl_slit : ContractibleSpace ↥slitᶜ := by
  have h : StarConvex ℝ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) (Subtype.val '' slitᶜ) := by
    rintro _ ⟨v, hv, rfl⟩ s t hs ht hst
    refine ⟨⟨s • !₂[2, 0] + t • v.val, ?_⟩, fun h => hv ?_, rfl⟩
    · simpa using add_nonneg (mul_nonneg hs zero_le_two) (mul_nonneg ht v.2)
    · obtain ⟨h1, h0⟩ : s * 0 + t * v.val 1 = 0 ∧ s * 2 + t * v.val 0 ≤ 1 := h
      have ht0 : 0 < t := ht.lt_of_ne' fun ht0 => by rw [ht0] at h0 hst; linarith
      exact ⟨by simpa [ht0.ne'] using h1, le_of_mul_le_mul_left (by linarith) ht0⟩
  have := h.contractibleSpace ⟨_, ⟨!₂[2, 0], by simp⟩, fun h => absurd h.2 (by simp), rfl⟩
  exact (IsEmbedding.subtypeVal.homeomorphImage slitᶜ).contractibleSpace

/-- Small half discs are neighbourhoods of the centre, and every neighbourhood holds one. -/
theorem mem_nhds_zero_iff {U : Set (EuclideanHalfSpace 2)} :
    U ∈ 𝓝 (0 : EuclideanHalfSpace 2) ↔
      ∃ r > 0, {v : EuclideanHalfSpace 2 | ‖v.val‖ < r} ⊆ U := by
  have h0 : (0 : EuclideanHalfSpace 2).val = 0 := rfl
  rw [nhds_induced, h0, Metric.nhds_basis_ball.comap _ |>.mem_iff]
  simp only [preimage, Metric.mem_ball, dist_zero_right, gt_iff_lt]

/-- The half disc as a chart of the half-plane. -/
noncomputable def planeChart :
    OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
  OpenPartialHomeomorph.ofSet {v | ‖v.val‖ < 1}
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)

variable {S : Type*} [TopologicalSpace S] {A : Set S} {p : S}
  {c c' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

/-- The centre of the half disc has norm zero. -/
theorem norm_zero_lt : ‖(0 : EuclideanHalfSpace 2).val‖ < 1 := by
  change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1; simp

/-- A chart onto the half disc is centred at a point of the boundary. -/
theorem symm_zero_mem_boundary (hc : c.target = {v | ‖v.val‖ < 1}) :
    c.symm 0 ∈ TopManifold.boundary 2 S := by
  have h : (0 : EuclideanHalfSpace 2) ∈ c.target := hc ▸ norm_zero_lt
  exact ⟨c, c.map_target h, by rw [c.right_inv h]; rfl⟩

/-- Two charts onto the half disc with the same centre, in which a set is the axis, have the same
quarters near the centre, up to a permutation: every quarter of one chart meets the corresponding
quarter of the other. -/
theorem exists_perm (hc : c.target = {v | ‖v.val‖ < 1}) (h0 : c.symm 0 = p)
    (hA : ∀ v : EuclideanHalfSpace 2, ‖v.val‖ < 1 → (c.symm v ∈ A ↔ v.val 1 = 0))
    (hc' : c'.target = {v | ‖v.val‖ < 1}) (h0' : c'.symm 0 = p)
    (hA' : ∀ v : EuclideanHalfSpace 2, ‖v.val‖ < 1 → (c'.symm v ∈ A ↔ v.val 1 = 0)) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ j,
      (c.symm '' quarter 1 j ∩ c'.symm '' quarter 1 (σ j)).Nonempty := by
  have ht : (0 : EuclideanHalfSpace 2) ∈ c.target := hc ▸ norm_zero_lt
  have ht' : (0 : EuclideanHalfSpace 2) ∈ c'.target := hc' ▸ norm_zero_lt
  have hsrc : c'.symm 0 ∈ c.source := by rw [h0', ← h0]; exact c.map_target ht
  -- a small half disc of the second chart inside the domain of the first
  obtain ⟨ε, hε, hεs⟩ := mem_nhds_zero_iff.1
    ((c'.continuousAt_symm ht').preimage_mem_nhds (c.open_source.mem_nhds hsrc))
  set r := min ε 1
  have hr0 : 0 < r := lt_min hε one_pos
  have hr1 : ∀ {v : EuclideanHalfSpace 2}, ‖v.val‖ < r → ‖v.val‖ < 1 := fun h =>
    h.trans_le (min_le_right _ _)
  have hrs : ∀ {v : EuclideanHalfSpace 2}, ‖v.val‖ < r → c'.symm v ∈ c.source := fun h =>
    hεs (h.trans_le (min_le_left _ _))
  -- the transition map sends a small quarter into one quarter
  have hoff : ∀ {v : EuclideanHalfSpace 2} {j : Fin 2}, v ∈ quarter r j →
      ‖(c (c'.symm v)).val‖ < 1 ∧ c (c'.symm v) ∉ ray := by
    intro v j hv
    have h1 : ‖(c (c'.symm v)).val‖ < 1 := hc.subset (c.map_source (hrs hv.1))
    refine ⟨h1, fun h => notMem_ray_of_mem_side hv.2 ?_⟩
    have h2 := (hA _ h1).2 h
    rwa [c.left_inv (hrs hv.1), hA' v (hr1 hv.1)] at h2
  have hT : ∀ j' : Fin 2, ∃ j : Fin 2, ∀ v ∈ quarter r j', c (c'.symm v) ∈ quarter 1 j := by
    intro j'
    obtain ⟨v₀, hv₀, hv₀r⟩ := exists_mem_quarter_norm_lt j' hr0
    have hv₀ : v₀ ∈ quarter r j' := ⟨hv₀r, hv₀.2⟩
    obtain ⟨j, hj⟩ := exists_mem_side (hoff hv₀).2
    have hcont : ContinuousOn (fun v => c (c'.symm v)) (quarter r j') :=
      c.continuousOn.comp (c'.continuousOn_symm.mono fun v hv => hc' ▸ hr1 hv.1)
        fun v hv => hrs hv.1
    refine ⟨j, fun v hv => ⟨(hoff hv).1, ?_⟩⟩
    rw [← connectedComponentIn_ray hj]
    exact ((isPreconnected_quarter r j').image _ hcont).subset_connectedComponentIn
      ⟨v₀, hv₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact (hoff hw).2) ⟨v, hv, rfl⟩
  choose τ hτ using hT
  -- every quarter of the first chart is reached
  have hmeet : ∀ j : Fin 2, ∃ j' : Fin 2, τ j' = j ∧
      (c.symm '' quarter 1 j ∩ c'.symm '' quarter 1 j').Nonempty := by
    intro j
    have hV : c'.symm '' {v | ‖v.val‖ < r} ∈ 𝓝 (c.symm 0) := by
      rw [h0, ← h0']
      exact c'.symm.image_mem_nhds ht' (mem_nhds_zero_iff.2 ⟨r, hr0, subset_rfl⟩)
    obtain ⟨δ, hδ, hδs⟩ := mem_nhds_zero_iff.1 ((c.continuousAt_symm ht).preimage_mem_nhds hV)
    obtain ⟨v, hv, hvδ⟩ := exists_mem_quarter_norm_lt j hδ
    obtain ⟨w, hw, hwv⟩ := hδs hvδ
    have hw1 : w ∉ ray := fun h => by
      have h1 := (hA' w (hr1 hw)).2 h
      rw [hwv, hA v hv.1] at h1
      exact notMem_ray_of_mem_side hv.2 h1
    obtain ⟨j', hj'⟩ := exists_mem_side hw1
    have hτv := hτ j' w ⟨hw, hj'⟩
    rw [hwv, c.right_inv (hc ▸ hv.1)] at hτv
    exact ⟨j', eq_of_mem_side hτv.2 hv.2, c.symm v, ⟨v, hv, rfl⟩, w, ⟨hr1 hw, hj'⟩, hwv⟩
  choose σ hσ hmeet using hmeet
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1
    (Function.LeftInverse.injective hσ)), hmeet⟩

end FloerAnalysis.HalfDisc
