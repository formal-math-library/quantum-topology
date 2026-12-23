import Canon.Lemmas.BordismPresentation.StringNet.Moves.HalfStar
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Discs
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimList

/-!
# Rays leaving the shrunk square

A ray from an inner point of the square to a point of its rim leaves the shrunk square in one point.
In the coordinates of the shrunk square this point is near the end of the ray when the square is
shrunk a little.

## Main results

* `BordismPresentation.StringNets.exists_rayExit`: the point in which a ray leaves.
* `BordismPresentation.StringNets.mem_segment_of_rayExit`: up to there it is in the shrunk square.
* `BordismPresentation.StringNets.eventually_rayExit_mem`: it is near the end of the ray.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet

/-- The square shrunk towards its centre by the height `η`. -/
noncomputable abbrev shrink (η : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.homothety squareCentre (1 - 2 * η)

/-- Shrinking a point of a segment. -/
theorem shrink_segment_point (η : ℝ) (a b : ℂ) (r : ℝ) :
    shrink η (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * b) = (1 - r) • shrink η a + r • shrink η b :=
  affineMap_segment_point _ a b r

theorem shrink_inv {η : ℝ} (hη : η ≠ 1 / 2) (z : ℂ) :
    shrink η (AffineMap.homothety squareCentre (1 - 2 * η)⁻¹ z) = z := by
  have h : 1 - 2 * η ≠ 0 := fun h => hη (by linarith)
  rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ h]
  simp

theorem shrink_injective {η : ℝ} (hη : η ≠ 1 / 2) : Function.Injective (shrink η) := by
  have h : 1 - 2 * η ≠ 0 := fun h => hη (by linarith)
  intro x y e
  have := congrArg (AffineMap.homothety squareCentre (1 - 2 * η)⁻¹) e
  rw [← AffineMap.homothety_mul_apply, ← AffineMap.homothety_mul_apply, inv_mul_cancel₀ h] at this
  simpa using this

variable {η : ℝ} {m b : ℂ}

/-- **A ray from an inner point leaves the shrunk square.** -/
theorem exists_rayExit (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hm : m ∈ openUnitSquare)
    (hb : b ∈ unitSquare \ openUnitSquare) :
    ∃ q ∈ frontier unitSquare, ∃ r ∈ Ioo (0 : ℝ) 1,
      shrink η q = (1 - r) • shrink η m + r • b := by
  set b' := AffineMap.homothety squareCentre (1 - 2 * η)⁻¹ b with hb'
  have e : shrink η b' = b := shrink_inv hη.2.ne b
  have hout : b' ∉ unitSquare := fun h => hb.2 (e ▸ homothety_mem_openUnitSquare
    ⟨by linarith [hη.2], by linarith [hη.1]⟩ h)
  obtain ⟨r, hr, hq⟩ := exists_exit isPiece_unitSquare (interior_unitSquare.symm ▸ hm)
    fun h => hout (interior_subset h)
  refine ⟨_, hq, r, ⟨hr.1, hr.2.lt_of_ne fun h1 => hout ?_⟩, by rw [shrink_segment_point, e]⟩
  subst h1
  simpa using isPiece_unitSquare.frontier_subset hq

/-- The points of the ray in the shrunk square are those up to its exit. -/
theorem mem_segment_of_rayExit (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hm : m ∈ openUnitSquare) {q w : ℂ}
    (hq : q ∈ frontier unitSquare) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hqr : shrink η q = (1 - r) • shrink η m + r • b) (hw : w ∈ unitSquare)
    (hws : shrink η w = (1 - s) • shrink η m + s • b) : w ∈ segment ℝ m q := by
  have hm' : m ∈ interior unitSquare := interior_unitSquare.symm ▸ hm
  have key : ∀ t : ℝ, shrink η (((1 - t : ℝ) : ℂ) * m + (t : ℂ) * q) =
      (1 - t * r) • shrink η m + (t * r) • b := fun t => by
    rw [shrink_segment_point, hqr]
    module
  rcases le_or_gt s r with hle | hgt
  · refine mem_segment_iff_exists.2 ⟨s / r, ⟨div_nonneg hs hr.le, (div_le_one hr).2 hle⟩,
      shrink_injective hη.2.ne ?_⟩
    rw [key, div_mul_cancel₀ _ hr.ne', hws]
  · have hs0 := hr.trans hgt
    refine absurd (isPiece_unitSquare.convex.openSegment_interior_closure_subset_interior hm'
      (subset_closure hw) ⟨1 - r / s, r / s, sub_pos.2 ((div_lt_one hs0).2 hgt), div_pos hr hs0,
        sub_add_cancel 1 _, shrink_injective hη.2.ne ?_⟩) hq.2
    have := shrink_segment_point η m w (r / s)
    simp only [← Complex.real_smul] at this
    rw [this, hws, hqr]
    match_scalars <;> field_simp
    ring

/-- **The exit of a ray is near its end** in the coordinates of a slightly shrunk square. -/
theorem eventually_rayExit_mem {a : ℂ} (ha : a ∈ openUnitSquare)
    (hb : b ∈ unitSquare \ openUnitSquare) {N : Set ℂ} (hN : N ∈ 𝓝 b) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ frontier unitSquare, ∀ r ∈ Icc (0 : ℝ) 1,
      shrink η q = (1 - r) • a + r • b → q ∈ N := by
  set F : ℝ × ℝ → ℂ := fun p =>
    (1 - 2 * p.1)⁻¹ • ((1 - p.2) • a + p.2 • b - squareCentre) + squareCentre with hF
  have hc : ∀ r, ContinuousAt F (0, r) := fun r => by
    have h : ContinuousAt (fun p : ℝ × ℝ => (1 - 2 * p.1)⁻¹) (0, r) :=
      ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    exact (h.smul (by fun_prop)).add continuousAt_const
  have hF0 : ∀ r, F (0, r) = (1 - r) • a + r • b := fun r => by simp [hF]
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, F (η, r) ∈ N ∪ openUnitSquare := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    refine (hc r).eventually_mem ?_
    rw [hF0]
    rcases hr.2.eq_or_lt with rfl | h1
    · simpa using mem_of_superset hN subset_union_left
    · refine mem_of_superset (isOpen_openUnitSquare.mem_nhds ?_) subset_union_right
      rw [← interior_unitSquare] at ha ⊢
      exact isPiece_unitSquare.convex.combo_interior_self_mem_interior ha hb.1 (by linarith) hr.1
        (by ring)
  filter_upwards [hev, eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)]
    with η h hη q hq r hr e
  have hl : 1 - 2 * η ≠ 0 := by linarith
  have hFq : F (η, r) = q := by
    simp only [hF, ← e, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hl, one_smul, sub_add_cancel]
  exact hFq ▸ (h r hr).resolve_right fun h' => (frontier_unitSquare_subset hq).2 (hFq ▸ h')

end BordismPresentation.StringNets
