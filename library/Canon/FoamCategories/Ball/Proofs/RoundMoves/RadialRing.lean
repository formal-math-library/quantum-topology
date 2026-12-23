/-
The radial model of a ring between a convex set and a circle.
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The radial ring

The ring between a compact convex set of the plane and a circle about one of its interior points
that encloses it is the image of the cylinder by a map which is affine on each fibre, so that the
fibres go to the radial segments.

## Main definitions

* `FloerLinks.RoundMoves.rim`, `FloerLinks.RoundMoves.ringPt`: the boundary of the set and
  the ring, in polar coordinates.

## Main results

* `FloerLinks.RoundMoves.image_ringPt`: the ring.
-/

noncomputable section

open Set Metric
open scoped Topology

namespace FloerLinks.RoundMoves

variable {U : Set ℂ} {o : ℂ} {ρ : ℝ}

/-- The distance from `o` to the boundary of the convex set in the direction `ζ`. -/
def rimRadius (U : Set ℂ) (o : ℂ) (ζ : Circle) : ℝ :=
  (gauge ((fun z => o + z) ⁻¹' U) (ζ : ℂ))⁻¹

/-- The boundary point in the direction `ζ`. -/
def rim (U : Set ℂ) (o : ℂ) (ζ : Circle) : ℂ := o + rimRadius U o ζ • (ζ : ℂ)

/-- The point at height `t` over the direction `ζ`. -/
def ringPt (U : Set ℂ) (o : ℂ) (ρ : ℝ) (p : Circle × ℝ) : ℂ :=
  o + ((1 - p.2) * rimRadius U o p.1 + p.2 * ρ) • (p.1 : ℂ)

theorem rim_eq_ringPt (ζ : Circle) : rim U o ζ = ringPt U o ρ (ζ, 0) := by simp [rim, ringPt]

/-- A polar form is unique. -/
theorem polar_inj {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {ζ ξ : Circle}
    (h : o + s • (ζ : ℂ) = o + t • (ξ : ℂ)) : s = t ∧ ζ = ξ := by
  have h' := add_left_cancel h
  have hst := congrArg norm h'
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le] at hst
  subst hst
  exact ⟨rfl, Subtype.ext (smul_right_injective ℂ hs.ne' h')⟩

/-- A point other than `o` has a polar form. -/
theorem exists_polar {z : ℂ} (hz : z ≠ o) : ∃ ζ : Circle, z = o + ‖z - o‖ • (ζ : ℂ) := by
  have hn : ‖z - o‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  refine ⟨⟨(‖z - o‖)⁻¹ • (z - o), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · show z = o + ‖z - o‖ • (‖z - o‖⁻¹ • (z - o))
    rw [smul_inv_smul₀ hn, add_sub_cancel]

section Convex

variable (hU : Convex ℝ U) (hUc : IsCompact U) (ho : o ∈ interior U)
include ho

theorem preimage_mem_nhds_zero : (fun z => o + z) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
  (continuous_const_add o).continuousAt.preimage_mem_nhds
    (by rw [add_zero]; exact mem_interior_iff_mem_nhds.1 ho)

include hUc

theorem gauge_pos_of_ne {w : ℂ} (hw : w ≠ 0) : 0 < gauge ((fun z => o + z) ⁻¹' U) w := by
  refine (gauge_pos (absorbent_nhds_zero (preimage_mem_nhds_zero ho))
    ((NormedSpace.isVonNBounded_iff ℝ).2 ?_)).2 hw
  exact ((Homeomorph.addLeft o).isCompact_preimage.2 hUc).isBounded

theorem rimRadius_pos (ζ : Circle) : 0 < rimRadius U o ζ :=
  inv_pos.2 (gauge_pos_of_ne hUc ho (Circle.coe_ne_zero ζ))

include hU

theorem continuous_rimRadius : Continuous (rimRadius U o) :=
  ((continuous_gauge (hU.translate_preimage_right o) (preimage_mem_nhds_zero ho)).comp
    continuous_subtype_val).inv₀ fun ζ => (gauge_pos_of_ne hUc ho (Circle.coe_ne_zero ζ)).ne'

theorem continuous_rim : Continuous (rim U o) :=
  continuous_const.add ((continuous_rimRadius hU hUc ho).smul continuous_subtype_val)

theorem continuous_ringPt : Continuous (ringPt U o ρ) := by
  have := continuous_rimRadius hU hUc ho
  unfold ringPt
  fun_prop

/-- The points of the set in a direction. -/
theorem polar_mem_iff {t : ℝ} (ht : 0 ≤ t) (ζ : Circle) :
    (o + t • (ζ : ℂ) ∈ U ↔ t ≤ rimRadius U o ζ) ∧
      (o + t • (ζ : ℂ) ∈ interior U ↔ t < rimRadius U o ζ) ∧
      (o + t • (ζ : ℂ) ∈ frontier U ↔ t = rimRadius U o ζ) := by
  have hc := hU.translate_preimage_right o
  have hn := preimage_mem_nhds_zero ho
  have hg := gauge_pos_of_ne hUc ho (Circle.coe_ne_zero ζ)
  have hs : gauge ((fun z => o + z) ⁻¹' U) (t • (ζ : ℂ)) =
      t / rimRadius U o ζ := by
    rw [gauge_smul_of_nonneg ht, rimRadius, div_inv_eq_mul, smul_eq_mul]
  have hr := rimRadius_pos hUc ho ζ
  have hcl : IsClosed ((fun z => o + z) ⁻¹' U) := hUc.isClosed.preimage (continuous_const_add o)
  refine ⟨?_, ?_, ?_⟩
  · rw [← div_le_one hr, ← hs, gauge_le_one_iff_mem_closure hc hn, hcl.closure_eq]
    rfl
  · rw [← div_lt_one hr, ← hs, gauge_lt_one_iff_mem_interior hc hn,
      show (fun z => o + z) = ⇑(Homeomorph.addLeft o) from rfl, ← Homeomorph.preimage_interior]
    rfl
  · rw [← div_eq_one_iff_eq hr.ne', ← hs, gauge_eq_one_iff_mem_frontier hc hn,
      show (fun z => o + z) = ⇑(Homeomorph.addLeft o) from rfl, ← Homeomorph.preimage_frontier]
    rfl

theorem range_rim : range (rim U o) = frontier U := by
  refine Subset.antisymm (range_subset_iff.2 fun ζ =>
    (polar_mem_iff hU hUc ho (rimRadius_pos hUc ho ζ).le ζ).2.2.2 rfl) fun z hz => ?_
  have hne : z ≠ o := fun h => hz.2 (h ▸ ho)
  obtain ⟨ζ, hζ⟩ := exists_polar hne
  have := (polar_mem_iff hU hUc ho (norm_nonneg (z - o)) ζ).2.2.1 (hζ ▸ hz)
  exact ⟨ζ, by rw [rim, ← this, ← hζ]⟩

omit hU in
theorem rim_injective : Function.Injective (rim U o) := fun _ _ h =>
  (polar_inj (rimRadius_pos hUc ho _) (rimRadius_pos hUc ho _) h).2

omit hU in
theorem ringPt_radius_pos (hρ : 0 < ρ) {p : Circle × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    0 < (1 - p.2) * rimRadius U o p.1 + p.2 * ρ := by
  rcases hp.1.eq_or_lt with h | h
  · rw [← h]
    simpa using rimRadius_pos hUc ho p.1
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hp.2) (rimRadius_pos hUc ho _).le) (mul_pos h hρ)

omit hU in
theorem injOn_ringPt (hρ : ∀ ζ, rimRadius U o ζ < ρ) :
    InjOn (ringPt U o ρ) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hρ0 : 0 < ρ := (rimRadius_pos hUc ho 1).trans (hρ 1)
  rintro ⟨ζ, t⟩ ⟨-, ht⟩ ⟨ξ, s⟩ ⟨-, hs⟩ h
  obtain ⟨hr, rfl⟩ := polar_inj (ringPt_radius_pos hUc ho hρ0 (p := (ζ, t)) ht)
    (ringPt_radius_pos hUc ho hρ0 (p := (ξ, s)) hs) h
  have h0 : (t - s) * (ρ - rimRadius U o ζ) = 0 := by linear_combination hr
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 (hρ ζ).ne'))]

/-- **The ring.** -/
theorem image_ringPt (hρ : ∀ ζ, rimRadius U o ζ < ρ) :
    ringPt U o ρ '' (univ ×ˢ Icc (0 : ℝ) 1) = closedBall o ρ \ interior U := by
  have hρ0 : 0 < ρ := (rimRadius_pos hUc ho 1).trans (hρ 1)
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨⟨ζ, t⟩, ⟨-, ht⟩, rfl⟩
    have hp := ringPt_radius_pos hUc ho hρ0 (p := (ζ, t)) ht
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ringPt, add_sub_cancel_left, norm_smul, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg hp.le]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hρ ζ).le)]
    · have := (polar_mem_iff hU hUc ho hp.le ζ).2.1.1 h
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 (hρ ζ).le)]
  · obtain ⟨ζ, hζ⟩ := exists_polar (o := o) (z := z) fun h => hz.2 (h ▸ ho)
    have hge : rimRadius U o ζ ≤ ‖z - o‖ := not_lt.1 fun h =>
      hz.2 (hζ.symm ▸ (polar_mem_iff hU hUc ho (norm_nonneg _) ζ).2.1.2 h)
    have hle : ‖z - o‖ ≤ ρ := by simpa [dist_eq_norm] using hz.1
    have hd : 0 < ρ - rimRadius U o ζ := sub_pos.2 (hρ ζ)
    refine ⟨(ζ, (‖z - o‖ - rimRadius U o ζ) / (ρ - rimRadius U o ζ)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.2 hge) hd.le
    · exact (div_le_one hd).2 (sub_le_sub hle le_rfl)
    · refine (congrArg (fun a : ℝ => o + a • (ζ : ℂ)) ?_).trans hζ.symm
      field_simp
      ring

end Convex

end FloerLinks.RoundMoves
