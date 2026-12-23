import Canon.Lemmas.FlatTangle.Bridge

/-!
# Smooth maps of the heights with two slopes

The increasing map of the line with one slope below a height and another slope above it is smoothed
near this height. A set in the plane that is vertical near this height is moved by both maps to the
same set.

## Main definition

* `ComplementaryLemmas.IsotopyTrace.bend α β b c`: the map with the slopes `α` and `β` that takes the
  height `b` to `c`.

## Main result

* `ComplementaryLemmas.IsotopyTrace.exists_image_eq_bend`: the smooth map.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.IsotopyTrace

/-- The map of the line that takes the height `b` to `c`, with the slope `α` below `b` and the slope
`β` above `b`. -/
def bend (α β b c y : ℝ) : ℝ :=
  c + α * min (y - b) 0 + β * max (y - b) 0

variable {α β b c y δ : ℝ}

/-- The map below the height `b`. -/
theorem bend_of_le (h : y ≤ b) : bend α β b c y = c + α * (y - b) := by
  rw [bend, min_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]

/-- The map above the height `b`. -/
theorem bend_of_ge (h : b ≤ y) : bend α β b c y = c + β * (y - b) := by
  rw [bend, min_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h), mul_zero, add_zero]

/-- A smooth map of the line with positive derivative that has one slope below `-δ` and another
above `δ`. -/
theorem exists_smooth_bend (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ u, 0 < deriv k u) ∧ (∀ u ≤ -δ, k u = α * u) ∧
      ∀ u ≥ δ, k u = β * u := by
  have hd (γ u : ℝ) : deriv (fun u => γ * u) u = γ := by
    simp
  have hs (γ : ℝ) : ContDiff ℝ ∞ fun u : ℝ => γ * u := contDiff_const.mul contDiff_id
  have h₁ (u : ℝ) (hu : u ≤ -δ) :=
    FlatTangle.Bridge.bridge_of_le (F := fun u => α * u) (G := fun u => β * u) (y₀ := 0)
      (μ := min α β) hδ hu
  have h₂ (u : ℝ) (hu : δ ≤ u) :=
    FlatTangle.Bridge.bridge_of_ge (F := fun u => α * u) (G := fun u => β * u) (y₀ := 0)
      (μ := min α β) hδ hu
  refine ⟨FlatTangle.Bridge.bridge (fun u => α * u) (fun u => β * u) 0 (min α β) δ,
    FlatTangle.Bridge.contDiff_bridge (hs α) (hs β), fun u => ?_, h₁, h₂⟩
  rcases lt_or_ge u (-δ) with hu | hu
  · rw [Filter.EventuallyEq.deriv_eq (f := fun u => α * u) (by
      filter_upwards [Iio_mem_nhds hu] with v hv using h₁ v (le_of_lt hv)), hd]
    exact hα
  rcases lt_or_ge δ u with hu' | hu'
  · rw [Filter.EventuallyEq.deriv_eq (f := fun u => β * u) (by
      filter_upwards [Ioi_mem_nhds hu'] with v hv using h₂ v (le_of_lt hv)), hd]
    exact hβ
  refine (lt_min hα hβ).trans_le (FlatTangle.Bridge.le_deriv_bridge hδ
    ((hs α).differentiable (by simp)) ((hs β).differentiable (by simp)) (fun v _ => ?_)
    (fun v _ => ?_) (fun v hv => ?_) (fun v hv => ?_) ⟨hu, hu'⟩)
  · rw [hd]
    exact min_le_left _ _
  · rw [hd]
    exact min_le_right _ _
  · rw [zero_add]
    exact mul_le_mul_of_nonpos_right (min_le_left _ _) hv.2
  · rw [zero_add]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hv.1

/-- **The smooth map.** If a set `T` in the plane is vertical near the height `b`, then there is a
smooth map with positive derivative that agrees with the map with two slopes off this neighbourhood
and moves `T` to the same set. -/
theorem exists_image_eq_bend (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) {T : Set (ℝ × ℝ)}
    (hT : ∀ x, ∀ y ∈ Icc (b - δ) (b + δ), ∀ y' ∈ Icc (b - δ) (b + δ), (x, y) ∈ T → (x, y') ∈ T)
    (c : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, 0 < deriv ψ y) ∧
      (∀ y, y ∉ Ioo (b - δ) (b + δ) → ψ y = bend α β b c y) ∧
      (fun x => (x.1, ψ x.2)) '' T = (fun x => (x.1, bend α β b c x.2)) '' T := by
  obtain ⟨k, hk, hk', h₁, h₂⟩ := exists_smooth_bend hα hβ hδ
  have hoff (y : ℝ) (hy : y ∉ Ioo (b - δ) (b + δ)) : c + k (y - b) = bend α β b c y := by
    rcases le_or_gt y (b - δ) with h | h
    · rw [h₁ _ (by linarith), bend_of_le (by linarith)]
    · have h' : b + δ ≤ y := not_lt.1 fun h' => hy ⟨h, h'⟩
      rw [h₂ _ (by linarith), bend_of_ge (by linarith)]
  have hkc : Continuous fun y => c + k (y - b) :=
    continuous_const.add (hk.continuous.comp (continuous_id.sub continuous_const))
  have hbc : Continuous (bend α β b c) := by
    unfold bend
    fun_prop
  have hle : b - δ ≤ b + δ := by linarith
  have hlo := hoff (b - δ) fun h => lt_irrefl _ h.1
  have hhi := hoff (b + δ) fun h => lt_irrefl _ h.2
  have hmono : StrictMono k := strictMono_of_deriv_pos hk'
  have hbmono : Monotone (bend α β b c) := fun y z h => by
    have h₃ : min (y - b) 0 ≤ min (z - b) 0 := min_le_min_right _ (by linarith)
    have h₄ : max (y - b) 0 ≤ max (z - b) 0 := max_le_max_right _ (by linarith)
    have h₅ := mul_le_mul_of_nonneg_left h₃ hα.le
    have h₆ := mul_le_mul_of_nonneg_left h₄ hβ.le
    unfold bend
    linarith
  refine ⟨fun y => c + k (y - b), contDiff_const.add (hk.comp (contDiff_id.sub contDiff_const)),
    fun y => ?_, hoff, ?_⟩
  · have h := ((hk.differentiable (by simp) (y - b)).hasDerivAt.comp_sub_const y b).const_add c
    rw [h.deriv]
    exact hk' _
  · ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, hy, h⟩
      cases h
      by_cases hy' : y ∈ Ioo (b - δ) (b + δ)
      · obtain ⟨y', h₃, h₄⟩ := intermediate_value_Icc hle hbc.continuousOn
          (show c + k (y - b) ∈ Icc _ _ from
            ⟨hlo ▸ add_le_add_right (hmono.monotone (by linarith [hy'.1])) c,
              hhi ▸ add_le_add_right (hmono.monotone (by linarith [hy'.2])) c⟩)
        exact ⟨(x', y'), hT x' y (Ioo_subset_Icc_self hy') y' h₃ hy, Prod.ext rfl h₄⟩
      · exact ⟨(x', y), hy, Prod.ext rfl (hoff y hy').symm⟩
    · rintro ⟨⟨x', y⟩, hy, h⟩
      cases h
      by_cases hy' : y ∈ Ioo (b - δ) (b + δ)
      · obtain ⟨y', h₃, h₄⟩ := intermediate_value_Icc hle hkc.continuousOn
          (show bend α β b c y ∈ Icc _ _ from
            ⟨hlo ▸ hbmono hy'.1.le, hhi ▸ hbmono hy'.2.le⟩)
        exact ⟨(x', y'), hT x' y (Ioo_subset_Icc_self hy') y' h₃ hy, Prod.ext rfl h₄⟩
      · exact ⟨(x', y), hy, Prod.ext rfl (hoff y hy')⟩

end ComplementaryLemmas.IsotopyTrace
