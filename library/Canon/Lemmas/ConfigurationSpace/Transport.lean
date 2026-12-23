import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UnitInterval

/-!
# Carrying a point along a motion of finitely many points of the plane

When finitely many distinct points of the plane move, with a compact space of parameters, a
further point can be carried along so that it never meets them: cut the time into short steps
and, in each step, push the plane by the displacements of the points, cut off in small discs
around them. A parameter at which the points rest leaves the further point at rest.

## Main definitions

* `ConfigurationSpace.Tuples n`: the ordered `n`-tuples of distinct points of the plane.
* `ConfigurationSpace.push ε q q' z`: the push of the plane that carries `q` to `q'`.

## Main results

* `ConfigurationSpace.push_ne`: a push avoids the new points off the old ones.
* `ConfigurationSpace.exists_transport`: the carried point.
-/

open Set Filter Topology
open scoped unitInterval

namespace ConfigurationSpace

/-- The ordered `n`-tuples of distinct points of the plane. -/
abbrev Tuples (n : ℕ) : Type := {q : Fin n → ℂ // Function.Injective q}

variable {n : ℕ}

/-- The push of the plane by the displacements from `q` to `q'`, cut off at distance `ε`. -/
noncomputable def push (ε : ℝ) (q q' : Fin n → ℂ) (z : ℂ) : ℂ :=
  z + ∑ j, max 0 (1 - ‖z - q j‖ / ε) • (q' j - q j)

/-- The push of a resting configuration is the identity. -/
theorem push_self (ε : ℝ) (q : Fin n → ℂ) (z : ℂ) : push ε q q z = z := by simp [push]

/-- A push carries each old point to the new one. -/
theorem push_apply {ε : ℝ} (hε : 0 < ε) {q : Fin n → ℂ} (q' : Fin n → ℂ)
    (hsep : ∀ i j, i ≠ j → ε ≤ ‖q i - q j‖) (k : Fin n) : push ε q q' (q k) = q' k := by
  rw [push, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp
  · intro j _ hj
    rw [max_eq_left, zero_smul]
    rw [sub_nonpos, one_le_div hε]
    exact hsep k j (Ne.symm hj)

/-- A push by small displacements is injective. -/
theorem push_injective {ε : ℝ} (hε : 0 < ε) {q q' : Fin n → ℂ}
    (h : ∑ j, ‖q' j - q j‖ < ε) : Function.Injective (push ε q q') := by
  intro z w hzw
  by_contra hne
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hψ : ∀ j, |max 0 (1 - ‖w - q j‖ / ε) - max 0 (1 - ‖z - q j‖ / ε)| ≤ ‖z - w‖ / ε := by
    intro j
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [show 1 - ‖w - q j‖ / ε - (1 - ‖z - q j‖ / ε) = (‖z - q j‖ - ‖w - q j‖) / ε by ring,
      abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    simpa using abs_norm_sub_norm_le (z - q j) (w - q j)
  have he : z - w = ∑ j, (max 0 (1 - ‖w - q j‖ / ε) - max 0 (1 - ‖z - q j‖ / ε)) •
      (q' j - q j) := by
    simp only [push] at hzw
    simp only [sub_smul, Finset.sum_sub_distrib]
    linear_combination hzw
  have hle : ‖z - w‖ ≤ ‖z - w‖ / ε * ∑ j, ‖q' j - q j‖ := by
    conv_lhs => rw [he]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψ j) (norm_nonneg _)
  have : ‖z - w‖ / ε * ∑ j, ‖q' j - q j‖ < ‖z - w‖ / ε * ε :=
    mul_lt_mul_of_pos_left h (div_pos hpos hε)
  rw [div_mul_cancel₀ _ hε.ne'] at this
  exact hle.not_gt this

/-- A push avoids the new points off the old ones. -/
theorem push_ne {ε : ℝ} (hε : 0 < ε) {q q' : Fin n → ℂ}
    (hsep : ∀ i j, i ≠ j → ε ≤ ‖q i - q j‖) (h : ∑ j, ‖q' j - q j‖ < ε) {z : ℂ}
    (hz : ∀ k, z ≠ q k) (k : Fin n) : push ε q q' z ≠ q' k := fun he =>
  hz k (push_injective hε h (he.trans (push_apply hε q' hsep k).symm))

/-- Pushes depend continuously on both configurations and on the point. -/
theorem continuous_push {Z : Type*} [TopologicalSpace Z] (ε : ℝ) {q q' : Z → Fin n → ℂ}
    {z : Z → ℂ} (hq : Continuous q) (hq' : Continuous q') (hz : Continuous z) :
    Continuous fun p => push ε (q p) (q' p) (z p) := by
  unfold push
  fun_prop

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- A moving configuration stays uniformly separated and, on short intervals of time, moves
uniformly little. -/
theorem exists_steps (H : C(I × Y, Tuples n)) :
    ∃ ε > 0, ∃ δ > 0, (∀ p i j, i ≠ j → ε ≤ ‖(H p).1 i - (H p).1 j‖) ∧
      ∀ s s' : I, ∀ y, |(s : ℝ) - s'| < δ → ∑ j, ‖(H (s', y)).1 j - (H (s, y)).1 j‖ < ε := by
  have hHj : ∀ j, Continuous fun p => (H p).1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp H.continuous)
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ p i j, i ≠ j → ε ≤ ‖(H p).1 i - (H p).1 j‖ := by
    have hc : IsCompact ((univ : Set (I × Y)) ×ˢ {ij : Fin n × Fin n | ij.1 ≠ ij.2}) :=
      isCompact_univ.prod (Set.toFinite _).isCompact
    have hcont : Continuous fun r : (I × Y) × (Fin n × Fin n) =>
        ‖(H r.1).1 r.2.1 - (H r.1).1 r.2.2‖ := by
      refine continuous_prod_of_discrete_right.2 fun ij => ?_
      exact (((hHj ij.1)).sub (hHj ij.2)).norm
    obtain ⟨a, ha, hb⟩ := hc.exists_forall_le' hcont.continuousOn (a := 0) fun r hr =>
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hr.2 ((H r.1).2 h))
    exact ⟨a, ha, fun p i j hij => hb (p, (i, j)) ⟨mem_univ _, hij⟩⟩
  have hD : Continuous fun r : I × I × Y =>
      ∑ j, ‖(H (r.2.1, r.2.2)).1 j - (H (r.1, r.2.2)).1 j‖ :=
    continuous_finsetSum _ fun j _ =>
      (((hHj j).comp (by fun_prop)).sub ((hHj j).comp (by fun_prop))).norm
  have hC : IsCompact {r : I × I × Y | ε ≤ ∑ j, ‖(H (r.2.1, r.2.2)).1 j - (H (r.1, r.2.2)).1 j‖} :=
    (isClosed_le continuous_const hD).isCompact
  obtain ⟨δ, hδ, hb⟩ := hC.exists_forall_le' (f := fun r : I × I × Y => |(r.1 : ℝ) - r.2.1|)
    (by fun_prop) (a := 0) fun r hr => by
      rw [abs_pos, sub_ne_zero]
      intro h
      simp only [mem_ofPred_eq, Subtype.ext h, sub_self, norm_zero, Finset.sum_const_zero] at hr
      exact hε.not_ge hr
  exact ⟨ε, hε, δ, hδ, hsep, fun s s' y hss => not_le.1 fun hle =>
    absurd (hb (s, s', y) hle) (not_le.2 hss)⟩

/-- **Transport of a further point.** Along a motion of distinct points with compact parameters a
further point can be carried so that it stays off them; it rests where they rest. -/
theorem exists_transport (H : C(I × Y, Tuples n)) (w : C(Y, ℂ))
    (hw : ∀ y k, w y ≠ (H (0, y)).1 k) :
    ∃ W : C(I × Y, ℂ), (∀ y, W (0, y) = w y) ∧ (∀ p k, W p ≠ (H p).1 k) ∧
      ∀ y, (∀ s, H (s, y) = H (0, y)) → ∀ s, W (s, y) = w y := by
  obtain ⟨ε, hε, δ, hδ, hsep, hstep⟩ := exists_steps H
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm0 : (0 : ℝ) < m := (inv_pos.2 hδ).trans hm
  have hmδ : (1 : ℝ) / m < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ hm
  let t : ℕ → I := fun i => projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / m)
  have key : ∀ i : ℕ, i ≤ m → ∃ W : C(I × Y, ℂ), (∀ y, W (0, y) = w y) ∧
      (∀ p : I × Y, p.1 ≤ t i → ∀ k, W p ≠ (H p).1 k) ∧
      ∀ y, (∀ s, H (s, y) = H (0, y)) → ∀ s, W (s, y) = w y := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨w.comp ContinuousMap.snd, fun y => rfl, fun p hp k => ?_, fun y _ s => rfl⟩
      have : p.1 = 0 := le_antisymm (by simpa [t] using hp) unitInterval.nonneg'
      obtain ⟨s, y⟩ := p
      obtain rfl : s = 0 := this
      exact hw y k
    | succ i ih =>
      obtain ⟨W, hW0, hW1, hW2⟩ := ih (by omega)
      have hle : ((i : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hm0]
        exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / m := by positivity
      have hlt : (i : ℝ) / m ≤ ((i : ℝ) + 1) / m :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm0.le
      have hti : (t i : ℝ) = (i : ℝ) / m := by
        simp only [t, projIcc_of_mem zero_le_one ⟨hi0, hlt.trans hle⟩]
      have htj : (t (i + 1) : ℝ) = ((i : ℝ) + 1) / m := by
        simp only [t, Nat.cast_succ, projIcc_of_mem zero_le_one ⟨hi0.trans hlt, hle⟩]
      have hmono : t i ≤ t (i + 1) := by
        rw [← Subtype.coe_le_coe, hti, htj]
        exact hlt
      let c : I → I := fun s => max (t i) (min s (t (i + 1)))
      refine ⟨⟨fun p => push ε (H (t i, p.2)).1 (H (c p.1, p.2)).1 (W (min p.1 (t i), p.2)),
        continuous_push ε (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun y => ?_,
        fun p hp k => ?_, fun y hy s => ?_⟩
      · simp only [ContinuousMap.coe_mk, c, min_eq_left (unitInterval.nonneg' (t := t (i + 1))),
          max_eq_left (unitInterval.nonneg' (t := t i)), push_self,
          min_eq_left (unitInterval.nonneg' (t := t i)), hW0]
      · simp only [ContinuousMap.coe_mk, c, min_eq_left hp]
        rcases le_total p.1 (t i) with h | h
        · rw [max_eq_left h, min_eq_left h, push_self]
          exact hW1 p h k
        · rw [max_eq_right h, min_eq_right h]
          refine push_ne hε (hsep _) (hstep _ _ _ (lt_of_le_of_lt ?_ hmδ))
            (fun j => hW1 (t i, p.2) le_rfl j) k
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h))]
          have h2 : (p.1 : ℝ) ≤ t (i + 1) := hp
          rw [htj] at h2
          rw [hti]
          rw [add_div] at h2
          exact sub_le_iff_le_add'.2 h2
      · simp only [ContinuousMap.coe_mk, hy, push_self, hW2 y hy]
  obtain ⟨W, hW0, hW1, hW2⟩ := key m le_rfl
  refine ⟨W, hW0, fun p k => hW1 p ?_ k, hW2⟩
  have : (t m : ℝ) = 1 := by simp [t, div_self hm0.ne']
  exact Subtype.coe_le_coe.1 (this.symm ▸ p.1.2.2)

end ConfigurationSpace
