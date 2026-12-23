/-
A holomorphic function on a disc as a combination of powers over functions of a power.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Functions over a power map

A holomorphic function on a disc invariant under the rotations by the `m`-th roots of unity is a
holomorphic function of `z ^ m`, and any holomorphic function on the disc is
`∑ j < m, c j (z ^ m) * z ^ j` with holomorphic `c j`: the push forward of the structure sheaf
along `z ↦ z ^ m` is free on `1, z, …, z ^ (m - 1)`.

## Main results

* `PowerSplitting.exists_descend`, `PowerSplitting.exists_split`.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace PowerSplitting

variable {m : ℕ} {r : ℝ}

/-- The chosen root of a point of the small disc is in the disc. -/
theorem cpow_mem_ball (hm : m ≠ 0) (hr : 0 < r) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (r ^ m)) :
    w ^ ((m : ℂ)⁻¹) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hw ⊢
  refine lt_of_pow_lt_pow_left₀ m hr.le ?_
  rwa [← norm_pow, cpow_nat_inv_pow w hm]

/-- A holomorphic function invariant under the rotations by the roots of unity is a holomorphic
function of the power. -/
theorem exists_descend (hm : m ≠ 0) (hr : 0 < r) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (ball 0 r))
    (hinv : ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ ball (0 : ℂ) r, q (ζ * z) = q z) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 (r ^ m)) ∧
      ∀ z ∈ ball (0 : ℂ) r, q z = k (z ^ m) := by
  have hpow : ∀ z ∈ ball (0 : ℂ) r, z ^ m ∈ ball (0 : ℂ) (r ^ m) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_pow_left₀ hz (norm_nonneg _) hm
  refine ⟨fun w => q (w ^ ((m : ℂ)⁻¹)), ?_, fun z hz => ?_⟩
  swap
  · set s := (z ^ m) ^ ((m : ℂ)⁻¹)
    have hs : s ^ m = z ^ m := cpow_nat_inv_pow _ hm
    by_cases h0 : z = 0
    · subst h0
      have : s = 0 := pow_eq_zero_iff hm |>.1 (hs.trans (zero_pow hm))
      show q 0 = q s
      rw [this]
    · show q z = q s
      rw [← hinv (s / z) (by rw [div_pow, hs, div_self (pow_ne_zero m h0)]) z hz,
        div_mul_cancel₀ s h0]
  have hroot : ContinuousAt (fun w : ℂ => w ^ ((m : ℂ)⁻¹)) 0 :=
    continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by
      rw [show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)))
  refine (differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) (pow_pos hr m))).1 ⟨fun w ⟨hw, hw0⟩ => ?_, ?_⟩
  · -- near a point other than the origin a branch of the root is holomorphic
    set a := w ^ ((m : ℂ)⁻¹)
    set br : ℂ → ℂ := fun u => a * (u / w) ^ ((m : ℂ)⁻¹)
    have hbr : DifferentiableAt ℂ br w := by
      refine ((differentiableAt_id.div_const w).cpow_const ?_).const_mul a
      show w / w ∈ slitPlane
      rw [div_self hw0]
      exact one_mem_slitPlane
    have hbrw : br w = a := by simp [br, div_self hw0]
    have hbrp : ∀ u, br u ^ m = u := fun u => by
      rw [mul_pow, cpow_nat_inv_pow _ hm, cpow_nat_inv_pow _ hm, mul_div_cancel₀ _ hw0]
    have hev : (fun u => q (u ^ ((m : ℂ)⁻¹))) =ᶠ[𝓝 w] q ∘ br := by
      filter_upwards [hbr.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hbrw]; exact cpow_mem_ball hm hr hw)),
        isOpen_ne.mem_nhds hw0] with u hu hu0
      have hb0 : br u ≠ 0 := fun h => hu0 (by rw [← hbrp u, h, zero_pow hm])
      show q _ = q (br u)
      rw [← hinv (u ^ ((m : ℂ)⁻¹) / br u)
        (by rw [div_pow, cpow_nat_inv_pow _ hm, hbrp, div_self hu0]) _ hu,
        div_mul_cancel₀ _ hb0]
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine DifferentiableAt.comp w ?_ hbr
    rw [hbrw]
    exact hq.differentiableAt (isOpen_ball.mem_nhds (cpow_mem_ball hm hr hw))
  · have h0 : (0 : ℂ) ^ ((m : ℂ)⁻¹) = 0 := zero_cpow (inv_ne_zero (Nat.cast_ne_zero.2 hm))
    refine ContinuousAt.comp ?_ hroot
    show ContinuousAt q ((0 : ℂ) ^ ((m : ℂ)⁻¹))
    rw [h0]
    exact hq.continuousOn.continuousAt (ball_mem_nhds _ hr)

/-- **Splitting over a power.**  A holomorphic function on a disc is a combination of
`1, z, …, z ^ (m - 1)` over holomorphic functions of `z ^ m`. -/
theorem exists_split (hm : m ≠ 0) (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) :
    ∃ c : Fin m → ℂ → ℂ, (∀ j, DifferentiableOn ℂ (c j) (ball 0 (r ^ m))) ∧
      ∀ z ∈ ball (0 : ℂ) r, f z = ∑ j : Fin m, c j (z ^ m) * z ^ (j : ℕ) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, IsPrimitiveRoot μ m := ⟨_, isPrimitiveRoot_exp m hm⟩
  have hμm : ∀ i : ℕ, (μ ^ i) ^ m = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]
  have hrot : ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ ball (0 : ℂ) r, ζ * z ∈ ball (0 : ℂ) r :=
      fun ζ hζ z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_mul, norm_eq_one_of_pow_eq_one hζ hm, one_mul]
  -- the component of weight `j`, multiplied by `z ^ (m - j)`
  let q : Fin m → ℂ → ℂ := fun j z =>
    z ^ (m - (j : ℕ)) * ((m : ℂ)⁻¹ * ∑ l ∈ Finset.range m,
      μ ^ ((m - (j : ℕ)) * l) * f (μ ^ l * z))
  have hqd : ∀ j, DifferentiableOn ℂ (q j) (ball 0 r) := fun j => by
    refine (differentiableOn_id.pow _).mul ((DifferentiableOn.fun_sum fun l _ => ?_).const_mul _)
    exact (hf.comp (differentiableOn_id.const_mul (μ ^ l))
      fun z hz => hrot _ (hμm l) z hz).const_mul _
  have hqinv : ∀ j, ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ ball (0 : ℂ) r, q j (ζ * z) = q j z := by
    intro j ζ hζ z _
    have : NeZero m := ⟨hm⟩
    obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hζ
    set F : ℕ → ℂ := fun l => μ ^ ((m - (j : ℕ)) * l) * f (μ ^ l * z)
    have hper : ∀ l, F (l + m) = F l := fun l => by
      simp only [F, mul_add, pow_add, mul_comm (m - (j : ℕ)) m, pow_mul μ m, hμ.pow_eq_one,
        one_pow, mul_one]
    have hshift : ∑ l ∈ Finset.range m, F (l + i) = ∑ l ∈ Finset.range m, F l := by
      clear hζ
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← ih]
        have := (Finset.sum_range_succ (fun l => F (l + i)) m).symm.trans
          (Finset.sum_range_succ' (fun l => F (l + i)) m)
        rw [show F (m + i) = F i by rw [add_comm, hper], zero_add] at this
        exact (Finset.sum_congr rfl fun l _ => by rw [add_assoc, add_comm 1 i]).trans
          (add_right_cancel this).symm
    show _ * (_ * _) = _ * (_ * ∑ l ∈ Finset.range m, F l)
    rw [← hshift, mul_pow, mul_assoc, ← mul_left_comm (z ^ (m - (j : ℕ))), mul_left_comm _
      ((m : ℂ)⁻¹), Finset.mul_sum]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun l _ => ?_))
    simp only [F, ← mul_assoc, ← pow_add, ← pow_mul]
    ring_nf
  choose k hk hkq using fun j => exists_descend hm hr (hqd j) (hqinv j)
  have hball : ball (0 : ℂ) (r ^ m) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (pow_pos hr m)
  refine ⟨fun j => dslope (k j) 0, fun j => (differentiableOn_dslope hball).2 (hk j), ?_⟩
  have hkey : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 →
      f z = ∑ j : Fin m, dslope (k j) 0 (z ^ m) * z ^ (j : ℕ) := by
    intro z hz hz0
    have hk0 : ∀ j, k j 0 = 0 := fun j => by
      have := (hkq j 0 (mem_ball_self hr)).symm
      rw [zero_pow hm] at this
      rw [this]
      simp [q, zero_pow (Nat.sub_ne_zero_of_lt j.2)]
    have hterm : ∀ j : Fin m, dslope (k j) 0 (z ^ m) * z ^ (j : ℕ) =
        (m : ℂ)⁻¹ * ∑ l ∈ Finset.range m, μ ^ ((m - (j : ℕ)) * l) * f (μ ^ l * z) := fun j => by
      rw [dslope_of_ne _ (pow_ne_zero m hz0), slope_def_field, hk0, sub_zero, sub_zero,
        ← hkq j z hz, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero m hz0)]
      have hsplit : z ^ m = z ^ (m - (j : ℕ)) * z ^ (j : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel j.2.le]
      simp only [q, hsplit]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have hsum : ∀ l ∈ Finset.range m, (∑ j : Fin m, μ ^ ((m - (j : ℕ)) * l)) =
        if l = 0 then (m : ℂ) else 0 := fun l hl => by
      split_ifs with h
      · simp [h]
      · have hx : μ ^ l ≠ 1 := fun h' => h <| Nat.eq_zero_of_dvd_of_lt
          ((hμ.pow_eq_one_iff_dvd l).1 h') (Finset.mem_range.1 hl)
        calc (∑ j : Fin m, μ ^ ((m - (j : ℕ)) * l))
            = ∑ j ∈ Finset.range m, (μ ^ l) ^ (m - 1 - j + 1) := by
              rw [Finset.sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← pow_mul, show m - 1 - (j : ℕ) + 1 = m - j by omega, mul_comm]
          _ = ∑ j ∈ Finset.range m, (μ ^ l) ^ (j + 1) :=
              Finset.sum_range_reflect (fun j => (μ ^ l) ^ (j + 1)) m
          _ = 0 := by
              simp only [pow_succ, ← Finset.sum_mul, geom_sum_eq hx, hμm, sub_self, zero_div,
                zero_mul]
    rw [Finset.sum_congr rfl fun l hl => by rw [hsum l hl],
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hm))
        fun l _ hl => by rw [if_neg hl, zero_mul], if_pos rfl, pow_zero, one_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : ContinuousAt (fun z => ∑ j : Fin m, dslope (k j) 0 (z ^ m) * z ^ (j : ℕ)) 0 := by
      refine tendsto_finsetSum _ fun j _ => (ContinuousAt.mul ?_ (by fun_prop))
      refine ContinuousAt.comp (g := dslope (k j) 0) ?_ (by fun_prop)
      rw [zero_pow hm]
      exact ((differentiableOn_dslope hball).2 (hk j)).continuousOn.continuousAt hball
    refine tendsto_nhds_unique
      ((hf.continuousOn.continuousAt (ball_mem_nhds 0 hr)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))
      ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hr)] with w h h'
    exact (hkey w h' h).symm
  · exact hkey z hz hz0

end PowerSplitting
