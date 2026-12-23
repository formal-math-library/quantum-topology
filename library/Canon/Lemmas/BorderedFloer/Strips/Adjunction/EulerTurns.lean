/-
The turns of the square of a function, damped to one where the square degenerates.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings

/-!
# Damped turns

For a number `q` and a weight `t` between zero and one the `n`th power of the direction of the
square of `q` is turned back by the part `t` of its principal angle: it is one for `t = 1`.  Where
the weight is one on a set and vanishes where the square is negative, these powers are continuous
across that set, with any locally constant exponent.  Round a point their order is read arc by
arc from any continuous angle of the square, rounded at the ends of each arc to whole turns.  On
a closed surface the orders sum to zero.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_arc_lift`: the angle along one arc.
* `BorderedFloer.Strips.Adjunction.eq_sum_of_arcs`: an order as a sum over arcs.
* `BorderedFloer.Strips.Adjunction.hasOrder_turnPower`: the order at an isolated zero.
* `BorderedFloer.Strips.Adjunction.sum_order_eq_zero`: the orders on a closed surface.
-/

open Set Filter Metric Complex
open scoped Topology Real Manifold ContDiff

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The `n`th power of the direction of `q ^ 2`, turned back by the part `t` of its angle. -/
def turnPower (n : ℤ) (t : ℝ) (q : ℂ) : ℂ :=
  exp (((n : ℝ) * ((1 - t) * arg (q ^ 2)) : ℝ) * I)

/-- It has norm one. -/
theorem norm_turnPower (n : ℤ) (t : ℝ) (q : ℂ) : ‖turnPower n t q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- For the weight one it is one. -/
theorem turnPower_one (n : ℤ) (q : ℂ) : turnPower n 1 q = 1 := by
  simp [turnPower]

/-- Whole turns do not count. -/
theorem exp_add_turns (x : ℝ) (j : ℤ) :
    exp (((x + 2 * π * j : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := by
  rw [show (((x + 2 * π * j : ℝ) : ℂ) * I) = (x : ℂ) * I + (j : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- A continuous angle of `z` differs from the principal one by whole turns. -/
theorem exists_turns {z : ℂ} (hz : z ≠ 0) {A : ℝ}
    (hA : exp ((A : ℂ) * I) = z / ‖z‖) : ∃ j : ℤ, A = arg z + 2 * π * j := by
  rw [← HeegaardFloer.ModelDisk.exp_arg_mul_I hz] at hA
  obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 hA
  refine ⟨j, ?_⟩
  have := congrArg Complex.im hj
  simp at this
  linarith

section Arc

variable {a b : ℝ} {q : ℝ → ℂ} {t A : ℝ → ℝ}

/-- Next to an end of an arc the damped angle tends to the whole turns there. -/
theorem tendsto_damped {c : ℝ} {l : Filter ℝ} (ht : Tendsto t l (𝓝 1)) {j : ℤ}
    (hA : ∀ᶠ θ in l, q θ ≠ 0 ∧ exp ((A θ : ℂ) * I) = q θ ^ 2 / ‖q θ ^ 2‖ ∧
      |A θ - 2 * π * j| < π) :
    Tendsto (fun θ => c * (A θ - t θ * arg (q θ ^ 2))) l (𝓝 (c * (2 * π * j))) := by
  refine Tendsto.const_mul c ?_
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun θ => |1 - t θ| * π) ?_ ?_
  · filter_upwards [hA] with θ hθ
    obtain ⟨hq, hexp, hclose⟩ := hθ
    obtain ⟨i, hi⟩ := exists_turns (pow_ne_zero 2 hq) hexp
    have harg := Complex.abs_arg_le_pi (q θ ^ 2)
    have hij : i = j := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h2 : 2 * π * |((i - j : ℤ) : ℝ)| ≤ |A θ - 2 * π * j| + |arg (q θ ^ 2)| := by
        rw [show 2 * π * |((i - j : ℤ) : ℝ)| = |2 * π * ((i - j : ℤ) : ℝ)| by
            rw [abs_mul, abs_of_pos Real.two_pi_pos],
          show 2 * π * ((i - j : ℤ) : ℝ) = (A θ - 2 * π * j) - arg (q θ ^ 2) by
            rw [hi]; push_cast; ring]
        exact abs_sub (A θ - 2 * π * j) (arg (q θ ^ 2))
      nlinarith [Real.pi_pos]
    rw [hi, hij, Real.norm_eq_abs, show arg (q θ ^ 2) + 2 * π * j - t θ * arg (q θ ^ 2) -
      2 * π * j = (1 - t θ) * arg (q θ ^ 2) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left harg (abs_nonneg _)
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).abs.mul_const π

/-- **The angle along an arc.**  The weight is one at the two ends and vanishes near the inner
points at which the square is negative; a continuous angle of the square is near the whole turns
`ja` at the first end and `jb` at the second. -/
theorem exists_arc_lift (hab : a < b) (n : ℤ) (hq : ContinuousOn q (Ioo a b))
    (hq0 : ∀ θ ∈ Ioo a b, q θ ≠ 0) (ht : ContinuousOn t (Icc a b)) (hta : t a = 1)
    (htb : t b = 1) (hslit : ∀ θ ∈ Ioo a b, q θ ^ 2 ∈ slitPlane ∨ ∀ᶠ s in 𝓝 θ, t s = 0)
    (hA : ContinuousOn A (Ioo a b))
    (hAq : ∀ θ ∈ Ioo a b, exp ((A θ : ℂ) * I) = q θ ^ 2 / ‖q θ ^ 2‖) {ja jb : ℤ}
    (hja : ∀ᶠ θ in 𝓝[>] a, |A θ - 2 * π * ja| < π)
    (hjb : ∀ᶠ θ in 𝓝[<] b, |A θ - 2 * π * jb| < π) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc a b) ∧
      (∀ θ ∈ Icc a b, exp ((L θ : ℂ) * I) = turnPower n (t θ) (q θ)) ∧
      L b - L a = 2 * π * ((n * (jb - ja) : ℤ) : ℝ) := by
  classical
  set Λ : ℝ → ℝ := fun θ => (n : ℝ) * (A θ - t θ * arg (q θ ^ 2)) with hΛ
  set L : ℝ → ℝ := fun θ => if θ ≤ a then (n : ℝ) * (2 * π * ja) else
    if θ < b then Λ θ else (n : ℝ) * (2 * π * jb) with hL
  have hmid : ∀ θ ∈ Ioo a b, L θ = Λ θ := fun θ hθ => by
    simp only [hL, if_neg (not_le.2 hθ.1), if_pos hθ.2]
  have hLa : L a = (n : ℝ) * (2 * π * ja) := by simp only [hL, if_pos le_rfl]
  have hLb : L b = (n : ℝ) * (2 * π * jb) := by
    simp only [hL, if_neg (not_le.2 hab), if_neg (lt_irrefl b)]
  have hΛc : ∀ θ ∈ Ioo a b, ContinuousAt Λ θ := fun θ hθ => by
    have hnb : Ioo a b ∈ 𝓝 θ := Ioo_mem_nhds hθ.1 hθ.2
    refine continuousAt_const.mul ((hA.continuousAt hnb).sub ?_)
    rcases hslit θ hθ with hs | h0
    · exact (ht.continuousAt (Icc_mem_nhds hθ.1 hθ.2)).mul
        ((continuousAt_arg hs).comp (f := fun θ => q θ ^ 2) ((hq.continuousAt hnb).pow 2))
    · exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun s hs => by simp [hs])
  have hends : ∀ (c : ℝ) (j : ℤ) (l : Filter ℝ), c ∈ Icc a b → t c = 1 → l ≤ 𝓝 c →
      (∀ᶠ θ in l, θ ∈ Ioo a b ∧ |A θ - 2 * π * j| < π) →
      Tendsto Λ l (𝓝 ((n : ℝ) * (2 * π * j))) := by
    intro c j l hc htc hl hev
    refine tendsto_damped ?_ ?_
    · have h := ht c hc
      rw [ContinuousWithinAt, htc] at h
      exact h.mono_left (le_inf hl (le_principal_iff.2 (hev.mono fun θ hθ =>
        Ioo_subset_Icc_self hθ.1)))
    · exact hev.mono fun θ hθ => ⟨hq0 θ hθ.1, hAq θ hθ.1, hθ.2⟩
  refine ⟨L, fun θ hθ => ?_, fun θ hθ => ?_, ?_⟩
  · rcases hθ.1.eq_or_lt with rfl | h1
    · have h2 : ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a b := Ioo_mem_nhdsGT hab
      have h3 := hends a ja _ hθ hta nhdsWithin_le_nhds (h2.and hja)
      rw [← hLa] at h3
      exact (continuousWithinAt_Ioi_iff_Ici.1
        (h3.congr' (h2.mono fun s hs => (hmid s hs).symm))).mono fun s hs => hs.1
    rcases hθ.2.eq_or_lt with rfl | h2
    · have h2 : ∀ᶠ s in 𝓝[<] θ, s ∈ Ioo a θ := Ioo_mem_nhdsLT hab
      have h3 := hends θ jb _ hθ htb nhdsWithin_le_nhds (h2.and hjb)
      rw [← hLb] at h3
      exact (continuousWithinAt_Iio_iff_Iic.1
        (h3.congr' (h2.mono fun s hs => (hmid s hs).symm))).mono fun s hs => hs.2
    · exact ((hΛc θ ⟨h1, h2⟩).congr (eventually_of_mem (Ioo_mem_nhds h1 h2)
        fun s hs => (hmid s hs).symm)).continuousWithinAt
  · rcases hθ.1.eq_or_lt with rfl | h1
    · rw [hLa, hta, turnPower_one, show ((n : ℝ) * (2 * π * ja)) =
        0 + 2 * π * ((n * ja : ℤ) : ℝ) by push_cast; ring, exp_add_turns]
      simp
    rcases hθ.2.eq_or_lt with rfl | h2
    · rw [hLb, htb, turnPower_one, show ((n : ℝ) * (2 * π * jb)) =
        0 + 2 * π * ((n * jb : ℤ) : ℝ) by push_cast; ring, exp_add_turns]
      simp
    obtain ⟨j, hj⟩ := exists_turns (pow_ne_zero 2 (hq0 θ ⟨h1, h2⟩)) (hAq θ ⟨h1, h2⟩)
    rw [hmid θ ⟨h1, h2⟩, turnPower, hΛ]
    simp only [hj]
    rw [show (n : ℝ) * (arg (q θ ^ 2) + 2 * π * j - t θ * arg (q θ ^ 2)) =
      (n : ℝ) * ((1 - t θ) * arg (q θ ^ 2)) + 2 * π * ((n * j : ℤ) : ℝ) by push_cast; ring,
      exp_add_turns]
  · rw [hLa, hLb]
    push_cast
    ring

end Arc

/-- **An order as a sum over arcs.**  If along the arcs into which small circles round the point
are cut the angle of a function increases by whole turns, these add up to its order. -/
theorem eq_sum_of_arcs {F : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder F a m) {N : ℕ} {θ : ℕ → ℝ}
    (hmono : ∀ j < N, θ j ≤ θ (j + 1)) (hend : θ N = θ 0 + 2 * π) {k : ℕ → ℤ}
    (hk : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j < N, ∃ L : ℝ → ℝ, ContinuousOn L (Icc (θ j) (θ (j + 1))) ∧
      (∀ s ∈ Icc (θ j) (θ (j + 1)), exp ((L s : ℂ) * I) =
        F (a + r * exp (s * I)) / ‖F (a + r * exp (s * I))‖) ∧
      L (θ (j + 1)) - L (θ j) = 2 * π * (k j : ℝ)) :
    m = ∑ j ∈ Finset.range N, k j := by
  obtain ⟨R, Λ, hΛ, he⟩ := h
  obtain ⟨r, ⟨hr0, hrR⟩, hr⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (Real.exp_pos R))).and hk).exists
  set γ : ℝ → ℂ := fun s => (Real.log r : ℂ) + s * I
  have hγ : ∀ s, (γ s).re < R := fun s => by
    simpa [γ] using (Real.log_lt_iff_lt_exp hr0).2 hrR
  have hγe : ∀ s, exp (γ s) = r * exp (s * I) := fun s => by
    simp only [γ]
    rw [exp_add, ← ofReal_exp, Real.exp_log hr0]
  set l : ℝ → ℝ := fun s => (Λ (γ s)).im
  have hlc : Continuous l := Complex.continuous_im.comp
    (hΛ.comp_continuous (by fun_prop) hγ)
  have hle : ∀ s, exp ((l s : ℂ) * I) = F (a + r * exp (s * I)) / ‖F (a + r * exp (s * I))‖ := by
    intro s
    rw [← hγe, (he _ (hγ s)).1, Complex.norm_exp, ofReal_exp, ← exp_sub]
    congr 1
    apply Complex.ext <;> simp [l]
  have hstep : ∀ j < N, l (θ (j + 1)) - l (θ j) = 2 * π * (k j : ℝ) := fun j hj => by
    obtain ⟨L, hL, hLe, hLk⟩ := hr j hj
    rw [← hLk]
    exact HeegaardFloer.ModelDisk.sub_eq_sub_of_exp_eq (hmono j hj) hlc.continuousOn hL
      fun s hs => (hle s).trans (hLe s hs).symm
  have htel : ∀ j ≤ N, l (θ j) - l (θ 0) = 2 * π * ((∑ i ∈ Finset.range j, k i : ℤ) : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have h1 := ih (Nat.le_of_succ_le hj)
      push_cast at h1
      linarith [hstep i hj]
  have h1 := htel N le_rfl
  have h2 : γ (θ N) = γ (θ 0) + 2 * π * I := by
    simp only [γ, hend]
    push_cast
    ring
  simp only [l, h2, (he _ (hγ (θ 0))).2, add_im] at h1
  rw [show ((m : ℂ) * (2 * π * I)).im = 2 * π * m by simp; exact mul_comm _ _, add_sub_cancel_left]
      at h1
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h1

/-- **The order at an isolated zero.** -/
theorem hasOrder_turnPower {G : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder G a m) (n : ℤ) :
    HasOrder (fun z => turnPower n 0 (G z)) a (2 * n * m) := by
  obtain ⟨R, L, hL, he⟩ := h
  refine ⟨R, fun w => ((2 * n : ℝ) * (L w).im : ℝ) * I, ?_, fun w hw => ?_⟩
  · exact (continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn hL))).mul continuousOn_const
  obtain ⟨h1, h2⟩ := he w hw
  refine ⟨?_, ?_⟩
  · have hne : G (a + exp w) ^ 2 ≠ 0 := pow_ne_zero 2 (h1 ▸ exp_ne_zero _)
    obtain ⟨j, hj⟩ := exists_turns hne (A := 2 * (L w).im) (by
      rw [h1, ← exp_nat_mul, Complex.norm_exp, ofReal_exp, ← exp_sub]
      congr 1
      apply Complex.ext <;> simp)
    simp only [turnPower]
    rw [show ((2 * n : ℝ) * (L w).im) =
      (n : ℝ) * ((1 - 0) * arg (G (a + exp w) ^ 2)) + 2 * π * ((n * j : ℤ) : ℝ) by
        rw [show (2 * (n : ℝ)) * (L w).im = (n : ℝ) * (2 * (L w).im) by ring, hj]
        push_cast
        ring, exp_add_turns]
  · simp only [h2, add_im]
    rw [show ((m : ℂ) * (2 * π * I)).im = 2 * π * m by simp; exact mul_comm _ _]
    push_cast
    ring

/-- **The orders sum to zero.**  A function on a closed surface, continuous and without zeros off
finitely many points, has at these, in the charts there, orders that sum to zero. -/
theorem sum_order_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] {P : Finset S} {F : S → ℂ}
    (hF : ContinuousOn F (P : Set S)ᶜ) (h0 : ∀ p ∉ P, F p ≠ 0) {m : S → ℤ}
    (hm : ∀ q ∈ P, HasOrder (fun z => F ((chartAt ℂ q).symm z)) (chartAt ℂ q q) (m q)) :
    ∑ q ∈ P, m q = 0 := by
  classical
  obtain ⟨U, hU, hUd⟩ := Set.Finite.t2_separation P.finite_toSet
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q ∈ P, 0 < ε ∧
      closedBall (chartAt ℂ q q) ε ⊆ (chartAt ℂ q).target ∧
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) ε ⊆ U q ∧
      HeegaardFloer.ModelDisk.HasWinding
        (fun z => F ((chartAt ℂ q).symm (chartAt ℂ q q + ε * z))) (m q) := by
    refine P.eventually_all.2 fun q hq => ?_
    set φ := chartAt ℂ q with hφ
    have hs := mem_chart_source ℂ q
    have hnb : φ.target ∩ φ.symm ⁻¹' U q ∈ 𝓝 (φ q) :=
      inter_mem (φ.open_target.mem_nhds (φ.map_source hs))
        ((φ.continuousAt_symm (φ.map_source hs)).preimage_mem_nhds
          (by rw [φ.left_inv hs]; exact (hU q).2.mem_nhds (hU q).1))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hnb
    filter_upwards [(hm q hq).eventually_hasWinding, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hε hε0 hεr
    have hsub := (closedBall_subset_ball (show ε < r from hεr)).trans hrs
    exact ⟨hε0, fun z hz => (hsub hz).1, image_subset_iff.2 fun z hz => (hsub hz).2, hε⟩
  obtain ⟨ε, hε⟩ := hev.exists
  exact FloerAnalysis.sum_winding_eq_zero hF h0 (r := fun _ => ε)
    (fun q hq => ⟨(hε q hq).1, (hε q hq).2.1⟩)
    (fun q hq q' hq' hne => (hUd hq hq' hne).mono (hε q hq).2.2.1 (hε q' hq').2.2.1)
    fun q hq => (hε q hq).2.2.2

end BorderedFloer.Strips.Adjunction

end
