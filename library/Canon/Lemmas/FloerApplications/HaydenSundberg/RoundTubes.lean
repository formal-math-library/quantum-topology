/-
Functions with thin round tubes as their low levels.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetLevels
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected

/-!
# Thin round tubes

Separate horizontal round circles of space have, at every small radius, a function that is `1/2`
on them, `3` outside thin tubes round them, between these values inside, and regular at the levels
`1` and `2`.  The tubes are given by a polynomial that decreases along a retraction to the circle,
so each of them is path connected at every level.

## Main definitions and results

* `FarFloer.HaydenSundberg.torusQ`, `FarFloer.HaydenSundberg.roundTube`.
* `FarFloer.HaydenSundberg.exists_roundTube_subset`.
* `FarFloer.HaydenSundberg.isPathConnected_torusQ_lt`.
-/

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The square of the distance of the shadow of `p` from that of the centre `c`. -/
def shadowSq (c p : E3) : ℝ :=
  (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2

/-- A polynomial that vanishes exactly on the horizontal circle of centre `c` and radius `ρ`. -/
def torusQ (c : E3) (ρ : ℝ) (p : E3) : ℝ :=
  ((shadowSq c p - ρ ^ 2) / (2 * ρ)) ^ 2 + (p 2 - c 2) ^ 2

variable {c p : E3} {ρ r : ℝ}

/-- The polynomial is smooth. -/
theorem contDiff_torusQ : ContDiff ℝ ∞ (torusQ c ρ) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : E3 => p i - c i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).sub contDiff_const
  exact ((((h 0).pow 2).add ((h 1).pow 2)).sub contDiff_const |>.div_const _ |>.pow 2).add
    ((h 2).pow 2)

/-- The polynomial has no stationary point where it is small and not zero. -/
theorem fderiv_torusQ_ne_zero (hρ : 0 < ρ) (h₀ : 0 < torusQ c ρ p)
    (h₁ : torusQ c ρ p < ρ ^ 2 / 4) : fderiv ℝ (torusQ c ρ) p ≠ 0 := by
  intro h
  have hd : HasFDerivAt (torusQ c ρ) (0 : E3 →L[ℝ] ℝ) p :=
    h ▸ (contDiff_torusQ.differentiable (by simp) p).hasFDerivAt
  -- the derivative along the line through `p` with the velocity `(a, b, e)`
  have hline : ∀ a b e : ℝ, 2 * ((shadowSq c p - ρ ^ 2) / (2 * ρ)) *
      ((2 * (p 0 - c 0) * a + 2 * (p 1 - c 1) * b) / (2 * ρ)) + 2 * (p 2 - c 2) * e = 0 := by
    intro a b e
    have hv := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun s : ℝ => p + s • !₂[a, b, e])
      (by rw [zero_smul, add_zero]; exact hd)
      (((hasDerivAt_id (0 : ℝ)).smul_const !₂[a, b, e]).const_add p)
    have hc : ∀ q w : ℝ, HasDerivAt (fun s : ℝ => q + s * w) w 0 := fun q w => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add q
    have h' := ((((((hc (p 0 - c 0) a).pow 2).add ((hc (p 1 - c 1) b).pow 2)).sub_const
      (ρ ^ 2)).div_const (2 * ρ)).pow 2).add ((hc (p 2 - c 2) e).pow 2)
    have he := hv.unique (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [torusQ, shadowSq]; ring))
    simp at he
    rw [shadowSq]
    linear_combination -he
  have hz := hline 0 0 1
  have hr := hline (p 0 - c 0) (p 1 - c 1) 0
  have hz' : p 2 - c 2 = 0 := by simpa using hz
  have hr' : (shadowSq c p - ρ ^ 2) * shadowSq c p = 0 := by
    have : 2 * ((shadowSq c p - ρ ^ 2) / (2 * ρ)) *
        ((2 * shadowSq c p) / (2 * ρ)) = 0 := by
      rw [shadowSq] at hr ⊢
      linear_combination hr
    field_simp at this
    linarith
  rcases mul_eq_zero.1 hr' with h' | h'
  · rw [torusQ, h', hz'] at h₀
    norm_num at h₀
  · rw [torusQ, h', hz'] at h₁
    rw [show ((0 - ρ ^ 2) / (2 * ρ)) ^ 2 = ρ ^ 2 / 4 by field_simp; ring] at h₁
    simp at h₁

/-- **The retraction to the circle shrinks the polynomial.** -/
theorem exists_path_torusQ_le (hρ : 0 < ρ) (h : torusQ c ρ p < ρ ^ 2 / 4) :
    ∃ γ : ℝ → E3, Continuous γ ∧ γ 0 = p ∧ torusQ c ρ (γ 1) = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, torusQ c ρ (γ t) = (1 - t) ^ 2 * torusQ c ρ p := by
  set σ := shadowSq c p with hσ
  have hσ0 : 0 < σ := by
    have h' : ((σ - ρ ^ 2) / (2 * ρ)) ^ 2 < ρ ^ 2 / 4 := by
      rw [torusQ] at h
      linarith [sq_nonneg (p 2 - c 2)]
    rw [div_pow, div_lt_iff₀ (by positivity)] at h'
    by_contra hn
    have : σ = 0 := le_antisymm (not_lt.1 hn) (by rw [hσ, shadowSq]; positivity)
    rw [this] at h'
    nlinarith
  refine ⟨fun t => !₂[c 0 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 0 - c 0),
    c 1 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 1 - c 1),
    c 2 + (1 - t) * (p 2 - c 2)], ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;>
      fun_prop)
  · ext i
    fin_cases i <;> simp [hσ0.ne']
  suffices key : ∀ t ∈ Icc (0 : ℝ) 1,
      torusQ c ρ !₂[c 0 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 0 - c 0),
        c 1 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 1 - c 1),
        c 2 + (1 - t) * (p 2 - c 2)] = (1 - t) ^ 2 * torusQ c ρ p from
    ⟨by simpa using key 1 ⟨zero_le_one, le_rfl⟩, key⟩
  intro t ht
  have hs := Real.sq_sqrt (show 0 ≤ ((1 - t) * σ + t * ρ ^ 2) / σ by
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith [ht.2]) hσ0.le)
      (mul_nonneg ht.1 (sq_nonneg ρ))) hσ0.le)
  have hsh : shadowSq c !₂[c 0 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 0 - c 0),
      c 1 + Real.sqrt (((1 - t) * σ + t * ρ ^ 2) / σ) * (p 1 - c 1),
      c 2 + (1 - t) * (p 2 - c 2)] = (1 - t) * σ + t * ρ ^ 2 := by
    simp [shadowSq, mul_pow, hs, ← mul_add]
    rw [hσ, shadowSq] at *
    field_simp
  rw [torusQ, hsh, torusQ, ← hσ]
  simp
  ring

/-- The polynomial is never negative. -/
theorem torusQ_nonneg (c : E3) (ρ : ℝ) (p : E3) : 0 ≤ torusQ c ρ p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Its sublevels up to `ρ ^ 2` are compact. -/
theorem isCompact_torusQ_le (hρ : 0 < ρ) : IsCompact {p | torusQ c ρ p ≤ ρ ^ 2} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le contDiff_torusQ.continuous continuous_const)
    ((Metric.isBounded_closedBall (x := c) (r := 2 * ρ)).subset fun p hp => ?_)
  have hp' : ((shadowSq c p - ρ ^ 2) / (2 * ρ)) ^ 2 + (p 2 - c 2) ^ 2 ≤ ρ ^ 2 := hp
  have h₁ : (shadowSq c p - ρ ^ 2) ^ 2 ≤ (2 * ρ ^ 2) ^ 2 := by
    have h' : ((shadowSq c p - ρ ^ 2) / (2 * ρ)) ^ 2 ≤ ρ ^ 2 := by
      linarith [sq_nonneg (p 2 - c 2)]
    rw [div_pow, div_le_iff₀ (by positivity)] at h'
    linarith
  have h₂ := (abs_le.1 (abs_le_of_sq_le_sq h₁ (by positivity))).2
  rw [mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  rw [shadowSq] at h₂
  nlinarith [sq_nonneg ((shadowSq c p - ρ ^ 2) / (2 * ρ))]

/-- Low sublevels of a function lie in an open set round its zeros. -/
theorem eventually_sublevel_subset {X : Type*} [TopologicalSpace X] {F : X → ℝ} (hF : Continuous F)
    {b : ℝ} (hb : 0 < b) (hK : IsCompact {x | F x ≤ b}) {O : Set X} (hO : IsOpen O)
    (h₀ : ∀ x, F x ≤ 0 → x ∈ O) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, F x ≤ s → x ∈ O := by
  rcases ({x | F x ≤ b} \ O).eq_empty_or_nonempty with he | hne
  · filter_upwards [Ioo_mem_nhdsGT hb] with s hs x hx
    by_contra hn
    exact (eq_empty_iff_forall_notMem.1 he x) ⟨show F x ≤ b from hx.trans hs.2.le, hn⟩
  · obtain ⟨m, hm, hmin⟩ := (hK.diff hO).exists_isMinOn hne hF.continuousOn
    have hpos : 0 < F m := lt_of_not_ge fun h => hm.2 (h₀ m h)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hb hpos)] with s hs x hx
    by_contra hn
    have h' : F m ≤ F x := hmin ⟨show F x ≤ b from hx.trans (hs.2.le.trans (min_le_left _ _)), hn⟩
    linarith [hs.2.trans_le (min_le_right b (F m))]

/-- **The open sublevels of a tube are path connected.** -/
theorem isPathConnected_torusQ_lt (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ ρ ^ 2 / 4) :
    IsPathConnected {p | torusQ c ρ p < a} := by
  let circle : ℝ → E3 := fun θ => !₂[c 0 + ρ * Real.cos θ, c 1 + ρ * Real.sin θ, c 2]
  have hcirc : ∀ θ, torusQ c ρ (circle θ) = 0 := fun θ => by
    simp [torusQ, shadowSq, circle, mul_pow, ← mul_add]
  have hcc : Continuous circle :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  refine ⟨circle 0, show torusQ c ρ (circle 0) < a by rwa [hcirc], fun {p} hp => ?_⟩
  obtain ⟨γ, hγ, h0, h1, hle⟩ := exists_path_torusQ_le hρ (lt_of_lt_of_le hp ha')
  have hj : JoinedIn {p | torusQ c ρ p < a} p (γ 1) :=
    JoinedIn.ofLine hγ.continuousOn h0 rfl (image_subset_iff.2 fun t ht => by
      show torusQ c ρ (γ t) < a
      rw [hle t ht]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (torusQ_nonneg c ρ p)
        (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))) hp)
  -- the end lies on the circle
  have h1' : shadowSq c (γ 1) = ρ ^ 2 ∧ γ 1 2 = c 2 := by
    rw [torusQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff, div_eq_zero_iff] at h1
    exact ⟨by linarith [h1.1.resolve_right (by positivity)], by linarith [h1.2]⟩
  let z : ℂ := ⟨(γ 1 0 - c 0) / ρ, (γ 1 1 - c 1) / ρ⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one, ← sq, ← sq, div_pow, div_pow,
      ← add_div, div_eq_one_iff_eq (by positivity)]
    exact h1'.1
  have he : circle z.arg = γ 1 := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
    ext i
    fin_cases i
    · simp [circle, Complex.cos_arg hz0, hz, z, mul_div_cancel₀ _ hρ.ne']
    · simp [circle, Complex.sin_arg, hz, z, mul_div_cancel₀ _ hρ.ne']
    · simp [circle, h1'.2]
  have hj' : JoinedIn {p | torusQ c ρ p < a} (circle 0) (γ 1) := by
    refine he ▸ JoinedIn.ofLine (f := fun t => circle (t * z.arg))
      (hcc.comp (continuous_id.mul continuous_const)).continuousOn (by simp) (by simp)
      (image_subset_iff.2 fun t _ => ?_)
    show torusQ c ρ (circle (t * z.arg)) < a
    rwa [hcirc]
  exact hj'.trans hj.symm

variable {n : ℕ} {C : Fin n → E3} {R : Fin n → ℝ}

/-- The function of thin tubes round the circles `(C i, R i)` of radius parameter `r`. -/
def roundTube (C : Fin n → E3) (R : Fin n → ℝ) (r : ℝ) (p : E3) : ℝ :=
  3 - 5/2 * ∑ i, hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p)

/-- The function of tubes is smooth. -/
theorem contDiff_roundTube : ContDiff ℝ ∞ (roundTube C R r) :=
  contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun _ _ => contDiff_hump.comp contDiff_torusQ))

/-- Off all tubes the function is `3`. -/
theorem roundTube_eq_three (hr : 0 < r) (h : ∀ i, r ^ 2 ≤ torusQ (C i) (R i) p) :
    roundTube C R r p = 3 := by
  rw [roundTube, Finset.sum_eq_zero fun i _ => hump_eq_zero (by nlinarith) (h i), mul_zero,
    sub_zero]

/-- **Thin tubes round separate circles inside any open set round them.** -/
theorem exists_roundTube_subset (hR : ∀ i, 0 < R i)
    (hdisj : ∀ i j p, torusQ (C i) (R i) p = 0 → torusQ (C j) (R j) p = 0 → i = j) {N : Set E3}
    (hN : IsOpen N) (hCN : ∀ i p, torusQ (C i) (R i) p = 0 → p ∈ N) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      (∀ i p, torusQ (C i) (R i) p < r ^ 2 → p ∈ N ∧ torusQ (C i) (R i) p < R i ^ 2 / 4 ∧
        roundTube C R r p = 3 - 5/2 * hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p)) ∧
      (∀ p, roundTube C R r p ∈ Icc (1/2 : ℝ) 3) ∧
      ∀ p, roundTube C R r p = 1 ∨ roundTube C R r p = 2 →
        fderiv ℝ (roundTube C R r) p ≠ 0 := by
  have hc : ∀ i, Continuous (torusQ (C i) (R i)) := fun i => contDiff_torusQ.continuous
  have hin : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p, torusQ (C i) (R i) p ≤ s →
      p ∈ N ∧ torusQ (C i) (R i) p < R i ^ 2 / 4 := fun i =>
    eventually_sublevel_subset (hc i) (pow_pos (hR i) 2) (isCompact_torusQ_le (hR i))
      (hN.inter (isOpen_lt (hc i) continuous_const)) fun p hp =>
      ⟨hCN i p (le_antisymm hp (torusQ_nonneg _ _ p)),
        show torusQ (C i) (R i) p < R i ^ 2 / 4 by
          linarith [div_pos (pow_pos (hR i) 2) four_pos]⟩
  have hapart : ∀ i j, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p,
      torusQ (C i) (R i) p ≤ s → torusQ (C j) (R j) p ≤ s → i = j := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ _ => hij
    refine (eventually_sublevel_subset ((hc i).max (hc j)) (pow_pos (hR i) 2)
      ((isCompact_torusQ_le (c := C i) (hR i)).of_isClosed_subset
        (isClosed_le ((hc i).max (hc j)) continuous_const)
        fun p hp => le_trans (le_max_left _ (torusQ (C j) (R j) p)) hp) isOpen_empty
      fun p hp => ?_).mono
      fun s hs p h₁ h₂ => (hs p (max_le h₁ h₂)).elim
    exact hij (hdisj i j p (le_antisymm (max_le_iff.1 hp).1 (torusQ_nonneg _ _ p))
      (le_antisymm (max_le_iff.1 hp).2 (torusQ_nonneg _ _ p)))
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((eventually_all.2 hin).and
    (eventually_all.2 fun i => eventually_all.2 (hapart i))).and self_mem_nhdsWithin |>.exists
  refine ⟨Real.sqrt s, Real.sqrt_pos.2 hs, fun r hr hrs => ?_⟩
  have hr2 : r ^ 2 ≤ s := by
    calc r ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
      _ = s := Real.sq_sqrt hs.le
  have hone : ∀ i p, torusQ (C i) (R i) p < r ^ 2 →
      roundTube C R r p = 3 - 5/2 * hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p) := by
    intro i p h
    rw [roundTube, Finset.sum_eq_single i (fun j _ hj => hump_eq_zero (by nlinarith) ?_) (by simp)]
    exact le_of_not_ge fun h' => hj (hs₂ j i p (h'.trans hr2) (h.le.trans hr2))
  refine ⟨fun i p h => ⟨(hs₁ i p (h.le.trans hr2)).1, (hs₁ i p (h.le.trans hr2)).2, hone i p h⟩,
    fun p => ?_, fun p hval => ?_⟩
  · by_cases hin' : ∃ i, torusQ (C i) (R i) p < r ^ 2
    · obtain ⟨i, hi⟩ := hin'
      rw [hone i p hi]
      exact ⟨by linarith [hump_le_one (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p)],
        by linarith [hump_nonneg (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p)]⟩
    · rw [roundTube_eq_three hr (by simpa using hin')]
      norm_num
  · obtain ⟨i, hi⟩ : ∃ i, torusQ (C i) (R i) p < r ^ 2 := by
      by_contra hn
      rw [roundTube_eq_three hr (by simpa using hn)] at hval
      norm_num at hval
    have hev : roundTube C R r =ᶠ[𝓝 p]
        fun q => 3 - 5/2 * hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) q) :=
      ((hc i).continuousAt.eventually_lt_const hi).mono fun q hq => hone i q hq
    have hv := hev.eq_of_nhds
    have hh₀ : 0 < hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p) := by
      rcases hval with h | h <;> linarith
    have hh₁ : hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) p) < 1 := by
      rcases hval with h | h <;> linarith
    have hab : r ^ 2 / 2 < r ^ 2 := by nlinarith
    have hd := contDiff_torusQ.differentiable (by simp) p (𝕜 := ℝ) (f := torusQ (C i) (R i))
    have hdh : DifferentiableAt ℝ
        (fun q => hump (r ^ 2 / 2) (r ^ 2) (torusQ (C i) (R i) q)) p :=
      (contDiff_hump.differentiable (by simp) _).comp p hd
    rw [hev.fderiv_eq, fderiv_const_sub, neg_ne_zero, fderiv_const_mul hdh]
    refine smul_ne_zero (by norm_num) (fderiv_hump_comp_ne_zero hab hd hh₀ hh₁ ?_)
    exact fderiv_torusQ_ne_zero (hR i) (lt_trans (by positivity) (lt_of_hump_lt_one hab hh₁))
      (hs₁ i p (hi.le.trans hr2)).2

end FarFloer.HaydenSundberg

end
