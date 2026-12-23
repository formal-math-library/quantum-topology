/-
Half discs removed from connected open sets, and the linear fractional map that reads them.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Basic

/-!
# Removing a half disc

A disc about a point of the boundary of a connected open set, cut by the boundary along a
diameter, meets the set in half discs; removing a smaller closed half disc leaves the set
connected.  The map `u ↦ (1 - u) / (1 + u)` carries the imaginary axis to the unit circle and the
right half plane into it.

## Main definitions

* `FloerAnalysis.Stab.cayley`: the linear fractional map.
* `FloerAnalysis.Stab.halfBall`: the open half disc on one side of the imaginary axis.

## Main results

* `FloerAnalysis.Stab.isPreconnected_sdiff_halfDisc`: the removal of a closed half disc.
-/

open Set Metric Topology Real

noncomputable section

namespace FloerAnalysis.Stab

/-- The map `u ↦ (1 - u) / (1 + u)`. -/
def cayley (u : ℂ) : ℂ := (1 - u) / (1 + u)

/-- The map is an involution off its pole. -/
theorem cayley_cayley {u : ℂ} (hu : 1 + u ≠ 0) : 1 + cayley u ≠ 0 ∧ cayley (cayley u) = u := by
  have h : 1 + cayley u = 2 / (1 + u) := by rw [cayley]; field_simp; ring
  refine ⟨h ▸ div_ne_zero two_ne_zero hu, ?_⟩
  show (1 - cayley u) / (1 + cayley u) = u
  rw [h, cayley]
  field_simp
  ring

/-- A point of norm less than one is not the pole. -/
theorem one_add_ne_zero {u : ℂ} (hu : ‖u‖ < 1) : 1 + u ≠ 0 := fun h => by
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hu
  exact lt_irrefl _ hu

/-- The sides of the imaginary axis go to the two sides of the unit circle. -/
theorem norm_cayley_lt_one_iff {u : ℂ} (hu : 1 + u ≠ 0) :
    (‖cayley u‖ < 1 ↔ 0 < u.re) ∧ (‖cayley u‖ = 1 ↔ u.re = 0) ∧ (1 < ‖cayley u‖ ↔ u.re < 0) := by
  have h0 : 0 < ‖1 + u‖ := norm_pos_iff.2 hu
  have hsq : ‖1 + u‖ ^ 2 - ‖1 - u‖ ^ 2 = 4 * u.re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hn := norm_nonneg (1 - u)
  rw [cayley, norm_div, div_lt_one h0, div_eq_one_iff_eq h0.ne', one_lt_div h0]
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  · rw [h] at hsq; linarith
  · exact (pow_left_inj₀ hn h0.le two_ne_zero).1 (by linarith)

/-- The open half disc of radius `R` on the side of the sign `s` of the imaginary axis. -/
def halfBall (s R : ℝ) : Set ℂ := {u | ‖u‖ < R ∧ 0 < s * u.re}

/-- A half disc is open and preconnected. -/
theorem isOpen_halfBall (s R : ℝ) : IsOpen (halfBall s R) ∧ IsPreconnected (halfBall s R) := by
  refine ⟨(isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)), ?_⟩
  have h : halfBall s R = ball 0 R ∩ {u : ℂ | 0 < s * u.re} := by ext u; simp [halfBall]
  rw [h]
  exact ((convex_ball _ _).inter (convex_halfSpace_gt
    ⟨fun x y => by rw [Complex.add_re, mul_add], fun c x => by
      rw [Complex.smul_re, smul_eq_mul, smul_eq_mul]; ring⟩ 0)).isPreconnected

/-- A half annulus is preconnected, and not empty when the radii differ. -/
theorem isPreconnected_halfAnnulus {s r R : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 ≤ r) :
    IsPreconnected (halfBall s R ∩ {u | r < ‖u‖}) := by
  have h : halfBall s R ∩ {u | r < ‖u‖} =
      (fun p : ℝ × ℝ => (s * p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Ioo r R ×ˢ Ioo (-(π / 2)) (π / 2)) := by
    ext u
    constructor
    · rintro ⟨⟨hu, hre⟩, hru⟩
      have hne : u ≠ 0 := fun h => by simp [h] at hre
      have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      set v : ℂ := (s : ℂ) * u
      have hv : ‖v‖ = ‖u‖ := by
        rcases hs with rfl | rfl <;> simp [v]
      refine ⟨(‖v‖, v.arg), ⟨⟨hv ▸ hru, hv ▸ hu⟩, ?_⟩, ?_⟩
      · exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa [v] using hre)))
      · show (s * ‖v‖ : ℂ) * _ = u
        rw [mul_assoc, Complex.norm_mul_exp_arg_mul_I, ← mul_assoc]
        exact_mod_cast (congrArg (fun a : ℝ => (a : ℂ) * u) hss).trans (by simp)
    · rintro ⟨⟨t, θ⟩, ⟨⟨htr, htR⟩, hθ⟩, rfl⟩
      have ht : 0 < t := hr.trans_lt htr
      have hnorm : ‖(s * t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
        rcases hs with rfl | rfl <;> simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos ht]
      refine ⟨⟨by rw [hnorm]; exact htR, ?_⟩, by show r < ‖_‖; rw [hnorm]; exact htr⟩
      have hc := Real.cos_pos_of_mem_Ioo hθ
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
        add_zero, sub_zero, Complex.mul_re]
      rcases hs with rfl | rfl <;> nlinarith [mul_pos ht hc]
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- **Removing a closed half disc.**  An open preconnected set that contains an open half disc
and meets no point of the diameter stays preconnected without a smaller closed half disc. -/
theorem isPreconnected_sdiff_halfDisc {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : ℂ → Y}
    {s r R : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContinuousOn f (ball 0 R)) (hinj : InjOn f (ball 0 R)) {O : Set Y} (hO : IsOpen O)
    (hOc : IsPreconnected O) (hopen : IsOpen (f '' halfBall s R)) (hH : f '' halfBall s R ⊆ O)
    (hax : ∀ u : ℂ, ‖u‖ ≤ r → u.re = 0 → f u ∉ O) :
    IsPreconnected (O \ f '' {u : ℂ | ‖u‖ ≤ r ∧ 0 ≤ s * u.re}) := by
  set K := f '' {u : ℂ | ‖u‖ ≤ r ∧ 0 ≤ s * u.re} with hKdef
  set H := f '' halfBall s R with hHdef
  have hsub : {u : ℂ | ‖u‖ ≤ r ∧ 0 ≤ s * u.re} ⊆ ball 0 R := fun u hu =>
    mem_ball_zero_iff.2 (hu.1.trans_lt hrR)
  have hK : IsClosed K := by
    refine (IsCompact.image_of_continuousOn ?_ (hf.mono hsub)).isClosed
    exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)))
      fun u hu => mem_closedBall_zero_iff.2 hu.1
  have hOK : O ∩ K ⊆ H := by
    rintro _ ⟨hy, u, ⟨hu, hre⟩, rfl⟩
    rcases hre.lt_or_eq with h | h
    · exact ⟨u, ⟨hu.trans_lt hrR, h⟩, rfl⟩
    · refine absurd hy (hax u hu ?_)
      rcases hs with rfl | rfl <;> linarith
  have hHK : H \ K = f '' (halfBall s R ∩ {u | r < ‖u‖}) := by
    ext y
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hK⟩
      exact ⟨u, ⟨hu, not_le.1 fun h => hK ⟨u, ⟨h, hu.2.le⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hru⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rintro ⟨v, hv, he⟩
      rw [hinj (hsub hv) (mem_ball_zero_iff.2 hu.1) he] at hv
      exact hv.1.not_gt hru
  have hHc : IsPreconnected (H \ K) := by
    rw [hHK]
    exact (isPreconnected_halfAnnulus hs hr).image _
      (hf.mono fun u hu => mem_ball_zero_iff.2 hu.1.1)
  have hHne : H.Nonempty := by
    refine ⟨_, ((s * ((r + R) / 2) : ℝ) : ℂ), ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]
      rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    · rw [Complex.ofReal_re]
      rcases hs with rfl | rfl <;> linarith
  have key : ∀ u v, IsOpen u → IsOpen v → O \ K ⊆ u ∪ v → (O \ K) ∩ (u ∩ v) = ∅ →
      H \ K ⊆ u → O \ K ⊆ u := by
    intro u v hu hv hsuv huv hHu
    rw [eq_empty_iff_forall_notMem] at huv
    have hcov : O ⊆ ((u ∩ (O \ K)) ∪ H) ∪ (v ∩ (O \ K)) := fun x hx => by
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hOK ⟨hx, hxK⟩))
      · rcases hsuv ⟨hx, hxK⟩ with h | h
        exacts [Or.inl (Or.inl ⟨h, hx, hxK⟩), Or.inr ⟨h, hx, hxK⟩]
    have hdis : O ∩ (((u ∩ (O \ K)) ∪ H) ∩ (v ∩ (O \ K))) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨-, h1 | h1, h2⟩
      · exact huv x ⟨h2.2, h1.1, h2.1⟩
      · exact huv x ⟨h2.2, hHu ⟨h1, h2.2.2⟩, h2.1⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hOc _ _
      ((hu.inter (hO.sdiff hK)).union hopen) (hv.inter (hO.sdiff hK)) hcov hdis with h | h
    · exact fun x hx => (h hx.1).elim (fun h' => h'.1) fun h' => hHu ⟨h', hx.2⟩
    · obtain ⟨x, hx⟩ := hHne
      obtain ⟨hxv, hxO⟩ := h (hH hx)
      exact absurd (hHu ⟨hx, hxO.2⟩) fun hxu => huv x ⟨hxO, hxu, hxv⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv huv
  rcases isPreconnected_iff_subset_of_disjoint.1 hHc u v hu hv
    (fun x hx => hsuv ⟨hH hx.1, hx.2⟩)
    (subset_eq_empty (inter_subset_inter_left _ (sdiff_subset_sdiff_left hH)) huv) with h | h
  · exact Or.inl (key u v hu hv hsuv huv h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ hsuv) (inter_comm u v ▸ huv) h)

end FloerAnalysis.Stab

end
