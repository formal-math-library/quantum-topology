/-
Parallels of cores shrink to exact small parallels in straightened coordinates.
-/
import Canon.Knot.LinkIsotopy
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shrinking parallels

Let a diffeomorphism `X` of space straighten the cores of disjoint embedded ribbons `P i`, so that
in its coordinates each core `c i` lies in a level of a linear function `ℓ` and the ribbon leaves
it with the velocity `v`, where `ℓ v = 1`.  A link of parallels at given heights in the ribbons is
then isotopic to the link of the straight parallels `c i + η h • v` for every small `η`, inside the
ribbons and the image of any open set round the cores.

## Main results

* `FarFloer.HaydenSundberg.exists_forall_norm_remainder_le`.
* `FarFloer.HaydenSundberg.exists_thinRibbons`.
* `FarFloer.HaydenSundberg.exists_parallelShrink`.
-/

open Set Filter Metric Real
open scoped ContDiff Topology Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The open strip over which the ribbons are given. -/
private abbrev strip : Set (ℝ × ℝ) := univ ×ˢ Ioo (-2) 2

/-- A periodic function on a strip that vanishes on the middle line to first order is small, with
its derivative, on a thin strip. -/
theorem exists_forall_norm_remainder_le {E : ℝ × ℝ → E3}
    (hE : ContDiffOn ℝ ∞ E strip) (hper : ∀ t s, E (t + 2 * π, s) = E (t, s))
    (h0 : ∀ t, E (t, 0) = 0) (h1 : ∀ t, HasDerivAt (fun s => E (t, s)) 0 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ p : ℝ × ℝ, |p.2| ≤ δ →
      ‖fderiv ℝ E p‖ ≤ ε ∧ ‖E p‖ ≤ ε * |p.2| ∧
        ∀ q : ℝ × ℝ, |q.2| ≤ δ → ‖E p - E q‖ ≤ ε * ‖p - q‖ := by
  have hopen : IsOpen (strip : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hd : ∀ p ∈ strip, DifferentiableAt ℝ E p := fun p hp =>
    (hE.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hzero : ∀ t, fderiv ℝ E (t, 0) = 0 := fun t => by
    have hF := (hd (t, 0) ⟨mem_univ _, by norm_num⟩).hasFDerivAt
    have e0 : fderiv ℝ E (t, 0) (1, 0) = 0 :=
      (hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))).unique
        ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall h0))
    have e1 : fderiv ℝ E (t, 0) (0, 1) = 0 :=
      (hF.comp_hasDerivAt 0 ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0))).unique (h1 t)
    refine ContinuousLinearMap.ext fun p => ?_
    rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul, e0, e1]
    simp
  have hperd : ∀ t s, fderiv ℝ E (t + 2 * π, s) = fderiv ℝ E (t, s) := fun t s => by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := E) (x := (t, s)) ((2 * π : ℝ), (0 : ℝ))
    rw [Prod.mk_add_mk, add_zero,
      show (fun x : ℝ × ℝ => E (x + (2 * π, 0))) = E from funext fun x => by
        rw [show x + (2 * π, 0) = (x.1 + 2 * π, x.2) by ext <;> simp, hper]] at this
    exact this.symm
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * π), ‖fderiv ℝ E (t, s)‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hsw : ContinuousAt (fun z : ℝ × ℝ => ‖fderiv ℝ E (z.2, z.1)‖) (0, t) :=
      ((hE.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
        (hopen.mem_nhds ⟨mem_univ t, by norm_num⟩) |>.comp_of_eq
          continuous_swap.continuousAt rfl).norm
    exact hsw.eventually_lt_const (by simp [hzero, hε])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set d := min (δ / 2) 1
  have hd0 : 0 < d := lt_min (half_pos hδ) one_pos
  have hsmall : ∀ p : ℝ × ℝ, |p.2| ≤ d → ‖fderiv ℝ E p‖ ≤ ε := fun p hp => by
    obtain ⟨k, hk⟩ := Knot.Perturbation.exists_int_sub_mul_mem_Ico two_pi_pos p.1
    have hs : dist p.2 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left (δ / 2) 1]
    have hP : Function.Periodic (fun t => fderiv ℝ E (t, p.2)) (2 * π) := fun t => hperd t p.2
    rw [show fderiv ℝ E p = fderiv ℝ E (p.1 - k * (2 * π), p.2) from
      (hP.sub_int_mul_eq k).symm]
    exact (hball hs _ ⟨hk.1, hk.2.le⟩).le
  have hconv : Convex ℝ (univ ×ˢ Icc (-d) d : Set (ℝ × ℝ)) :=
    convex_univ.prod (convex_Icc _ _)
  have hlip : ∀ p q : ℝ × ℝ, |p.2| ≤ d → |q.2| ≤ d → ‖E p - E q‖ ≤ ε * ‖p - q‖ := fun p q hp hq =>
    hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hd x ⟨mem_univ _, by
        constructor <;> linarith [hx.2.1, hx.2.2, min_le_right (δ / 2) 1]⟩)
      (fun x hx => hsmall x (abs_le.2 hx.2)) ⟨mem_univ _, abs_le.1 hq⟩ ⟨mem_univ _, abs_le.1 hp⟩
  refine ⟨d, hd0, min_le_right _ _, fun p hp => ⟨hsmall p hp, ?_, fun q => hlip p q hp⟩⟩
  have h := hlip p (p.1, 0) hp (by simpa using hd0.le)
  rw [h0, sub_zero] at h
  refine h.trans_eq ?_
  simp [Prod.norm_def]

variable {n m : ℕ}

/-- **Thin ribbons.**  Ribbons that differ from the straight ribbons `c i t + s • v` by maps that
vanish to first order at `s = 0` are embedded and in a given open set when they are thin, also
between them and the straight ones. -/
theorem exists_thinRibbons {c : Fin n → ℝ → E3} (hcd : ∀ i, ContDiff ℝ ∞ (c i))
    (hcp : ∀ i, Function.Periodic (c i) (2 * π)) (hcder : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j t t', c i t = c j t' → i = j ∧ ∃ k : ℤ, t - t' = k * (2 * π))
    {ℓ : E3 →L[ℝ] ℝ} {v : E3} {z : Fin n → ℝ} (hv : ℓ v = 1) (hℓ : ∀ i t, ℓ (c i t) = z i)
    {E : Fin n → ℝ × ℝ → E3} (hEd : ∀ i, ContDiffOn ℝ ∞ (E i) strip)
    (hEp : ∀ i t s, E i (t + 2 * π, s) = E i (t, s)) (hE0 : ∀ i t, E i (t, 0) = 0)
    (hE1 : ∀ i t, HasDerivAt (fun s => E i (t, s)) 0 0)
    {N : Set E3} (hN : IsOpen N) (hcN : ∀ i t, c i t ∈ N) :
    ∃ η > 0, η ≤ 1 ∧ ∀ (w : ℝ) i t (s : ℝ), |w| ≤ 1 → |s| ≤ η →
      c i t + s • v + w • E i (t, s) ∈ N ∧
      deriv (c i) t + w • fderiv ℝ (E i) (t, s) (1, 0) ≠ 0 ∧
      ∀ i' t' s', |s'| ≤ η →
        c i t + s • v + w • E i (t, s) = c i' t' + s' • v + w • E i' (t', s') →
        i = i' ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
  -- constants
  let C : Knot.Link 𝓘(ℝ, E3) E3 n := Knot.Link.ofContDiff c hcd hcp hcder hcinj
  obtain ⟨d, hd, hdist⟩ := C.exists_pos_le_norm_sub
  choose a ha ha' ha'' using fun i => Knot.Perturbation.exists_bilipschitz_of_embedded (c i)
    ((hcd i).of_le (by simp)) (hcp i) (fun s t e => (hcinj i i s t e).2) (hcder i)
  obtain ⟨a₀, ha₀, ha₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite a ha
  obtain ⟨ρ, hρ, hρN⟩ : ∃ ρ > 0, ∀ i t, ball (c i t) ρ ⊆ N := by
    have hK : IsCompact (⋃ i, c i '' Icc 0 (2 * π)) :=
      isCompact_iUnion fun i => isCompact_Icc.image (hcd i).continuous
    obtain ⟨ρ, hρ, hsub⟩ := hK.exists_thickening_subset_open hN (by
      simp only [iUnion_subset_iff, image_subset_iff]
      exact fun i t _ => hcN i t)
    refine ⟨ρ, hρ, fun i t => (ball_subset_thickening ?_ ρ).trans hsub⟩
    obtain ⟨k, hk⟩ := Knot.Perturbation.exists_int_sub_mul_mem_Ico two_pi_pos t
    exact mem_iUnion.2 ⟨i, t - k * (2 * π), ⟨hk.1, hk.2.le⟩, (hcp i).sub_int_mul_eq k⟩
  set A := ‖v‖ + 1
  have hA : 0 < A := by positivity
  set M := ‖ℓ‖ + 1
  have hM : 0 < M := by positivity
  set ε := min 1 (a₀ / (4 * (A * M + 1) * (a₀ + 1)))
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεM : ε * (4 * (A * M + 1) * (a₀ + 1)) ≤ a₀ := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  choose δ hδ hδ₁ hδE using fun i => exists_forall_norm_remainder_le (hEd i)
    (hEp i) (hE0 i) (hE1 i) hε
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite δ hδ
  refine ⟨min (min δ₀ 1) (min (d / (4 * A)) (ρ / (2 * A))), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  set η := min (min δ₀ 1) (min (d / (4 * A)) (ρ / (2 * A)))
  have hηδ : η ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη : 0 < η := by positivity
  have hηd : η * (4 * A) ≤ d := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηρ : η * (2 * A) ≤ ρ := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _))
  -- the thin ribbons between the straightened and the straight ones
  let F : ℝ → Fin n → ℝ → ℝ → E3 := fun w i t s => c i t + s • v + w • E i (t, s)
  have hoff : ∀ w i t s, |w| ≤ 1 → |s| ≤ η → ‖F w i t s - c i t‖ ≤ A * η := by
    intro w i t s hw hs
    have h1 := (hδE i (t, s) (le_trans hs (hηδ.trans (hδ₀' i)))).2.1
    simp only [F, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |w| * ‖E i (t, s)‖ ≤ 1 * η :=
      mul_le_mul hw (h1.trans ((mul_le_of_le_one_left (abs_nonneg _) hε₁).trans hs))
        (norm_nonneg _) zero_le_one
    have h3 : |s| * ‖v‖ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    simp only [A]
    linarith
  have hsep : ∀ w i i' t t' s s', |w| ≤ 1 → |s| ≤ η → |s'| ≤ η →
      F w i t s = F w i' t' s' → i = i' ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
    intro w i i' t t' s s' hw hs hs' e
    obtain rfl : i = i' := by
      by_contra hne
      have h1 := hdist i i' hne t t'
      have h2 := hoff w i t s hw hs
      have h3 := hoff w i' t' s' hw hs'
      rw [Knot.Link.ofContDiff_apply, Knot.Link.ofContDiff_apply] at h1
      have : ‖c i t - c i' t'‖ ≤ A * η + A * η := by
        calc ‖c i t - c i' t'‖ = ‖(F w i' t' s' - c i' t') - (F w i t s - c i t)‖ := by
              rw [e]; congr 1; abel
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h3 h2)
      nlinarith
    set k := round ((t - t') / (2 * π))
    set u := t' + k * (2 * π) with hu
    have hut : |t - u| ≤ π := by
      have e1 : t - u = ((t - t') / (2 * π) - k) * (2 * π) := by
        rw [hu]; field_simp; ring
      rw [e1, abs_mul, abs_of_pos two_pi_pos]
      nlinarith [abs_sub_round ((t - t') / (2 * π)), pi_pos]
    have hcu : c i u = c i t' := (hcp i).int_mul k t'
    have hEu : E i (u, s') = E i (t', s') :=
      (show Function.Periodic (fun t => E i (t, s')) (2 * π) from fun t => hEp i t s').int_mul k t'
    have e' : c i t + s • v + w • E i (t, s) = c i u + s' • v + w • E i (u, s') := by
      rw [hcu, hEu]; exact e
    set D := ‖(c i t - c i u) + (s - s') • v‖
    have hs₁ : |s - s'| ≤ M * D := by
      have h1 := ℓ.le_opNorm ((c i t - c i u) + (s - s') • v)
      rw [map_add, map_sub, map_smul, hℓ, hℓ, hv, sub_self, zero_add, smul_eq_mul, mul_one,
        Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by simp [M]) (norm_nonneg _))
    have ht₁ : a₀ * |t - u| ≤ D + |s - s'| * A := by
      refine ((mul_le_mul_of_nonneg_right (ha₀' i) (abs_nonneg _)).trans (ha'' i t u hut)).trans ?_
      calc ‖c i t - c i u‖ = ‖((c i t - c i u) + (s - s') • v) - (s - s') • v‖ := by
            rw [add_sub_cancel_right]
        _ ≤ D + ‖(s - s') • v‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simp [A]) (abs_nonneg _))
    have hD : D ≤ ε * (|t - u| + |s - s'|) := by
      have e1 : (c i t - c i u) + (s - s') • v = w • (E i (u, s') - E i (t, s)) := by
        rw [smul_sub, sub_smul]
        linear_combination (norm := abel) e'
      show ‖_‖ ≤ _
      rw [e1, norm_smul, norm_sub_rev, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans
        (((hδE i (t, s) (hs.trans (hηδ.trans (hδ₀' i)))).2.2 (u, s')
          (hs'.trans (hηδ.trans (hδ₀' i)))).trans (mul_le_mul_of_nonneg_left ?_ hε.le))
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hD0 : D = 0 := by
      have h1 : |t - u| + |s - s'| ≤ D * ((1 + M * A) / a₀ + M) := by
        have : |t - u| ≤ D * ((1 + M * A) / a₀) := by
          rw [← mul_div_assoc, le_div_iff₀ ha₀]
          nlinarith [mul_le_mul_of_nonneg_right hs₁ hA.le]
        linarith
      have h2 : ε * ((1 + M * A) / a₀ + M) < 1 := by
        rw [div_add' _ _ _ ha₀.ne', ← mul_div_assoc, div_lt_one ha₀]
        have hM4 : (1 + M * A + M * a₀) < 4 * (A * M + 1) * (a₀ + 1) := by
          nlinarith [mul_pos hA hM, mul_pos hM ha₀, mul_nonneg hM.le (norm_nonneg v),
            mul_nonneg (mul_nonneg hM.le ha₀.le) (norm_nonneg v)]
        nlinarith
      have h3 := hD.trans (mul_le_mul_of_nonneg_left h1 hε.le)
      have h0 : 0 ≤ D := norm_nonneg _
      by_contra hne
      have : ε * (D * ((1 + M * A) / a₀ + M)) < D := by
        calc _ = D * (ε * ((1 + M * A) / a₀ + M)) := by ring
          _ < D * 1 := mul_lt_mul_of_pos_left h2 (lt_of_le_of_ne h0 (Ne.symm hne))
          _ = D := mul_one D
      linarith
    have hs0 : s = s' := by
      have : |s - s'| ≤ 0 := by rwa [hD0, mul_zero] at hs₁
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
    have htu : a₀ * |t - u| ≤ 0 := by simpa [hD0, hs0] using ht₁
    refine ⟨rfl, hs0, k, ?_⟩
    have := abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right htu ha₀) (abs_nonneg (t - u)))
    rw [hu] at this
    linarith
  intro w i t s hw hs
  refine ⟨hρN i t ?_, fun h0 => ?_, fun i' t' s' hs' => hsep w i i' t t' s s' hw hs hs'⟩
  · rw [mem_ball, dist_eq_norm]
    exact (hoff w i t s hw hs).trans_lt (by nlinarith)
  · have h2 : ‖w • fderiv ℝ (E i) (t, s) (1, 0)‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [Prod.norm_def]
      simpa using (hδE i (t, s) (hs.trans (hηδ.trans (hδ₀' i)))).1
    have h3 := (ha₀' i).trans (ha' i t)
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at h3
    have hK : 2 ≤ 4 * (A * M + 1) * (a₀ + 1) := by nlinarith [mul_pos hA hM]
    nlinarith [mul_le_mul_of_nonneg_left hK hε.le]

/-- **Parallels shrink.**  The components of `L` are the parallels at the heights `h j` in the
ribbons `P (κ j)`, run forwards or backwards as `σ j` is `1` or `-1`.  For every small `η` they
move, inside the ribbons and `X '' N`, to the images under `X` of the straight parallels at the
heights `η * h j`, which lie in `N`. -/
theorem exists_parallelShrink {P : Fin n → ℝ × ℝ → E3}
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) strip) (hper : ∀ i t s, P i (t + 2 * π, s) = P i (t, s))
    (hinj : ∀ i j t s t' s', |s| ≤ 1 → |s'| ≤ 1 → P i (t, s) = P j (t', s') →
      i = j ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * π))
    (hder : ∀ i t s, |s| ≤ 1 → deriv (fun u => P i (u, s)) t ≠ 0)
    {X X' : E3 → E3} (hX : ContDiff ℝ ∞ X) (hX' : ContDiff ℝ ∞ X') (hl : ∀ x, X' (X x) = x)
    (hr : ∀ y, X (X' y) = y) {c : Fin n → ℝ → E3} (hc : ∀ i t, X' (P i (t, 0)) = c i t)
    {ℓ : E3 →L[ℝ] ℝ} {v : E3} {z : Fin n → ℝ} (hv : ℓ v = 1) (hℓ : ∀ i t, ℓ (c i t) = z i)
    (hν : ∀ i t, HasDerivAt (fun s => X' (P i (t, s))) v 0)
    {N : Set E3} (hN : IsOpen N) (hcN : ∀ i t, c i t ∈ N)
    (L : Knot.Link 𝓘(ℝ, E3) E3 m) (κ : Fin m → Fin n) {h σ : Fin m → ℝ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hκ : ∀ j j', κ j = κ j' → h j = h j' → j = j')
    (hh : ∀ j, |h j| ≤ 1) (hL : ∀ j t, L j t = P (κ j) (σ j * t, h j)) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∃ (L₂ : Knot.Link 𝓘(ℝ, E3) E3 m)
      (f : Knot.Link.Isotopy L L₂),
      (∀ j t, L₂ j t = X (c (κ j) (σ j * t) + (η * h j) • v) ∧
        c (κ j) (σ j * t) + (η * h j) • v ∈ N) ∧
        ∀ τ j t, (∃ i u s, |s| ≤ 1 ∧ f.toFun τ j t = P i (u, s)) ∨ f.toFun τ j t ∈ X '' N := by
  -- straightened ribbons and what they differ by from straight ribbons
  have hQ : ∀ i, ContDiffOn ℝ ∞ (fun p => X' (P i p)) strip := fun i =>
    hX'.comp_contDiffOn (hP i)
  have hcd : ∀ i, ContDiff ℝ ∞ (c i) := fun i => by
    rw [← funext (hc i)]
    exact (hQ i).comp_contDiff (contDiff_id.prodMk contDiff_const)
      fun u => by simp
  have hcp : ∀ i, Function.Periodic (c i) (2 * π) := fun i t => by rw [← hc, hper, hc]
  have hcder : ∀ i t, deriv (c i) t ≠ 0 := fun i t h0 => by
    have hd : HasDerivAt (fun u => X (c i u)) (fderiv ℝ X (c i t) (deriv (c i) t)) t :=
      (hX.differentiable (by simp) (c i t)).hasFDerivAt.comp_hasDerivAt t
        ((hcd i).differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero, funext fun u => (by rw [← hc, hr] : X (c i u) = P i (u, 0))] at hd
    exact hder i t 0 (by simp) hd.deriv
  have hcinj : ∀ i j t t', c i t = c j t' → i = j ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
    intro i j t t' e
    rw [← hc, ← hc] at e
    obtain ⟨a, -, b⟩ := hinj i j t 0 t' 0 (by simp) (by simp)
      (by rw [← hr (P i (t, 0)), e, hr])
    exact ⟨a, b⟩
  have hinjX : ∀ x, Function.Injective (fderiv ℝ X x) := fun x => by
    have e := (hX'.differentiable (by simp) (X x)).hasFDerivAt.comp x
      (hX.differentiable (by simp) x).hasFDerivAt
    rw [show X' ∘ X = id from funext hl] at e
    exact Function.LeftInverse.injective (g := fderiv ℝ X' (X x))
      fun u => DFunLike.congr_fun (e.unique (hasFDerivAt_id x)) u
  set E : Fin n → ℝ × ℝ → E3 := fun i p => X' (P i p) - c i p.1 - p.2 • v with hE
  have hEd : ∀ i, ContDiffOn ℝ ∞ (E i) strip := fun i =>
    ((hQ i).sub ((hcd i).comp contDiff_fst).contDiffOn).sub
      (contDiff_snd.smul contDiff_const).contDiffOn
  obtain ⟨η₀, hη₀, hη₁, hthin⟩ := exists_thinRibbons hcd hcp hcder hcinj hv hℓ hEd
    (fun i t s => by simp only [hE, hper, hcp i t]) (fun i t => by simp [hE, hc])
    (fun i t => by
      have h1 := ((hν i t).sub_const (c i t)).sub ((hasDerivAt_id 0).smul_const v)
      rw [one_smul, sub_self] at h1
      exact h1)
    hN hcN
  refine ⟨η₀, hη₀, fun η hη hηle => ?_⟩
  have hη1 : η ≤ 1 := hηle.trans hη₁
  let F : ℝ → Fin n → ℝ → ℝ → E3 := fun w i t s => c i t + s • v + w • E i (t, s)
  -- the motion
  let lam : ℝ → ℝ := fun τ => 1 - (1 - η) * Real.smoothTransition (4 * τ - 1)
  let wgt : ℝ → ℝ := fun τ => 1 - Real.smoothTransition (4 * τ - 2)
  have hlam : ∀ τ, 0 < lam τ ∧ lam τ ≤ 1 := fun τ => by
    constructor <;> nlinarith [Real.smoothTransition.nonneg (4 * τ - 1),
      Real.smoothTransition.le_one (4 * τ - 1)]
  have hwgt : ∀ τ, wgt τ ≠ 1 → lam τ = η := fun τ hτ => by
    have : 4 * τ - 1 ≥ 1 := by
      by_contra hlt
      exact hτ (by
        simp [wgt, Real.smoothTransition.zero_of_nonpos (show 4 * τ - 2 ≤ 0 by linarith)])
    simp [lam, Real.smoothTransition.one_of_one_le this]
  have hw1 : ∀ τ, |wgt τ| ≤ 1 := fun τ => abs_le.2
    ⟨by linarith [Real.smoothTransition.le_one (4 * τ - 2)],
      by linarith [Real.smoothTransition.nonneg (4 * τ - 2)]⟩
  let G : ℝ → Fin m → ℝ → E3 := fun τ j t => F (wgt τ) (κ j) t (lam τ * h j)
  have habs : ∀ τ j, |lam τ * h j| ≤ lam τ := fun τ j => by
    rw [abs_mul, abs_of_pos (hlam τ).1]
    exact mul_le_of_le_one_right (hlam τ).1.le (hh j)
  have hfull : ∀ τ j t, wgt τ = 1 → X (G τ j t) = P (κ j) (t, lam τ * h j) := fun τ j t e => by
    show X (c _ t + _ + _) = _
    rw [e, one_smul, hE]
    conv_rhs => rw [← hr (P (κ j) (t, lam τ * h j))]
    congr 1
    module
  have hGs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 j p.2 := fun j => by
    have hl' : ContDiff ℝ ∞ fun p : ℝ × ℝ => lam p.1 * h j :=
      ((contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)))).mul contDiff_const)
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => wgt p.1 :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const))
    have hin : ∀ p : ℝ × ℝ, (p.2, lam p.1 * h j) ∈ strip := fun p =>
      ⟨mem_univ _, by
        constructor <;> linarith [(abs_le.1 ((habs p.1 j).trans (hlam p.1).2)).1,
          (abs_le.1 ((habs p.1 j).trans (hlam p.1).2)).2]⟩
    exact (((hcd _).comp contDiff_snd).add (hl'.smul contDiff_const)).add
      (hw.smul ((hEd _).comp_contDiff (contDiff_snd.prodMk hl') hin))
  have hγs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => X (G p.1 j p.2) := fun j => hX.comp (hGs j)
  have hγper : ∀ τ j, Function.Periodic (fun t => X (G τ j t)) (2 * π) := fun τ j t => by
    simp only [G, F, hE, hper, hcp (κ j) t]
  have hγd : ∀ τ j t, deriv (fun u => X (G τ j u)) t ≠ 0 := by
    intro τ j t
    by_cases e : wgt τ = 1
    · rw [funext fun u => hfull τ j u e]
      exact hder _ t _ ((habs τ j).trans (hlam τ).2)
    · set s := lam τ * h j
      have hs : |s| ≤ η₀ := ((habs τ j).trans_eq (hwgt τ e)).trans hηle
      have hmem : (t, s) ∈ strip :=
        ⟨mem_univ _, by constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]⟩
      have hdE : HasDerivAt (fun u => E (κ j) (u, s)) (fderiv ℝ (E (κ j)) (t, s) (1, 0)) t :=
        HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, s)) t
          (((hEd _).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).differentiableAt
            (by simp)).hasFDerivAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
      have hdG : HasDerivAt (fun u => G τ j u)
          (deriv (c (κ j)) t + wgt τ • fderiv ℝ (E (κ j)) (t, s) (1, 0)) t :=
        ((((hcd _).differentiable (by simp) t).hasDerivAt).add_const (s • v)).add
          (hdE.const_smul (wgt τ))
      have hdX : HasDerivAt (fun u => X (G τ j u)) (fderiv ℝ X (G τ j t)
          (deriv (c (κ j)) t + wgt τ • fderiv ℝ (E (κ j)) (t, s) (1, 0))) t :=
        (hX.differentiable (by simp) (G τ j t)).hasFDerivAt.comp_hasDerivAt t hdG
      rw [hdX.deriv]
      intro h0
      refine (hthin _ (κ j) t s (hw1 τ) hs).2.1 (hinjX (G τ j t) ?_)
      rw [h0, map_zero]
  have hγi : ∀ τ j j' t t', X (G τ j t) = X (G τ j' t') →
      j = j' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
    intro τ j j' t t' e
    obtain ⟨a, b, hk⟩ : κ j = κ j' ∧ lam τ * h j = lam τ * h j' ∧
        ∃ k : ℤ, t - t' = k * (2 * π) := by
      by_cases e' : wgt τ = 1
      · rw [hfull τ j t e', hfull τ j' t' e'] at e
        exact hinj _ _ _ _ _ _ ((habs τ j).trans (hlam τ).2) ((habs τ j').trans (hlam τ).2) e
      · exact (hthin _ (κ j) t _ (hw1 τ) (((habs τ j).trans_eq (hwgt τ e')).trans hηle)).2.2
          (κ j') t' _ (((habs τ j').trans_eq (hwgt τ e')).trans hηle)
          (Function.LeftInverse.injective hl e)
    exact ⟨hκ j j' a (mul_left_cancel₀ (hlam τ).1.ne' b), hk⟩
  -- the two directions of running
  have hσ0 : ∀ j, σ j ≠ 0 := fun j => by rcases hσ j with e | e <;> rw [e] <;> norm_num
  have hσp : ∀ τ j, Function.Periodic (fun t => X (G τ j (σ j * t))) (2 * π) := fun τ j t => by
    rcases hσ j with e | e <;> simp only [e, one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]
    · exact hγper τ j t
    · exact (hγper τ j).sub_eq (-t)
  have hσd : ∀ τ j t, deriv (fun u => X (G τ j (σ j * u))) t ≠ 0 := fun τ j t => by
    rw [deriv_comp_mul_left (σ j) (fun u => X (G τ j u))]
    exact smul_ne_zero (hσ0 j) (hγd τ j _)
  have hσi : ∀ τ j j' t t', X (G τ j (σ j * t)) = X (G τ j' (σ j' * t')) →
      j = j' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := fun τ j j' t t' e => by
    obtain ⟨rfl, k, hk⟩ := hγi τ j j' _ _ e
    refine ⟨rfl, ?_⟩
    rcases hσ j with e' | e' <;> rw [e'] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  let Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 m := fun τ => Knot.Link.ofContDiff
    (fun j t => X (G τ j (σ j * t)))
    (fun j => (hγs j).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id)))
    (hσp τ) (hσd τ) (hσi τ)
  have hlate : ∀ τ, 3 / 4 ≤ τ → wgt τ = 0 ∧ lam τ = η := fun τ hτ => by
    have hw0 : wgt τ = 0 := by simp [wgt, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 4 * τ - 2 by linarith)]
    exact ⟨hw0, hwgt τ (by rw [hw0]; exact zero_ne_one)⟩
  have hlast : ∀ τ, 3 / 4 ≤ τ → ∀ j t, G τ j t = c (κ j) t + (η * h j) • v := fun τ hτ j t => by
    simp [G, F, hlate τ hτ]
  let f : Knot.Link.Isotopy L (Φ 1) :=
    { toFun := Φ
      contMDiff' := fun j => Knot.Link.contMDiff_prod_iff_contDiff.2
        ((hγs j).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      start' := ⟨1 / 4, by norm_num, fun τ hτ => Knot.Link.ext fun j t => by
        have e : wgt τ = 1 := by
          simp [wgt, Real.smoothTransition.zero_of_nonpos (show 4 * τ - 2 ≤ 0 by linarith)]
        show X (G τ j (σ j * t)) = L j t
        rw [hfull τ j _ e, hL]
        simp [lam, Real.smoothTransition.zero_of_nonpos (show 4 * τ - 1 ≤ 0 by linarith)]⟩
      finish' := ⟨1 / 4, by norm_num, fun τ hτ => Knot.Link.ext fun j t => by
        show X (G τ j (σ j * t)) = X (G 1 j (σ j * t))
        rw [hlast τ (by linarith), hlast 1 (by norm_num)]⟩
      isReparametrization' := ⟨1, fun _ => id, fun _ =>
        ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun _ => rfl⟩⟩ }
  have hball : ∀ w j t s, |w| ≤ 1 → |s| ≤ η → F w (κ j) t s ∈ N := fun w j t s hw hs =>
    (hthin w (κ j) t s hw (hs.trans hηle)).1
  refine ⟨Φ 1, f, fun j t => ⟨congrArg X (hlast 1 (by norm_num) j _), ?_⟩, fun τ j t => ?_⟩
  · have hs : |η * h j| ≤ η := by
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (hh j)
    simpa [F] using hball 0 j (σ j * t) _ (by simp) hs
  · show (∃ i u s, |s| ≤ 1 ∧ X (G τ j (σ j * t)) = P i (u, s)) ∨ X (G τ j (σ j * t)) ∈ X '' N
    by_cases e : wgt τ = 1
    · exact Or.inl ⟨κ j, _, _, (habs τ j).trans (hlam τ).2, hfull τ j _ e⟩
    · exact Or.inr (mem_image_of_mem X (hball _ j _ _ (hw1 τ) ((habs τ j).trans_eq (hwgt τ e))))

end FarFloer.HaydenSundberg

end
