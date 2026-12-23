/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sweeping an arc across a thickened disc

A thickened disc in a manifold whose lower half circle, and whose two caps left and right, lie
in a set carries an interior diffeotopy, supported next to the middle of the disc, which takes
the upper half circle into that set.

Route: in the coordinates of the thickened disc the motion is vertical.  Its end is an iterate of
a short downward step, each of positive vertical derivative, and the motion is the straight
homotopy from the identity to the end, implanted in the manifold.

## Main results

* `Skein.exists_isInteriorDiffeotopy_sweep`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter Canon.Smoothing

noncomputable section

namespace Skein

namespace Sweep

/-- The vertical unit vector of the thickened disc. -/
private def up : ℂ × ℝ := (Complex.I, 0)

private theorem up_ne_zero : up ≠ 0 := fun h => Complex.I_ne_zero (congrArg Prod.fst h)

/-- A map that moves only vertically, smoothly, with positive vertical derivative. -/
private structure IsVertical (G : ℂ × ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  exists_add : ∀ p, ∃ b : ℝ, G p = p + b • up
  exists_fderiv : ∀ p, ∃ L : ℂ × ℝ →L[ℝ] ℂ × ℝ, HasFDerivAt G L p ∧
    (∃ c : ℝ, 0 < c ∧ L up = c • up) ∧ ∀ w, ∃ b : ℝ, L w = w + b • up

private theorem IsVertical.id : IsVertical _root_.id :=
  ⟨contDiff_id, fun p => ⟨0, by simp⟩, fun p => ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id p,
    ⟨1, one_pos, by simp⟩, fun w => ⟨0, by simp⟩⟩⟩

private theorem IsVertical.comp {G K : ℂ × ℝ → ℂ × ℝ} (hG : IsVertical G) (hK : IsVertical K) :
    IsVertical (G ∘ K) := by
  refine ⟨hG.contDiff.comp hK.contDiff, fun p => ?_, fun p => ?_⟩
  · obtain ⟨b, hb⟩ := hK.exists_add p
    obtain ⟨b', hb'⟩ := hG.exists_add (K p)
    exact ⟨b + b', by rw [comp_apply, hb', hb, add_smul, add_assoc]⟩
  · obtain ⟨L, hL, ⟨c, hc, hLu⟩, hLw⟩ := hK.exists_fderiv p
    obtain ⟨L', hL', ⟨c', hc', hL'u⟩, hL'w⟩ := hG.exists_fderiv (K p)
    refine ⟨L'.comp L, hL'.comp p hL, ⟨c * c', mul_pos hc hc', ?_⟩, fun w => ?_⟩
    · rw [ContinuousLinearMap.comp_apply, hLu, map_smul, hL'u, smul_smul]
    · obtain ⟨b, hb⟩ := hLw w
      obtain ⟨b', hb'⟩ := hL'w w
      exact ⟨b' + b * c', by
        rw [ContinuousLinearMap.comp_apply, hb, map_add, map_smul, hb', hL'u, smul_smul, add_smul,
          add_assoc]⟩

private theorem IsVertical.iterate {G : ℂ × ℝ → ℂ × ℝ} (hG : IsVertical G) :
    ∀ n : ℕ, IsVertical G^[n]
  | 0 => IsVertical.id
  | n + 1 => (hG.iterate n).comp hG

/-- Straight homotopies from the identity to a vertical map go through vertical maps. -/
private theorem IsVertical.mix {G : ℂ × ℝ → ℂ × ℝ} (hG : IsVertical G) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : IsVertical fun p => p + v • (G p - p) := by
  refine ⟨contDiff_id.add ((hG.contDiff.sub contDiff_id).const_smul v), fun p => ?_, fun p => ?_⟩
  · obtain ⟨b, hb⟩ := hG.exists_add p
    exact ⟨v * b, by rw [hb, add_sub_cancel_left, smul_smul]⟩
  · obtain ⟨L, hL, ⟨c, hc, hLu⟩, hLw⟩ := hG.exists_fderiv p
    refine ⟨ContinuousLinearMap.id ℝ _ + v • (L - ContinuousLinearMap.id ℝ _),
      (hasFDerivAt_id p).add ((hL.sub (hasFDerivAt_id p)).const_smul v),
      ⟨1 + v * (c - 1), ?_, ?_⟩, fun w => ?_⟩
    · rcases hv.1.eq_or_lt with rfl | h
      · simp
      · nlinarith [mul_pos h hc, hv.2]
    · simp [hLu, add_smul, sub_smul, smul_sub, smul_smul, mul_sub]
    · obtain ⟨b, hb⟩ := hLw w
      exact ⟨v * b, by simp [hb, smul_smul]⟩

private theorem IsVertical.injective {G : ℂ × ℝ → ℂ × ℝ} (hG : IsVertical G) : Injective G := by
  intro p q h
  obtain ⟨b, hb⟩ := hG.exists_add p
  obtain ⟨b', hb'⟩ := hG.exists_add q
  set δ := b - b'
  have hq : q = p + δ • up := by
    rw [h, hb'] at hb
    rw [sub_smul, ← add_sub_assoc, ← hb, add_sub_cancel_right]
  have hline : ∀ t : ℝ, ∃ c > 0,
      HasDerivAt (fun t : ℝ => (G (p + t • up)).1.im) c t := fun t => by
    obtain ⟨L, hL, ⟨c, hc, hLu⟩, -⟩ := hG.exists_fderiv (p + t • up)
    have h1 : HasDerivAt (fun t : ℝ => p + t • up) up t := by
      simpa using ((hasDerivAt_id t).smul_const up).const_add p
    have h2 := hL.comp_hasDerivAt t h1
    rw [hLu] at h2
    have h3 : HasDerivAt (fun t : ℝ => (G (p + t • up)).1.im) ((c • up).1.im) t :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt t h2
    exact ⟨c, hc, h3.congr_deriv (by simp [up])⟩
  have hmono : StrictMono fun t : ℝ => (G (p + t • up)).1.im :=
    strictMono_of_deriv_pos fun t => by
      obtain ⟨c, hc, h'⟩ := hline t
      exact h'.deriv ▸ hc
  have : δ = 0 := hmono.injective (by simp only [zero_smul, add_zero, ← hq, h])
  rw [hq, this, zero_smul, add_zero]

private theorem IsVertical.isLocalDiffeomorphAt {G : ℂ × ℝ → ℂ × ℝ} (hG : IsVertical G)
    (p : ℂ × ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hG.contDiff.contMDiff) ?_
  obtain ⟨L, hL, ⟨c, hc, hLu⟩, hLw⟩ := hG.exists_fderiv p
  suffices hbij : Bijective L by rwa [mfderiv_eq_fderiv, hL.fderiv]
  have hinj : Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero L.toLinearMap).2 fun w hw => ?_
    obtain ⟨b, hb⟩ := hLw w
    have hw0 : L w = 0 := hw
    have hwb : w = (-b) • up := by rw [neg_smul, eq_neg_iff_add_eq_zero, ← hb, hw0]
    rw [hwb, map_smul, hLu, smul_smul, smul_eq_zero, or_iff_left up_ne_zero, mul_eq_zero,
      or_iff_left hc.ne'] at hw0
    rw [hwb, hw0, zero_smul]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A short step down, by a product of a function of the abscissa and the height with a cutoff of
the disc, is vertical. -/
private theorem isVertical_step {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk1 : ∀ p, |k p| ≤ 1)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {L : ℝ} (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) {ε : ℝ}
    (hε : 0 ≤ ε) (hεL : ε * L < 1) :
    IsVertical fun p => p + (-(ε * k (p.1.re, p.2) * χ p.1)) • up := by
  have hd : ContDiff ℝ ∞ fun p : ℂ × ℝ => -(ε * k (p.1.re, p.2) * χ p.1) :=
    ((contDiff_const.mul (hk.comp ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk
      contDiff_snd))).mul (hχ.comp contDiff_fst)).neg
  refine ⟨contDiff_id.add (hd.smul contDiff_const), fun p => ⟨_, rfl⟩, fun p => ?_⟩
  set D := fderiv ℝ (fun p : ℂ × ℝ => -(ε * k (p.1.re, p.2) * χ p.1)) p
  have hD := (hd.differentiable (by simp) p).hasFDerivAt
  refine ⟨ContinuousLinearMap.id ℝ _ + D.smulRight up,
    (hasFDerivAt_id p).add (hD.smul_const up), ⟨1 + D up, ?_, by simp [add_smul]⟩,
    fun w => ⟨D w, by simp⟩⟩
  have h1 : HasDerivAt (fun t : ℝ => p + t • up) up 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const up).const_add p
  have h2 : HasDerivAt (fun t : ℝ => p.1 + t • Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add p.1
  have h3 := (((hχ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).const_mul
    (ε * k (p.1.re, p.2))).neg
  have h4 := (show HasFDerivAt (fun p : ℂ × ℝ => -(ε * k (p.1.re, p.2) * χ p.1)) D
    (p + (0 : ℝ) • up) by rw [zero_smul, add_zero]; exact hD).comp_hasDerivAt (0 : ℝ) h1
  have h5 : D up = -(ε * k (p.1.re, p.2) * fderiv ℝ χ (p.1 + (0 : ℝ) • Complex.I) Complex.I) :=
    h4.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [up]))
  have h6 : |D up| ≤ ε * L := by
    rw [h5, abs_neg, abs_mul, abs_mul, abs_of_nonneg hε, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε
    refine (mul_le_of_le_one_left (abs_nonneg _) (hk1 _)).trans ?_
    refine (((fderiv ℝ χ _).le_opNorm Complex.I).trans ?_).trans le_rfl
    rw [Complex.norm_I, mul_one]
    exact hL _
  linarith [(abs_le.1 h6).1]

/-- The profile of the sweep: the height of the upper half circle, cut off before the ends. -/
private theorem exists_profile {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, (1 + ξ) / 2 ≤ |x| → k x = 0) ∧
      (∀ x, 0 ≤ k x ∧ k x ≤ 1) ∧ (∀ x, |x| ≤ 1 → k x ≤ √(1 - x ^ 2)) ∧
      ∀ x, |x| ≤ ξ → k x = √(1 - x ^ 2) := by
  let A : ContDiffBump (0 : ℝ) := ⟨ξ, (1 + ξ) / 2, hξ, by linarith⟩
  have hA : ∀ x, (1 + ξ) / 2 ≤ |x| → A x = 0 := fun x hx =>
    A.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  refine ⟨fun x => A x * √(1 - x ^ 2), contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x hx => by simp [hA x hx],
    fun x => ⟨mul_nonneg A.nonneg (Real.sqrt_nonneg _), mul_le_one₀ A.le_one (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x]))⟩,
    fun x _ => mul_le_of_le_one_left (Real.sqrt_nonneg _) A.le_one, fun x hx => ?_⟩
  · rcases lt_or_ge |x| 1 with hx | hx
    · refine A.contDiff.contDiffAt.mul
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (ne_of_gt ?_))
      show 0 < 1 - x ^ 2
      nlinarith [abs_lt.1 hx]
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt
        (show (1 + ξ) / 2 < |x| by linarith)] with y hy
      simp [hA y hy.le]
  · show A x * √(1 - x ^ 2) = _
    rw [A.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hx), one_mul]

/-- The motion of the thickened disc. -/
private theorem exists_motion {τ ν ξ : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ (h : ℝ × (ℂ × ℝ) → ℂ × ℝ) (C : Set (ℂ × ℝ)), IsCompact C ∧
      C ⊆ ball 0 (4 / 3) ×ˢ Ioo (-τ) τ ∧ ContDiff ℝ ∞ h ∧
      (∀ v, ∀ p ∉ C, h (v, p) = p) ∧
      (∀ v, ∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
        ¬(‖p.1‖ < 1 + ν ∧ |p.1.re| < (1 + ξ) / 2 ∧ |p.2| < ν) → h (v, p) = p) ∧
      (∀ p, h (0, p) = p) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, Injective fun p => h (v, p)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ p,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun q => h (v, q)) p) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, MapsTo (fun p => h (v, p)) C C) ∧
      ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → ∃ w : ℂ, h (1, (z, 0)) = (w, 0) ∧ w.re = z.re ∧
        |w.im| ≤ z.im ∧ (|z.re| ≤ ξ → w.im = -z.im) := by
  obtain ⟨k, hk, hk0, hk01, hkle, hkeq⟩ := exists_profile hξ hξ1
  set μ := min ν (min (1 / 6) (τ / 2))
  have hμ : 0 < μ := lt_min hν (lt_min (by norm_num) (half_pos hτ))
  have hμν : μ ≤ ν := min_le_left _ _
  have hμ6 : μ ≤ 1 / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hμτ : μ < τ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hτ)
  let B : ContDiffBump (0 : ℝ) := ⟨μ / 2, μ, half_pos hμ, half_lt_self hμ⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 1 + μ, one_pos, by linarith⟩
  obtain ⟨L, hL⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L + 1)
  have hN0 : (0 : ℝ) < N := by linarith
  have hstep : IsVertical fun p : ℂ × ℝ =>
      p + (-(2 / N * (k p.1.re * B p.2) * χ p.1)) • up := by
    refine isVertical_step (k := fun q : ℝ × ℝ => k q.1 * B q.2)
      ((hk.comp contDiff_fst).mul (B.contDiff.comp contDiff_snd)) (fun q => ?_) χ.contDiff hL
      (by positivity) ?_
    · rw [abs_of_nonneg (mul_nonneg (hk01 _).1 B.nonneg)]
      exact mul_le_one₀ (hk01 _).2 B.nonneg B.le_one
    · rw [div_mul_eq_mul_div, div_lt_one hN0]
      linarith
  set g : ℂ × ℝ → ℂ × ℝ := fun p => p + (-(2 / N * (k p.1.re * B p.2) * χ p.1)) • up
  set G := g^[N]
  have hG : IsVertical G := hstep.iterate N
  -- the points that move
  set C : Set (ℂ × ℝ) := closedBall 0 (1 + μ) ×ˢ Icc (-μ) μ
  have hgfix : ∀ p : ℂ × ℝ, ¬(‖p.1‖ < 1 + μ ∧ |p.1.re| < (1 + ξ) / 2 ∧ |p.2| < μ) → g p = p := by
    intro p hp
    simp only [not_and_or, not_lt] at hp
    rcases hp with h | h | h
    · simp [g, χ.zero_of_le_dist (show χ.rOut ≤ dist p.1 0 by simpa using h)]
    · simp [g, hk0 _ h]
    · simp [g, B.zero_of_le_dist (show B.rOut ≤ dist p.2 0 by simpa [Real.dist_eq] using h)]
  have hGfix : ∀ p, g p = p → G p = p := fun p hp => iterate_fixed hp N
  have hCfix : ∀ p ∉ C, g p = p := fun p hp => hgfix p fun ⟨h1, _, h3⟩ =>
    hp ⟨mem_closedBall_zero_iff.2 h1.le, abs_le.1 h3.le⟩
  set h : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => q.2 + q.1 • (G q.2 - q.2)
  have hfix : ∀ v p, g p = p → h (v, p) = p := fun v p hp => by simp [h, hGfix p hp]
  refine ⟨h, C, (isCompact_closedBall _ _).prod isCompact_Icc, ?_,
    contDiff_snd.add (contDiff_fst.smul ((hG.contDiff.comp contDiff_snd).sub contDiff_snd)),
    fun v p hp => hfix v p (hCfix p hp), fun v p _ hp => hfix v p (hgfix p fun ⟨h1, h2, h3⟩ =>
      hp ⟨h1.trans_le (by linarith), h2, h3.trans_le hμν⟩),
    fun p => by simp [h], fun v hv => (hG.mix hv).injective,
    fun v hv p => (hG.mix hv).isLocalDiffeomorphAt p, fun v hv p hp => ?_, fun z hz hzi => ?_⟩
  · refine prod_mono (closedBall_subset_ball (by linarith)) fun s hs => ?_
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · by_contra hq
    have e : h (v, p) = p := (hG.mix hv).injective (hfix v _ (hCfix _ hq))
    exact hq (show h (v, p) ∈ C from e.symm ▸ hp)
  -- the upper half circle
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz.le
  have hsq : √(1 - z.re ^ 2) = z.im := by
    have : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq hzi]
  have hkz : k z.re ≤ z.im := hsq ▸ hkle _ hre
  have hk0' := (hk01 z.re).1
  have hit : ∀ j ≤ N, g^[j] (z, 0) =
      ((⟨z.re, z.im - j * (2 / N * k z.re)⟩ : ℂ), (0 : ℝ)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [iterate_succ_apply', ih (by omega)]
      have hjN : (j : ℝ) * (2 / N * k z.re) ≤ 2 * z.im := by
        have h1 : (j : ℝ) * (2 / N) ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ hN0]
          have : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
          linarith
        calc (j : ℝ) * (2 / N * k z.re) = j * (2 / N) * k z.re := by ring
          _ ≤ 2 * z.im := mul_le_mul h1 hkz hk0' (by norm_num)
      have hpos : 0 ≤ (j : ℝ) * (2 / N * k z.re) := by positivity
      have hχ1 : χ (⟨z.re, z.im - j * (2 / N * k z.re)⟩ : ℂ) = 1 := by
        refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
        show _ ≤ (1 : ℝ)
        refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
        rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
        have := Complex.sq_norm z
        rw [hz, Complex.normSq_apply] at this
        show z.re * z.re + _ * _ ≤ 1
        nlinarith
      have hB : B (0 : ℝ) = 1 := B.one_of_mem_closedBall (mem_closedBall_self (half_pos hμ).le)
      simp only [g, hχ1, hB, up]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      ring
  refine ⟨⟨z.re, z.im - 2 * k z.re⟩, ?_, rfl, abs_le.2 ⟨?_, ?_⟩, fun hx => ?_⟩
  · have e : h (1, (z, 0)) = G (z, 0) := by simp [h]
    rw [e, show G = g^[N] from rfl, hit N le_rfl]
    congr 2
    field_simp
  · show -z.im ≤ z.im - 2 * k z.re
    linarith
  · show z.im - 2 * k z.re ≤ z.im
    linarith
  · show z.im - 2 * k z.re = -z.im
    rw [hkeq _ hx, hsq]
    ring

end Sweep

/-- A thickened disc carries an interior diffeotopy, supported next to its middle, that takes the
upper half of its circle into a set which holds the lower half and the two caps. -/
theorem exists_isInteriorDiffeotopy_sweep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    {e : ℂ × ℝ → M} {τ : ℝ} (hτ : 0 < τ)
    (he : ∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) J ∞ e p)
    (hinj : InjOn e (ball 0 (4 / 3) ×ˢ Ioo (-τ) τ)) {O : Set M}
    {ξ ν : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (hν : 0 < ν)
    (hlow : ∀ t ∈ Icc (1 / 2 : ℝ) 1, e (turnPoint t, 0) ∈ O)
    (hcap : ∀ z ∈ closedBall (0 : ℂ) 1, ξ ≤ |z.re| → e (z, 0) ∈ O) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy J Φ ∧
      (∀ u x, x ∉ e '' (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ ∩
        {p | ‖p.1‖ < 1 + ν ∧ |p.1.re| < (1 + ξ) / 2 ∧ |p.2| < ν}) → Φ u x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ 1 (e (turnPoint t, 0)) ∈ O := by
  obtain ⟨h, C, hC, hCW, hh, hid, hsupp, h0, hhinj, hloc, hCC, hend⟩ :=
    Sweep.exists_motion hτ hν hξ hξ1
  -- the motion, parametrised by the whole line
  set h' : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => h (Real.smoothTransition q.1, q.2)
  have hs : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hmaps : ∀ v, ∀ p ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ,
      h' (v, p) ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ := fun v p hp => by
    by_cases hpC : p ∈ C
    · exact hCW (hCC _ (hs v) hpC)
    · show h (_, p) ∈ _
      rwa [hid _ p hpC]
  refine ⟨fun v => Manifold.implantOn e (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ) fun p => h' (v, p),
    isInteriorDiffeotopy_implantOn (isOpen_ball.prod isOpen_Ioo) he hinj hC hCW
      (hh.comp (((Real.smoothTransition.contDiff).comp contDiff_fst).prodMk contDiff_snd))
      (fun v p hp => hid _ p hp) hmaps (fun p => by simp [h', h0])
      (fun v _ => hhinj _ (hs v)) (fun v _ => hloc _ (hs v)), fun u x hx => ?_, fun t ht => ?_⟩
  · by_cases hxW : x ∈ e '' (ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ)
    · obtain ⟨p, hp, rfl⟩ := hxW
      show Manifold.implantOn e _ _ (e p) = _
      rw [Manifold.implantOn_apply hinj _ hp]
      exact congrArg e (hsupp _ p hp fun hS => hx ⟨p, ⟨hp, hS⟩, rfl⟩)
    · exact Manifold.implantOn_of_notMem _ hxW
  have hn := norm_turnPoint t
  have hre : (turnPoint t).re = Real.cos (2 * Real.pi * t) := Complex.exp_ofReal_mul_I_re _
  have him : (turnPoint t).im = Real.sin (2 * Real.pi * t) := Complex.exp_ofReal_mul_I_im _
  obtain ⟨w, hw, hwre, hwim, hwlow⟩ := hend (turnPoint t) hn (by
    rw [him]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos]))
  have hmem : (turnPoint t, (0 : ℝ)) ∈ ball (0 : ℂ) (4 / 3) ×ˢ Ioo (-τ) τ :=
    ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), by linarith, hτ⟩
  show Manifold.implantOn e _ _ (e (turnPoint t, 0)) ∈ O
  rw [Manifold.implantOn_apply hinj _ hmem]
  show e (h (Real.smoothTransition 1, (turnPoint t, 0))) ∈ O
  rw [Real.smoothTransition.one, hw]
  by_cases hx : |(turnPoint t).re| ≤ ξ
  · have hwt : w = turnPoint (1 - t) := by
      refine Complex.ext ?_ ?_
      · rw [hwre, hre, turnPoint, Complex.exp_ofReal_mul_I_re, mul_sub, mul_one,
          Real.cos_two_pi_sub]
      · rw [hwlow hx, him, turnPoint, Complex.exp_ofReal_mul_I_im, mul_sub, mul_one,
          Real.sin_two_pi_sub]
    exact hwt ▸ hlow _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · refine hcap w (mem_closedBall_zero_iff.2 ?_) (hwre ▸ (not_le.1 hx).le)
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow, hwre]
    have h1 := Complex.sq_norm (turnPoint t)
    rw [hn, Complex.normSq_apply] at h1
    nlinarith [abs_le.1 hwim]

end Skein
