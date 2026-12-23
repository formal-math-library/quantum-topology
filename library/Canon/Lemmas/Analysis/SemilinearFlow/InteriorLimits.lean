/-
Solutions of linear equations which converge in square mean converge in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.Analysis.SemilinearFlow.WeakBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear.Basic

/-!
# Convergence in the middle of an interval

Let `T` be a solvable operator.  Paths `v i` solve linear equations, so that the difference of the
velocity and `T (v i)` is bounded by `v i` in every order but the first.  If they converge in square
mean over an interval, then their values in the middle converge in every order.

## Main result

* `SemilinearFlow.tendsto_embed_of_tendsto_integral`
-/

open Set MeasureTheory Filter Topology UniformSpace Module
open FarTopology.InstantonClosed.Cylinder (exists_eigenBasis inclusion_pow_embed_self)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- The values of a solution in order minus one are bounded by its square mean. -/
private theorem exists_norm_inclusion_le {r : ℝ} (hr : 0 < r) (K M : ℝ) : ∃ C : ℝ, ∀ v d : ℝ → S,
    (∀ n, Continuous fun t => hT.embed n (d t)) →
    (∀ n t, HasDerivAt (fun s => hT.embed n (v s)) (hT.embed n (d t)) t) →
    (∀ t, |t| ≤ r → ‖d t - T (v t)‖ ≤ K * ‖v t‖) → ∫ t in (-r)..r, ‖v t‖ ^ 2 ≤ M →
      ∀ t, |t| ≤ r → ‖hT.inclusion (v t)‖ ≤ C := by
  set L := 1 + |hT.shiftConst| * ‖hT.inclusion‖ + ‖hT.inclusion‖ * K
  refine ⟨(‖hT.inclusion‖ / (2 * r) + |L|) * (2 * r + M), fun v d hd hv hK hM t ht => ?_⟩
  have hvc : Continuous fun t => (v t : Completion S) :=
    continuous_iff_continuousAt.2 fun t => (hv 0 t).continuousAt
  have hn : Continuous fun t => ‖v t‖ := by simpa only [Completion.norm_coe] using hvc.norm
  have hq : Continuous fun t => ‖v t‖ ^ 2 := hn.pow 2
  have hq1 : Continuous fun t => 1 + ‖v t‖ ^ 2 := continuous_const.add hq
  have hi {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable a b
  -- the velocity in order minus one
  have h1 (s : ℝ) : HasDerivAt (fun s => hT.inclusion (v s)) (hT.inclusion (d s)) s :=
    hT.inclusion.hasFDerivAt.comp_hasDerivAt s (hv 0 s)
  have h2 (s : ℝ) (hs : |s| ≤ r) : ‖hT.inclusion (d s)‖ ≤ |L| * (1 + ‖v s‖ ^ 2) := by
    have h3 : hT.inclusion (d s) = v s + hT.shiftConst • hT.inclusion (v s) +
        hT.inclusion ((d s - T (v s) : S) : Completion S) := by
      have h4 := hT.inclusion_embed 0 (v s)
      rw [hT.embed_succ_eq 0, map_sub, map_smul, sub_eq_iff_eq_add, hT.embed_zero,
        hT.embed_zero] at h4
      rw [← h4, ← map_add, ← Completion.coe_add, add_sub_cancel]
    have h4 := hT.inclusion.le_opNorm (v s)
    have h5 := hT.inclusion.le_opNorm ((d s - T (v s) : S) : Completion S)
    rw [Completion.norm_coe] at h4 h5
    have h6 : ‖hT.inclusion (d s)‖ ≤ L * ‖v s‖ := by
      rw [h3]
      refine (norm_add₃_le).trans ?_
      rw [Completion.norm_coe, norm_smul, Real.norm_eq_abs]
      have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg hT.shiftConst)
      have h8 := mul_le_mul_of_nonneg_left (hK s hs) (norm_nonneg hT.inclusion)
      simp only [L]
      linarith
    refine h6.trans ((mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)))
    nlinarith [sq_nonneg (‖v s‖ - 1)]
  have hr' : -r ≤ r := by linarith
  have hI : ∫ s in (-r)..r, (1 + ‖v s‖ ^ 2) ≤ 2 * r + M := by
    rw [intervalIntegral.integral_add (hi continuous_const _ _) (hi hq _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have h3 (s : ℝ) (hs : |s| ≤ r) :
      ‖hT.inclusion (v t)‖ ≤ ‖hT.inclusion‖ * (1 + ‖v s‖ ^ 2) + |L| * (2 * r + M) := by
    have h4 : Continuous fun s => hT.inclusion (d s) := hT.inclusion.continuous.comp (hd 0)
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      (h4.intervalIntegrable s t)
    have h6 : ‖∫ s in s..t, hT.inclusion (d s)‖ ≤ |L| * (2 * r + M) := by
      refine intervalIntegral.norm_integral_le_abs_integral_norm.trans
        ((intervalIntegral.abs_integral_mono_interval (c := -r) (d := r) ?_
          (ae_of_all _ fun _ => norm_nonneg _) (hi h4.norm _ _)).trans ?_)
      · rw [uIoc_of_le hr']
        exact Ioc_subset_Ioc (le_min (abs_le.1 hs).1 (abs_le.1 ht).1)
          (max_le (abs_le.1 hs).2 (abs_le.1 ht).2)
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hr' fun _ _ => norm_nonneg _)]
        refine (intervalIntegral.integral_mono_on hr' (hi h4.norm _ _)
          ((hi hq1 _ _).const_mul _) fun s hs => h2 s (abs_le.2 hs)).trans ?_
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hI (abs_nonneg L)
    have h7 := hT.inclusion.le_opNorm (v s)
    rw [Completion.norm_coe] at h7
    have h8 : ‖v s‖ ≤ 1 + ‖v s‖ ^ 2 := by nlinarith [sq_nonneg (‖v s‖ - 1)]
    have h9 := norm_le_norm_add_norm_sub (hT.inclusion (v s)) (hT.inclusion (v t))
    rw [norm_sub_rev, ← h5] at h9
    have h10 := mul_le_mul_of_nonneg_left h8 (norm_nonneg hT.inclusion)
    linarith
  -- the mean over the interval
  have h4 := intervalIntegral.integral_mono_on hr' (hi continuous_const _ _)
    (((hi hq1 _ _).const_mul _).add (hi continuous_const _ _)) fun s hs => h3 s (abs_le.2 hs)
  rw [intervalIntegral.integral_add ((hi hq1 _ _).const_mul _) (hi continuous_const _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left hI (norm_nonneg hT.inclusion)
  have h6 : (‖hT.inclusion‖ / (2 * r) + |L|) * (2 * r + M) =
      (‖hT.inclusion‖ * (2 * r + M) + (r - -r) * (|L| * (2 * r + M))) / (2 * r) := by
    field_simp
    ring
  rw [h6, le_div_iff₀ (by linarith)]
  linarith

/-- **Interior bounds**: a solution is bounded in every order by its square mean. -/
private theorem exists_norm_embed_le {r : ℝ} (hr : 0 < r) (n : ℕ) (K M : ℝ) : ∃ C : ℝ,
    ∀ v d : ℝ → S, (∀ n, Continuous fun t => hT.embed n (d t)) →
    (∀ n t, HasDerivAt (fun s => hT.embed n (v s)) (hT.embed n (d t)) t) →
    (∀ t, |t| ≤ r → ‖hT.embed 0 (d t - T (v t))‖ ≤ K * ‖hT.embed 0 (v t)‖ ∧
      ‖hT.embed n (d t - T (v t))‖ ≤ K * ‖hT.embed n (v t)‖) →
    ∫ t in (-r)..r, ‖v t‖ ^ 2 ≤ M → ∀ t, |t| ≤ r / 4 → ‖hT.embed n (v t)‖ ≤ C := by
  obtain ⟨ι, b, v₀, lam, hb, hlam, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  have hb' (k : ι) : ∃ v : S, b k = v ∧ T v = - -lam k • v :=
    ⟨v₀ k, (hb k).symm, by rw [hlam, neg_neg]⟩
  obtain ⟨ρ, c, hc, hρ, hcρ⟩ := exists_inner_inclusion_basis (hT := hT) (lam := fun k => -lam k) hb'
  have hR (n : ℕ) (k : ι) (x : Completion S) :
      ⟪b k, (hT.inclusion ^ n) x⟫ = ρ k ^ n * ⟪b k, x⟫ := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, hρ, pow_succ, mul_assoc]
  have h0 (n : ℕ) (K : ℝ) {d : ℝ} (hd : 0 < d) := exists_norm_le_of_diagonal (b := b)
    (lam := fun k => -lam k) (R := hT.inclusion ^ n) (ρ := fun k => ρ k ^ n) (c := c ^ n) (m := n)
    (hR n) (by positivity) (fun k => by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ hc.le (hcρ k) n) K hd
  obtain ⟨A, hA⟩ := exists_norm_inclusion_le (hT := hT) hr K M
  obtain ⟨C₁, h1⟩ := h0 1 K (half_pos hr)
  obtain ⟨C₂, h2⟩ := h0 n K (d := r / 4) (by positivity)
  refine ⟨C₂ * (C₁ * (A + 0) + 0), fun v d hd hv hK hM t ht => ?_⟩
  have hvc (n : ℕ) : Continuous fun t => hT.embed n (v t) :=
    continuous_iff_continuousAt.2 fun t => (hv n t).continuousAt
  have hf (n : ℕ) : Continuous fun t => hT.embed n (d t - T (v t)) := by
    have h3 (t : ℝ) : hT.embed n (d t - T (v t)) =
        hT.embed n (d t) - (hT.embed (n + 1) (v t) + hT.shiftConst • hT.embed n (v t)) := by
      rw [hT.embed_succ_eq n, sub_add_cancel, map_sub]
    simp only [h3]
    exact (hd n).sub ((hvc (n + 1)).add ((continuous_const_smul hT.shiftConst).comp (hvc n)))
  have hs (n : ℕ) := isSolution_embed (lam := fun k => -lam k) hb' (hv n)
  refine h2 _ _ (hf n) (hvc n) (hs n) t _ 0 le_rfl (fun s hs => ?_) fun s hs' => ?_
  · rw [add_zero]
    exact (hK s (by linarith [abs_sub_abs_le_abs_sub s t])).2
  · rw [inclusion_pow_embed_self, ← hT.embed_zero]
    have h3 : |s| ≤ r / 2 := by linarith [abs_sub_abs_le_abs_sub s t]
    refine h1 _ _ (hf 0) (hvc 0) (hs 0) s _ 0 le_rfl (fun s' hs => ?_) fun s' hs => ?_
    · rw [add_zero]
      exact (hK s' (by linarith [abs_sub_abs_le_abs_sub s' s])).1
    · rw [pow_one]
      refine hA v d hd hv (fun t ht => ?_) hM s' (by linarith [abs_sub_abs_le_abs_sub s' s])
      simpa only [hT.embed_zero, Completion.norm_coe] using (hK t ht).1

/-- A curve in a normed space which is small in square mean is small in the middle, if its velocity
is bounded. -/
private theorem tendsto_of_tendsto_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type*} {l : Filter ι} {v d : ι → ℝ → G} {r R B : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hv : ∀ᶠ i in l, Continuous (v i) ∧ ∀ t, |t| ≤ r → HasDerivAt (v i) (d i t) t ∧ ‖d i t‖ ≤ B)
    (h : Tendsto (fun i => ∫ t in (-R)..R, ‖v i t‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun i => v i 0) l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2 ⟨fun a ha =>
    .of_forall fun _ => ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩)
  set s := min r (ε / (2 * (|B| + 1)))
  have hs : 0 < s := by positivity
  have hsr : s ≤ r := min_le_left _ _
  filter_upwards [hv, h.eventually_lt_const (u := 2 * s * (ε / 2) ^ 2) (by positivity)] with i hi hI
  by_contra! h0
  refine hI.not_ge ?_
  have h1 : Continuous fun t => ‖v i t‖ ^ 2 := hi.1.norm.pow 2
  have h2 (t : ℝ) (ht : t ∈ Icc (-s) s) : (ε / 2) ^ 2 ≤ ‖v i t‖ ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h3 := (convex_Icc (-s) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := v i) (C := |B|)
      (fun x hx => (hi.2 x ((abs_le.2 hx).trans hsr)).1.hasDerivWithinAt)
      (fun x hx => (hi.2 x ((abs_le.2 hx).trans hsr)).2.trans (le_abs_self B)) ht
      (⟨by linarith, hs.le⟩ : (0 : ℝ) ∈ Icc (-s) s)
    have h4 : |B| * ‖0 - t‖ ≤ ε / 2 := by
      rw [zero_sub, norm_neg, Real.norm_eq_abs]
      calc |B| * |t| ≤ (|B| + 1) * (ε / (2 * (|B| + 1))) :=
            mul_le_mul (by linarith) ((abs_le.2 ht).trans (min_le_right _ _)) (abs_nonneg t)
              (by positivity)
        _ = ε / 2 := by field_simp
    have h5 := norm_le_norm_add_norm_sub (v i t) (v i 0)
    rw [norm_sub_rev] at h5
    linarith
  calc 2 * s * (ε / 2) ^ 2 = ∫ _ in (-s)..s, (ε / 2) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ t in (-s)..s, ‖v i t‖ ^ 2 := intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (h1.intervalIntegrable _ _) h2
    _ ≤ ∫ t in (-R)..R, ‖v i t‖ ^ 2 := intervalIntegral.integral_mono_interval (by linarith)
        (by linarith) (hsr.trans hR) (ae_of_all _ fun _ => sq_nonneg _) (h1.intervalIntegrable _ _)

/-- **Solutions which converge in square mean** converge in every order in the middle. -/
theorem tendsto_embed_of_tendsto_integral {ι : Type*} {l : Filter ι} {v d : ι → ℝ → S}
    {w d' : ℝ → S} {r : ℝ} (hr : 0 < r)
    (hv : ∀ᶠ i in l, (∀ n, Continuous fun t => hT.embed n (d i t)) ∧
      ∀ n t, HasDerivAt (fun s => hT.embed n (v i s)) (hT.embed n (d i t)) t)
    (hK : ∀ n, n ≠ 1 → ∃ K, ∀ᶠ i in l, ∀ t, |t| ≤ r →
      ‖hT.embed n (d i t - T (v i t))‖ ≤ K * ‖hT.embed n (v i t)‖)
    (hd' : Continuous fun t => hT.embed 0 (d' t))
    (hw : ∀ t, HasDerivAt (fun s => hT.embed 0 (w s)) (hT.embed 0 (d' t)) t)
    (h : Tendsto (fun i => ∫ t in (-r)..r, ‖v i t - w t‖ ^ 2) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => hT.embed n (v i 0)) l (𝓝 (hT.embed n (w 0))) := by
  have hwc : Continuous fun t => ‖w t‖ := by
    simpa only [hT.embed_zero, Completion.norm_coe] using
      (continuous_iff_continuousAt.2 fun t => (hw t).continuousAt).norm
  have hsub : ∀ᶠ i in l, ∀ t, HasDerivAt (fun s => hT.embed 0 (v i s - w s))
      (hT.embed 0 (d i t - d' t)) t := hv.mono fun i h t => by
    simpa only [map_sub] using (h.2 0 t).fun_sub (hw t)
  -- the solutions are bounded in every order
  have hb (n : ℕ) (hn : n ≠ 1) :
      ∃ C, ∀ᶠ i in l, ∀ t, |t| ≤ r / 4 → ‖hT.embed n (v i t)‖ ≤ C := by
    obtain ⟨K₀, h0⟩ := hK 0 (by norm_num)
    obtain ⟨K, h1⟩ := hK n hn
    obtain ⟨C, hC⟩ := exists_norm_embed_le (hT := hT) hr n (max K₀ K)
      (2 * 1 + 2 * ∫ t in (-r)..r, ‖w t‖ ^ 2)
    refine ⟨C, ?_⟩
    filter_upwards [hv, h0, h1, h.eventually_le_const one_pos, hsub] with i h2 h3 h4 h5 h9
    refine hC _ _ h2.1 h2.2 (fun t ht => ⟨(h3 t ht).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)), (h4 t ht).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _))⟩) ?_
    have h6 : Continuous fun t => ‖v i t‖ := by
      simpa only [hT.embed_zero, Completion.norm_coe] using
        (continuous_iff_continuousAt.2 fun t => (h2.2 0 t).continuousAt).norm
    have h7 : Continuous fun t => ‖v i t - w t‖ := by
      simpa only [hT.embed_zero, Completion.norm_coe] using
        (continuous_iff_continuousAt.2 fun t => (h9 t).continuousAt).norm
    have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable (fun t => f t ^ 2) volume (-r) r :=
      (hf.pow 2).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on (by linarith) (hi h6)
      (((hi h7).const_mul 2).add ((hi hwc).const_mul 2)) fun t _ => ?_).trans ?_
    · have h8 := norm_add_le (v i t - w t) (w t)
      rw [sub_add_cancel] at h8
      nlinarith [sq_nonneg (‖v i t - w t‖ - ‖w t‖), norm_nonneg (v i t), norm_nonneg (v i t - w t),
        norm_nonneg (w t)]
    · rw [intervalIntegral.integral_add ((hi h7).const_mul 2) ((hi hwc).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
  -- they converge in order zero
  have h0 : Tendsto (fun i => hT.embed 0 (v i 0 - w 0)) l (𝓝 0) := by
    obtain ⟨C₀, h1⟩ := hb 0 (by norm_num)
    obtain ⟨C₂, h2⟩ := hb 2 (by norm_num)
    obtain ⟨K, h3⟩ := hK 0 (by norm_num)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd'.continuousOn (s := Icc (-r) r))
    refine tendsto_of_tendsto_integral (v := fun i t => hT.embed 0 (v i t - w t))
      (d := fun i t => hT.embed 0 (d i t - d' t)) (r := r / 4) (R := r)
      (B := |K| * C₀ + (‖hT.inclusion‖ * C₂ + |hT.shiftConst| * C₀) + B) (by positivity)
      (by linarith) ?_ ?_
    · filter_upwards [hsub, h1, h2, h3] with i h8 h5 h6 h7
      refine ⟨continuous_iff_continuousAt.2 fun t => (h8 t).continuousAt, fun t ht => ⟨h8 t, ?_⟩⟩
      have hB' := hB t (abs_le.1 (ht.trans (by linarith)))
      have h9 : hT.embed 0 (d i t - d' t) = hT.embed 0 (d i t - T (v i t)) +
          (hT.embed 1 (v i t) + hT.shiftConst • hT.embed 0 (v i t)) - hT.embed 0 (d' t) := by
        rw [hT.embed_succ_eq 0, sub_add_cancel, ← map_add, sub_add_cancel, map_sub]
      rw [h9]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)))) hB')
      · exact (h7 t (ht.trans (by linarith))).trans (mul_le_mul (le_abs_self K) (h5 t ht)
          (norm_nonneg _) (abs_nonneg K))
      · rw [← hT.inclusion_embed 1]
        exact (hT.inclusion.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h6 t ht) (norm_nonneg _))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h5 t ht) (abs_nonneg _)
    · simpa only [hT.embed_zero, Completion.norm_coe] using h
  -- the order `n` lies between the orders `0` and `2 n`
  obtain ⟨C, hC⟩ := hb (2 * n) (by omega)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 h0).mul_const (C + ‖hT.embed (2 * n) (w 0)‖)
  rw [zero_mul] at h1
  have h2 : Tendsto (fun i => ‖hT.embed n (v i 0) - hT.embed n (w 0)‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) (hC.mono fun i hi => ?_) h1
    rw [← map_sub]
    refine (FurtherProofs.InstantonKnot.norm_embed_sq_le n _).trans ?_
    rw [hT.embed_zero, Completion.norm_coe, map_sub]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_left (hi 0 (by simpa using (by positivity : 0 ≤ r / 4))) _)) (norm_nonneg _)
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h2.sqrt

end SemilinearFlow
