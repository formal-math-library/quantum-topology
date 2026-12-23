import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideTubes
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A tube with a given parallel, clear of a band at it

Band data in normal form give an annulus between the second curve and the curve at its far edge.
A link that has the latter as a component and misses the annulus otherwise has a tube in which the
second curve is the parallel of that component and whose open solid torus about it misses the flat
band. The coordinates about the annulus follow the band across its edge, so the band lies in the
level through the parallel.

## Main results

* `Canon.exists_pos_injective_near_slab`: periodic coordinates stay injective near a slab.
* `Canon.Skein.Slide.SlideData.exists_parallelCoordinates`: coordinates about the annulus.
* `Canon.Skein.Slide.SlideData.exists_tube_parallel`: the tube.
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Smooth coordinates of period one that are regular and injective on a slab in the plane `b = 0`
are so near it, and stay clear of a closed set that the slab misses. -/
theorem exists_pos_injective_near_slab {G : ℝ × ℝ × ℝ → E3} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ (t : ℝ) (y : ℝ × ℝ), G (t + 1, y) = G (t, y)) {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ t, ∀ a ∈ Icc 0 w, Injective (fderiv ℝ G (t, a, 0)))
    (hinj : ∀ a ∈ Icc 0 w, ∀ a' ∈ Icc 0 w, ∀ t u,
      G (t, a, 0) = G (u, a', 0) → a = a' ∧ ∃ k : ℤ, u = t + k)
    {C : Set E3} (hC : IsClosed C) (hout : ∀ t, ∀ a ∈ Icc 0 w, G (t, a, 0) ∉ C) :
    ∃ η > 0, ∀ t, ∀ a ∈ Icc (-η) (w + η), ∀ b : ℝ, |b| ≤ η →
      Injective (fderiv ℝ G (t, a, b)) ∧ G (t, a, b) ∉ C ∧
      ∀ u, ∀ a' ∈ Icc (-η) (w + η), ∀ b' : ℝ, |b'| ≤ η →
        G (t, a, b) = G (u, a', b') → a = a' ∧ b = b' ∧ ∃ k : ℤ, u = t + k := by
  have hperk : ∀ (k : ℤ) (t : ℝ) (y : ℝ × ℝ), G (t + k, y) = G (t, y) := fun k t y => by
    have h : Periodic (fun t => G (t, y)) 1 := fun t => hper t y
    simpa using h.int_mul k t
  have key₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) w,
      Injective (fderiv ℝ G (q.1, q.2 + z.1, z.2)) ∧ G (q.1, q.2 + z.1, z.2) ∉ C := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hc : Tendsto (fun x : (ℝ × ℝ) × ℝ × ℝ => (x.2.1, x.2.2 + x.1.1, x.1.2))
        (𝓝 ((0 : ℝ × ℝ), q)) (𝓝 (q.1, q.2, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact hc.eventually (inter_mem ((ContinuousLinearMap.isOpen_injective.preimage
      (hG.continuous_fderiv (by simp))).mem_nhds (hd q.1 q.2 hq.2))
      ((hC.isOpen_compl.preimage hG.continuous).mem_nhds (hout q.1 q.2 hq.2)))
  have key₂ : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 0,
      ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ×ˢ (Icc (0 : ℝ) w ×ˢ Icc (0 : ℝ) w),
        G (q.1.1, q.2.1 + z.1.1, z.1.2) = G (q.1.1 + q.1.2, q.2.2 + z.2.1, z.2.2) →
          q.1.2 = 0 ∧ q.2.1 + z.1.1 = q.2.2 + z.2.1 ∧ z.1.2 = z.2.2 := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun ⟨⟨t, h⟩, a, a'⟩ ⟨⟨_, hh⟩, ha, ha'⟩ => ?_
    set l₁ : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun x => (x.2.1.1, x.2.2.1 + x.1.1.1, x.1.1.2)
    set l₂ : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun x => (x.2.1.1 + x.2.1.2, x.2.2.2 + x.1.2.1, x.1.2.2)
    have c₁ : Tendsto l₁ (𝓝 (0, (t, h), a, a')) (𝓝 (t, a, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [l₁])
    have c₂ : Tendsto l₂ (𝓝 (0, (t, h), a, a')) (𝓝 (t + h, a', 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [l₂])
    by_cases hsame : h = 0 ∧ a = a'
    · obtain ⟨rfl, rfl⟩ := hsame
      obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt
        (hG.contDiffAt.hasStrictFDerivAt (x := (t, a, (0 : ℝ))) (by simp)) (hd t a ha)
      rw [add_zero] at c₂
      filter_upwards [c₁.eventually_mem hN, c₂.eventually_mem hN] with x h₁ h₂ e
      have := hNi h₁ h₂ e
      simp only [l₁, l₂, Prod.mk.injEq] at this
      exact ⟨by linarith [this.1], this.2⟩
    · have hne : G (t, a, 0) ≠ G (t + h, a', 0) := fun e => by
        obtain ⟨rfl, k, hk⟩ := hinj a ha a' ha' t (t + h) e
        obtain rfl : h = k := by linarith
        refine hsame ⟨Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ?_), rfl⟩
        have : |(k : ℝ)| < 1 := (abs_le.2 hh).trans_lt (by norm_num)
        exact_mod_cast this
      filter_upwards [(((hG.continuous.tendsto _).comp c₁).prodMk_nhds
        ((hG.continuous.tendsto _).comp c₂)).eventually
          ((isClosed_diagonal.isOpen_compl).mem_nhds (x := (_, _)) hne)] with x hx e
      exact absurd e hx
  obtain ⟨η₁, hη₁, hb₁⟩ := Metric.eventually_nhds_iff.1 key₁
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.eventually_nhds_iff.1 key₂
  obtain ⟨η, hη, hη₁', hη₂'⟩ : ∃ η : ℝ, 0 < η ∧ η < η₁ ∧ η < η₂ :=
    ⟨min η₁ η₂ / 2, by positivity, by linarith [min_le_left η₁ η₂],
      by linarith [min_le_right η₁ η₂]⟩
  have clamp : ∀ a ∈ Icc (-η) (w + η), ∃ a₀ ∈ Icc 0 w, |a - a₀| ≤ η := fun a ha => by
    refine ⟨max 0 (min a w), ⟨le_max_left _ _, max_le hw (min_le_right _ _)⟩, abs_le.2 ?_⟩
    constructor <;> rcases le_total a w with h | h <;> rcases le_total 0 a with h' | h' <;>
      simp [h, h', hw] <;> linarith [ha.1, ha.2]
  have hperd : ∀ (k : ℤ) (t : ℝ) (y : ℝ × ℝ),
      fderiv ℝ G (t + k, y) = fderiv ℝ G (t, y) := fun k t y => by
    rw [show ((t + k, y) : ℝ × ℝ × ℝ) = (t, y) + ((k : ℝ), (0 : ℝ × ℝ)) by simp,
      ← fderiv_comp_add_right]
    congr 1
    funext x
    rw [Prod.add_def, add_zero]
    exact hperk k x.1 x.2
  refine ⟨η, hη, fun t a ha b hb => ?_⟩
  obtain ⟨a₀, ha₀, haa⟩ := clamp a ha
  have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have ht : t = Int.fract t + ⌊t⌋ := (Int.fract_add_floor t).symm
  obtain ⟨hd', hout'⟩ := hb₁ (y := (a - a₀, b)) (by
    rw [dist_zero_right]
    exact max_lt (haa.trans_lt hη₁') (hb.trans_lt hη₁')) (Int.fract t, a₀) ⟨hfr, ha₀⟩
  simp only [add_sub_cancel] at hd' hout'
  refine ⟨by rw [ht, hperd]; exact hd', by rw [ht, hperk]; exact hout',
    fun u a' ha' b' hb' e => ?_⟩
  obtain ⟨a₁, ha₁, haa'⟩ := clamp a' ha'
  set k : ℤ := round (u - t)
  obtain ⟨h0, hA, hB⟩ := hb₂ (y := ((a - a₀, b), (a' - a₁, b'))) (by
    rw [dist_zero_right]
    exact max_lt (max_lt (haa.trans_lt hη₂') (hb.trans_lt hη₂'))
      (max_lt (haa'.trans_lt hη₂') (hb'.trans_lt hη₂')))
    ((Int.fract t, u - t - k), a₀, a₁) ⟨⟨hfr, abs_le.1 (abs_sub_round _)⟩, ha₀, ha₁⟩ (by
      simp only [add_sub_cancel]
      rw [← hperk ⌊t⌋ (Int.fract t), ← ht, e,
        ← hperk (⌊t⌋ + k) (Int.fract t + (u - t - k)),
        show Int.fract t + (u - t - k) + ((⌊t⌋ + k : ℤ) : ℝ) = u by
          rw [← Int.self_sub_floor]; push_cast; ring])
  exact ⟨by linarith [hA], hB, k, by linarith [h0]⟩

namespace Skein.Slide.SlideData

variable {S : Set E3} (D : SlideData S)

/-- The velocity of the second curve and its framing make a negative frame with the direction of
the band across its side. -/
theorem inner_frameNormal_side_neg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 4)) :
    ⟪frameNormal (deriv D.b u) (D.vb u),
      fderiv ℝ D.φ !₂[1, 2 - 16 * u, 0] (EuclideanSpace.single 0 1)⟫ < 0 := by
  set q : E3 := !₂[1, 2 - 16 * u, 0] with hq
  have hline : HasDerivAt (fun x : ℝ => (!₂[1, 2 - 16 * x, 0] : E3))
      ((-16 : ℝ) • EuclideanSpace.single 1 1) u := by
    have e : (fun x : ℝ => (!₂[1, 2 - 16 * x, 0] : E3)) =
        fun x => !₂[1, 2, 0] + x • ((-16 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) := by
      funext x
      ext k
      fin_cases k <;> simp
      ring
    rw [e]
    simpa using ((hasDerivAt_id u).smul_const
      ((-16 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))).const_add (!₂[1, 2, 0] : E3)
  have hb : deriv D.b u = (-16 : ℝ) • fderiv ℝ D.φ q (EuclideanSpace.single 1 1) := by
    rw [← map_smul]
    refine (((D.smooth_chart.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt u
      hline).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact (D.side_b x (Ioo_subset_Icc_self hx)).1
  rw [hb, (D.side_b u (Ioo_subset_Icc_self hu)).2, chartVertical, ← hq]
  have h := D.pos_chart q
  rw [Matrix.det_fin_three] at h
  simp [frameNormal, PiLp.inner_apply, Fin.sum_univ_three] at h ⊢
  linarith

/-- Smooth functions of period one that read the height on the middle of the side: where the
first does not vanish the second is the height of the side at that time. -/
theorem exists_sideCutoff : ∃ β Y : ℝ → ℝ, ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ Y ∧
    (∀ t, β (t + 1) = β t) ∧ (∀ t, Y (t + 1) = Y t) ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, β t ≠ 0 → Int.fract t ∈ Icc (1 / 32 : ℝ) (7 / 32) ∧ Y t = 2 - 16 * Int.fract t) ∧
    ∀ t ∈ Icc (5 / 64 : ℝ) (11 / 64), β t = 1 := by
  let bump : ContDiffBump (1 / 8 : ℝ) := ⟨3 / 64, 3 / 32, by norm_num, by norm_num⟩
  let bump₂ : ContDiffBump (1 / 8 : ℝ) := ⟨3 / 32, 7 / 64, by norm_num, by norm_num⟩
  have hev : ∀ (f : ContDiffBump (1 / 8 : ℝ)), f.rOut ≤ 7 / 64 →
      ∀ᶠ x in 𝓝 (0 : ℝ), f (x + 1) = 0 ∧ f x = 0 := fun f hf => by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 64) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 64 by norm_num)] with x hx
    refine ⟨f.zero_of_le_dist ?_, f.zero_of_le_dist ?_⟩ <;> rw [Real.dist_eq]
    · rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
    · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  have hfr : ∀ t, toIcoMod (one_pos (α := ℝ)) 0 t = Int.fract t := fun t => by
    simp [toIcoMod_eq_fract_mul]
  refine ⟨periodicContinuation one_pos bump,
    periodicContinuation one_pos fun u => bump₂ u * (2 - 16 * u),
    contDiff_periodicContinuation one_pos bump.contDiff
      ((hev bump (by norm_num [bump])).mono fun x hx => hx.1.trans hx.2.symm),
    contDiff_periodicContinuation one_pos
      (bump₂.contDiff.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
      ((hev bump₂ le_rfl).mono fun x hx => by simp [hx.1, hx.2]),
    periodicContinuation_periodic one_pos _, periodicContinuation_periodic one_pos _,
    fun t => ⟨bump.nonneg, bump.le_one⟩, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [periodicContinuation, hfr] at ht ⊢
    have hd : dist (Int.fract t) (1 / 8) < 3 / 32 := by
      by_contra h
      exact ht (bump.zero_of_le_dist (not_lt.1 h))
    rw [bump₂.one_of_mem_closedBall (Metric.mem_closedBall.2 (hd.le.trans le_rfl)), one_mul]
    rw [Real.dist_eq] at hd
    obtain ⟨h0, h1⟩ := abs_lt.1 hd
    exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · rw [periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    refine bump.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> norm_num [bump] <;> linarith [ht.1, ht.2]

/-- Near the edge of the band the direction of the band is on the negative side of the annulus. -/
theorem exists_pos_inner_frameNormal_neg :
    ∃ δ > 0, ∀ a, |a - D.width| < δ → ∀ u ∈ Icc (1 / 32 : ℝ) (7 / 32),
      ⟪frameNormal (deriv D.b u - (D.width - a) • deriv D.vb u) (D.vb u),
        fderiv ℝ D.φ !₂[1, 2 - 16 * u, 0] (EuclideanSpace.single 0 1)⟫ < 0 := by
  have hT : Continuous fun p : ℝ × ℝ => deriv D.b p.2 - (D.width - p.1) • deriv D.vb p.2 :=
    ((contDiff_infty_iff_deriv.1 D.smooth_b).2.continuous.comp continuous_snd).sub
      ((continuous_const.sub continuous_fst).smul
        ((contDiff_infty_iff_deriv.1 D.smooth_vb).2.continuous.comp continuous_snd))
  have hn : Continuous fun p : ℝ × ℝ =>
      frameNormal (deriv D.b p.2 - (D.width - p.1) • deriv D.vb p.2) (D.vb p.2) := by
    have hTk := fun k => (PiLp.continuous_apply 2 _ k).comp hT
    have hvk := fun k => (PiLp.continuous_apply 2 _ k).comp
      (D.smooth_vb.continuous.comp (continuous_snd (X := ℝ)))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> exact ((hTk _).mul (hvk _)).sub ((hTk _).mul (hvk _))
  have hp : Continuous fun p : ℝ × ℝ =>
      fderiv ℝ D.φ !₂[1, 2 - 16 * p.2, 0] (EuclideanSpace.single 0 1) := by
    refine ((D.smooth_chart.continuous_fderiv (by simp)).comp ?_).clm_apply continuous_const
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := D.width)
    (K := Icc (1 / 32 : ℝ) (7 / 32))
    (P := fun a u => ⟪frameNormal (deriv D.b u - (D.width - a) • deriv D.vb u) (D.vb u),
      fderiv ℝ D.φ !₂[1, 2 - 16 * u, 0] (EuclideanSpace.single 0 1)⟫ < 0) fun u hu =>
      ((hn.inner hp).tendsto _).eventually_lt_const (by
        simpa using D.inner_frameNormal_side_neg
          (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨δ, hδ, fun a ha => hball (by rwa [Real.dist_eq])⟩

omit D in
/-- A linear map of the coordinates is injective if it carries the axes to two independent vectors
and a third one off their plane. -/
theorem injective_of_inner_frameNormal_ne_zero {L : ℝ × ℝ × ℝ →L[ℝ] E3} {u v n : E3}
    (h₁ : L (1, 0, 0) = u) (h₂ : L (0, 1, 0) = v) (h₃ : L (0, 0, 1) = n)
    (hind : LinearIndependent ℝ ![u, v]) (hn : ⟪frameNormal u v, n⟫ ≠ 0) : Injective L := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨x, y, z⟩ hxyz => ?_
  rw [show ((x, y, z) : ℝ × ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ),
      (0 : ℝ)) + z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_add, map_smul, map_smul,
    map_smul, h₁, h₂, h₃] at hxyz
  have h1 : ⟪frameNormal u v, u⟫ = 0 := by
    simp [frameNormal, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have h2 : ⟪frameNormal u v, v⟫ = 0 := by
    simp [frameNormal, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hz := congrArg (fun w => ⟪frameNormal u v, w⟫) hxyz
  simp only [inner_add_right, real_inner_smul_right, h1, h2, mul_zero, zero_add,
    inner_zero_right, mul_eq_zero, hn, or_false] at hz
  subst hz
  rw [zero_smul, add_zero] at hxyz
  obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 hind x y hxyz
  rfl

omit D in
/-- The normal of two independent vectors has positive length. -/
theorem inner_frameNormal_self_pos {u v : E3} (h : LinearIndependent ℝ ![u, v]) :
    0 < ⟪frameNormal u v, frameNormal u v⟫ := by
  have h := det_frameNormal_pos h
  rw [Matrix.det_fin_three] at h
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [frameNormal] at h ⊢
  linarith

/-- Coordinates `(t, a, b)` about the annulus below the second curve: at `b = 0` the point of the
annulus at the depth `width - a`, and in the level `a = width` over the middle of the side the
points of the flat band. -/
theorem exists_parallelCoordinates :
    ∃ G : ℝ × ℝ × ℝ → E3, ContDiff ℝ ∞ G ∧
      (∀ (t : ℝ) (y : ℝ × ℝ), G (t + 1, y) = G (t, y)) ∧
      (∀ t a, G (t, a, 0) = D.b t - (D.width - a) • D.vb t) ∧
      (∀ t, ∀ a ∈ Icc 0 D.width, Injective (fderiv ℝ G (t, a, 0))) ∧
      ∀ t ∈ Icc (5 / 64 : ℝ) (11 / 64), ∀ b,
        G (t, D.width, b) = D.φ !₂[1 + b, 2 - 16 * t, 0] := by
  obtain ⟨β, Y, hβ, hY, hβp, hYp, hβ01, hsupp, hβ1⟩ := exists_sideCutoff
  obtain ⟨δ, hδ, hneg⟩ := D.exists_pos_inner_frameNormal_neg
  let γ : ContDiffBump D.width := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set T : ℝ → ℝ → E3 := fun a t => deriv D.b t - (D.width - a) • deriv D.vb t with hTdef
  set N : ℝ → ℝ → E3 := fun a t => -frameNormal (T a t) (D.vb t) with hNdef
  set G : ℝ × ℝ × ℝ → E3 := fun p =>
    D.b p.1 - (D.width - p.2.1) • D.vb p.1 + p.2.2 • N p.2.1 p.1 +
      (γ p.2.1 * β p.1) •
        (D.φ !₂[1 + p.2.2, Y p.1, 0] - D.φ !₂[1, Y p.1, 0] - p.2.2 • N p.2.1 p.1) with hGdef
  have hdb : ContDiff ℝ ∞ (deriv D.b) := (contDiff_infty_iff_deriv.1 D.smooth_b).2
  have hdv : ContDiff ℝ ∞ (deriv D.vb) := (contDiff_infty_iff_deriv.1 D.smooth_vb).2
  have hp₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hp₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hp₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => N p.2.1 p.1 := by
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => T p.2.1 p.1 :=
      (hdb.comp hp₁).sub ((contDiff_const.sub hp₂).smul (hdv.comp hp₁))
    have hTk := contDiff_euclidean.1 hT
    have hvk := contDiff_euclidean.1 (D.smooth_vb.comp hp₁)
    refine (contDiff_euclidean.2 fun k => ?_).neg
    fin_cases k <;> exact ((hTk _).mul (hvk _)).sub ((hTk _).mul (hvk _))
  have hφ : ∀ {x : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => D.φ !₂[x p, Y p.1, 0] := fun {x} hx => by
    refine D.smooth_chart.comp (contDiff_euclidean.2 fun k => ?_)
    fin_cases k
    exacts [hx, hY.comp hp₁, contDiff_const]
  have hG : ContDiff ℝ ∞ G :=
    (((D.smooth_b.comp hp₁).sub ((contDiff_const.sub hp₂).smul (D.smooth_vb.comp hp₁))).add
      (hp₃.smul hN)).add (((γ.contDiff.comp hp₂).mul (hβ.comp hp₁)).smul
        (((hφ (contDiff_const.add hp₃)).sub (hφ contDiff_const)).sub (hp₃.smul hN)))
  have hline : ∀ t a, G (t, a, 0) = D.b t - (D.width - a) • D.vb t := fun t a => by simp [G]
  refine ⟨G, hG, fun t y => ?_, hline, fun t a ha => ?_, fun t ht b => ?_⟩
  · have hd : ∀ {f : ℝ → E3}, Periodic f 1 → deriv f (t + 1) = deriv f t := fun {f} hf => by
      rw [← deriv_comp_add_const, funext hf]
    simp only [G, hNdef, hTdef, hβp, hYp, D.periodic_b t, D.periodic_vb t, hd D.periodic_b,
      hd D.periodic_vb]
  · set c := γ a * β t with hc
    set nb : E3 := (1 - c) • N a t +
      c • fderiv ℝ D.φ !₂[1, Y t, 0] (EuclideanSpace.single 0 1) with hnb
    have hd := (hG.differentiable (by simp) (t, a, 0)).hasFDerivAt
    have hA : HasDerivAt (fun u => D.b u - (D.width - a) • D.vb u) (T a t) t :=
      (D.smooth_b.differentiable (by simp) t).hasDerivAt.sub
        ((D.smooth_vb.differentiable (by simp) t).hasDerivAt.const_smul (D.width - a))
    have d₁ : fderiv ℝ G (t, a, 0) (1, 0, 0) = T a t := by
      have h := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
        (hasDerivAt_const t ((a, 0) : ℝ × ℝ)))
      refine h.unique (hA.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_))
      exact hline u a
    have d₂ : fderiv ℝ G (t, a, 0) (0, 1, 0) = D.vb t := by
      have h := hd.comp_hasDerivAt a ((hasDerivAt_const a t).prodMk
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ))))
      refine h.unique ((?_ : HasDerivAt (fun u => D.b t - (D.width - u) • D.vb t) (D.vb t)
        a).congr_of_eventuallyEq (Eventually.of_forall fun u => hline t u))
      simpa using ((((hasDerivAt_id a).const_sub D.width).smul_const (D.vb t)).const_sub (D.b t))
    have d₃ : fderiv ℝ G (t, a, 0) (0, 0, 1) = nb := by
      have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk
        ((hasDerivAt_const (0 : ℝ) a).prodMk (hasDerivAt_id (0 : ℝ)))) rfl
      refine h.unique ?_
      have hq : HasDerivAt (fun s : ℝ => (!₂[1 + s, Y t, 0] : E3)) (EuclideanSpace.single 0 1)
          0 := by
        have e : (fun s : ℝ => (!₂[1 + s, Y t, 0] : E3)) =
            fun s => !₂[1, Y t, 0] + s • EuclideanSpace.single 0 (1 : ℝ) := by
          funext s
          ext k
          fin_cases k <;> simp
        rw [e]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 0 (1 : ℝ))).const_add (!₂[1, Y t, 0] : E3)
      have hφ' := (D.smooth_chart.differentiable (by simp) !₂[1, Y t, 0]).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hq (by simp)
      have hs := (hasDerivAt_id (0 : ℝ)).smul_const (N a t)
      have h' := (hs.const_add (D.b t - (D.width - a) • D.vb t)).add
        (((hφ'.sub_const (D.φ !₂[1, Y t, 0])).sub hs).const_smul c)
      refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [hGdef, hc]
      · simp only [hnb, one_smul]
        module
    have hind : LinearIndependent ℝ ![T a t, D.vb t] := by
      have h := D.independent_b (D.width - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ t
      rwa [hA.deriv] at h
    refine injective_of_inner_frameNormal_ne_zero d₁ d₂ d₃ hind (ne_of_lt ?_)
    set ν := frameNormal (T a t) (D.vb t) with hν
    have hpos : 0 < ⟪ν, ν⟫ := inner_frameNormal_self_pos hind
    have e : ⟪ν, nb⟫ = (1 - c) * -⟪ν, ν⟫ +
        c * ⟪ν, fderiv ℝ D.φ !₂[1, Y t, 0] (EuclideanSpace.single 0 1)⟫ := by
      simp only [hnb, hNdef, ← hν, inner_add_right, real_inner_smul_right, inner_neg_right]
    rw [e]
    have c1 : c ≤ 1 := mul_le_one₀ γ.le_one (hβ01 t).1 (hβ01 t).2
    rcases (show 0 ≤ c from mul_nonneg γ.nonneg (hβ01 t).1).eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    have hγ : γ a ≠ 0 := left_ne_zero_of_mul h0.ne'
    obtain ⟨hmem, hYt⟩ := hsupp t (right_ne_zero_of_mul h0.ne')
    have hlt : |a - D.width| < δ := by
      by_contra h
      exact hγ (γ.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 h))
    have hp : ∀ {f : ℝ → E3}, Periodic f 1 → f t = f (Int.fract t) := fun {f} hf => by
      rw [← Int.self_sub_floor, show t - (⌊t⌋ : ℝ) = t - ⌊t⌋ * (1 : ℝ) by rw [mul_one],
        hf.sub_int_mul_eq]
    have hder : ∀ {f : ℝ → E3}, Periodic f 1 → Periodic (deriv f) 1 := fun {f} hf x => by
      rw [← deriv_comp_add_const, funext hf]
    have h := hneg a hlt _ hmem
    rw [← hYt, ← hp D.periodic_vb, ← hp (hder D.periodic_b), ← hp (hder D.periodic_vb)] at h
    nlinarith [mul_lt_mul_of_pos_left (h : ⟪ν, _⟫ < 0) h0]
  · obtain ⟨-, hYt⟩ := hsupp t (by rw [hβ1 t ht]; exact one_ne_zero)
    rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hYt
    have hb' := (D.side_b t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    simp only [hGdef, sub_self, zero_smul, sub_zero, hβ1 t ht, hYt, mul_one,
      γ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le), one_smul, hb']
    abel


/-- The second curve links the far edge of the annulus as the framing of that edge says. -/
theorem linkingNumber_far_edge {N : SpatialFramedLink} {j : Fin N.numComponents}
    (hcj : N.curve j = fun t => D.b t - D.width • D.vb t) (hvj : N.framing j = D.vb)
    (hd : AreDisjointLoops (N.curve j) D.b) : linkingNumber hd = N.framingNumber j := by
  have hpush : ∀ s, N.pushOff j s = fun t => D.b t - (D.width - s) • D.vb t := fun s => by
    funext t
    rw [SpatialFramedLink.pushOff, hcj, hvj]
    module
  have hP : ContDiff ℝ ∞ (uncurry fun s t => N.pushOff j s t) :=
    N.contDiff_uncurry_pushOff j
  have hne : ∀ s ∈ Ioc 0 D.width, ∀ t u, N.curve j u ≠ N.pushOff j s t := fun s hs t u e => by
    rw [hpush, hcj] at e
    have := (D.injective_annulus _ (right_mem_Icc.2 D.width_pos.le) _
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ u t e).1
    linarith [hs.1]
  obtain ⟨s₀, hs₀, hval⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT D.width_pos)
    (N.hasPushOffLinking_framingNumber j)).exists
  have d : AreDisjointLoops (N.curve j) (N.pushOff j s₀) :=
    ⟨(N.smooth j).of_le (by simp),
      (hP.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), N.periodic j,
      N.periodic_pushOff j s₀, fun t u => hne s₀ hs₀ u t⟩
  have hdval : linkingNumber d = N.framingNumber j :=
    linkingNumber_eq_of_eq_intCast d
      (show gaussLinkingIntegral (N.curve j) (N.pushOff j s₀) = _ from hval)
  rw [← hdval]
  set σ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (D.width - s₀) with hσ
  have hσI : ∀ u, σ u ∈ Ioc 0 D.width := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [hσ] <;> nlinarith [hs₀.1, hs₀.2]
  refine linkingNumber_eq_of_hasLogShift hd ?_
  have := hasLogShift_of_homotopy (a := 0) (k := linkingNumber d)
    (F := fun u t => gaussPhase (N.curve j) (N.pushOff j (σ u) t))
    (continuous_gaussPhase_comp ((N.smooth j).of_le (by simp)) (N.periodic j)
      (hP.continuous.comp ((continuous_const.add ((Real.smoothTransition.continuous.comp
        continuous_fst).mul continuous_const)).prodMk continuous_snd))
      fun p u e' => hne _ (hσI p.1) p.2 u e')
    (fun u t => by simp only [N.periodic_pushOff j (σ u) t]) (fun u t => gaussPhase_ne_zero _ _)
    (by simpa [hσ] using hasLogShift_gaussPhase d) 1
  simpa [hσ, hpush] using this

omit D in
/-- The profile of the discs of the tube: an increasing map of the line into `(-η, w + η)` that
takes `0` to `0` and `1` to `w`. -/
theorem exists_discProfile {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧ g 0 = 0 ∧ g 1 = w ∧
      ∀ x, g x ∈ Icc (-η) (w + η) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = π / 2 * (w / (w + 2 * η)) := ⟨_, rfl⟩
  have hfrac : w / (w + 2 * η) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθ0 : 0 < θ := hθ ▸ mul_pos (by positivity) (by positivity)
  have hθ1 : θ < π / 2 := hθ ▸ mul_lt_of_lt_one_right (by positivity) hfrac
  have hat : arctan (tan θ) = θ := arctan_tan (by linarith) hθ1
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  obtain ⟨K, hK, hKdef⟩ : ∃ K, 0 < K ∧ K = (w / 2 + η) * (2 / π) := ⟨_, by positivity, rfl⟩
  have hKθ : K * θ = w / 2 := by
    rw [hKdef, hθ]
    have : (w + 2 * η) ≠ 0 := by linarith
    field_simp
  have hKπ : K * (π / 2) = w / 2 + η := by
    rw [hKdef]
    field_simp
  refine ⟨fun x => w / 2 + K * arctan (2 * tan θ * (x - 1 / 2)),
    contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const)))), fun x => ?_, ?_, ?_, fun x => ?_⟩
  · have h : HasDerivAt (fun x => w / 2 + K * arctan (2 * tan θ * (x - 1 / 2)))
        (K * (1 / (1 + (2 * tan θ * (x - 1 / 2)) ^ 2) * (2 * tan θ * 1))) x :=
      ((((hasDerivAt_id' x).sub_const (1 / 2)).const_mul (2 * tan θ)).arctan.const_mul K).const_add
        (w / 2)
    rw [h.deriv]
    positivity
  · simp only
    rw [show 2 * tan θ * ((0 : ℝ) - 1 / 2) = -tan θ by ring, arctan_neg, hat]
    linarith
  · simp only
    rw [show 2 * tan θ * ((1 : ℝ) - 1 / 2) = tan θ by ring, hat]
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two
      (2 * tan θ * (x - 1 / 2))).le hK.le
    have h₂ := mul_le_mul_of_nonneg_left (neg_pi_div_two_lt_arctan
      (2 * tan θ * (x - 1 / 2))).le hK.le
    constructor <;> nlinarith

/-- **A tube with the second curve as a parallel.** A link whose component `j` is the far edge of
the annulus and that misses the annulus otherwise has a tube in which the parallel of `j` is the
second curve, with linking number the framing number, and whose open solid torus about `j` misses
the middle part `|x| ≤ 1`, `|y| ≤ 5/8` of the flat band. -/
theorem exists_tube_parallel {N : SpatialFramedLink} {j : Fin N.numComponents}
    (hcj : N.curve j = fun t => D.b t - D.width • D.vb t) (hvj : N.framing j = D.vb)
    (hmiss : ∀ k, k ≠ j → ∀ s ∈ Icc 0 D.width, ∀ t u, D.b t - s • D.vb t ≠ N.curve k u)
    {n : ℕ} (e : Fin n ≃ Fin N.numComponents) :
    ∃ T : _root_.Knot.Tube (_root_.Knot.Link.ofPeriodOne N.toLink e),
      (∀ t, T (e.symm j) (t, 1) = D.b ((2 * π)⁻¹ * t)) ∧
      (T.corePair (e.symm j)).linkingNumber 0 1 = N.framingNumber j ∧
      ∀ (q : E3) (p : ℝ × ℂ), |q 0| ≤ 1 → |q 1| ≤ 5 / 8 → q 2 = 0 → ‖p.2‖ < 1 →
        D.φ q ≠ T (e.symm j) p := by
  classical
  have hw := D.width_pos
  obtain ⟨G, hG, hGp, hGline, hGd, hGband⟩ := D.exists_parallelCoordinates
  have hinj₀ : ∀ a ∈ Icc 0 D.width, ∀ a' ∈ Icc 0 D.width, ∀ t u,
      G (t, a, 0) = G (u, a', 0) → a = a' ∧ ∃ k : ℤ, u = t + k := fun a ha a' ha' t u h => by
    rw [hGline, hGline] at h
    obtain ⟨h1, h2⟩ := D.injective_annulus _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _
      ⟨by linarith [ha'.2], by linarith [ha'.1]⟩ t u h
    exact ⟨by linarith, h2⟩
  -- clear of the other components
  set C₁ : Set E3 := ⋃ k : {k // k ≠ j}, range (N.curve k.1)
  have hC₁ : IsClosed C₁ :=
    (isCompact_iUnion fun k : {k // k ≠ j} => N.toLink.isCompact_range_curve k.1).isClosed
  obtain ⟨η₁, hη₁, h₁⟩ := exists_pos_injective_near_slab hG hGp hw.le hGd hinj₀ hC₁
    fun t a ha h => by
      obtain ⟨⟨k, hk⟩, u, hu⟩ := mem_iUnion.1 h
      rw [hGline] at hu
      exact hmiss k hk _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ t u hu.symm
  -- clear of the band away from its edge
  set C₂ : Set E3 := (fun x : ℝ × ℝ => D.φ !₂[x.1, x.2, 0]) ''
    (Icc (-1) (1 - η₁) ×ˢ Icc (-(5 / 8)) (5 / 8))
  have hC₂ : IsClosed C₂ := by
    refine ((isCompact_Icc.prod isCompact_Icc).image (D.smooth_chart.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)))).isClosed
    fin_cases k <;> simp <;> fun_prop
  obtain ⟨η₂, hη₂, h₂⟩ := exists_pos_injective_near_slab hG hGp hw.le hGd hinj₀ hC₂ <| by
    rintro t a ha ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    rw [hGline] at hxy
    have hq : (!₂[x, y, 0] : E3) ∈ bandCube := fun k => by
      fin_cases k <;> simp [abs_le] <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rcases (show 0 ≤ D.width - a by linarith [ha.2]).eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, sub_zero] at hxy
      have := (D.cube_b t _ hq hxy).1
      simp at this
      linarith [hx.2]
    · exact D.annulus_ne_band _ ⟨h0, by linarith [ha.1]⟩ t _ hq (by simp) hxy
  obtain ⟨η, hη, hηη₁, hηη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₁ η₂, lt_min hη₁ hη₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨g, hg, hg', hg0, hg1, hgmem⟩ := exists_discProfile hw hη
  have hsub : ∀ {η' : ℝ}, η ≤ η' → ∀ {a}, a ∈ Icc (-η) (D.width + η) →
      a ∈ Icc (-η') (D.width + η') := fun h a ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩
  set h : ℝ → ℝ := fun y => η * (2 / π) * arctan y with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_const.mul contDiff_arctan
  have hh' : ∀ y, 0 < deriv h y := fun y => by
    rw [((hasDerivAt_arctan y).const_mul (η * (2 / π))).deriv]
    positivity
  have hhabs : ∀ y, |h y| ≤ η := fun y => by
    have e : η * (2 / π) * (π / 2) = η := by field_simp
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two y).le
        (show 0 ≤ η * (2 / π) by positivity), mul_le_mul_of_nonneg_left
        (neg_pi_div_two_lt_arctan y).le (show 0 ≤ η * (2 / π) by positivity)]
  set Tj : ℝ × ℂ → E3 := fun p => G ((2 * π)⁻¹ * p.1, g p.2.re, h p.2.im) with hTj
  have hTjs : ContDiff ℝ ∞ Tj := hG.comp ((contDiff_const.mul contDiff_fst).prodMk
    ((hg.comp (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
      (hhs.comp (Complex.imCLM.contDiff.comp contDiff_snd))))
  -- thin tubes of the other components, off the neighbourhood of the annulus
  set C₃ : Set E3 := G '' (Icc 0 1 ×ˢ Icc (-η) (D.width + η) ×ˢ Icc (-η) η)
  have hC₃ : IsClosed C₃ :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hG.continuous).isClosed
  have hTjC : ∀ p, Tj p ∈ C₃ := fun p => by
    refine ⟨(Int.fract ((2 * π)⁻¹ * p.1), g p.2.re, h p.2.im),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hgmem _, abs_le.1 (hhabs _)⟩, ?_⟩
    have hp : Periodic (fun t => G (t, g p.2.re, h p.2.im)) 1 := fun t => hGp t _
    rw [← Int.self_sub_floor]
    simpa [Tj] using hp.sub_int_mul_eq ((⌊(2 * π)⁻¹ * p.1⌋)) (x := (2 * π)⁻¹ * p.1)
  obtain ⟨τ, hτ⟩ := N.exists_hasTubeFramings
  set T₀ := _root_.Knot.Tube.ofPeriodOne hτ.1 e with hT₀
  have hrad : ∀ i : Fin n, ∃ δ > 0, e i ≠ j →
      ∀ t z, ‖z‖ < δ → T₀ i (2 * π * t, z) ∉ C₃ := fun i => by
    by_cases hi : e i = j
    · exact ⟨1, one_pos, fun h => absurd hi h⟩
    obtain ⟨δ, hδ, hm⟩ := exists_radius_notMem (f := fun p => T₀ i (2 * π * p.1, p.2))
      ((T₀.contMDiff i).continuous.comp (by fun_prop))
      (fun t z => by simp only [mul_add, mul_one]; exact T₀.periodic i _ z) hC₃ fun t => by
        rw [T₀.core]
        rintro ⟨⟨u, a, b⟩, ⟨-, ha, hb⟩, he⟩
        refine (h₁ u a (hsub hηη₁ ha) b ((abs_le.2 hb).trans hηη₁)).2.1 ?_
        rw [he]
        exact mem_iUnion.2 ⟨⟨e i, hi⟩, _, rfl⟩
    exact ⟨δ, hδ, fun _ => hm⟩
  choose δ hδ hmissC using hrad
  set T₁ := T₀.squeeze (fun i => (δ i ^ 2)⁻¹) fun i => by positivity
  have hT₁C : ∀ i, e i ≠ j → ∀ p, T₁ i p ∉ C₃ := fun i hi p => by
    have hlt : ‖_root_.Knot.radialShrink (δ i ^ 2)⁻¹ p.2‖ < δ i := by
      have h := _root_.Knot.mul_normSq_radialShrink_lt
        (by positivity : 0 ≤ (δ i ^ 2)⁻¹) p.2
      rw [Complex.normSq_eq_norm_sq, inv_mul_lt_iff₀ (pow_pos (hδ i) 2), mul_one] at h
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (hδ i).le two_ne_zero).1 h
    have := hmissC i hi ((2 * π)⁻¹ * p.1) _ hlt
    rwa [mul_inv_cancel_left₀ (by positivity)] at this
  have hTjinj : ∀ p p', Tj p = Tj p' → p.2 = p'.2 ∧
      ∃ k : ℤ, p.1 - p'.1 = k * (2 * π) := fun p p' he => by
    obtain ⟨ha, hb, k, hk⟩ := (h₁ _ _ (hsub hηη₁ (hgmem _)) _ ((hhabs _).trans hηη₁)).2.2 _ _
      (hsub hηη₁ (hgmem _)) _ ((hhabs _).trans hηη₁) he
    refine ⟨Complex.ext ((strictMono_of_deriv_pos hg').injective ha)
      ((strictMono_of_deriv_pos hh').injective hb), -k, ?_⟩
    field_simp at hk
    push_cast
    linear_combination -hk
  let T : _root_.Knot.Tube (_root_.Knot.Link.ofPeriodOne N.toLink e) :=
    { toFun := fun i => if e i = j then Tj else T₁ i
      contMDiff' := fun i => by
        split_ifs
        · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact hTjs.contMDiff
        · exact T₁.contMDiff i
      periodic' := fun i t z => by
        split_ifs
        · simp only [Tj, mul_add, inv_mul_cancel₀ (by positivity : 2 * π ≠ 0)]
          exact hGp _ _
        · exact T₁.periodic i t z
      mfderiv_injective' := fun i p => by
        suffices H : ∀ f : ℝ × ℂ → E3, f = Tj ∨ f = T₁ i →
            Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p) from
          H _ (by split_ifs <;> simp)
        rintro f (rfl | rfl)
        · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
          have hr := (hg.differentiable (by simp) p.2.re).hasDerivAt.comp_hasFDerivAt p
            (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd)
          have hi := (hhs.differentiable (by simp) p.2.im).hasDerivAt.comp_hasFDerivAt p
            (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)
          have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * π)⁻¹
          have hd : HasFDerivAt Tj _ p := ((hG.differentiable (by simp)
            ((2 * π)⁻¹ * p.1, g p.2.re, h p.2.im)).hasFDerivAt).comp p (hc.prodMk (hr.prodMk hi))
          rw [hd.fderiv]
          refine (h₁ _ _ (hsub hηη₁ (hgmem _)) _ ((hhabs _).trans hηη₁)).1.comp ?_
          refine (injective_iff_map_eq_zero _).2 fun ⟨a, z⟩ hz => ?_
          have hz' : ((2 * π)⁻¹ * a, deriv g p.2.re * z.re, deriv h p.2.im * z.im) = 0 := hz
          simp [(hg' _).ne', (hh' _).ne', pi_ne_zero] at hz'
          exact Prod.ext hz'.1 (Complex.ext hz'.2.1 hz'.2.2)
        · exact T₁.mfderiv_injective i p
      injective' := fun i i' s t z z' he => by
        split_ifs at he with hi hi' hi'
        · obtain ⟨hz, hk⟩ := hTjinj _ _ he
          exact ⟨e.injective (hi.trans hi'.symm), hz, hk⟩
        · exact absurd (he ▸ hTjC (s, z)) (hT₁C i' hi' (t, z'))
        · exact absurd (he.symm ▸ hTjC (t, z')) (hT₁C i hi (s, z))
        · exact T₁.injective he
      core' := fun i t => by
        split_ifs with hi
        · simp only [Tj, Complex.zero_re, Complex.zero_im, hg0, hh, arctan_zero, mul_zero,
            hGline, sub_zero]
          show _ = N.curve (e i) _
          rw [hi, hcj]
        · exact T₁.core i t }
  have hTfun : T (e.symm j) = Tj := if_pos (e.apply_symm_apply j)
  have hone : ∀ t, T (e.symm j) (t, 1) = D.b ((2 * π)⁻¹ * t) := fun t => by
    rw [hTfun]
    simp [Tj, hg1, hh, hGline]
  refine ⟨T, hone, ?_, fun q p hq0 hq1 hq2 hp => ?_⟩
  · have hcur : (_root_.Knot.Link.ofPeriodOne N.toLink e).toPeriodOne.curve (e.symm j) =
        N.curve j := by
      funext t
      show N.curve (e (e.symm j)) ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [e.apply_symm_apply, inv_mul_cancel_left₀ (by positivity)]
    have hpar : (fun t => T.toPeriodOne (e.symm j) (t, 1)) = D.b := by
      funext t
      show T (e.symm j) (2 * π * t, 1) = _
      rw [hone, inv_mul_cancel_left₀ (by positivity)]
    have hd : AreDisjointLoops (N.curve j) D.b := by
      refine ⟨(N.smooth j).of_le (by simp), D.smooth_b.of_le (by simp), N.periodic j,
        D.periodic_b, fun t u h => ?_⟩
      rw [hcj] at h
      have := (D.injective_annulus _ (right_mem_Icc.2 hw.le) 0 (left_mem_Icc.2 hw.le) t u
        (by simpa using h)).1
      exact hw.ne' this
    have key : ∀ {γ γ' ζ ζ' : ℝ → E3} (h : AreDisjointLoops γ ζ) (h' : AreDisjointLoops γ' ζ'),
        γ = γ' → ζ = ζ' → linkingNumber h = linkingNumber h' := by
      rintro γ γ' ζ ζ' h h' rfl rfl
      rfl
    have hd' : AreDisjointLoops ((_root_.Knot.Link.ofPeriodOne N.toLink e).toPeriodOne.curve
        (e.symm j)) fun t => T.toPeriodOne (e.symm j) (t, 1) := by rw [hcur, hpar]; exact hd
    rw [← T.linkingNumber_toPeriodOne _ hd', key hd' hd hcur hpar,
      D.linkingNumber_far_edge hcj hvj hd]
  · rw [hTfun]
    intro he
    have hpre : p.2.re < 1 := lt_of_le_of_lt (Complex.re_le_norm _) hp
    have hgw : g p.2.re < D.width := hg1 ▸ strictMono_of_deriv_pos hg' hpre
    obtain ⟨x0, x1⟩ := abs_le.1 hq0
    obtain ⟨y0, y1⟩ := abs_le.1 hq1
    have hq : q = !₂[q 0, q 1, 0] := by
      ext k
      fin_cases k <;> simp [hq2]
    rcases le_or_gt (q 0) (1 - η₁) with hx | hx
    · exact (h₂ _ _ (hsub hηη₂ (hgmem _)) _ ((hhabs _).trans hηη₂)).2.1
        ⟨(q 0, q 1), ⟨⟨x0, hx⟩, y0, y1⟩, (congrArg D.φ hq.symm).trans he⟩
    · have hb := hGband ((2 - q 1) / 16) ⟨by linarith, by linarith⟩ (q 0 - 1)
      rw [show 1 + (q 0 - 1) = q 0 by ring, show 2 - 16 * ((2 - q 1) / 16) = q 1 by ring, ← hq,
        he] at hb
      have := ((h₁ _ _ ⟨by linarith, by linarith⟩ _ (abs_le.2 ⟨by linarith, by linarith⟩)).2.2 _ _
        (hsub hηη₁ (hgmem _)) _ ((hhabs _).trans hηη₁) hb).1
      linarith

end Skein.Slide.SlideData

end Canon

end
