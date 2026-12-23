/-
Derivative bounds for solutions in a disc of the plane.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarStructure
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.LogCutoff

/-!
# Bounded solutions in the plane have bounded derivatives

Let maps of parts of the strip near the first edge take values in a fixed disc, be real on the
edge and satisfy `∂f/∂s + A(z, f) ∂f/∂t = 0` for complex structures with bounded derivatives.
Their Dirichlet integral on a small disc is then small: the area has the primitive
`(x dy - y dx) / 2`, which is bounded on the disc and vanishes along the real line, and the
logarithmic cut-off applies.  So no gradient blows up and all derivatives are bounded at every
distance from the ends of the domains; neither energy nor smallness of the image is assumed.

## Main results

* `BorderedFloer.CurveBootstrap.exists_lintegral_sq_norm_fderiv_le`: small discs carry little
  energy.
* `BorderedFloer.CurveBootstrap.exists_deriv_bound_planar`: the bounds.
-/

open Set Metric MeasureTheory Filter FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace BorderedFloer.CurveBootstrap

/-- Half of the area, the primitive of the area form: bilinear in the point and the vector. -/
def areaPrimitive : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.reCLM Complex.imCLM -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.imCLM Complex.reCLM)

/-- The value of the primitive. -/
theorem areaPrimitive_apply (y w : ℂ) : areaPrimitive y w = area y w / 2 := by
  simp [areaPrimitive, area]
  ring

/-- An operator on the plane of pairs is bounded by its values on the two unit vectors. -/
theorem sq_opNorm_le (L : ℝ × ℝ →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  have h : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
    refine L.opNorm_le_bound (by positivity) fun p => ?_
    rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    have h1 : |p.1| ≤ ‖p‖ := by simpa using norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := by simpa using norm_snd_le p
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    rw [show p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) = p by ext <;> simp]
    rw [mul_comm ‖L (1, 0)‖, mul_comm ‖L (0, 1)‖]
    gcongr
  nlinarith [norm_nonneg L, sq_nonneg (‖L (1, 0)‖ - ‖L (0, 1)‖)]

variable {A : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ} {f : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)} {N : ℝ}

/-- The equation holds up to the edge. -/
theorem equation_on_edge (hD : IsOpen D) (hD1 : ∀ z ∈ D, z.1 < 1)
    (hf : ContDiffOn ℝ ∞ f (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hA : ContinuousOn A ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ univ))
    (heq : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, fderiv ℝ f z (1, 0) + A (z, f z) (fderiv ℝ f z (0, 1)) = 0)
    {p : ℝ × ℝ} (hp : p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) p (1, 0) +
      A (p, f p) (fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) p (0, 1)) = 0 := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set g : ℝ × ℝ → ℂ := fun q => fderivWithin ℝ f S q (1, 0) +
    A (q, f q) (fderivWithin ℝ f S q (0, 1)) with hg
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hd : ContinuousOn (fderivWithin ℝ f S) (D ∩ S) := by
    refine ((hf.continuousOn_fderivWithin ?_ (by simp)).congr fun q hq => ?_)
    · rw [inter_comm]
      exact hSu.inter hD
    · rw [inter_comm, fderivWithin_inter (hD.mem_nhds hq.1)]
  have hgc : ContinuousOn g (D ∩ S) :=
    (hd.clm_apply continuousOn_const).add ((hA.comp (continuousOn_id.prodMk hf.continuousOn)
      fun q hq => ⟨hq.2, trivial⟩).clm_apply (hd.clm_apply continuousOn_const))
  have hint : ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, g q = 0 := fun q hq => by
    have hn : S ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq.2)
      (prod_mono Ioo_subset_Icc_self subset_rfl)
    simp only [hg, fderivWithin_of_mem_nhds hn]
    exact heq q hq
  by_cases hp0 : 0 < p.1
  · exact hint p ⟨hp.1, ⟨hp0, hD1 p hp.1⟩, trivial⟩
  have ht : Tendsto (fun ε : ℝ => (ε, p.2)) (𝓝[>] 0) (𝓝[D ∩ S] p) := by
    have hp1 : p.1 = 0 := le_antisymm (not_lt.1 hp0) hp.2.1.1
    have hc : Tendsto (fun ε : ℝ => (ε, p.2)) (𝓝[>] 0) (𝓝 p) := by
      have := ((continuous_id.prodMk (continuous_const (y := p.2))).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [show ((id (0 : ℝ)), p.2) = p from Prod.ext hp1.symm rfl] at this
    refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
    filter_upwards [hc.eventually_mem (hD.mem_nhds hp.1), self_mem_nhdsWithin] with ε h1 h2
    exact ⟨h1, ⟨le_of_lt h2, (hD1 _ h1).le⟩, trivial⟩
  have h0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 (g p)) := by
    refine ((hgc p hp).tendsto.comp ht).congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with ε h1 h2
    exact hint _ ⟨h1.1, ⟨h2, hD1 _ h1.1⟩, trivial⟩
  exact tendsto_nhds_unique h0 tendsto_const_nhds

/-- **Small discs carry little energy.**  The Dirichlet integral of a solution with values in
`‖y‖ ≤ M` over the disc of radius `s` is at most a universal multiple of
`(M + 1)² (N + 1)⁶ / n` when the disc of radius `2 ^ n (2 s)` lies in the domain. -/
theorem exists_lintegral_sq_norm_fderiv_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {A : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ} {f : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)} {N M : ℝ},
      0 ≤ N → 0 ≤ M → IsOpen D → (∀ z ∈ D, z.1 < 1) →
      ContDiffOn ℝ ∞ f (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      ContinuousOn A ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ univ) →
      (∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℂ), ‖A q‖ ≤ N ∧
        ∀ w, A q (A q w) = -w ∧ 0 ≤ area w (A q w)) →
      (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        fderiv ℝ f z (1, 0) + A (z, f z) (fderiv ℝ f z (0, 1)) = 0) →
      (∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ‖f z‖ ≤ M) →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → (f (0, t)).im = 0) →
      ∀ {z : ℝ × ℝ} {s : ℝ} {n : ℕ}, 0 < s → n ≠ 0 → closedBall z (2 ^ n * (2 * s)) ⊆ D →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) ≤
          ENNReal.ofReal (K * (M + 1) ^ 2 * (N + 1) ^ 6 / n) := by
  obtain ⟨K, hK, hcut⟩ := Cutoff.exists_lintegral_le
  refine ⟨2 * K, by positivity,
    fun {A f D N M} hN0 hM0 hD hD1 hf hAc hA heq hfM hedge z s n hs hn hball => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  set R : ℝ := 2 ^ n * (2 * s) with hR
  have hR0 : 0 < R := by positivity
  set H := Cutoff.halfDisc 0 z R with hH
  have hHD : H ⊆ D ∩ S := fun p hp => by
    have hd : p ∈ D := hball (by
      have := Cutoff.mem_Icc_of_distSq_le hR0.le hp.2
      simp only [mem_Icc, Prod.le_def] at this
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
      constructor <;> constructor <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2])
    exact ⟨hd, ⟨hp.1, (hD1 p hd).le⟩, trivial⟩
  have hd : ContinuousOn (fderivWithin ℝ f S) (D ∩ S) := by
    refine ((hf.continuousOn_fderivWithin ?_ (by simp)).congr fun q hq => ?_)
    · rw [inter_comm]
      exact hSu.inter hD
    · rw [inter_comm, fderivWithin_inter (hD.mem_nhds hq.1)]
  set gs : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ f S p (1, 0) with hgs
  set gt : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ f S p (0, 1) with hgt
  have hgsc : ContinuousOn gs (D ∩ S) := hd.clm_apply continuousOn_const
  have hgtc : ContinuousOn gt (D ∩ S) := hd.clm_apply continuousOn_const
  set e : ℝ × ℝ → ℝ := fun p => area (gs p) (gt p) with he
  set P : ℝ × ℝ → ℝ := fun p => areaPrimitive (f p) (gs p) with hP
  set Q : ℝ × ℝ → ℝ := fun p => areaPrimitive (f p) (gt p) with hQ
  -- the two derivatives are bounded by the area they span
  have htame : ∀ p ∈ D ∩ S, ‖gs p‖ ^ 2 ≤ N * e p ∧ ‖gt p‖ ^ 2 ≤ N ^ 3 * e p := fun p hp => by
    obtain ⟨hAN, hA'⟩ := hA (p, f p) ⟨hp.2, trivial⟩
    have h := equation_on_edge hD hD1 hf hAc heq hp
    have hgtA : gt p = A (p, f p) (gs p) := by
      have h' := congrArg (A (p, f p)) h
      rw [map_add, (hA' _).1, map_zero, add_neg_eq_zero] at h'
      exact h'.symm
    have harea : 0 ≤ e p := by
      show 0 ≤ area (gs p) (gt p)
      rw [hgtA]
      exact (hA' _).2
    have h1 : ‖gs p‖ ^ 2 ≤ N * e p := by
      have := norm_sq_le_area (fun w => (hA' w).1) (v := gs p) (hA' _).2
      rw [← hgtA] at this
      exact this.trans (mul_le_mul_of_nonneg_right hAN harea)
    refine ⟨h1, ?_⟩
    have h2 : ‖gt p‖ ≤ N * ‖gs p‖ := by
      rw [hgtA]
      exact ((A (p, f p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hAN (norm_nonneg _))
    calc ‖gt p‖ ^ 2 ≤ (N * ‖gs p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = N ^ 2 * ‖gs p‖ ^ 2 := by ring
      _ ≤ N ^ 2 * (N * e p) := mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
      _ = N ^ 3 * e p := by ring
  have he0 : ∀ p ∈ D ∩ S, 0 ≤ e p := fun p hp => by
    rcases eq_or_lt_of_le hN0 with hN | hN
    · have := (htame p hp).1
      rw [← hN, zero_mul] at this
      have hz : gs p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm this (sq_nonneg _)))
      simp [he, hz, area]
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (htame p hp).1) hN
  set C : ℝ := (M + 1) ^ 2 * (N + 1) ^ 3 with hC
  have hC0 : 0 < C := by positivity
  have hbound : ∀ p ∈ D ∩ S, ∀ w : ℂ, ‖w‖ ^ 2 ≤ (N + 1) ^ 3 * e p →
      areaPrimitive (f p) w ^ 2 ≤ C * e p := fun p hp w hw => by
    rw [areaPrimitive_apply, div_pow]
    have h1 := area_sq_le (f p) w
    have h2 : ‖f p‖ ^ 2 ≤ (M + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hfM p hp).trans (by linarith)) 2
    have h3 : ‖f p‖ ^ 2 * ‖w‖ ^ 2 ≤ (M + 1) ^ 2 * ((N + 1) ^ 3 * e p) :=
      mul_le_mul h2 hw (sq_nonneg _) (by positivity)
    have h4 := mul_nonneg hC0.le (he0 p hp)
    rw [hC] at h4 ⊢
    linarith
  have hN1 : N ≤ (N + 1) ^ 3 := by nlinarith [pow_nonneg hN0 3, sq_nonneg N]
  have hN3 : N ^ 3 ≤ (N + 1) ^ 3 := pow_le_pow_left₀ hN0 (by linarith) 3
  have hfc : ContinuousOn f (D ∩ S) := hf.continuousOn
  -- the cut-off
  have key : ∫⁻ p in Cutoff.halfDisc 0 z (2 * s), ENNReal.ofReal (e p) ≤
      ENNReal.ofReal (K * C / n) := by
    refine hcut hC0 (by positivity) hn (Z := ∅) finite_empty (P := P) (Q := Q) ?_ ?_ ?_
      (fun p hp hpos => ?_) (fun p hp => ?_) fun p hp hp0 => ?_
    · simp only [sdiff_empty]
      exact ((areaPrimitive.continuous.comp_continuousOn hfc).clm_apply hgsc).mono hHD
    · simp only [sdiff_empty]
      exact ((areaPrimitive.continuous.comp_continuousOn hfc).clm_apply hgtc).mono hHD
    · simp only [sdiff_empty]
      refine (ContinuousOn.sub ?_ ?_).mono hHD
      · exact (Complex.continuous_re.comp_continuousOn hgsc).mul
          (Complex.continuous_im.comp_continuousOn hgtc)
      · exact (Complex.continuous_im.comp_continuousOn hgsc).mul
          (Complex.continuous_re.comp_continuousOn hgtc)
    · have hp' := hHD hp.1
      set U : Set (ℝ × ℝ) := D ∩ Ioo (0 : ℝ) 1 ×ˢ univ
      have hUo : IsOpen U := hD.inter (isOpen_Ioo.prod isOpen_univ)
      have hpU : p ∈ U := ⟨hp'.1, ⟨hpos, hD1 p hp'.1⟩, trivial⟩
      have hfU : ContDiffAt ℝ ∞ f p :=
        (hf.mono fun q hq => ⟨hq.1, Ioo_subset_Icc_self hq.2.1, trivial⟩).contDiffAt
          (hUo.mem_nhds hpU)
      have hev : fderivWithin ℝ f S =ᶠ[𝓝 p] fderiv ℝ f := by
        filter_upwards [hUo.mem_nhds hpU] with q hq
        exact fderivWithin_of_mem_nhds (mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq.2) (prod_mono Ioo_subset_Icc_self subset_rfl))
      have hf1 : HasFDerivAt f (fderiv ℝ f p) p :=
        (hfU.differentiableAt (by simp)).hasFDerivAt
      have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
        ((hfU.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by norm_num)).hasFDerivAt
      have hsym : fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) :=
        (hfU.isSymmSndFDerivAt (by
          simp only [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 le_top)) _ _
      have happ : ∀ v : ℝ × ℝ, HasFDerivAt (fun q => fderivWithin ℝ f S q v)
          ((fderiv ℝ (fderiv ℝ f) p).flip v) p := fun v => by
        refine HasFDerivAt.congr_of_eventuallyEq (f := fun q => fderiv ℝ f q v) ?_
          (hev.mono fun q hq => by simp only [hq])
        exact ((hf2.clm_apply (hasFDerivAt_const v p)).congr_fderiv (by refine ContinuousLinearMap.ext fun w => ?_; simp))
      have hQd := (areaPrimitive.hasFDerivAt.comp p hf1).clm_apply (happ (0, 1))
      have hPd := (areaPrimitive.hasFDerivAt.comp p hf1).clm_apply (happ (1, 0))
      refine ⟨hPd.differentiableAt, hQd.differentiableAt, ?_⟩
      show area (gs p) (gt p) = fderiv ℝ Q p (1, 0) - fderiv ℝ P p (0, 1)
      rw [show fderiv ℝ Q p = _ from hQd.fderiv, show fderiv ℝ P p = _ from hPd.fderiv]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply, areaPrimitive_apply, hgs, hgt, hev.eq_of_nhds]
      rw [hsym]
      simp only [area]
      ring
    · have hp' := hHD hp.1
      exact ⟨hbound p hp' _ ((htame p hp').1.trans
          (mul_le_mul_of_nonneg_right hN1 (he0 p hp'))),
        hbound p hp' _ ((htame p hp').2.trans (mul_le_mul_of_nonneg_right hN3 (he0 p hp')))⟩
    · have hp' := hHD hp.1
      have him : (f p).im = 0 := by
        have hpe : p = ((0 : ℝ), p.2) := Prod.ext hp0 rfl
        rw [hpe]
        exact hedge p.2 (hpe ▸ hp'.1)
      have hgim : (gt p).im = 0 := by
        have h1 : HasFDerivWithinAt f (fderivWithin ℝ f S p) (D ∩ S) p :=
          (((hf p hp').differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
            (inter_mem (nhdsWithin_le_nhds (hD.mem_nhds hp'.1)) self_mem_nhdsWithin)
            : DifferentiableWithinAt ℝ f S p).hasFDerivWithinAt.mono inter_subset_right
        have hline : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 (0 : ℝ)).prodMk (hasDerivAt_id p.2)
        have hT : {t : ℝ | ((0 : ℝ), t) ∈ D} ∈ 𝓝 p.2 :=
          (hD.preimage (by fun_prop)).mem_nhds
            (by simp only [mem_preimage, ← hp0]; exact hp'.1)
        have hcomp := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt p h1)
        have h2 : HasDerivAt (fun t : ℝ => (f (0, t)).im) (gt p).im p.2 := by
          have h3 := (hcomp.congr_fderiv rfl).comp_hasDerivWithinAt_of_eq p.2
            (hline.hasDerivWithinAt (s := {t : ℝ | ((0 : ℝ), t) ∈ D}))
            (fun t ht => ⟨ht, ⟨le_rfl, zero_le_one⟩, trivial⟩) (by rw [← hp0])
          exact h3.hasDerivAt hT
        have h0 : HasDerivAt (fun t : ℝ => (f (0, t)).im) 0 p.2 :=
          (hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq
            (mem_of_superset hT fun t ht => hedge t ht)
        exact h2.unique h0
      simp [hQ, areaPrimitive_apply, area, him, hgim]
  -- comparison of the densities
  calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)
      ≤ ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (2 * (N + 1) ^ 3) * ENNReal.ofReal (e w) := by
        refine setLIntegral_mono' ((measurableSet_Ioo.prod MeasurableSet.univ).inter
          measurableSet_closedBall) fun w hw => ?_
        have hsb : closedBall z s ⊆ D := (closedBall_subset_closedBall (by
          have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
          nlinarith)).trans hball
        have hw' : w ∈ D ∩ S := ⟨hsb hw.2, Ioo_subset_Icc_self hw.1.1, trivial⟩
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((sq_opNorm_le _).trans ?_)
        have hn : S ∈ 𝓝 w := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.1)
          (prod_mono Ioo_subset_Icc_self subset_rfl)
        rw [← fderivWithin_of_mem_nhds hn]
        obtain ⟨h1, h2⟩ := htame w hw'
        have hcube : N + N ^ 3 ≤ (N + 1) ^ 3 := by nlinarith [sq_nonneg N]
        calc 2 * (‖gs w‖ ^ 2 + ‖gt w‖ ^ 2) ≤ 2 * ((N + N ^ 3) * e w) := by linarith
          _ ≤ 2 * (N + 1) ^ 3 * e w := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcube (he0 w hw')) two_pos.le
    _ ≤ ∫⁻ w in Cutoff.halfDisc 0 z (2 * s),
          ENNReal.ofReal (2 * (N + 1) ^ 3) * ENNReal.ofReal (e w) := by
        refine lintegral_mono_set fun w hw => ⟨hw.1.1.1.le, ?_⟩
        have := mem_closedBall.1 hw.2
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at this
        obtain ⟨h1, h2⟩ := this
        have h1' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        have h2' := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
        unfold Cutoff.distSq
        nlinarith
    _ = ENNReal.ofReal (2 * (N + 1) ^ 3) * ∫⁻ w in Cutoff.halfDisc 0 z (2 * s),
          ENNReal.ofReal (e w) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * (N + 1) ^ 3) * ENNReal.ofReal (K * C / n) := by gcongr
    _ = ENNReal.ofReal (2 * K * (M + 1) ^ 2 * (N + 1) ^ 6 / n) := by
        rw [← ENNReal.ofReal_mul (by positivity), hC]
        congr 1
        ring

/-- **Bounds on all derivatives.**  Solutions on parts of `[0, 1) × [-1, 1]` with values in the
disc of radius `R / 2`, for complex structures with bounded derivatives on a box, have bounded
derivatives of each order at each distance from the ends of their domains. -/
theorem exists_deriv_bound_planar {ι : Type*} {A : ι → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ} {R : ℝ}
    (hR : 0 < R) (hA : HasUniformDerivBounds ⊤ A (box 6 R))
    (hsq : ∀ i, ∀ q ∈ box 6 R, ∀ w, A i q (A i q w) = -w)
    (hpos : ∀ i, ∀ q ∈ box 6 R, ∀ w, 0 ≤ area w (A i q w))
    {D : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℂ} (hD : ∀ i, IsOpen (D i))
    (hD1 : ∀ i, D i ⊆ Iio 1 ×ˢ Icc (-1) 1)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (D i ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ i, ∀ z ∈ D i ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      fderiv ℝ (f i) z (1, 0) + A i (z, f i z) (fderiv ℝ (f i) z (0, 1)) = 0)
    (hedge : ∀ i, ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D i → (f i (0, t)).im = 0)
    (hval : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, ‖f i z‖ ≤ R / 2) {r : ℝ} (hr : 0 < r)
    (k : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D i →
      ‖iteratedFDerivWithin ℝ k (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  classical
  obtain ⟨A', N, hN0, hJ, hA', hAc, hAA⟩ := exists_planarFamily hR hA hsq hpos
  have hbox : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, A' i (z, f i z) = A i (z, f i z) :=
    fun i z hz => hAA i z ⟨hz.2.1, (hD1 i hz.1).2⟩ _
      (mem_closedBall_zero_iff.2 (hval i z hz))
  have hIoo : ∀ z : ℝ × ℝ, z ∈ Ioo (0 : ℝ) 1 ×ˢ univ → z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨Ioo_subset_Icc_self hz.1, trivial⟩
  have heq' : ∀ i, ∀ z ∈ D i ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
      fderiv ℝ (f i) z (1, 0) + A' i (z, f i z) (fderiv ℝ (f i) z (0, 1)) = 0 := fun i z hz => by
    rw [hbox i z ⟨hz.1, hIoo z hz.2⟩]
    exact heq i z hz
  set D' : ι → Set (ℝ × ℝ) := fun i => interior {z | closedBall z (r / 2) ⊆ D i}
  have hsub : ∀ i, D' i ⊆ D i := fun i z hz => interior_subset hz (mem_closedBall_self (by linarith))
  have hv : ∀ i, IsStripSolution {z : ℂ | z.im = 0} ∅
      (fun z (x : ℂ) => (A' i (z, x) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x))
      (D' i) (f i) := fun i =>
    { isOpen := isOpen_interior
      contMDiffOn := contMDiffOn_iff_contDiffOn.2
        ((hf i).mono (inter_subset_inter_left _ (hsub i)))
      equation := fun z hz => by
        rw [mfderiv_eq_fderiv]
        exact heq' i z ⟨hsub i hz.1, hz.2⟩
      edge_zero := fun t ht => hedge i t (hsub i ht)
      edge_one := fun t ht => absurd (mem_Iio.1 (hD1 i (hsub i ht)).1) (lt_irrefl 1) }
  obtain ⟨K, hK, henergy⟩ := exists_lintegral_sq_norm_fderiv_le
  have hsmall : ∀ η > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r₀, closedBall z s ⊆ D' i → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (id ∘ f i) w‖ ^ 2) ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (K * (R / 2 + 1) ^ 2 * (N + 1) ^ 6 / η)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hn0' : n ≠ 0 := by exact_mod_cast hn0.ne'
    refine ⟨r / (4 * 2 ^ n), by positivity, fun i z hz s hs hsD => ?_⟩
    rcases lt_or_ge s 0 with hs0 | hs0
    · simp [closedBall_eq_empty.2 hs0]
    have hz' : closedBall z (r / 2) ⊆ D i :=
      interior_subset (hsD (mem_closedBall_self hs0) : z ∈ D' i)
    calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (id ∘ f i) w‖ ^ 2)
        ≤ ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z (r / (4 * 2 ^ n)),
          ENNReal.ofReal (‖fderiv ℝ (f i) w‖ ^ 2) :=
          lintegral_mono_set (inter_subset_inter_right _ (closedBall_subset_closedBall hs))
      _ ≤ ENNReal.ofReal (K * (R / 2 + 1) ^ 2 * (N + 1) ^ 6 / n) := by
          refine henergy hN0 (half_pos hR).le (hD i) (fun w hw => (hD1 i hw).1) (hf i) (hAc i)
            (hA' i) (heq' i) (hval i) (hedge i) (by positivity) hn0' ?_
          refine (closedBall_subset_closedBall (le_of_eq ?_)).trans hz'
          field_simp
          ring
      _ ≤ ENNReal.ofReal η := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_lt_iff₀ hη] at hn
          rw [div_le_iff₀ hn0]
          linarith
  obtain ⟨C, hC⟩ := exists_deriv_bound_of_small_energy isStripTarget_plane hJ hv
    (K := closedBall (0 : ℂ) (R / 2)) (isCompact_closedBall _ _)
    (fun i z hz => mem_closedBall_zero_iff.2 (hval i z ⟨hsub i hz.1, hz.2⟩)) hsmall
    (r := r / 4) (by positivity) k
  refine ⟨C, fun i z hz hD => hC i z hz fun w hw => mem_interior.2 ⟨ball z (r / 2),
    fun p hp => (closedBall_subset_closedBall' (by linarith [mem_ball.1 hp])).trans hD,
    isOpen_ball, closedBall_subset_ball (by linarith) hw⟩⟩

end BorderedFloer.CurveBootstrap
