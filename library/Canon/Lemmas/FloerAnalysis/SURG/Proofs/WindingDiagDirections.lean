/-
The directions along the triangle beside a generator in an immersed chart of its band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.BandImmersedChart
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagDiscs

/-!
# The directions along the triangle beside a generator

The triangle beside a generator in the strip over a band lies in a rectangle, so in one immersed
chart, also when it winds round the band of the meridian.  There the radius, the winding family
and the core have continuous directions along its three sides, and at the vertices they differ as
for a triangle with straight sides.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_diagDirections`: the chart and the directions.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Surgery

open Isotopy (bandDeriv mem_bandStrip)

/-- A number above the axis has its argument strictly inside the half turn. -/
theorem arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 π :=
  ⟨(Complex.arg_nonneg_iff.2 hz.le).lt_of_ne fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2,
    Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)

omit [Nonempty S] in
include hσ hk in
/-- **The directions along the triangle beside a generator.**  Its composite with the band is an
immersed chart after a continuous map, in which the lower circle through the radius, the winding
family and the core have continuous arguments of their directions along the sides, with shifts
that add up as for straight sides. -/
theorem exists_diagDirections {j : Fin d} {Ψ : ℂ → ℝ × ℝ} (hΨ : F.IsDiagTriangle a b σ k j Ψ)
    {i : Fin d} (hi : F.diagLevel σ k j ∈ F.level j i) :
    ∃ (h : ℂ → S) (O : Set ℂ) (χ : ℂ → OpenPartialHomeomorph S ℂ) (w : ℂ → ℂ)
      (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ) (mx my : ℤ),
      IsImmersedChart h O χ ∧ ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) O ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, h (w z) = F.band j (Ψ z)) ∧
      ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
      ContinuousOn Lb (Icc π (3 * π / 2)) ∧
      (∀ t ∈ Icc (-(π / 2)) (π / 2),
        F.lower i (σa t) = F.band j (Ψ (Complex.exp (t * Complex.I))) ∧
        turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) (F.lower i) (σa t)) =
          Complex.exp ((2 * La t : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc (π / 2) π,
        F.core j (σc t) = F.band j (Ψ (Complex.exp (t * Complex.I))) ∧
        turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) (F.core j) (σc t)) =
          Complex.exp ((2 * Lc t : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc π (3 * π / 2),
        F.winding a b j (σb t) = F.band j (Ψ (Complex.exp (t * Complex.I))) ∧
        turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) (F.winding a b j) (σb t)) =
          Complex.exp ((2 * Lb t : ℝ) * Complex.I)) ∧
      Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π ∧
      Lc π - Lb π + my * π ∈ Ioo 0 π ∧
      Lc (π / 2) - La (π / 2) + ((mx + my : ℤ) : ℝ) * π ∈ Ioo 0 π := by
  have hG := F.isBand j
  have hpos : Isotopy.IsPositiveAt (F.band j) 0 := by
    have h := F.band_pos j (0, 0) (by simp)
    have hd := ((hG.contMDiff (0, 0)).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
    rw [hd] at h
    exact h
  have hπ := Real.pi_pos
  -- the rectangle
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hΨ.continuousOn).isBounded.subset_closedBall 0
  set R := max M 0
  set P : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-(1 / 2)) (1 / 2)
  set K : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(3 / 4)) (3 / 4)
  have hR : 0 ≤ R := le_max_right _ _
  have hKi : interior K = Ioo (-(R + 1)) (R + 1) ×ˢ Ioo (-(3 / 4)) (3 / 4) := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hPK : P ⊆ interior K := fun p hp => by
    rw [hKi]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hK1 : ∀ p ∈ interior K, |p.2| < 1 := fun p hp => by
    rw [hKi] at hp
    exact abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hΨP : MapsTo Ψ (closedBall 0 1) P := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 (hM (mem_image_of_mem Ψ hz))
    have h2 := F.abs_snd_le_half_of_mem_diagTriangle hσ hk (hΨ.bijOn.mapsTo hz)
    exact ⟨abs_le.1 ((norm_fst_le (Ψ z)).trans (h1.trans (le_max_left M 0))), abs_le.1 h2⟩
  obtain ⟨h, O, χ, ζ, hχ, hζd, hζ⟩ := hG.exists_immersedChart
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(0, 0), hPK ⟨⟨by linarith, hR⟩, by norm_num, by norm_num⟩⟩
    (fun p (hp : p ∈ K) => mem_bandStrip.2
      (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
  obtain ⟨U, ρ, hU, hρc, hρ, hturn⟩ := Isotopy.exists_frame_of_contDiffOn isOpen_interior hPK
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hζd
    fun p hp => hG.signedArea_fderiv_immersedCoord_pos hpos hχ isOpen_interior hζ hζd.continuousOn
      (hPK hp) (hK1 p (hPK hp))
  set p : ℝ → ℝ × ℝ := fun t => Ψ (Complex.exp (t * Complex.I))
  have hcb : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hpP : ∀ t, p t ∈ P := fun t => hΨP (hcb t)
  have hpc : Continuous p := hΨ.continuousOn.comp_continuous (by fun_prop) hcb
  have hre : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f P → Continuous fun t => f (p t) :=
    fun hf => hf.comp_continuous hpc hpP
  have hρp : Continuous fun t => ρ (p t) := hρc.comp_continuous hpc hpP
  have harg : ∀ {f : ℝ → ℂ} {s : Set ℝ}, ContinuousOn f s → (∀ t ∈ s, f t ∈ Complex.slitPlane) →
      ContinuousOn (fun t => (f t).arg) s := fun hf hs t ht =>
    (Complex.continuousAt_arg (hs t ht)).comp_continuousWithinAt (hf t ht)
  -- the direction of a curve in the chart from its velocity in the band
  have hdir : ∀ {c : Circle → S}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => c (Circle.exp θ)) →
      ∀ {s : Circle} {r t : ℝ}, r ≠ 0 → c s = F.band j (p t) → ∀ {v : ℝ × ℝ}, v ≠ 0 →
      velocity c s = r * bandDeriv (F.band j) (p t) v →
      turn (chartVelocity (χ (ζ (p t))) c s) =
        Complex.exp ((2 * (U (p t) + ((v.1 : ℂ) + v.2 * ρ (p t)).arg) : ℝ) * Complex.I) :=
    fun {c} hc {s r t} hr hs {v} hv hvel => (hG.turn_chartVelocity_immersed hχ isOpen_interior hζ hζd.continuousOn
      (hPK (hpP _)) hc hs hr hvel).trans (hturn _ (hpP _) _ hv)
  -- the radius
  set σa : ℝ → Circle := fun t => invFun (F.lower i) (F.band j (p t))
  have hα := F.isCurveFamily_lower
  have ha : ∀ t ∈ Icc (-(π / 2)) (π / 2), F.lower i (σa t) = F.band j (p t) ∧
      turn (chartVelocity (χ (ζ (p t))) (F.lower i) (σa t)) =
        Complex.exp ((2 * (U (p t) + (ρ (p t)).arg) : ℝ) * Complex.I) := by
    intro t ht
    have hl : (p t).1 = F.diagLevel σ k j :=
      hΨ.mem_a _ (Complex.norm_exp_ofReal_mul_I t) (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonneg_of_mem_Icc ht)
    have hp1 := hK1 _ (hPK (hpP t))
    have hmem : F.band j (p t) ∈ range (F.lower i) :=
      ((F.isRadial j).mem_iff i _ hp1).2 (hl ▸ hi)
    have hs : F.lower i (σa t) = F.band j (p t) := invFun_eq hmem
    obtain ⟨v, hv, hvel⟩ := (F.isRadial j).exists_velocity_eq hG hα.velocity_ne_zero hp1 hs
    refine ⟨hs, ?_⟩
    have h := hdir (hα.contMDiff i) hv hs (v := (0, 1)) (by simp) (by
      rw [hvel, ← Complex.real_smul, ← map_smul]
      simp)
    simpa using h
  -- the core
  set σc : ℝ → Circle := fun t => Circle.exp (p t).1
  have hc : ∀ t ∈ Icc (π / 2) π, F.core j (σc t) = F.band j (p t) ∧
      turn (chartVelocity (χ (ζ (p t))) (F.core j) (σc t)) =
        Complex.exp ((2 * U (p t) : ℝ) * Complex.I) := by
    intro t ht
    have hl : (p t).2 = 0 :=
      hΨ.mem_c _ (Complex.norm_exp_ofReal_mul_I t)
        (by
          rw [Complex.exp_ofReal_mul_I_re]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
        (by
          rw [Complex.exp_ofReal_mul_I_im]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    have he : ((p t).1, (0 : ℝ)) = p t := Prod.ext rfl hl.symm
    have hs : F.core j (σc t) = F.band j (p t) := by rw [F.core_exp, he]
    refine ⟨hs, ?_⟩
    have hcm := F.isCurveFamily_core.contMDiff j
    have h := hdir hcm one_ne_zero hs (v := (1, 0)) (by simp) (by
      rw [hG.velocity_eq hcm ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℝ)))
        (Eventually.of_forall fun s => F.core_exp j s)]
      simp only [he, Complex.ofReal_one, one_mul])
    simpa using h
  -- the winding family: the direction and its shifts at the two vertices
  have hbm := (F.isCurveFamily_winding a b).contMDiff j
  have hedge : ∀ t ∈ Icc π (3 * π / 2), p t ∈ F.windingEdge a b j := fun t ht =>
    hΨ.mem_b _ (Complex.norm_exp_ofReal_mul_I t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by
        rw [Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
  have hx : ∀ t : ℝ, Complex.exp (t * Complex.I) = -Complex.I →
      p t = (F.diagLevel σ k j, F.diagHeight a b σ k j) := fun t ht => by
    simp only [p, ht, hΨ.apply_x]
  have e1 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e2 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul]
  set x : ℝ × ℝ := (F.diagLevel σ k j, F.diagHeight a b σ k j)
  have hxP : x ∈ P := hx _ e1 ▸ hpP _
  set y : ℝ × ℝ := (F.coreVertex a b j, 0)
  have hy : p π = y := by
    simp only [p, Complex.exp_pi_mul_I, hΨ.apply_y, y]
  have hyP : y ∈ P := hy ▸ hpP _
  obtain ⟨σb, Ab, mx, my, hsum, hAc, hAb, hAx, hAy⟩ : ∃ (σb : ℝ → Circle) (Ab : ℝ × ℝ → ℝ)
      (mx my : ℤ), mx + my = 1 ∧ ContinuousOn (fun t => Ab (p t)) (Icc π (3 * π / 2)) ∧
      (∀ t ∈ Icc π (3 * π / 2), F.winding a b j (σb t) = F.band j (p t) ∧
        turn (chartVelocity (χ (ζ (p t))) (F.winding a b j) (σb t)) =
          Complex.exp ((2 * (U (p t) + Ab (p t)) : ℝ) * Complex.I)) ∧
      Ab x - (ρ x).arg + mx * π ∈ Ioo 0 π ∧ -Ab y + my * π ∈ Ioo 0 π := by
    rcases eq_or_ne j F.μ with rfl | hj
    · -- the curve cuts across
      set C := F.windingLevel a b
      have hCd : ∀ s, HasDerivAt C (deriv C s) s := fun s =>
        (F.differentiable_windingLevel a b s).hasDerivAt
      have hC' : Continuous (deriv C) :=
        ((contDiff_const.add
          (contDiff_const.mul (contDiff_windingTurns (1 / 2) (1 / 4) a b)).neg).of_le (by simp) :
            ContDiff ℝ 1 C).continuous_deriv le_rfl
      set A : ℝ × ℝ → ℂ := fun q => ((deriv C q.2 : ℝ) : ℂ) + ρ q
      have hAim : ∀ q ∈ P, 0 < (A q).im := fun q hq => by simpa [A] using hρ q hq
      refine ⟨fun t => Circle.exp (p t).2, fun q => (A q).arg, 0, 1, by norm_num,
        harg (((Complex.continuous_ofReal.comp (hC'.comp (continuous_snd.comp hpc))).add
          hρp).continuousOn) (fun t _ => Complex.mem_slitPlane_iff.2
            (Or.inr (hAim _ (hpP t)).ne')), fun t ht => ?_, ?_, ?_⟩
      · have he := hedge t ht
        rw [windingEdge, if_pos rfl] at he
        change (p t).1 = C (p t).2 at he
        have he' : (C (p t).2, (p t).2) = p t := Prod.ext he.symm rfl
        have hq : ∀ᶠ s in 𝓝 (p t).2,
            F.winding a b F.μ (Circle.exp s) = F.band F.μ (C s, s) := by
          filter_upwards [(continuous_abs.continuousAt (x := (p t).2)).eventually
            (gt_mem_nhds (hK1 _ (hPK (hpP t))))] with s hs
          rw [winding_self, F.isRadius.windingCurve_exp hG a b hs]
          rfl
        have hs : F.winding a b F.μ (Circle.exp (p t).2) = F.band F.μ (p t) :=
          hq.self_of_nhds.trans (by rw [he'])
        refine ⟨hs, ?_⟩
        have h := hdir hbm one_ne_zero hs (v := (deriv C (p t).2, 1)) (by simp) (by
          rw [hG.velocity_eq hbm ((hCd _).prodMk (hasDerivAt_id _)) hq]
          simp only [id_eq, he', Complex.ofReal_one, one_mul])
        simpa [A] using h
      · obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
        have hd : deriv C x.2 < 0 := by
          simp only [x, diagHeight, if_pos]
          exact (F.windingLevel_eq_iff a b hL).2.2
        have h1 := arg_mem_Ioo_of_im_pos (hAim x hxP)
        have h2 := arg_mem_Ioo_of_im_pos (hρ x hxP)
        simp only [Int.cast_zero, zero_mul, add_zero]
        refine Isotopy.arg_sub_mem_of_cross ?_ (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
        simp only [A, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [hρ x hxP]
      · have h1 := arg_mem_Ioo_of_im_pos (hAim y hyP)
        simp only [Int.cast_one, one_mul]
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · -- the curve runs along
      set A : ℝ × ℝ → ℂ := fun q => 1 + ((deriv translateHeight q.1 : ℝ) : ℂ) * ρ q
      have hgd : ∀ s, HasDerivAt translateHeight (deriv translateHeight s) s := fun s =>
        (translateHeight_spec.1.differentiable (by simp) s).hasDerivAt
      have hg' : Continuous (deriv translateHeight) :=
        (translateHeight_spec.1.of_le (by simp) : ContDiff ℝ 1 translateHeight).continuous_deriv
          le_rfl
      refine ⟨fun t => Circle.exp (p t).1, fun q => (A q).arg, 1, 0, by norm_num,
        harg ((continuous_const.add ((Complex.continuous_ofReal.comp
          (hg'.comp (continuous_fst.comp hpc))).mul hρp)).continuousOn)
          (fun t _ => Isotopy.one_add_mul_mem_slitPlane (hρ _ (hpP t)) _),
        fun t ht => ?_, ?_, ?_⟩
      · have he := hedge t ht
        rw [windingEdge, if_neg hj] at he
        have he' : ((p t).1, translateHeight (p t).1) = p t := Prod.ext rfl he.symm
        have hs : F.winding a b j (Circle.exp (p t).1) = F.band j (p t) := by
          rw [F.winding_exp a b hj, he']
        refine ⟨hs, ?_⟩
        have h := hdir hbm one_ne_zero hs (v := (1, deriv translateHeight (p t).1)) (by simp) (by
          rw [hG.velocity_eq hbm ((hasDerivAt_id _).prodMk (hgd _))
            (Eventually.of_forall fun s => F.winding_exp a b hj s)]
          simp only [he', Complex.ofReal_one, one_mul])
        simpa [A] using h
      · have h := Isotopy.arg_sub_arg_mem_vertical (hρ x hxP) (m := 0)
          (m' := deriv translateHeight x.1) (by simp)
        simp only [Complex.ofReal_zero, zero_add] at h
        simp only [A, Int.cast_one, one_mul]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · have hd : deriv translateHeight y.1 < 0 := by
          simp only [y, coreVertex, if_neg hj]
          rw [show deriv translateHeight π = Real.cos π / 4 from
            ((Real.hasDerivAt_sin π).div_const 4).deriv, Real.cos_pi]
          norm_num
        have h := Isotopy.arg_sub_arg_mem (hρ y hyP) hd
        simpa [A] using h
  refine ⟨h, O, χ, fun z => ζ (Ψ z), σa, σb, σc, fun t => U (p t) + (ρ (p t)).arg,
    fun t => U (p t) + Ab (p t), fun t => U (p t), mx, my, hχ,
    hζd.continuousOn.comp hΨ.continuousOn (hΨP.mono_right hPK),
    fun z hz => (hζ _ (hPK (hΨP hz))).1, fun z hz => (hζ _ (hPK (hΨP hz))).2,
    ((hre hU).continuousOn.add (harg hρp.continuousOn fun t _ =>
      Complex.mem_slitPlane_iff.2 (Or.inr (hρ _ (hpP t)).ne'))),
    (hre hU).continuousOn, (hre hU).continuousOn.add hAc, ha, hc, hAb, ?_, ?_, ?_⟩
  · show U (p (3 * π / 2)) + Ab (p (3 * π / 2)) - (U (p (-(π / 2))) + (ρ (p (-(π / 2)))).arg) +
      mx * π ∈ _
    rw [hx _ e1, hx _ e2, add_sub_add_left_eq_sub]
    exact hAx
  · show U (p π) - (U (p π) + Ab (p π)) + my * π ∈ _
    rw [hy, sub_add_cancel_left]
    exact hAy
  · show U (p (π / 2)) - (U (p (π / 2)) + (ρ (p (π / 2))).arg) + ((mx + my : ℤ) : ℝ) * π ∈ _
    have h1 := arg_mem_Ioo_of_im_pos (hρ _ (hpP (π / 2)))
    rw [sub_add_cancel_left, hsum, Int.cast_one, one_mul]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

end WindingFrame

end FloerAnalysis.Surgery
