/-
A function of the surface that winds once along the second of two crossing circles and is one on
the first.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction.Basic
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Angle functions of a cross

Two smoothly embedded circles `a`, `b` of a compact Riemann surface meet at one point only, and
cross there.  There is a smooth complex function of the surface which is `1` on `a`, is the
parameter, turned to be `1` at the crossing, on `b`, and whose imaginary part increases across
`a` towards the side to which `b` goes.  Such functions are glued by a partition of unity from
straightening charts: on `a` all local ones have the value `1`, so the derivatives of the
partition cancel there.

## Main results

* `FloerAnalysis.Stab.exists_crossFunction`: the function.
-/

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

/-- An endomorphism of the plane multiplies the area spanned by two vectors by its
determinant. -/
theorem im_conj_map_mul_map (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    (conj (L u) * L v).im = L.det * (conj u * v).im := by
  have h : L = reCLM.smulRight (L 1) + imCLM.smulRight (L I) := by
    ext x
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul]
    simp
  rw [h, det_reCLM_smulRight_add]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply, add_im,
    mul_im, conj_re, conj_im, add_re, smul_re, smul_im, smul_eq_mul]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A straightening chart in which an embedded circle is the real axis, run at speed `r`, turns
the left of the circle upwards. -/
theorem IsStraightening.im_mfderiv_pos {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsStraightening ⊤ p Ψ) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hinj : Injective c)
    {θ r : ℝ} (hr : 0 < r) (haxis : ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u)))
    {s : Circle} (hs : c s ∈ Ψ.source) (h0 : (Ψ (c s)).im = 0) :
    0 < ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (c s) : ℂ →L[ℝ] ℂ) (I * velocity c s)).im := by
  have hn : ‖Ψ (c s)‖ < 1 := mem_ball_zero_iff.1 (h.target_eq ▸ Ψ.map_source hs)
  set u₀ := (Ψ (c s)).re with hu₀
  have hu : |u₀| < 1 := (Complex.abs_re_le_norm _).trans_lt hn
  have hsu : s = Circle.exp (θ + r * u₀) := hinj (by
    rw [← haxis u₀ hu, show (u₀ : ℂ) = Ψ (c s) from Complex.ext rfl (by simp [h0]), Ψ.left_inv hs])
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (c s) with hM
  set g : ℝ → S := fun u => c (Circle.exp (θ + r * u)) with hg
  have hgd : HasDerivAt (chartAt ℂ (c s) ∘ g) ((r : ℂ) * velocity c s) u₀ := by
    have h1 : HasDerivAt (fun u : ℝ => θ + r * u) r u₀ := by
      simpa using ((hasDerivAt_id u₀).const_mul r).const_add θ
    have h2 := (hasDerivAt_velocity hc (θ + r * u₀)).scomp u₀ h1
    rw [← hsu, Complex.real_smul] at h2
    exact h2
  have hgs : g u₀ = c s := by rw [hg, hsu]
  have hev : Ψ ∘ g =ᶠ[𝓝 u₀] fun u : ℝ => (u : ℂ) := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)] with u hu'
    have hmem : (u : ℂ) ∈ Ψ.target := by
      rw [h.target_eq, mem_ball_zero_iff, Complex.norm_real]
      exact hu'
    simp only [hg, comp_apply, ← haxis u hu', Ψ.right_inv hmem]
  have hgc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g u₀ :=
    (hc.mdifferentiableAt one_ne_zero).comp u₀
      ((hasDerivAt_id u₀).const_mul r |>.const_add θ |>.differentiableAt.mdifferentiableAt)
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (g u₀) := by
    rw [hgs]
    exact (h.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply u₀ hΨd hgc (1 : ℝ)
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hgc.mfderiv] at hchain
  have hl : fderiv ℝ (fun u : ℝ => (u : ℂ)) u₀ 1 = 1 := by
    show fderiv ℝ Complex.ofRealCLM u₀ 1 = 1
    rw [ContinuousLinearMap.fderiv]
    simp
  have hr' : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) u₀ g) (range 𝓘(ℝ, ℝ))
      (extChartAt 𝓘(ℝ, ℝ) u₀ u₀) (1 : ℝ) = (r : ℂ) * velocity c s := by
    simp only [writtenInExtChartAt, hgs, mfld_simps, fderivWithin_univ]
    rw [show g ∘ (chartAt ℝ u₀).symm = g from rfl, show chartAt ℝ u₀ u₀ = u₀ from rfl,
      hgd.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  have hM1 : M ((r : ℂ) * velocity c s) = 1 := by
    rw [hM, ← hgs, ← hr']
    exact hchain.symm.trans hl
  have hMv : M (velocity c s) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.real_smul, map_smul, Complex.real_smul] at hM1
    rw [Complex.ofReal_inv]
    exact (eq_inv_of_mul_eq_one_right hM1)
  have hv : velocity c s ≠ 0 := fun hv0 => by simp [hv0] at hM1
  have harea := im_conj_map_mul_map M (velocity c s) (I * velocity c s)
  rw [hMv, show conj (velocity c s) * (I * velocity c s) =
      (Complex.normSq (velocity c s) : ℂ) * I by
      rw [Complex.normSq_eq_conj_mul_self]; ring] at harea
  simp only [Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero] at harea
  exact pos_of_mul_pos_right (harea ▸ mul_pos (h.det_mfderiv_pos hs) (Complex.normSq_pos.2 hv))
    (inv_pos.2 hr).le

namespace Stab

/-- **An angle function of a cross.**  Two smoothly embedded circles meet at the point
`a sa = b tb` alone and cross there.  Some smooth function is one on `a`, is `t / tb` at `b t`,
and its imaginary part changes across `a`, to the left, with the sign of the crossing. -/
theorem exists_crossFunction [CompactSpace S] {a b : Circle → S}
    (ha : IsCurveFamily fun _ : Fin 1 => a) (hb : IsCurveFamily fun _ : Fin 1 => b)
    (has : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ))
    (hbs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b (Circle.exp θ))
    {sa tb : Circle} (hc : a sa = b tb) (hone : range a ∩ range b = {a sa}) {k : ℝ}
    (hk : 0 < k * (conj (velocity a sa) * velocity b tb).im) :
    ∃ F : S → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ∧ (∀ s, F (a s) = 1) ∧
      (∀ t, F (b t) = ((t / tb : Circle) : ℂ)) ∧
      ∀ s, 0 < k * ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (a s) : ℂ →L[ℝ] ℂ)
        (I * velocity a s)).im := by
  have hac : Continuous a := ha.continuous 0
  have hbc : Continuous b := hb.continuous 0
  have hainj : Injective a := ha.injective 0
  have hbinj : Injective b := hb.injective 0
  have hA : IsClosed (range a) := (isCompact_range hac).isClosed
  have hB : IsClosed (range b) := (isCompact_range hbc).isClosed
  have hcross : CurveFamily.Crosses (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := by
    intro _ _ s t hst
    have h : a s ∈ range a ∩ range b := ⟨mem_range_self s, t, hst.symm⟩
    rw [hone, mem_singleton_iff] at h
    rw [hainj h, hbinj ((hst.symm.trans h).trans hc)]
    exact fun h0 => by simp [h0] at hk
  -- the local functions
  have hloc : ∀ p : S, ∃ (U : Set S) (G : S → ℂ), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G U ∧
      (∀ s, a s ∈ U → G (a s) = 0 ∧
        0 < k * ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (a s) : ℂ →L[ℝ] ℂ) (I * velocity a s)).im) ∧
      ∀ t, b t ∈ U → G (b t) = ((t / tb : Circle) : ℂ) - 1 := by
    intro p
    by_cases hpa : p ∈ range a <;> by_cases hpb : p ∈ range b
    · -- the crossing
      have hp : p = a sa := by
        have : p ∈ range a ∩ range b := ⟨hpa, hpb⟩
        rwa [hone] at this
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective sa
      obtain ⟨φ, hφ⟩ := Circle.exp_surjective tb
      obtain ⟨r, σ, Ψ, hr, -, hσ, hσκ, hΨ, -, haxa, haxb, haxis⟩ :=
        exists_straightening_crossing (n := ⊤) (by simp) ha hb hcross (fun _ => has) (fun _ => hbs)
          (i := 0) (j := 0) (θ := θ) (φ := φ) (by rw [hθ, hφ]; exact hc) (U := univ) univ_mem
      rw [hθ] at hΨ
      rw [hθ, hφ] at hσκ
      have hkσ : 0 < k * σ := by
        have h2 : 0 < (k * σ) * (conj (velocity a sa) * velocity b tb).im ^ 2 :=
          (mul_pos hk hσκ).trans_eq (by ring)
        exact pos_of_mul_pos_left h2 (sq_nonneg _)
      refine ⟨Ψ.source, fun x => Complex.exp (((σ * (Ψ x).im : ℝ) : ℂ) * I) - 1,
        Ψ.open_source, hp ▸ hΨ.mem_source, ?_, fun s hs => ?_, fun t ht => ?_⟩
      · have hh : ContDiff ℝ ∞ fun z : ℂ => Complex.exp (((σ * z.im : ℝ) : ℂ) * I) - 1 :=
          (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul
            contDiff_const).cexp).sub contDiff_const
        exact hh.contMDiff.comp_contMDiffOn hΨ.contMDiffOn
      · have h0 : (Ψ (a s)).im = 0 := ((haxis _ hs).1).1 (mem_iUnion.2 ⟨0, s, rfl⟩)
        refine ⟨by simp [h0], ?_⟩
        have hd : HasFDerivAt (fun z : ℂ => Complex.exp (((σ * z.im : ℝ) : ℂ) * I) - 1)
            ((σ • imCLM).smulRight I) (Ψ (a s)) := by
          have h1 : HasFDerivAt (fun z : ℂ => σ * z.im) (σ • imCLM) (Ψ (a s)) :=
            imCLM.hasFDerivAt.const_mul σ
          have h2 := (((Complex.ofRealCLM.hasFDerivAt.comp _ h1).mul_const I).cexp).sub_const 1
          refine h2.congr_fderiv ?_
          ext z
          simp [h0, mul_comm]
        have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (a s) :=
          (hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
        have hpos := hΨ.im_mfderiv_pos (ha.contMDiff 0) hainj hr haxa hs h0
        rw [show (fun x => Complex.exp (((σ * (Ψ x).im : ℝ) : ℂ) * I) - 1) =
          (fun z : ℂ => Complex.exp (((σ * z.im : ℝ) : ℂ) * I) - 1) ∘ Ψ from rfl,
          (hd.hasMFDerivAt.comp (a s) hΨd.hasMFDerivAt).mfderiv]
        show 0 < k * ((σ • imCLM).smulRight I
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (a s) : ℂ →L[ℝ] ℂ) (I * velocity a s))).im
        have key : ∀ z : ℂ, k * σ * z.im = k * ((σ • imCLM).smulRight I z).im :=
          fun z => by simp; ring
        exact (mul_pos hkσ hpos).trans_eq (key _)
      · have h0 : (Ψ (b t)).re = 0 := ((haxis _ ht).2).1 (mem_iUnion.2 ⟨0, t, rfl⟩)
        set v := (Ψ (b t)).im
        have hv : |v| < 1 := (Complex.abs_im_le_norm _).trans_lt
          (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source ht))
        have ht' : t = Circle.exp (φ + σ * v) := hbinj (by
          rw [← haxb v hv, show (v : ℂ) * I = Ψ (b t) from Complex.ext (by simp [h0]) (by simp [v]),
            Ψ.left_inv ht])
        have : t / tb = Circle.exp (σ * v) := by
          rw [ht', ← hφ, Circle.exp_add, mul_div_cancel_left]
        simp only [this, Circle.coe_exp, v]
    · -- on the first circle only
      obtain ⟨s₀, rfl⟩ := hpa
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s₀
      obtain ⟨r, Ψ, hr, -, hΨ, hsub, haxa, haxis⟩ := exists_straightening_arc (n := ⊤) (by simp)
        ha (fun _ => has) 0 θ (hB.isOpen_compl.mem_nhds hpb)
      refine ⟨Ψ.source, fun x => ((k * (Ψ x).im : ℝ) : ℂ) * I, Ψ.open_source, hΨ.mem_source,
        ?_, fun s hs => ?_, fun t ht => absurd (mem_range_self t) (hsub ht)⟩
      · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul
          contDiff_const).contMDiff.comp_contMDiffOn hΨ.contMDiffOn
      · have h0 : (Ψ (a s)).im = 0 := (haxis _ hs).1 (mem_iUnion.2 ⟨0, s, rfl⟩)
        refine ⟨by simp [h0], ?_⟩
        have hd : HasFDerivAt (fun z : ℂ => ((k * z.im : ℝ) : ℂ) * I)
            ((k • imCLM).smulRight I) (Ψ (a s)) := by
          refine ((Complex.ofRealCLM.hasFDerivAt.comp _
            (imCLM.hasFDerivAt.const_mul k)).mul_const I).congr_fderiv ?_
          ext z
          simp [mul_comm]
        have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (a s) :=
          (hΨ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
        have hpos := hΨ.im_mfderiv_pos (ha.contMDiff 0) hainj hr haxa hs h0
        have hk0 : k ≠ 0 := fun h => by simp [h] at hk
        rw [show (fun x => ((k * (Ψ x).im : ℝ) : ℂ) * I) =
          (fun z : ℂ => ((k * z.im : ℝ) : ℂ) * I) ∘ Ψ from rfl,
          (hd.hasMFDerivAt.comp (a s) hΨd.hasMFDerivAt).mfderiv]
        show 0 < k * ((k • imCLM).smulRight I
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (a s) : ℂ →L[ℝ] ℂ) (I * velocity a s))).im
        have key : ∀ z : ℂ, k * k * z.im = k * ((k • imCLM).smulRight I z).im :=
          fun z => by simp; ring
        exact (mul_pos (mul_self_pos.2 hk0) hpos).trans_eq (key _)
    · -- on the second circle only
      obtain ⟨t₀, rfl⟩ := hpb
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective t₀
      obtain ⟨φ, hφ⟩ := Circle.exp_surjective tb
      obtain ⟨r, Ψ, hr, -, hΨ, hsub, haxb, haxis⟩ := exists_straightening_arc (n := ⊤) (by simp)
        hb (fun _ => hbs) 0 θ (hA.isOpen_compl.mem_nhds hpa)
      refine ⟨Ψ.source, fun x => Complex.exp (((θ - φ + r * (Ψ x).re : ℝ) : ℂ) * I) - 1,
        Ψ.open_source, hΨ.mem_source, ?_, fun s hs => absurd (mem_range_self s) (hsub hs),
        fun t ht => ?_⟩
      · exact ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
          (contDiff_const.mul Complex.reCLM.contDiff))).mul contDiff_const).cexp).sub
            contDiff_const).contMDiff.comp_contMDiffOn hΨ.contMDiffOn
      · have h0 : (Ψ (b t)).im = 0 := (haxis _ ht).1 (mem_iUnion.2 ⟨0, t, rfl⟩)
        set u := (Ψ (b t)).re
        have hu : |u| < 1 := (Complex.abs_re_le_norm _).trans_lt
          (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source ht))
        have ht' : t = Circle.exp (θ + r * u) := hbinj (by
          rw [← haxb u hu, show (u : ℂ) = Ψ (b t) from Complex.ext rfl (by simp [h0]),
            Ψ.left_inv ht])
        have : t / tb = Circle.exp (θ - φ + r * u) := by
          rw [ht', ← hφ, ← Circle.exp_sub]
          congr 1
          ring
        simp only [this, Circle.coe_exp, u]
    · exact ⟨(range a)ᶜ ∩ (range b)ᶜ, fun _ => 0, hA.isOpen_compl.inter hB.isOpen_compl,
        ⟨hpa, hpb⟩, contMDiffOn_const, fun s hs => absurd (mem_range_self s) hs.1,
        fun t ht => absurd (mem_range_self t) ht.2⟩
  -- the partition of unity
  choose U G hUo hpU hG hGa hGb using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ U hUo
    fun x _ => mem_iUnion.2 ⟨x, hpU x⟩
  refine ⟨fun x => 1 + ∑ᶠ i, ρ i x • G i x,
    contMDiff_const.add (hρ.contMDiff_finsum_smul hUo hG), fun s => ?_, fun t => ?_, fun s => ?_⟩
  · dsimp only
    rw [← ρ.sum_finsupport_smul_eq_finsum, Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [(hGa i s (hρ i (subset_tsupport _ ((ρ.mem_finsupport _).1 hi)))).1, smul_zero]
  · dsimp only
    rw [← ρ.sum_finsupport_smul_eq_finsum, Finset.sum_congr rfl (g := fun i =>
      ρ i (b t) • (((t / tb : Circle) : ℂ) - 1)) fun i hi => by
        rw [hGb i t (hρ i (subset_tsupport _ ((ρ.mem_finsupport _).1 hi)))],
      ← Finset.sum_smul, ρ.sum_finsupport _ (mem_univ _), one_smul, add_sub_cancel]
  · set x := a s with hx
    set φ := chartAt ℂ x with hφ
    set T := ρ.fintsupport x
    have hTU : ∀ i ∈ T, x ∈ U i := fun i hi => hρ i ((ρ.mem_fintsupport_iff x i).1 hi)
    have hρd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (ρ i) x := fun i =>
      (ρ i).contMDiff.mdifferentiable (by simp) x
    have hGd : ∀ i ∈ T, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G i) x := fun i hi =>
      ((hG i).contMDiffAt ((hUo i).mem_nhds (hTU i hi))).mdifferentiableAt (by simp)
    set L : S → ℂ →L[ℝ] ℂ := fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G i) x with hL
    have hd : HasFDerivAt ((fun y => 1 + ∑ᶠ i, ρ i y • G i y) ∘ φ.symm)
        (∑ i ∈ T, ρ i x • L i) (φ x) := by
      have hsum : HasFDerivAt (fun z => 1 + ∑ i ∈ T, ρ i (φ.symm z) • G i (φ.symm z))
          (∑ i ∈ T, ρ i x • L i) (φ x) := by
        refine (HasFDerivAt.fun_sum fun i hi => ?_).const_add 1
        have h1 := (hasFDerivAt_comp_chartAt_symm (hρd i)).smul
          (hasFDerivAt_comp_chartAt_symm (hGd i hi))
        refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
        ext v
        simp [L, φ, φ.left_inv (mem_chart_source ℂ x),
          show G i x = 0 from (hGa i s (hTU i hi)).1]
        exact smul_zero (M := ℝ) (A := ℂ) _
      refine hsum.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ z in 𝓝 (φ x), ρ.finsupport (φ.symm z) ⊆ T := by
        refine (φ.continuousAt_symm (mem_chart_target ℂ x)).eventually
          (?_ : ∀ᶠ y in 𝓝 (φ.symm (φ x)), ρ.finsupport y ⊆ T)
        rw [φ.left_inv (mem_chart_source ℂ x)]
        exact ρ.eventually_finsupport_subset x
      filter_upwards [hev] with z hz
      simp only [comp_apply]
      rw [← ρ.sum_finsupport_smul_eq_finsum, Finset.sum_subset hz]
      intro i _ hi
      rw [show ρ i (φ.symm z) = 0 by simpa using mt (ρ.mem_finsupport _).2 hi, zero_smul]
    have hFs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => 1 + ∑ᶠ i, ρ i y • G i y) :=
      contMDiff_const.add (hρ.contMDiff_finsum_smul hUo hG)
    have hF := hFs.mdifferentiable (by simp) x
    have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => 1 + ∑ᶠ i, ρ i y • G i y) x : ℂ →L[ℝ] ℂ) =
        ∑ i ∈ T, ρ i x • L i :=
      (hd.unique (hasFDerivAt_comp_chartAt_symm hF)).symm
    rw [e]
    show 0 < k * ((∑ i ∈ T, ρ i x • L i) (I * velocity a s : ℂ)).im
    rw [sum_apply, Complex.im_sum, Finset.mul_sum]
    obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (mem_univ x)
    refine Finset.sum_pos' (fun i hi => ?_) ⟨j, ρ.finsupport_subset_fintsupport x
      ((ρ.mem_finsupport x).2 hj.ne'), ?_⟩
    · rw [smul_apply, Complex.smul_im, smul_eq_mul, mul_left_comm]
      exact mul_nonneg (ρ.nonneg i x) (hGa i s (hTU i hi)).2.le
    · rw [smul_apply, Complex.smul_im, smul_eq_mul, mul_left_comm]
      exact mul_pos hj (hGa j s (hρ j (subset_tsupport _ hj.ne'))).2

end Stab

end FloerAnalysis
