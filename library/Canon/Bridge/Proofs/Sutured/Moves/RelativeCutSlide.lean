/-
Cuts through given points, changed with compact support.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativePseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide

/-!
# Cuts through given points, relative to the boundary

On a manifold which need not be compact a cut is changed on a compact set so that near a point of
an orbit it crosses it becomes the level of the function through that point, however long the
orbit takes from the cut to the point.  For a relative field linear at the critical points the
orbits which miss a cut with standard end are finitely many, so the crossed points are dense.

## Main results

* `Sutured.Moves.exists_cut_eq_sub_nhds`: the changed cut.
* `Sutured.Moves.exists_dense_crossed`: the crossed points are dense for some field with the cut.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Sutured.Moves

open Canon Canon.IsFlowCut EndFlow

section Model

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [T2Space P] {X : P → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → P → P}
  {f h k : P → ℝ} {p : P}

/-- Near a point which is not critical the difference with the value there is a cut, on any
manifold on which the function has finitely many critical points. -/
theorem exists_isFlowCut_eq_sub_of_finite (hX : IsPseudoGradient f X)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hC : {q | IsCriticalPoint (𝓡 3) f q}.Finite)
    (hφ : IsFlowOf φ X) (hp : ¬IsCriticalPoint (𝓡 3) f p) :
    ∃ k, IsFlowCut X k ∧ k =ᶠ[𝓝 p] fun x => f x - f p := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (c := p)).mem_iff.1
    (hC.isClosed.isOpen_compl.mem_nhds hp)
  have hZ : IsCompact (tsupport b) := b.hasCompactSupport
  have hcont : ∀ {u : P → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      Continuous fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) u x (X x) := fun hu =>
    continuous_differential_apply hX.contMDiff_field hu
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ tsupport b, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) -
      c * differential (𝓡 3) 𝓘(ℝ, ℝ) b x (X x) :=
    hZ.eventually_forall_of_forall_eventually fun x hx =>
      ((((hcont hf).comp continuous_snd).sub (continuous_fst.mul
        ((hcont b.contMDiff).comp continuous_snd))).tendsto ((0 : ℝ), x)).eventually
        (eventually_gt_nhds (by simpa using hX.pos x (hb hx)))
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ q ∈ {q | IsCriticalPoint (𝓡 3) f q}, f q - f p + c ≠ 0 :=
    (eventually_all_finite hC).2 fun q _ => by
      rcases eq_or_ne (f q - f p) 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
        rw [h0, zero_add]; exact hc.ne'
      · exact ((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          |>.eventually (eventually_ne_nhds (by simpa using h0))
  obtain ⟨c, hc1, hc2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f x - f p + c * (1 - b x) :=
    (hf.sub contMDiff_const).add (contMDiff_const.mul (contMDiff_const.sub b.contMDiff))
  refine ⟨_, ⟨hsm, fun x hx => ?_⟩, ?_⟩
  · have d1 := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0
    have d2 := hφ.hasDerivAt_comp (b.contMDiff.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at d1 d2
    rw [hφ.differential_eq_of_hasDerivAt hsm
      ((d1.sub_const (f p)).fun_add ((d2.const_sub 1).const_mul c))]
    by_cases hxZ : x ∈ tsupport b
    · linarith [hc1 x hxZ]
    · have hb0 : (b : P → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.1 hxZ
      have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) b x (X x) = 0 := by
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) b x = differential (𝓡 3) 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) x
          from hb0.mfderiv_eq]
        simp [differential, mfderiv_const]
        rfl
      rw [hd, neg_zero, mul_zero, add_zero]
      exact hX.pos x fun hcr => hc2 x hcr (by simpa [hb0.eq_of_nhds] using hx)
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hy]

/-- A cut is changed along the orbits near one it crosses, on a compact set, so as to have near a
given point of that orbit the signs of another cut through the point. -/
theorem exists_retimed_of_mem_crossed (hh : IsFlowCut X h) (hk : IsFlowCut X k)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) P))
    (hφ : IsFlowOf φ X) (hp : p ∈ crossed φ h) (hp' : k p = 0) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → h' q = h q) ∧ (∀ᶠ y in cocompact P, h' y = h y) ∧
      ∀ᶠ x in 𝓝 p, (0 < h' x ↔ 0 < k x) ∧ (h' x = 0 ↔ k x = 0) := by
  set D := crossed φ h
  set T₀ := crossTime φ h
  set T₁ := crossTime φ k
  set t₀ := T₀ p
  set y₀ := φ (-t₀) p
  have hpE : p ∈ crossed φ k := ⟨0, by rwa [hφ.map_zero]⟩
  have hT₁ : T₁ p = 0 := (hk.eq_zero_iff hφ hpE).1 hp'
  obtain ⟨hyE, hT₁y⟩ := hk.crossTime_flow hφ hpE (-t₀)
  have hyD : y₀ ∈ D := (hh.crossTime_flow hφ hp (-t₀)).1
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := θ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((θ.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- how far the crossing is moved, and over which times the move is made
  set C₀ := |t₀| + 1
  have hC₀ : 0 < C₀ := by positivity
  set R := C₀ * B + C₀
  have hR : 0 < R := by positivity
  have hCR : C₀ ≤ R := le_add_of_nonneg_left (by positivity)
  have hN' : ∀ᶠ y in 𝓝 y₀, y ∈ D ∧ y ∈ crossed φ k ∧ |T₁ y| < C₀ := by
    have h2 := (hk.contMDiffAt_crossTime hφ hyE).2.continuousAt.abs
    filter_upwards [hDo.mem_nhds hyD, (hk.contMDiffAt_crossTime hφ hyE).1,
      h2.eventually (eventually_lt_nhds (show |T₁ y₀| < C₀ by
        rw [show T₁ y₀ = T₁ p + -t₀ from hT₁y, hT₁, zero_add, abs_neg]
        exact lt_add_one _))] with y a b c using ⟨a, b, c⟩
  obtain ⟨η, -, hη⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (c := y₀)).mem_iff.1 hN'
  set w : P → ℝ := fun y => η y * -T₁ y
  have hws : ∀ y ∈ tsupport w, y ∈ D ∧ y ∈ crossed φ k ∧ |T₁ y| < C₀ :=
    fun y hy => hη (tsupport_mul_subset_left hy)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := contMDiff_of_tsupport fun y hy =>
    η.contMDiff.contMDiffAt.mul (hk.contMDiffAt_crossTime hφ (hws y hy).2.1).2.neg
  have hwK : IsCompact (tsupport w) :=
    η.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_left)
  have hwb : ∀ y, |w y| ≤ C₀ := fun y => by
    by_cases hy : w y = 0
    · rw [hy, abs_zero]; exact hC₀.le
    · simp only [w, abs_mul, abs_neg, abs_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) η.le_one).trans
        (hws y (subset_tsupport _ hy)).2.2.le
  set foot : P → P := fun x => φ (-T₀ x) x
  classical
  set g : P → ℝ := fun x => if x ∈ D then w (foot x) * θ (T₀ x / R) else 0
  have hgD : ∀ x ∈ D, ∀ s, g (φ s x) = w (foot x) * θ ((T₀ x + s) / R) := fun x hx s => by
    have hc := hh.crossTime_flow hφ hx s
    simp only [g, D, hc.1, if_true, foot, T₀, hc.2]
    rw [← hφ.map_add, show -(crossTime φ h x + s) + s = -crossTime φ h x by ring]
  have hinv : ∀ x, x ∉ D → ∀ s, φ s x ∉ D := fun x hx s hs => hx <| by
    have := (hh.crossTime_flow hφ hs (-s)).1
    rwa [hφ.neg_apply] at this
  set K : Set P := (fun q : ℝ × P => φ q.1 q.2) '' (Icc (-(2 * R)) (2 * R) ×ˢ tsupport w)
  have hK : IsCompact K := (isCompact_Icc.prod hwK).image hφ.continuous
  have hKD : K ⊆ D := by
    rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    exact (hh.crossTime_flow hφ (hws y hy).1 s).1
  have hgK : ∀ x ∉ K, g x = 0 := fun x hx => by
    by_contra hne
    by_cases hxD : x ∈ D
    · simp only [g, hxD, if_true] at hne
      refine hx ⟨(T₀ x, foot x), ⟨?_, subset_tsupport _ (left_ne_zero_of_mul hne)⟩,
        hφ.apply_neg _ _⟩
      have h2 : T₀ x / R ∈ support (θ : ℝ → ℝ) := right_ne_zero_of_mul hne
      rw [θ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR,
        div_lt_iff₀ hR] at h2
      exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
    · simp [g, hxD] at hne
  have hθR : ContDiff ℝ ∞ fun t => θ (t / R) := θ.contDiff.comp (contDiff_id.div_const R)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hxD : x ∈ D
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (show g =ᶠ[𝓝 x] fun y => w (foot y) * θ (T₀ y / R) by
          filter_upwards [hDo.mem_nhds hxD] with y hy using if_pos hy)
      have hT := (hh.contMDiffAt_crossTime hφ hxD).2
      exact (hw.contMDiffAt.comp x (hφ.contMDiff.contMDiffAt.comp x
        (hT.neg.prodMk contMDiffAt_id))).mul (hθR.contMDiff.contMDiffAt.comp x hT)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hxD (hKD h')] with y hy
        using hgK y hy
  have hgd : ∀ x, ∃ d, HasDerivAt (fun s => g (φ s x)) d 0 ∧ d < 1 := fun x => by
    by_cases hxD : x ∈ D
    · refine ⟨w (foot x) * (deriv θ (T₀ x / R) * (1 / R)), ?_, ?_⟩
      · simp only [hgD x hxD]
        have h1 : HasDerivAt (θ : ℝ → ℝ) (deriv θ (T₀ x / R)) (T₀ x / R) :=
          ((θ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        exact (h1.comp_of_eq 0 (((hasDerivAt_id' (0 : ℝ)).const_add (T₀ x)).div_const R)
          (by simp)).const_mul _
      · refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul, abs_mul (deriv _ _), abs_of_pos (one_div_pos.2 hR)]
        calc |w (foot x)| * (|deriv θ (T₀ x / R)| * (1 / R)) ≤ C₀ * (B * (1 / R)) := by
              gcongr
              exacts [hwb _, hB _]
          _ < 1 := by rw [mul_one_div, mul_div, div_lt_one hR]; linarith
    · refine ⟨0, ?_, one_pos⟩
      rw [show (fun s => g (φ s x)) = fun _ => 0 from funext fun s => if_neg (hinv x hxD s)]
      exact hasDerivAt_const 0 0
  set h' : P → ℝ := fun x => h (φ (-g x) x)
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' :=
    hh.contMDiff.comp (hφ.contMDiff.comp (hg.neg.prodMk contMDiff_id))
  refine ⟨h', ⟨hh', fun x hx => ?_⟩, fun q hq => ?_,
    mem_cocompact.2 ⟨K, hK, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨d, hd, hd1⟩ := hgd x
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x (-g x)
    have h2 : HasDerivAt (fun s => -g (φ s x) + s) (-d + 1) 0 := hd.neg.add (hasDerivAt_id' 0)
    have h3 := h1.comp_of_eq (0 : ℝ) h2 (by simp [hφ.map_zero])
    have e : (fun s => h' (φ s x)) = (fun s => h (φ s x)) ∘ fun s => -g (φ s x) + s :=
      funext fun s => by simp only [h', comp_apply, hφ.map_add]
    rw [← e] at h3
    rw [hφ.differential_eq_of_hasDerivAt hh' h3]
    exact mul_pos (hh.pos _ hx) (by linarith)
  · show h (φ (-g q) q) = h q
    rw [hφ.eq_self_of_field_eq_zero hX hq]
  · show h (φ (-g y) y) = h y
    rw [hgK y hy, neg_zero, hφ.map_zero]
  · have hfoot : ContinuousAt foot p := ((hφ.contMDiff.contMDiffAt.comp p
      ((hh.contMDiffAt_crossTime hφ hp).2.neg.prodMk contMDiffAt_id))).continuousAt
    have hη1 : ∀ᶠ x in 𝓝 p, η (foot x) = 1 := hfoot.eventually η.eventuallyEq_one
    have hT : ∀ᶠ x in 𝓝 p, |T₀ x| < R := (hh.contMDiffAt_crossTime hφ hp).2.continuousAt.abs
      |>.eventually (eventually_lt_nhds (show |t₀| < R from (lt_add_one _).trans_le hCR))
    filter_upwards [hη1, hT, hDo.mem_nhds hp, (hk.contMDiffAt_crossTime hφ hpE).1]
      with x hx1 hx2 hxD hxE
    have hT₁x : T₁ (foot x) = T₁ x + -T₀ x := (hk.crossTime_flow hφ hxE _).2
    have hgx : g x = T₀ x - T₁ x := by
      simp only [g, hxD, if_true, w, hx1, hT₁x,
        θ.one_of_mem_closedBall (x := T₀ x / R) (by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR]
          exact (div_le_one hR).2 hx2.le)]
      ring
    obtain ⟨hy, hyT⟩ := hh.crossTime_flow hφ hxD (-g x)
    rw [hh.pos_iff hφ hy, hh.eq_zero_iff hφ hy, hk.pos_iff hφ hxE, hk.eq_zero_iff hφ hxE, hyT, hgx]
    simp [T₀, T₁]

/-- **A cut through a crossed point.** Some cut of the same field, equal to the given one at the
zeros and outside a compact set, is near a crossed point the function less its value there. -/
theorem exists_cut_eq_sub_nhds (hX : IsPseudoGradient f X) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hC : {q | IsCriticalPoint (𝓡 3) f q}.Finite) (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hp : p ∈ crossed φ h) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → h' q = h q) ∧ (∀ᶠ y in cocompact P, h' y = h y) ∧
      h' =ᶠ[𝓝 p] fun x => f x - f p := by
  have hpc : ¬IsCriticalPoint (𝓡 3) f p := fun hc => by
    obtain ⟨t, ht⟩ := hp
    rw [hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hX.eq_zero p hc)] at ht
    exact hh.ne_zero_of_field_eq_zero (hX.eq_zero p hc) ht
  obtain ⟨k, hk, hkf⟩ := exists_isFlowCut_eq_sub_of_finite hX hf hC hφ hpc
  obtain ⟨h₁, h1, hq1, he1, hev⟩ := exists_retimed_of_mem_crossed hh hk hX.contMDiff_field hφ hp
    (hkf.eq_of_nhds.trans (sub_self _))
  -- the two are blended near the point
  have hne : ∀ᶠ x in 𝓝 p, X x ≠ 0 :=
    mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds hpc) fun x hx h0 => hx (hX.eq_zero_iff.1 h0)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (c := p)).mem_iff.1
    (hev.and hne)
  set h' : P → ℝ := fun x => χ x * k x + (1 - χ x) * h₁ x
  have hout : ∀ x ∉ tsupport χ, h' =ᶠ[𝓝 x] h₁ := fun x hx => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [h', hy]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' := (χ.contMDiff.mul hk.contMDiff).add
    ((contMDiff_const.sub χ.contMDiff).mul h1.contMDiff)
  refine ⟨h', ⟨hsm, fun x hx => ?_⟩, fun q hq => ?_, ?_, ?_⟩
  · by_cases hxN : x ∈ tsupport χ
    · obtain ⟨⟨hsign, hzero⟩, -⟩ := hχ hxN
      have hc0 : 0 ≤ χ x := χ.nonneg
      have hc1 : χ x ≤ 1 := χ.le_one
      have hh0 : h₁ x = 0 := by
        rcases lt_trichotomy (h₁ x) 0 with hlt | he | hgt
        · have hkx : k x < 0 := lt_of_le_of_ne (not_lt.1 fun h' => (hsign.2 h').not_gt hlt)
            fun e => hlt.ne (hzero.2 e)
          rcases hc0.eq_or_lt with e | e
          · simp [h', ← e, hlt.ne] at hx
          · simp only [h'] at hx; nlinarith [mul_neg_of_pos_of_neg e hkx]
        · exact he
        · have hkx := hsign.1 hgt
          rcases hc0.eq_or_lt with e | e
          · simp [h', ← e, hgt.ne'] at hx
          · simp only [h'] at hx; nlinarith [mul_pos e hkx]
      have hk0 := hzero.1 hh0
      have d1 := hφ.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) x 0
      have d2 := hφ.hasDerivAt_comp (hk.contMDiff.mdifferentiable (by simp)) x 0
      have d3 := hφ.hasDerivAt_comp (h1.contMDiff.mdifferentiable (by simp)) x 0
      rw [hφ.map_zero] at d1 d2 d3
      rw [hφ.differential_eq_of_hasDerivAt hsm ((d1.fun_mul d2).fun_add
        ((d1.const_sub 1).fun_mul d3)), hφ.map_zero, hh0, hk0]
      simp only [mul_zero, zero_add]
      have p1 := h1.pos x hh0
      have p2 := hk.pos x hk0
      rcases hc0.eq_or_lt with e | e
      · simp [← e, p1]
      · nlinarith [mul_pos e p2, mul_nonneg (sub_nonneg.2 hc1) p1.le]
    · have he := hout x hxN
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) h' x = differential (𝓡 3) 𝓘(ℝ, ℝ) h₁ x from he.mfderiv_eq]
      exact h1.pos x (he.eq_of_nhds.symm.trans hx)
  · exact (hout q fun hqN => (hχ hqN).2 hq).eq_of_nhds.trans (hq1 q hq)
  · exact (he1.and (mem_cocompact.2 ⟨tsupport χ, χ.hasCompactSupport, Subset.rfl⟩)).mono
      fun y hy => (hout y hy.2).eq_of_nhds.trans hy.1
  · filter_upwards [χ.eventuallyEq_one, hkf] with y hy hy'
    simp [h', hy, hy']

end Model

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ} {h : P → ℝ} {Θ : Flow ℝ M}
  {φ : ℝ → P → P}

omit [T2Space P] in
/-- Along an orbit which leaves the compact sets forwards the given height is in the end
positive. -/
theorem IsRelField.eventually_pos_of_cocompact (hB : IsBoundaryPair ι v₀ g)
    (hf : IsRelFunction ι g f) (hv : IsRelField ι v₀ f v) (hF : IsPairFlow ι v Θ φ) {x : P}
    (hx : ¬IsCriticalPoint (𝓡 3) (f ∘ ι) x)
    (hlim : Tendsto (fun t => φ t x) atTop (cocompact P)) :
    ∀ᶠ t in atTop, 0 < g (ι (φ t x)) := by
  have := Ends.t2Space (f := f) hf.contMDiff.continuous
  obtain ⟨hloc, -⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  have hψ := hv.isLyapunovFlow hB hf hF
  have hj := isOpenEmbedding_mk hB hf
  obtain ⟨c, hc, hcl⟩ := hψ.exists_tendsto (Ends.mk f (ι x))
  have hcl' : Tendsto (fun t => Ends.mk f (ι (φ t x))) atTop (𝓝 c) :=
    hcl.congr fun t => by simp [hF.map_flow]
  have hxr : Ends.mk f (ι x) ∉ restEnds ι f := by
    rintro (h1 | ⟨y, hy, hyx⟩)
    · exact (hf.abs_lt x).ne h1
    · exact hx ((show y = x from hj.injective hyx) ▸ hy)
  have hlt := hψ.height_lt hxr hcl
  rw [Ends.height_mk] at hlt
  rcases hc with hc | ⟨y, -, rfl⟩
  · have hc1 : Ends.height c = 1 := ((abs_eq (zero_le_one (α := ℝ))).1 hc).resolve_right
      fun e => by linarith [(abs_lt.1 (hf.abs_lt x)).1]
    filter_upwards [((hψ.continuous_height.tendsto c).comp hcl').eventually
      (eventually_gt_nhds (show 0 < Ends.height c by rw [hc1]; exact one_pos)),
      hlim.eventually (eventually_cocompact_of_boundary hB.isInteriorModel hf.eventuallyEq)]
      with t ht hte
    exact hte ▸ ht
  · have hty : Tendsto (fun t => φ t x) atTop (𝓝 y) := hj.isEmbedding.tendsto_nhds_iff.2 hcl'
    obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
    obtain ⟨t, ht, ht'⟩ := ((hty.eventually hyK).and
      (hlim.eventually hK.compl_mem_cocompact)).exists
    exact absurd ht ht'

omit [T2Space P] in
/-- Along an orbit which leaves the compact sets backwards the given height is in the end
negative. -/
theorem IsRelField.eventually_neg_of_cocompact (hB : IsBoundaryPair ι v₀ g)
    (hf : IsRelFunction ι g f) (hv : IsRelField ι v₀ f v) (hF : IsPairFlow ι v Θ φ) {x : P}
    (hx : ¬IsCriticalPoint (𝓡 3) (f ∘ ι) x)
    (hlim : Tendsto (fun t => φ t x) atBot (cocompact P)) :
    ∀ᶠ t in atBot, g (ι (φ t x)) < 0 := by
  have := Ends.t2Space (f := f) hf.contMDiff.continuous
  obtain ⟨hloc, -⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  have hψ := hv.isLyapunovFlow hB hf hF
  have hj := isOpenEmbedding_mk hB hf
  obtain ⟨c, hc, hcl⟩ := hψ.reverse.exists_tendsto (Ends.mk f (ι x))
  have hcl' : Tendsto (fun t => Ends.mk f (ι (φ t x))) atBot (𝓝 c) :=
    (hcl.comp tendsto_neg_atBot_atTop).congr fun t => by simp [hF.map_flow]
  have hxr : Ends.mk f (ι x) ∉ restEnds ι f := by
    rintro (h1 | ⟨y, hy, hyx⟩)
    · exact (hf.abs_lt x).ne h1
    · exact hx ((show y = x from hj.injective hyx) ▸ hy)
  have hlt := hψ.reverse.height_lt hxr hcl
  rw [Ends.height_mk] at hlt
  rcases hc with hc | ⟨y, -, rfl⟩
  · have hc1 : Ends.height c = -1 := ((abs_eq (zero_le_one (α := ℝ))).1 hc).resolve_left
      fun e => by linarith [(abs_lt.1 (hf.abs_lt x)).2]
    filter_upwards [((hψ.continuous_height.tendsto c).comp hcl').eventually
      (eventually_lt_nhds (show Ends.height c < 0 by rw [hc1]; norm_num)),
      hlim.eventually (eventually_cocompact_of_boundary hB.isInteriorModel hf.eventuallyEq)]
      with t ht hte
    exact hte ▸ ht
  · have hty : Tendsto (fun t => φ t x) atBot (𝓝 y) := hj.isEmbedding.tendsto_nhds_iff.2 hcl'
    obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
    obtain ⟨t, ht, ht'⟩ := ((hty.eventually hyK).and
      (hlim.eventually hK.compl_mem_cocompact)).exists
    exact absurd ht ht'

/-- **Dense crossings.** For some relative field with the same cut the crossed points are dense. -/
theorem exists_dense_crossed (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f)
    (hv : IsRelField ι v₀ f v) (hs : IsSplitting (f ∘ ι) (pullField ι v) h)
    (hend : HasStandardEnd ι g h) :
    ∃ v' Θ φ, IsRelField ι v₀ f v' ∧ IsSplitting (f ∘ ι) (pullField ι v') h ∧
      IsPairFlow ι v' Θ φ ∧ Dense (crossed φ h) := by
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  set C := {q // IsCriticalPoint (𝓡 3) (f ∘ ι) q}
  have hfin := hf.finite_critical hB
  have : Finite C := hfin.to_subtype
  obtain ⟨K₁, hK₁, hCK⟩ := exists_compact_superset hfin.isCompact
  set L : Set P := {x | h x = 0} ∪ (interior K₁)ᶜ
  have hLc : IsClosed L :=
    (isClosed_eq hs.cut.contMDiff.continuous continuous_const).union isOpen_interior.isClosed_compl
  obtain ⟨i, e, he, hdis, heL⟩ := hf.exists_normalCharts hB hLc fun p hp => by
    rintro (h0 | h0)
    · exact hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp) h0
    · exact h0 (hCK hp)
  choose K hKc hqK hK using fun q : C => exists_compact_subset (e q).open_source
    (he q).2.1.mem_source
  obtain ⟨Z, hZ, hZL, hZK⟩ := exists_linearField_of_finite hf.isMorse.1 (fun q => (he q).2.1)
    (fun q => q.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (fun q => (hKc q).isClosed) hK
    (fun q => interior_subset (hqK q)) heL (pullField ι v) fun x₀ _ =>
      ⟨univ, univ_mem, pullField ι v, hs.pseudoGradient.contMDiff_field.contMDiffOn,
        fun y _ => ⟨hs.pseudoGradient.pos y, fun _ => rfl⟩⟩
  have hZ₀ : ∀ᶠ y in cocompact P, Z y = pullField ι v₀ y :=
    ((hv.eventually_eq hB.isInteriorModel).and hK₁.compl_mem_cocompact).mono fun y hy =>
      (hZL (Or.inr fun h => hy.2 (interior_subset h))).trans hy.1
  obtain ⟨v', hv', hpull⟩ := exists_isRelField_of_pullField hB hZ hZ₀
  subst hpull
  set Z := pullField ι v'
  have hcut : IsFlowCut Z h := ⟨hs.cut.contMDiff, fun x hx => by
    rw [hZL (Or.inl hx)]; exact hs.cut.pos x hx⟩
  have hsZ : IsSplitting (f ∘ ι) Z h := ⟨hZ, hcut, hs.neg_iff⟩
  obtain ⟨Θ, ψ, hF⟩ := hv'.exists_isPairFlow hB
  refine ⟨v', Θ, ψ, hv', hsZ, hF, ?_⟩
  have hψ := hF.isFlowOf
  have hsrc : ∀ q, ((e q).restr (interior (K q))).source = (e q).source ∩ interior (K q) :=
    fun q => (e q).restr_source' _ isOpen_interior
  have hlin : ∀ q, IsLinearChart Z q.1 (i q) ((e q).restr (interior (K q))) := fun q =>
    ⟨restr_mem_maximalAtlas _ (he q).2.1.mem_atlas isOpen_interior,
      (hsrc q).symm ▸ ⟨(he q).2.1.mem_source, hqK q⟩, (he q).2.1.map_center,
      fun x hx l => congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z l)
        (hZK q x (interior_subset (hsrc q ▸ hx : x ∈ (e q).source ∩ interior (K q)).2))⟩
  choose r hr0 hr using fun q : C => exists_coordBox_subset
    (((e q).restr (interior (K q))).open_target.mem_nhds
      ((hlin q).map_center ▸ ((e q).restr (interior (K q))).map_source (hlin q).mem_source))
  let pt : C × Bool → P := fun j => ((e j.1).restr (interior (K j.1))).symm
    (((bif j.2 then 1 else -1) * r j.1) • EuclideanSpace.single
      (if i j.1 ≤ 1 then 0 else 2) 1)
  let γ : C × Bool ⊕ C → ℝ → P := Sum.elim (fun j t => ψ t (pt j)) fun q _ => q.1
  have hγ : ∀ j, ∀ t ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ j) t := by
    rintro (j | q) t -
    · exact ((hψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)).contMDiffAt
    · exact contMDiffAt_const
  rw [← compl_compl (crossed ψ h), ← interior_eq_empty_iff_dense_compl]
  refine interior_eq_empty_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (γ := γ) (by simp) hγ
    fun x hx => ?_
  by_cases hxc : IsCriticalPoint (𝓡 3) (f ∘ ι) x
  · exact mem_iUnion.2 ⟨.inr ⟨x, hxc⟩, 0, trivial, rfl⟩
  have key : ∀ (q : C) (d : ℝ), (d = 1 ∨ d = -1) →
      (∀ l : Fin 3, l ≠ (if i q ≤ 1 then 0 else 2) → morseSign (i q) l = d) →
      Tendsto (fun t => ψ (d * t) x) atTop (𝓝 q.1) → x ∈ ⋃ j, γ j '' univ := by
    intro q d hd hl hlim
    obtain ⟨t, σ, hσ, ht⟩ := (hlin q).exists_flow_eq_axis hψ hZ.contMDiff_field hd (hr0 q) (hr q)
      hl (fun h' : x = q.1 => hxc (h' ▸ q.2)) hlim
    refine mem_iUnion.2 ⟨.inl (q, decide (σ = 1)), -t, trivial, ?_⟩
    show ψ (-t) (pt _) = x
    rw [← hψ.neg_apply t x, ht]
    rcases hσ with rfl | rfl
    · simp [pt]
    · norm_num [pt]
  have hlow : ∀ q : C, IsLowCritical (f ∘ ι) q.1 ↔ i q ≤ 1 := fun q => by
    obtain ⟨hi3, -, A, hA⟩ := he q
    exact isLowCritical_iff_le_one q.2 hi3 hA
  have hcont : Continuous fun t => h (ψ t x) := hcut.contMDiff.continuous.comp
    (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨hbot, htop⟩ := hv'.hasEndLimits hB hf hF x
  have hneg : (x ∈ ⋃ j, γ j '' univ) ∨ ∃ t, h (ψ t x) < 0 := by
    rcases hbot with ⟨a, ha, hal⟩ | hl
    · have hac := hZ.eq_zero_iff.1 ha
      by_cases hla : IsLowCritical (f ∘ ι) a
      · exact Or.inr ((((hcut.contMDiff.continuous.tendsto a).comp hal).eventually
          (eventually_lt_nhds ((hs.neg_iff a hac).2 hla))).exists)
      · have hi : ¬i ⟨a, hac⟩ ≤ 1 := fun hi => hla ((hlow ⟨a, hac⟩).2 hi)
        refine Or.inl <| key ⟨a, hac⟩ (-1) (.inr rfl) (fun l hl => ?_)
          ((hal.comp tendsto_neg_atTop_atBot).congr fun t => by simp)
        rw [if_neg hi] at hl
        exact if_pos (by have := Fin.val_ne_of_ne hl; simp at this; omega)
    · obtain ⟨t, ht, hte⟩ := ((hv'.eventually_neg_of_cocompact hB hf hF hxc hl).and
        (hl.eventually hend)).exists
      exact Or.inr ⟨t, hte.1.2 ht⟩
  rcases htop with ⟨b, hb, hbl⟩ | hl
  · have hbc := hZ.eq_zero_iff.1 hb
    by_cases hlb : IsLowCritical (f ∘ ι) b
    · have hi : i ⟨b, hbc⟩ ≤ 1 := (hlow ⟨b, hbc⟩).1 hlb
      refine key ⟨b, hbc⟩ 1 (.inl rfl) (fun l hl => ?_) (by simpa using hbl)
      rw [if_pos hi] at hl
      exact if_neg (by have := Fin.val_ne_of_ne hl; simp at this; omega)
    · obtain ⟨t₁, ht₁⟩ := (((hcut.contMDiff.continuous.tendsto b).comp hbl).eventually
        (eventually_gt_nhds ((hcut.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left
          fun hn => hlb ((hs.neg_iff b hbc).1 hn)))).exists
      rcases hneg with hk | ⟨t₀, ht₀⟩
      · exact hk
      · exact absurd (intermediate_value_univ t₀ t₁ hcont ⟨ht₀.le, ht₁.le⟩) hx
  · obtain ⟨t₁, ht₁, hte⟩ := ((hv'.eventually_pos_of_cocompact hB hf hF hxc hl).and
      (hl.eventually hend)).exists
    have ht₁' : 0 < h (ψ t₁ x) := lt_of_le_of_ne (not_lt.1 fun hn => (hte.1.1 hn).not_gt ht₁)
      fun e => ht₁.ne' (hte.2.1 e.symm)
    rcases hneg with hk | ⟨t₀, ht₀⟩
    · exact hk
    · exact absurd (intermediate_value_univ t₀ t₁ hcont ⟨ht₀.le, ht₁'.le⟩) hx

end Sutured.Moves

end
