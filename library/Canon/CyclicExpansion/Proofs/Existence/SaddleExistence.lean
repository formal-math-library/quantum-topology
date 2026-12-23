import Canon.CyclicExpansion.Proofs.Existence.SideFunction
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleLevel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Two strands replaced by two turns

In a window where a curve system runs as two strands with one colour on the outer sides, the two
strands are replaced by two turns, and the colour of the outer sides spreads to the middle. The
new curves are found as the regular zero set of a function, which inside the window is the
equation of the turns.

## Main results

* `Canon.CurveSystem.exists_support_eq_zeroSet`: a regular zero set is a curve system.
* `Canon.CurveSystem.exists_saddle`: the saddle.
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

/-- Where a function vanishes with derivative not zero it is positive arbitrarily near. -/
private theorem frequently_pos_of_hasDerivAt {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAt g d a)
    (h0 : g a = 0) (hd : d ≠ 0) : ∃ᶠ z in 𝓝 a, 0 < g z := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hg
  rcases lt_or_gt_of_ne hd with h | h
  · refine ((((hs.mono_left (nhdsLT_le_nhdsNE a)).eventually (gt_mem_nhds h)).and
      self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_
    obtain ⟨hz1, hz2 : z < a⟩ := hz
    rw [slope_def_field, h0, sub_zero, div_lt_iff_of_neg (sub_neg.2 hz2), zero_mul] at hz1
    exact hz1
  · refine ((((hs.mono_left (nhdsGT_le_nhdsNE a)).eventually (lt_mem_nhds h)).and
      self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_
    obtain ⟨hz1, hz2 : a < z⟩ := hz
    rw [slope_def_field, h0, sub_zero, lt_div_iff₀ (sub_pos.2 hz2), zero_mul] at hz1
    exact hz1

/-- A function vanishing at a point and not negative on its right has a derivative there which is
not negative. -/
private theorem hasDerivAt_nonneg_of_eventually {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAt g d a)
    (h0 : g a = 0) (hev : ∀ᶠ z in 𝓝[>] a, 0 ≤ g z) : 0 ≤ d := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE a)) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with z hz (hza : a < z)
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg hz (sub_pos.2 hza).le

/-- The profile of the turns is `1` beyond `|y| = 1`. -/
private theorem saddleProfile_eq_one {y : ℝ} (hy : 1 ≤ |y|) : saddleProfile y = 1 := by
  rw [saddleProfile, smoothTransition.one_of_one_le (by nlinarith [sq_abs y])]
  norm_num

/-- The profile of the turns is smooth. -/
private theorem contDiff_saddleProfile : ContDiff ℝ ∞ saddleProfile :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.pow 2)))).sub contDiff_const

/-- The profile of the turns has no critical zero. -/
private theorem exists_hasDerivAt_saddleProfile {y : ℝ} (hy : saddleProfile y = 0) :
    ∃ d, d ≠ 0 ∧ HasDerivAt saddleProfile d y := by
  have hh : smoothTransition (2 * y ^ 2) = 1 / 2 := by rw [saddleProfile] at hy; linarith
  have h0 : 0 < 2 * y ^ 2 := lt_of_not_ge fun h => by
    rw [smoothTransition.zero_of_nonpos h] at hh
    norm_num at hh
  have h1 : 2 * y ^ 2 < 1 := lt_of_not_ge fun h => by
    rw [smoothTransition.one_of_one_le h] at hh
    norm_num at hh
  have hy0 : y ≠ 0 := fun h => by simp [h] at h0
  refine ⟨2 * (deriv smoothTransition (2 * y ^ 2) * (2 * (2 * y))),
    mul_ne_zero two_ne_zero (mul_ne_zero (deriv_smoothTransition_pos h0 h1).ne'
      (by positivity)), ?_⟩
  have h2 : HasDerivAt (fun z : ℝ => 2 * z ^ 2) (2 * (2 * y)) y :=
    ((hasDerivAt_pow 2 y).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact ((HasDerivAt.comp y (hasDerivAt_smoothTransition (2 * y ^ 2)) h2).const_mul
    (2 : ℝ)).sub_const 1

namespace CurveSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A regular zero set of a function on a closed oriented surface is a curve system. -/
theorem exists_support_eq_zeroSet (o : ManifoldOrientation (𝓡 2) X) {u : X → ℝ}
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u) (hreg : ∀ y, u y = 0 → mfderiv (𝓡 2) 𝓘(ℝ) u y ≠ 0) :
    ∃ C : CurveSystem X, C.support = {y | u y = 0} := by
  set S : ClosedOrientedManifold 2 := { carrier := X, orientation := o }
  have hden : ∀ r : ℝ, 1 + r ^ 2 ≠ 0 := fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  set a : ℝ → ℝ := fun r => (1 - r ^ 2) / (1 + r ^ 2)
  set b : ℝ → ℝ := fun r => 2 * r / (1 + r ^ 2)
  have ha : ContDiff ℝ ∞ a := (contDiff_const.sub (contDiff_id.pow 2)).div
    (contDiff_const.add (contDiff_id.pow 2)) hden
  have hb : ContDiff ℝ ∞ b := (contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_id.pow 2)) hden
  set W : X → ℂ := fun y => Complex.equivRealProdCLM.symm (a (u y), b (u y))
  have hW : ∀ y, (W y).re = a (u y) ∧ (W y).im = b (u y) := fun y => by
    constructor <;> simp [W]
  have hWs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ W :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((ha.contMDiff.comp hu).prodMk_space (hb.contMDiff.comp hu))
  have hW1 : ∀ y, ‖W y‖ = 1 := fun y => by
    rw [Complex.norm_def, Complex.normSq_apply, (hW y).1, (hW y).2, Real.sqrt_eq_one]
    have := hden (u y)
    change (1 - u y ^ 2) / (1 + u y ^ 2) * ((1 - u y ^ 2) / (1 + u y ^ 2)) +
      2 * u y / (1 + u y ^ 2) * (2 * u y / (1 + u y ^ 2)) = 1
    field_simp
    ring
  have hone : ∀ y, W y = 1 ↔ u y = 0 := fun y => by
    constructor
    · intro h
      have h2 : 2 * u y / (1 + u y ^ 2) = 0 :=
        (hW y).2.symm.trans ((congrArg Complex.im h).trans Complex.one_im)
      rcases div_eq_zero_iff.1 h2 with e | e
      · linarith
      · exact absurd e (hden _)
    · intro h
      refine Complex.ext ?_ ?_
      · simp [(hW y).1, a, h]
      · simp [(hW y).2, b, h]
  obtain ⟨n, γ, hdis, hcov⟩ := exists_fibreCurves S (w := W) hWs hW1 fun y hy h0 => by
    refine hreg y ((hone y).1 hy) ?_
    have hb0 : HasDerivAt b 2 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).div
        (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1) (hden 0)).congr_deriv (by simp)
    rw [← (hone y).1 hy] at hb0
    have hd := hb0.hasFDerivAt.hasMFDerivAt.comp y
      (hu.mdifferentiable (by simp) y).hasMFDerivAt
    rw [show (fun z => (W z).im) = b ∘ u from funext fun z => (hW z).2, hd.mfderiv] at h0
    ext v
    have h1 := DFunLike.congr_fun h0 v
    have h2 : (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ) u y v) • (2 : ℝ) = 0 := h1
    exact (smul_eq_zero.1 h2).resolve_right two_ne_zero
  refine ⟨⟨n, γ, fun i k hik => disjoint_left.2 fun y hi hk => hik (hdis i k y hi hk)⟩, ?_⟩
  ext y
  change y ∈ ⋃ i, (γ i).range ↔ u y = 0
  rw [mem_iUnion, ← hcov y, hone]

variable {C : CurveSystem X} {σ : X → ℤ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] in
/-- The colours in a window on two strands with one colour outside, and their difference. -/
theorem window_colours (hσ : C.IsColouring σ) {w : ℝ × ℝ → X} (hw : IsOpenEmbedding w)
    (hC : w ⁻¹' C.support = strandPair) (hs : σ (w (-1, 0)) = σ (w (1, 0))) :
    (∀ q : ℝ × ℝ, 1 < 4 * q.1 ^ 2 → σ (w q) = σ (w (-1, 0))) ∧
      (∀ q : ℝ × ℝ, 4 * q.1 ^ 2 < 1 → σ (w q) = σ (w (0, 0))) ∧
      |σ (w (-1, 0)) - σ (w (0, 0))| = 1 := by
  have hmem : ∀ q : ℝ × ℝ, w q ∈ C.support ↔ 4 * q.1 ^ 2 = 1 := fun q => Set.ext_iff.1 hC q
  have hconst : ∀ T : Set ℝ, IsPreconnected T → (∀ x ∈ T, 4 * x ^ 2 ≠ 1) → ∀ q q' : ℝ × ℝ,
      q.1 ∈ T → q'.1 ∈ T → σ (w q) = σ (w q') := fun T hT hne q q' hq hq' => by
    have hoff : w q ∉ C.support := fun h => hne _ hq ((hmem q).1 h)
    refine hσ.eqOn_region (connectedComponentIn_mem_regions hoff)
      (mem_connectedComponentIn hoff) ?_
    refine ((hT.prod isPreconnected_univ).image w hw.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨q, ⟨hq, trivial⟩, rfl⟩ ?_ ⟨q', ⟨hq', trivial⟩, rfl⟩
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩ hc
    exact hne _ hp ((hmem p).1 hc)
  have hout : ∀ q : ℝ × ℝ, 1 < 4 * q.1 ^ 2 → σ (w q) = σ (w (-1, 0)) := fun q hq => by
    rcases le_or_gt 0 q.1 with h | h
    · rw [hs]
      refine hconst (Ioi (1 / 2)) isPreconnected_Ioi (fun x (hx : 1 / 2 < x) e => ?_) q (1, 0)
        (show 1 / 2 < q.1 by nlinarith) (show (1 / 2 : ℝ) < 1 by norm_num)
      nlinarith
    · refine hconst (Iio (-(1 / 2))) isPreconnected_Iio (fun x (hx : x < -(1 / 2)) e => ?_) q
        (-1, 0) (show q.1 < -(1 / 2) by nlinarith) (show (-1 : ℝ) < -(1 / 2) by norm_num)
      nlinarith
  have hin : ∀ q : ℝ × ℝ, 4 * q.1 ^ 2 < 1 → σ (w q) = σ (w (0, 0)) := fun q hq => by
    refine hconst (Ioo (-(1 / 2)) (1 / 2)) isPreconnected_Ioo (fun x hx e => ?_) q (0, 0)
      ⟨by nlinarith, by nlinarith⟩ (by norm_num)
    nlinarith [hx.1, hx.2]
  refine ⟨hout, hin, ?_⟩
  obtain ⟨a, -, ha₀, ha₁⟩ := hσ.exists_step (w (1 / 2, 0)) ((hmem _).2 (by norm_num))
  refine abs_sub_eq_one_of_step ha₀ ha₁ ?_
  filter_upwards [nhdsWithin_le_nhds (hw.isOpen_range.mem_nhds ⟨_, rfl⟩), self_mem_nhdsWithin]
    with y hy hyC
  obtain ⟨p, rfl⟩ := hy
  rcases lt_trichotomy (4 * p.1 ^ 2) 1 with h | h | h
  · exact .inr (hin p h)
  · exact absurd ((hmem p).2 h) hyC
  · exact .inl (hout p h)

/-- Two strands with one colour on the outer sides are replaced by two turns. -/
theorem exists_saddle (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) {σ : X → ℤ}
    (hσ : C.IsColouring σ) (w : ℝ × ℝ → X) (hw : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p))
    (hC : w ⁻¹' C.support = strandPair) (hs : σ (w (-1, 0)) = σ (w (1, 0))) :
    ∃ (C' : CurveSystem X) (σ' : X → ℤ), C'.IsColouring σ' ∧ w ⁻¹' C'.support = turnPair ∧
      C.support \ range w = C'.support \ range w ∧
      EqOn σ σ' (C.support ∪ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))ᶜ ∧
      σ' (w (0, 0)) = σ (w (-1, 0)) := by
  classical
  obtain ⟨hout, hin, hst⟩ := window_colours hσ hw hC hs
  set s := σ (w (-1, 0))
  set t := σ (w (0, 0))
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w q) := fun q => by
    let D : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w q).toLinearMap
    exact ⟨hwi q,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 (hwi q)⟩
  obtain ⟨u, hus, hu0, hupos, hureg⟩ := exists_sideFunction o hσ
  set c := paritySign s
  have hcc : c * c = 1 := paritySign_mul_self s
  have hmem : ∀ q : ℝ × ℝ, w q ∈ C.support ↔ 4 * q.1 ^ 2 = 1 := fun q => Set.ext_iff.1 hC q
  -- the signs of the old function in the window
  have hv1 : ∀ q : ℝ × ℝ, 1 < 4 * q.1 ^ 2 → 0 < c * u (w q) := fun q hq => by
    have := hupos _ fun h => hq.ne' ((hmem q).1 h)
    rwa [hout q hq] at this
  have hv2 : ∀ q : ℝ × ℝ, 4 * q.1 ^ 2 < 1 → c * u (w q) < 0 := fun q hq => by
    have := hupos _ fun h => hq.ne ((hmem q).1 h)
    rw [hin q hq, paritySign_of_abs_sub hst] at this
    linarith
  have hv3 : ∀ q : ℝ × ℝ, 4 * q.1 ^ 2 = 1 → u (w q) = 0 := fun q hq => hu0 _ ((hmem q).2 hq)
  have huw : ContDiff ℝ ∞ fun q => u (w q) := contMDiff_iff_contDiff.1 (hus.comp hws)
  -- the equation of the turns and the cut-off
  set F : ℝ × ℝ → ℝ := fun q => 4 * q.1 ^ 2 - saddleProfile q.2
  have hFs : ContDiff ℝ ∞ F := (contDiff_const.mul (contDiff_fst.pow 2)).sub
    (contDiff_saddleProfile.comp contDiff_snd)
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set f : ℝ × ℝ → ℝ := fun q => β q.1 * β q.2
  have hfs : ContDiff ℝ ∞ f := (β.contDiff.comp contDiff_fst).mul (β.contDiff.comp contDiff_snd)
  have hf01 : ∀ q, f q ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨mul_nonneg β.nonneg β.nonneg, mul_le_one₀ β.le_one β.nonneg β.le_one⟩
  have hfbox : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f q = 1 := fun q hq => by
    have h : ∀ z ∈ Icc (-1 : ℝ) 1, β z = 1 := fun z hz =>
      β.one_of_mem_closedBall (by simpa [abs_le] using hz)
    change β q.1 * β q.2 = 1
    rw [h _ hq.1, h _ hq.2, one_mul]
  set K : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hfK : ∀ q ∉ K, f q = 0 := fun q hq => by
    have h : ∀ z ∉ Icc (-2 : ℝ) 2, β z = 0 := fun z hz => β.zero_of_le_dist
      (by rw [Real.dist_eq, sub_zero]; exact le_of_not_ge fun h => hz (abs_le.1 h))
    rcases not_and_or.1 hq with h' | h'
    · change β q.1 * β q.2 = 0
      rw [h _ h', zero_mul]
    · change β q.1 * β q.2 = 0
      rw [h _ h', mul_zero]
  -- outside the box the turns are the strands
  have hFout : ∀ q ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (0 < F q ↔ 1 < 4 * q.1 ^ 2) ∧
      (F q < 0 ↔ 4 * q.1 ^ 2 < 1) ∧ (F q = 0 ↔ 4 * q.1 ^ 2 = 1) := fun q hq => by
    rcases not_and_or.1 hq with h | h
    · have h4 : 4 < 4 * q.1 ^ 2 := by
        have := lt_of_not_ge fun e : |q.1| ≤ 1 => h (abs_le.1 e)
        nlinarith [sq_abs q.1]
      have hP : saddleProfile q.2 ≤ 1 := by
        rw [saddleProfile]
        linarith [smoothTransition.le_one (2 * q.2 ^ 2)]
      simp only [F]
      refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun e => ?_, fun e => ?_⟩,
        ⟨fun e => ?_, fun e => ?_⟩⟩ <;> linarith
    · have hP := saddleProfile_eq_one (le_of_lt (lt_of_not_ge fun e : |q.2| ≤ 1 => h (abs_le.1 e)))
      simp only [F, hP, sub_pos, sub_neg, sub_eq_zero, and_self]
  -- the new function
  set H : ℝ × ℝ → ℝ := fun q => f q * (c * F q - u (w q))
  set u' : X → ℝ := fun y => u y + extend w H 0 y
  have hu'w : ∀ q, u' (w q) = f q * (c * F q) + (1 - f q) * u (w q) := fun q => by
    simp only [u', hw.injective.extend_apply, H]
    ring
  have hKc : IsClosed (w '' K) :=
    ((isCompact_Icc.prod isCompact_Icc).image hw.continuous).isClosed
  have hu'off : ∀ y ∉ w '' K, u' y = u y := fun y hy => by
    by_cases h : y ∈ range w
    · obtain ⟨q, rfl⟩ := h
      rw [hu'w, hfK q fun hq => hy ⟨q, hq, rfl⟩]
      ring
    · simp only [u', extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  have hu's : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u' := fun y => by
    by_cases h : y ∈ range w
    · obtain ⟨q, rfl⟩ := h
      refine contMDiffAt_of_comp_bijective_mfderiv hws (hbij q) ?_
      rw [show u' ∘ w = fun q => f q * (c * F q) + (1 - f q) * u (w q) from funext hu'w]
      exact ((hfs.mul (contDiff_const.mul hFs)).add
        ((contDiff_const.sub hfs).mul huw)).contDiffAt
    · exact (hus y).congr_of_eventuallyEq (eventually_of_mem
        (hKc.isOpen_compl.mem_nhds fun h' => h (image_subset_range w K h')) hu'off)
  -- its signs in the window
  have hsign : ∀ q, (0 < F q → 0 < c * u' (w q)) ∧ (F q < 0 → c * u' (w q) < 0) ∧
      (F q = 0 → u' (w q) = 0) := fun q => by
    have he : c * u' (w q) = f q * F q + (1 - f q) * (c * u (w q)) := by
      rw [hu'w]
      linear_combination (f q * F q) * hcc
    obtain ⟨h0, h1⟩ := hf01 q
    rcases eq_or_lt_of_le h1 with h | h
    · rw [he, hu'w, h]
      refine ⟨fun hF => by linarith, fun hF => by linarith, fun hF => by rw [hF]; ring⟩
    · obtain ⟨e1, e2, e3⟩ := hFout q fun h' => h.ne (hfbox q h')
      refine ⟨fun hF => ?_, fun hF => ?_, fun hF => ?_⟩
      · rw [he]
        nlinarith [hv1 q (e1.1 hF)]
      · rw [he]
        nlinarith [hv2 q (e2.1 hF)]
      · rw [hu'w, hF, hv3 q (e3.1 hF)]
        ring
  have hzero : ∀ q, u' (w q) = 0 ↔ F q = 0 := fun q => by
    refine ⟨fun h => ?_, (hsign q).2.2⟩
    rcases lt_trichotomy (F q) 0 with hF | hF | hF
    · simpa [h] using (hsign q).2.1 hF
    · exact hF
    · simpa [h] using (hsign q).1 hF
  -- the lines through a zero of the equation
  have hline : ∀ q, F q = 0 → (q.1 = 0 → ∃ d, d ≠ 0 ∧
      HasDerivAt (fun y => F (q.1, y)) d q.2) ∧
      HasDerivAt (fun x => F (x, q.2)) (8 * q.1) q.1 := fun q hF => by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_saddleProfile (y := q.2) (by
        simp only [F, hx] at hF; linarith)
      exact ⟨-d, neg_ne_zero.2 hd, hdd.const_sub (4 * q.1 ^ 2)⟩
    · exact (((hasDerivAt_pow 2 q.1).const_mul (4 : ℝ)).sub_const
        (saddleProfile q.2)).congr_deriv (by ring)
  have hreg : ∀ y, u' y = 0 → mfderiv (𝓡 2) 𝓘(ℝ) u' y ≠ 0 := by
    intro y hy h0
    by_cases hK : y ∈ w '' K
    swap
    · have hev : u' =ᶠ[𝓝 y] u := eventually_of_mem (hKc.isOpen_compl.mem_nhds hK) hu'off
      rw [hev.mfderiv_eq] at h0
      refine hureg y (by_contra fun hyC => ?_) h0
      have := hupos y hyC
      rw [← hu'off y hK, hy, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨q, -, rfl⟩ := hK
    have hF := (hzero q).1 hy
    have hG : HasFDerivAt (u' ∘ w) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
      have h := (hu's.mdifferentiable (by simp) (w q)).hasMFDerivAt.comp q
        (hws.mdifferentiable (by simp) q).hasMFDerivAt
      rw [h0, ContinuousLinearMap.zero_comp] at h
      exact hasMFDerivAt_iff_hasFDerivAt.1 h
    have hGx : HasDerivAt (fun x => u' (w (x, q.2))) 0 q.1 :=
      (HasFDerivAt.comp_hasDerivAt (l := u' ∘ w) (f := fun x => (x, q.2)) q.1
        (show HasFDerivAt (u' ∘ w) (0 : ℝ × ℝ →L[ℝ] ℝ) (q.1, q.2) from hG)
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).congr_deriv (by simp)
    by_cases hx : q.1 = 0
    · obtain ⟨d, hd, hdd⟩ := (hline q hF).1 hx
      have hGy : HasDerivAt (fun y => u' (w (q.1, y))) 0 q.2 :=
        (HasFDerivAt.comp_hasDerivAt (l := u' ∘ w) (f := fun y => (q.1, y)) q.2
          (show HasFDerivAt (u' ∘ w) (0 : ℝ × ℝ →L[ℝ] ℝ) (q.1, q.2) from hG)
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).congr_deriv (by simp)
      have hy1 : |q.2| < 1 := lt_of_not_ge fun e => by
        simp only [F, hx, saddleProfile_eq_one e] at hF
        norm_num at hF
      have hev : (fun y => u' (w (q.1, y))) =ᶠ[𝓝 q.2] fun y => c * F (q.1, y) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 hy1)] with y hy
        rw [hu'w, hfbox (q.1, y) ⟨by rw [hx]; norm_num, hy.1.le, hy.2.le⟩]
        ring
      have h := (hGy.congr_of_eventuallyEq hev.symm).unique (hdd.const_mul c)
      rcases mul_eq_zero.1 h.symm with e | e
      · simp [e] at hcc
      · exact hd e
    · set g : ℝ → ℝ := fun x => c * u (w (x, q.2))
      have hgd := ((huw.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      set D := c * fderiv ℝ (fun q => u (w q)) q (1, 0)
      have hgD : HasDerivAt g D q.1 := hgd.const_mul c
      have hφ : HasDerivAt (fun x => f (x, q.2)) (deriv (fun x => f (x, q.2)) q.1) q.1 :=
        ((hfs.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1).hasDerivAt
      set φ' := deriv (fun x => f (x, q.2)) q.1
      have hsum : HasDerivAt (fun x => c * u' (w (x, q.2)))
          (φ' * F q + f q * (8 * q.1) + ((0 - φ') * g q.1 + (1 - f q) * D)) q.1 := by
        refine ((hφ.mul (hline q hF).2).add
          (((hasDerivAt_const q.1 (1 : ℝ)).sub hφ).mul hgD)).congr_of_eventuallyEq
            (.of_forall fun x => ?_)
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, g, hu'w]
        linear_combination (f (x, q.2) * F (x, q.2)) * hcc
      have h := hsum.unique ((hGx.const_mul c).congr_deriv (mul_zero c))
      rw [hF, mul_zero, zero_add] at h
      obtain ⟨h0f, h1f⟩ := hf01 q
      rcases eq_or_lt_of_le h1f with hf1 | hf1
      · have hφ0 : φ' = 0 := IsLocalMax.hasDerivAt_eq_zero
          (.of_forall fun x => (hf01 (x, q.2)).2.trans_eq hf1.symm) hφ
        rw [hf1, hφ0] at h
        simp [hx] at h
      · obtain ⟨-, -, e3⟩ := hFout q fun h' => hf1.ne (hfbox q h')
        have hq1 := e3.1 hF
        have hg0 : g q.1 = 0 := by
          change c * u (w (q.1, q.2)) = 0
          rw [hv3 q hq1, mul_zero]
        rw [hg0, mul_zero, zero_add] at h
        have hD0 : D ≠ 0 := fun hD => by
          have h1 : fderiv ℝ (fun q => u (w q)) q (1, 0) = 0 :=
            (mul_eq_zero.1 hD).resolve_left fun e => by simp [e] at hcc
          have h2 : fderiv ℝ (fun q => u (w q)) q (0, 1) = 0 := by
            have hd2 := ((huw.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.2
              ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
            exact hd2.unique ((hasDerivAt_const q.2 (0 : ℝ)).congr_of_eventuallyEq
              (.of_forall fun y => hv3 (q.1, y) hq1))
          have hcomp := (hus.mdifferentiable (by simp) (w q)).hasMFDerivAt.comp q
            (hws.mdifferentiable (by simp) q).hasMFDerivAt
          have hzero' : fderiv ℝ (fun q => u (w q)) q = 0 := by
            refine ContinuousLinearMap.ext fun v => ?_
            rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul,
              map_smul, h1, h2]
            simp
          have heq := hcomp.mfderiv.symm.trans (mfderiv_eq_fderiv.trans hzero')
          refine hureg (w q) ((hmem q).2 hq1) (ContinuousLinearMap.ext fun v => ?_)
          obtain ⟨z, rfl⟩ := (hbij q).2 v
          exact DFunLike.congr_fun heq z
        rcases lt_or_gt_of_ne hx with hx' | hx'
        · -- the left strand
          have hD : 0 ≤ -D := hasDerivAt_nonneg_of_eventually hgD.neg
            (by change -g q.1 = 0; rw [hg0, neg_zero]) (by
              filter_upwards [Ioo_mem_nhdsGT hx'] with x hx2
              have := hv2 (x, q.2) (show 4 * x ^ 2 < 1 by nlinarith [hx2.1, hx2.2])
              change 0 ≤ -(c * u (w (x, q.2)))
              linarith)
          nlinarith [mul_pos (sub_pos.2 hf1) (neg_pos.2 (lt_of_le_of_ne (by linarith) hD0))]
        · have hD : 0 ≤ D := hasDerivAt_nonneg_of_eventually hgD hg0 (by
            filter_upwards [self_mem_nhdsWithin] with x (hx2 : q.1 < x)
            exact (hv1 (x, q.2) (show 1 < 4 * x ^ 2 by nlinarith)).le)
          nlinarith [mul_pos (sub_pos.2 hf1) (lt_of_le_of_ne hD (Ne.symm hD0))]
  obtain ⟨C', hC'⟩ := exists_support_eq_zeroSet o hu's hreg
  have hmem' : ∀ q, w q ∈ C'.support ↔ F q = 0 := fun q => by
    rw [hC']
    exact hzero q
  have hout' : ∀ y ∉ w '' K, y ∈ C'.support ↔ y ∈ C.support := fun y hy => by
    rw [hC', mem_ofPred_eq, hu'off y hy]
    exact ⟨fun h => by_contra fun hyC => by simpa [h] using hupos y hyC, hu0 y⟩
  -- the new colours
  set box := w '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hbox : IsClosed box :=
    ((isCompact_Icc.prod isCompact_Icc).image hw.continuous).isClosed
  set σ' : X → ℤ := fun y =>
    if y ∈ box then extend w (fun q => if 0 < F q then s else t) σ y else σ y
  have hσ'w : ∀ q, F q ≠ 0 → σ' (w q) = if 0 < F q then s else t := fun q hq => by
    simp only [σ']
    by_cases h : w q ∈ box
    · rw [if_pos h, hw.injective.extend_apply]
    · rw [if_neg h]
      obtain ⟨e1, e2, -⟩ := hFout q fun h' => h ⟨q, h', rfl⟩
      split_ifs with hF
      · exact hout q (e1.1 hF)
      · exact hin q (e2.1 (lt_of_le_of_ne (not_lt.1 hF) hq))
  have hσ'off : ∀ y ∉ box, σ' y = σ y := fun y hy => if_neg hy
  refine ⟨C', σ', ⟨fun y hy => ?_, fun y hy => ?_⟩, Set.ext fun q => ?_, ?_, fun y hy => ?_, ?_⟩
  · -- locally constant
    by_cases hyw : y ∈ range w
    · obtain ⟨q, rfl⟩ := hyw
      have hq : F q ≠ 0 := fun h => hy ((hmem' q).2 h)
      have hev : ∀ᶠ p in 𝓝 q, F p ≠ 0 ∧ (0 < F p ↔ 0 < F q) := by
        rcases lt_or_gt_of_ne hq with h | h
        · filter_upwards [hFs.continuous.continuousAt.eventually (gt_mem_nhds h)] with p hp
          exact ⟨hp.ne, iff_of_false (lt_asymm hp) (lt_asymm h)⟩
        · filter_upwards [hFs.continuous.continuousAt.eventually (lt_mem_nhds h)] with p hp
          exact ⟨hp.ne', iff_of_true hp h⟩
      rw [← hw.map_nhds_eq q, eventually_map]
      filter_upwards [hev] with p hp
      rw [hσ'w p hp.1, hσ'w q hq]
      simp only [hp.2]
    · have hyK : y ∉ w '' K := fun h => hyw (image_subset_range w K h)
      have hyb : y ∉ box := fun h => hyw (image_subset_range w _ h)
      filter_upwards [hσ.eventually_eq y fun h => hy ((hout' y hyK).2 h),
        hbox.isOpen_compl.mem_nhds hyb] with z hz hzb
      rw [hσ'off z hzb, hσ'off y hyb, hz]
  · -- the step at a curve
    by_cases hyw : y ∈ range w
    · obtain ⟨q, rfl⟩ := hyw
      have hF := (hmem' q).1 hy
      have hfreq : ∀ {L : ℝ → ℝ × ℝ} {z₀ d : ℝ}, Continuous L → L z₀ = q → d ≠ 0 →
          HasDerivAt (fun z => F (L z)) d z₀ →
          (∃ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = s) ∧
            ∃ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = t := fun {L z₀ d} hL hLz hd hdd => by
        have hpush : ∀ {P : ℝ × ℝ → Prop} {r : ℤ}, (∀ p, P p → F p ≠ 0 ∧ σ' (w p) = r) →
            (∃ᶠ z in 𝓝 z₀, P (L z)) → ∃ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = r :=
              fun {P r} hP hf' => by
          rw [frequently_nhdsWithin_iff]
          have htend : Tendsto (w ∘ L) (𝓝 z₀) (𝓝 (w q)) := by
            rw [← hLz]
            exact (hw.continuous.comp hL).tendsto z₀
          exact htend.frequently (hf'.mono fun z hz =>
            ⟨(hP _ hz).2, fun h => (hP _ hz).1 ((hmem' _).1 h)⟩)
        refine ⟨hpush (P := fun p => 0 < F p) (fun p hp => ⟨hp.ne', by
          rw [hσ'w p hp.ne', if_pos hp]⟩) (frequently_pos_of_hasDerivAt hdd (hLz ▸ hF) hd),
          hpush (P := fun p => F p < 0) (fun p hp => ⟨hp.ne, by
            rw [hσ'w p hp.ne, if_neg (lt_asymm hp)]⟩) ?_⟩
        refine (frequently_pos_of_hasDerivAt hdd.neg (by simp [hLz, hF]) (neg_ne_zero.2 hd)).mono
          fun z hz => ?_
        simpa using hz
      have hboth : (∃ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = s) ∧
          ∃ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = t := by
        by_cases hx : q.1 = 0
        · obtain ⟨d, hd, hdd⟩ := (hline q hF).1 hx
          exact hfreq (L := fun z => (q.1, z)) (by fun_prop) rfl hd hdd
        · exact hfreq (L := fun z => (z, q.2)) (by fun_prop) rfl
            (mul_ne_zero (by norm_num) hx) (hline q hF).2
      have hev : ∀ᶠ x in 𝓝[C'.supportᶜ] (w q), σ' x = s ∨ σ' x = t := by
        filter_upwards [nhdsWithin_le_nhds (hw.isOpen_range.mem_nhds ⟨q, rfl⟩),
          self_mem_nhdsWithin] with x hx hxC
        obtain ⟨p, rfl⟩ := hx
        rw [hσ'w p fun h => hxC ((hmem' p).2 h)]
        split_ifs <;> simp
      rcases (abs_eq zero_le_one).1 hst with h | h
      · refine ⟨t, hev.mono fun x hx => ?_, hboth.2, hboth.1.mono fun x hx => by omega⟩
        omega
      · refine ⟨s, hev.mono fun x hx => ?_, hboth.1, hboth.2.mono fun x hx => by omega⟩
        omega
    · have hyK : y ∉ w '' K := fun h => hyw (image_subset_range w K h)
      obtain ⟨a, ha, ha₀, ha₁⟩ := hσ.exists_step y ((hout' y hyK).1 hy)
      have hnear : (w '' K)ᶜ ∩ boxᶜ ∈ 𝓝 y := inter_mem (hKc.isOpen_compl.mem_nhds hyK)
        (hbox.isOpen_compl.mem_nhds fun h => hyw (image_subset_range w _ h))
      rw [eventually_nhdsWithin_iff] at ha
      rw [frequently_nhdsWithin_iff] at ha₀ ha₁
      refine ⟨a, ?_, ?_, ?_⟩
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [ha, hnear] with z hz hz' hzC
        rw [hσ'off z hz'.2]
        exact hz fun h => hzC ((hout' z hz'.1).2 h)
      all_goals rw [frequently_nhdsWithin_iff]
      · refine (ha₀.and_eventually hnear).mono fun z hz => ?_
        exact ⟨(hσ'off z hz.2.2).trans hz.1.1, fun h => hz.1.2 ((hout' z hz.2.1).1 h)⟩
      · refine (ha₁.and_eventually hnear).mono fun z hz => ?_
        exact ⟨(hσ'off z hz.2.2).trans hz.1.1, fun h => hz.1.2 ((hout' z hz.2.1).1 h)⟩
  · change w q ∈ C'.support ↔ 4 * q.1 ^ 2 = saddleProfile q.2
    rw [hmem', sub_eq_zero]
  · ext y
    refine and_congr_left fun hy => ?_
    exact (hout' y fun h => hy (image_subset_range w K h)).symm
  · exact (hσ'off y fun h => hy (.inr h)).symm
  · have h0 : 0 < F (0, 0) := by
      simp [F, saddleProfile, smoothTransition.zero_of_nonpos]
    rw [hσ'w _ h0.ne', if_pos h0]

end CurveSystem

end Canon

end
