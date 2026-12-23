import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Meridian
import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.Filling
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.RimCrossing

/-!
# Immersed discs on null framed circles

A framed circle on a sheet, whose push off the sheet is null-homotopic in an open set missing the
sheet, bounds a thickened immersed disc with open disc in that set and with the collar of the
circle turned at most once.  The one crossing with the sheet which such a turn costs is replaced
by a thickened disc in that set bounded by a small meridian circle of the sheet.  Near the whole
turns of the circle the set need only hold the open cone about the direction of the push.

## Main results

* `DiscEmbedding.exists_immersedDisc_turned`: the disc.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

variable [T2Space M] [SecondCountableTopology M]

/-- A framed circle filled at the height `ε`: beyond it the rim model, turned, inside a disc. -/
private theorem exists_filledCollar (hdim : finrank ℝ EM = 4) {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) {O : Set M} (hO : IsOpen O) (hOint : O ⊆ J.interior M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hnull : IsNullIn O C 0 1 (ε : ℂ)) :
    ∃ (j : ℤ) (h : ℂ × ℂ → M), (j = 0 ∨ j = 1 ∨ j = -1) ∧
      (∀ x : ℂ, ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (x, 0)) ∧
      (∀ x v : ℂ, 1 - ε ≤ ‖x‖ → h (x, v) = rimModel j ε C (x, v)) ∧
      ∀ x : ℂ, ‖x‖ ≤ 1 - ε → h (x, 0) ∈ O := by
  classical
  set a := 1 - ε with ha
  have ha0 : 0 < a := by linarith
  set F := rimModel 0 ε C
  have hpt : ∀ s : ℝ, F (a • (Circle.exp (2 * Real.pi * s) : ℂ), 0) = C ((s : ℂ), (ε : ℂ)) := by
    intro s
    have h := hC.rimModel_rimExp 0 ε (p := (⟨s, ε⟩, 0)) hε1
    rw [rimTwist_zero] at h
    simp only [rimExp, collarCoord_apply, Complex.zero_re, Complex.zero_im] at h
    rw [show (a • (Circle.exp (2 * Real.pi * s) : ℂ)) = ((1 - ε : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) by rw [Complex.real_smul, Circle.coe_exp]]
    exact h
  have hexp : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  obtain ⟨γ, hγ, hγnull⟩ := hnull
  have hFγ : ∀ θ, (γ θ : M) = F (a • (θ : ℂ), 0) := fun θ => by
    obtain ⟨s, rfl⟩ := hexp θ
    rw [hγ, hpt]
    simp
  have hnorm : ∀ x : ℂ, a ≤ ‖x‖ → x ≠ 0 := fun x hx => norm_pos_iff.1 (ha0.trans_le hx)
  obtain ⟨k, h, hk, hh, hgerm, hmem, -⟩ := exists_filling hdim ha0 (by linarith)
    (fun x hx _ => hC.isLocalDiffeomorphAt_rimModel hdim hε (hnorm x hx))
    (fun θ θ' he => by
      obtain ⟨s, rfl⟩ := hexp θ
      obtain ⟨s', rfl⟩ := hexp θ'
      obtain ⟨-, h2⟩ := (hC.eq_iff ((s : ℂ), (ε : ℂ)) ((s' : ℂ), (ε : ℂ))).1
        ((hpt s).symm.trans (he.trans (hpt s')))
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
      refine Circle.exp_eq_exp.2 ⟨-n, ?_⟩
      have := congrArg Complex.re hn
      simp at this
      push_cast
      rw [show s' = s + n by linarith]
      ring) hO hOint hFγ hγnull
  have hsame : ∀ x v : ℂ, a ≤ ‖x‖ → 2 * ε / 3 ≤ 1 - ‖x‖ →
      rimModel (-k) ε C (x, v) = h (x, v) := fun x v hx hx' => by
    rw [IsTube.rimModel_of_ge (-k) hε (hnorm x hx) hx', hgerm x v hx]
    refine congrArg (fun w => F (x, w)) ?_
    rw [rimPhase, neg_neg]
    congr 1
    rw [Circle.coe_zpow, coe_circleDirection (hnorm x hx)]
    congr 1
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  set h₁ : ℂ × ℂ → M := fun q => if a ≤ ‖q.1‖ then rimModel (-k) ε C q else h q with hh₁
  have hcn : Continuous fun q : ℂ × ℂ => ‖q.1‖ := continuous_fst.norm
  refine ⟨-k, h₁, by omega, fun x hx => ?_, fun x v hxv => if_pos hxv, fun x hxa => ?_⟩
  · rcases lt_or_ge ‖x‖ (1 - 2 * ε / 3) with hx' | hx'
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hh x hx) ?_
      filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_lt_const hx'] with q hq
      simp only [hh₁]
      split_ifs with hq'
      · exact (hsame q.1 q.2 hq' (by linarith)).symm
      · rfl
    · have hax : a < ‖x‖ := by linarith
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hC.isLocalDiffeomorphAt_rimModel hdim hε (j := -k) (hnorm x hax.le)) ?_
      filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_const_lt hax] with q hq
      exact (if_pos hq.le).symm
  · rcases hxa.lt_or_eq with hlt | heq
    · simp only [hh₁, if_neg hlt.not_ge]
      exact hmem x hxa
    · simp only [hh₁, if_pos heq.ge]
      rw [hsame x 0 heq.ge (by linarith)]
      exact hmem x hxa

/-- Smooth maps of `ℂ × ℂ` with bijective differential are local diffeomorphisms. -/
private theorem isLocalDiffeomorphAt_of_bijective {f : ℂ × ℂ → ℂ × ℂ} (hf : ContDiff ℝ ∞ f)
    {q : ℂ × ℂ} (hb : Bijective (fderiv ℝ f q)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f q :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun _ => hf.contMDiff.contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact hb)

/-- **Null framed circles bound immersed discs with turned collar.** -/
theorem exists_immersedDisc_turned (hdim : finrank ℝ EM = 4) {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) {O : Set M} (hO : IsOpen O) (hOint : O ⊆ J.interior M)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {κ : ℝ} (hκ : κ < 1 / 8)
    (hthin : ∀ z w : ℂ, |z.im| ≤ r₀ → w ≠ 0 → ‖w‖ ≤ r₀ →
      (∀ n : ℤ, |z.re - n| ≤ κ → 0 < w.re ∧ |w.im| < w.re) → C (z, w) ∈ O)
    (hsheet : ∀ z : ℂ, z.re ∈ Ioo κ (1 - κ) → |z.im| ≤ r₀ → C (z, 0) ∉ O)
    (hnull : IsNullIn O C 0 1 (r₀ : ℂ)) {z₁ : ℂ} (hz₁ : z₁.re ∈ Ioo 0 1 ∩ Ioo κ (1 - κ))
    (hz₁' : z₁.im ∈ Ioo 0 r₀)
    (hmer : HasMeridianDiscs J O C z₁) :
    ∃ (j : ℤ) (h : ℂ × ℂ → M), (j = 0 ∨ j = 1 ∨ j = -1) ∧
      (∀ x : ℂ, ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (x, 0)) ∧
      (∃ η > 0, ∀ (s ρ : ℝ) (v : ℂ), |ρ| < η → ‖v‖ < η →
        h ((1 - ρ : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
          turnCircle j C (⟨s, v.re⟩, ⟨ρ, v.im⟩)) ∧
      ∀ x : ℂ, ‖x‖ < 1 → h (x, 0) ∈ O := by
  classical
  set ε := min r₀ 1 / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hr₀ one_pos)
  have hεr : ε < r₀ := (half_lt_self (lt_min hr₀ one_pos)).trans_le (min_le_left _ _)
  have hε1 : ε < 1 := (half_lt_self (lt_min hr₀ one_pos)).trans_le (min_le_right _ _)
  have hnullε : IsNullIn O C 0 1 (ε : ℂ) := by
    refine hnull.of_homotopy (fun q => C ((q.2 : ℂ), (((1 - q.1) * r₀ + q.1 * ε : ℝ) : ℂ)))
      (hC.contMDiff.continuous.comp (by fun_prop)).continuousOn (fun t ht s => ?_)
      (fun t _ s => ?_) (fun s => by simp) (fun s => by simp)
    · have hpos : 0 < (1 - t) * r₀ + t * ε := by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h]; linarith
        · nlinarith [ht.2, mul_pos h hε]
      refine hthin _ _ (by simp [hr₀.le]) (by exact_mod_cast hpos.ne') ?_
        (fun n _ => by simp [hpos])
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
      nlinarith [ht.1, ht.2]
    · simpa using hC.periodic ((s : ℂ), (((1 - t) * r₀ + t * ε : ℝ) : ℂ))
  obtain ⟨j, h₁, hj, hd₁, hrim₁, hin₁⟩ := exists_filledCollar hdim hC hO hOint hε hε1 hnullε
  have hcore : ∀ x : ℂ, ‖x‖ < 1 → h₁ (x, 0) ∈ O ∨ j ≠ 0 ∧ x = rimCrossing ε := fun x hx => by
    rcases le_or_gt ‖x‖ (1 - ε) with hx' | hx'
    · exact Or.inl (hin₁ x hx')
    · rcases rimModel_core_mem (C := C) hε hε1 hj hx'.le hx with ⟨z, w, he, hz, hw, hw', hn⟩ | h
      · refine Or.inl ?_
        rw [hrim₁ x 0 hx'.le, he]
        exact hthin z w (hz.trans hεr.le) hw (hw'.trans hεr.le)
          fun n h => hn n (h.trans_lt hκ)
      · exact Or.inr h
  have hcollar : ∀ (s ρ : ℝ) (v : ℂ), |ρ| < ε / 3 →
      h₁ ((1 - ρ : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
        turnCircle j C (⟨s, v.re⟩, ⟨ρ, v.im⟩) := fun s ρ v hρ => by
    obtain ⟨hρ1, hρ2⟩ := abs_lt.1 hρ
    rw [hrim₁ _ v (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)]
    exact hC.rimModel_of_le j hε (p := (⟨s, ρ⟩, v)) hρ2.le (show ρ < 1 by linarith)
  rcases eq_or_ne j 0 with hj0 | hj0
  · exact ⟨j, h₁, hj, hd₁, ⟨ε / 3, by positivity, fun s ρ v hρ _ => hcollar s ρ v hρ⟩,
      fun x hx => (hcore x hx).resolve_right fun h => h.1 hj0⟩
  -- the crossing in the coordinates of the circle
  obtain ⟨S, Q, r, hS, hx₀S, hQ, hQC, hr, hrε, hQ0, hQb, htr⟩ :=
    exists_rimCrossing_reading hC hε hε1 (hj.resolve_left hj0)
  set x₀ := rimCrossing ε
  have hx₀n : ‖x₀‖ = 1 - ε / 2 := norm_rimCrossing hε1
  set lo := min r z₁.im / 2 with hlo
  have hlo0 : 0 < lo := half_pos (lt_min hr hz₁'.1)
  have hlor : lo < r := (half_lt_self (lt_min hr hz₁'.1)).trans_le (min_le_left _ _)
  have hlo1 : lo < z₁.im := (half_lt_self (lt_min hr hz₁'.1)).trans_le (min_le_right _ _)
  set I₁ : Set ℝ := Ioo 0 1 ∩ Ioo κ (1 - κ)
  set N : Set ℂ := Complex.re ⁻¹' I₁ ∩ Complex.im ⁻¹' Ioo lo r₀
  set U : Set (ℂ × ℂ) := N ×ˢ ball (0 : ℂ) r₀
  have hN : IsOpen N :=
    ((isOpen_Ioo.inter isOpen_Ioo).preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hNc : IsPreconnected N := ((((convex_Ioo (0 : ℝ) 1).inter
    (convex_Ioo κ (1 - κ))).linear_preimage
    Complex.reLm).inter
    ((convex_Ioo lo r₀).linear_preimage Complex.imLm)).isPreconnected
  have hU : IsOpen U := hN.prod isOpen_ball
  have hinjC : InjOn C U := fun p hp q hq he => by
    obtain ⟨h2, h1⟩ := (hC.eq_iff p q).1 he
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    have hre : (n : ℝ) = q.1.re - p.1.re := by simpa using congrArg Complex.re hn
    have hn1 : (n : ℝ) < 1 ∧ -1 < (n : ℝ) := by
      constructor <;> linarith [hp.1.1.1.1, hp.1.1.1.2, hq.1.1.1.1, hq.1.1.1.2]
    have hn0 : n = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast hn1.1))
      (Int.lt_add_one_iff.1 (by
        have : ((-1 : ℤ) : ℝ) < n := by exact_mod_cast hn1.2
        have := Int.cast_lt.1 this
        omega))
    exact Prod.ext (sub_eq_zero.1 (by rw [← hn, hn0, zero_smul])).symm h2
  -- bring the crossing into normal form at the point of the meridian disc
  set rΨ := ε / 4 with hrΨ
  obtain ⟨Ψ, Θ, Θ', sa, sb, hΨs, hΨcore, hΨb, hΨid, ⟨hΘ, hΘ'⟩, ⟨hkeep, hkeep'⟩, hnorm⟩ :=
    exists_crossingNormalForm hS hQ hx₀S hQb hQ0 htr hU hN hNc
      (fun y hy => ⟨hy, mem_ball_self hr₀⟩)
      (⟨⟨⟨by norm_num, by norm_num⟩, show κ < 1 / 2 by linarith, show 1 / 2 < 1 - κ by linarith⟩,
        hlor, hrε.trans_lt hεr⟩ : (⟨1 / 2, r⟩ : ℂ) ∈ N)
      (⟨hz₁, hlo1, hz₁'.2⟩ : z₁ ∈ N) (r := rΨ) (by positivity)
  obtain ⟨ψ, -, hoff, hon⟩ := (hΘ'.comp hΘ).exists_isFixingIsotopy (q := C) hU
    (fun z _ => hC.isLocalDiffeomorphAt z) hinjC fun z _ => hC.mem_interior z
  set Φ := ψ 1
  have hΦO : ∀ y ∈ O, Φ y ∈ O := fun y hy => by
    by_cases hyU : y ∈ C '' U
    · obtain ⟨q, hq, rfl⟩ := hyU
      rw [hon 1 q hq]
      have hq' := hΘ'.mapsTo 1 (hΘ.mapsTo 1 hq)
      refine hthin _ _ (abs_le.2 ⟨by linarith [hq'.1.2.1], hq'.1.2.2.le⟩) ?_
        (mem_ball_zero_iff.1 hq'.2).le ?_
      swap
      · intro n hn
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq'.1.1
        rw [abs_le] at hn
        rcases le_or_gt n 0 with hn0 | hn0
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
          linarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
          linarith
      rw [ne_eq, hkeep', hkeep]
      intro h0
      refine hsheet q.1 hq.1.1.2 (abs_le.2 ⟨by linarith [hq.1.2.1], hq.1.2.2.le⟩) ?_
      rwa [show (q.1, (0 : ℂ)) = q from Prod.ext rfl h0.symm]
    · rwa [hoff 1 y hyU]
  set τ : ℂ × ℂ → ℂ × ℂ := fun q => (x₀, 0) + Ψ (q - (x₀, 0))
  have hτs : ContDiff ℝ ∞ τ := contDiff_const.add (hΨs.comp (contDiff_id.sub contDiff_const))
  have hτcore : ∀ x : ℂ, τ (x, 0) = (x, 0) := fun x => by simp [τ, hΨcore]
  have hτb : ∀ x : ℂ, Bijective (fderiv ℝ τ (x, 0)) := fun x => by
    have hd : HasFDerivAt τ (fderiv ℝ Ψ (x - x₀, 0)) (x, 0) := by
      have h1 := (hΨs.differentiable (by simp) (x - x₀, 0)).hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℂ × ℂ => Ψ (q - (x₀, 0))) (fderiv ℝ Ψ (x - x₀, 0)) (x, 0) := by
        have h1' : HasFDerivAt Ψ (fderiv ℝ Ψ (x - x₀, 0)) ((x, 0) - (x₀, 0)) := by simpa using h1
        exact h1'.comp (x, (0 : ℂ)) ((hasFDerivAt_id _).sub_const _)
      exact h2.const_add _
    rw [hd.fderiv]
    exact hΨb _
  set h₂ : ℂ × ℂ → M := fun q => Φ (h₁ (τ q))
  -- the germ at the crossing
  obtain ⟨η, hη, hgerm⟩ : ∃ η > 0, ∀ p : ℂ × ℂ, ‖p‖ < η →
      h₂ ((x₀, 0) + p) = C (normalGerm z₁ sa sb p) := by
    have ht : Tendsto (fun p => (x₀, (0 : ℂ)) + Ψ p) (𝓝 0) (𝓝 (x₀, 0)) := by
      refine (continuous_const.add hΨs.continuous).tendsto' _ _ ?_
      rw [Pi.add_apply, show (0 : ℂ × ℂ) = (0, 0) from rfl, hΨcore]
      simp
    have hQU : ∀ᶠ q in 𝓝 (x₀, (0 : ℂ)), q ∈ S ∧ Q q ∈ U ∧ 1 - ε ≤ ‖q.1‖ := by
      refine (hS.eventually_mem hx₀S).and (((hQ.contDiffAt (hS.mem_nhds hx₀S)).continuousAt
        |>.eventually_mem (hU.mem_nhds ?_)).and ?_)
      · rw [hQ0]
        exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, show κ < 1 / 2 by linarith,
          show 1 / 2 < 1 - κ by linarith⟩, hlor, hrε.trans_lt hεr⟩, mem_ball_self hr₀⟩
      · exact ((continuous_fst.norm.continuousAt (x := (x₀, (0 : ℂ)))).eventually_const_lt
          (show 1 - ε < ‖x₀‖ by rw [hx₀n]; linarith)).mono fun q hq => hq.le
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 ((ht.eventually hQU).and hnorm)
    refine ⟨η, hη, fun p hp => ?_⟩
    obtain ⟨⟨hpS, hpU, hpn⟩, hpe⟩ := hη' (show dist p 0 < η by rwa [dist_zero_right])
    show Φ (h₁ ((x₀, 0) + Ψ ((x₀, 0) + p - (x₀, 0)))) = _
    rw [add_sub_cancel_left, show h₁ ((x₀, 0) + Ψ p) = rimModel j ε C ((x₀, 0) + Ψ p) from
      hrim₁ _ _ hpn, hQC _ hpS, hon 1 _ hpU, hpe]
  obtain ⟨c, hc, hδex⟩ : ∃ c ∈ Ioo (0 : ℝ) (min (η / 4) (ε / 8)),
      ∃ δ, IsRimDisc J O (meridianGerm C z₁ c) δ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity))) hmer).exists)
  obtain ⟨δ, hδ⟩ := hδex
  obtain ⟨hc0, hc1⟩ := hc
  have hcη : c < η / 4 := hc1.trans_le (min_le_left _ _)
  have hcε : c < ε / 8 := hc1.trans_le (min_le_right _ _)
  -- reparametrise the meridian disc
  set L : ℂ × ℂ → ℂ × ℂ := fun q =>
    (c⁻¹ • sheetFlip sa (q.1 - x₀), c⁻¹ • sheetFlip sb q.2)
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := c⁻¹ • (flipCLM sa).prodMap (flipCLM sb)
  have hA : ∀ u, A u = (c⁻¹ • sheetFlip sa u.1, c⁻¹ • sheetFlip sb u.2) := fun u => by
    simp only [A, ← flipCLM_apply]
    rfl
  have hLA : L = fun q => A (q - (x₀, 0)) := funext fun q => by simp [L, hA]
  have hLs : ContDiff ℝ ∞ L := by rw [hLA]; exact A.contDiff.comp (contDiff_id.sub contDiff_const)
  have hLb : ∀ q, Bijective (fderiv ℝ L q) := fun q => by
    rw [hLA, (show HasFDerivAt (fun q => A (q - (x₀, 0))) A q from
      A.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _)).fderiv]
    have hi : Injective A := fun u u' huu => by
      rw [hA, hA, Prod.ext_iff] at huu
      have h1 := congrArg (sheetFlip sa) (smul_right_injective ℂ (inv_ne_zero hc0.ne') huu.1)
      have h2 := congrArg (sheetFlip sb) (smul_right_injective ℂ (inv_ne_zero hc0.ne') huu.2)
      rw [sheetFlip_sheetFlip, sheetFlip_sheetFlip] at h1 h2
      exact Prod.ext h1 h2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hnf : ∀ (b : Bool) (u : ℂ), ‖sheetFlip b u‖ = ‖u‖ := fun b u => by
    cases b <;> simp [sheetFlip]
  have hnL : ∀ x : ℂ, ‖(L (x, 0)).1‖ = ‖x - x₀‖ / c := fun x => by
    simp [L, hnf, abs_of_pos hc0, inv_mul_eq_div]
  set h₃ : ℂ × ℂ → M := fun q => if ‖q.1 - x₀‖ < c then δ (L q) else h₂ q with hh₃
  have hside : ∀ x : ℂ, ‖x - x₀‖ = c → h₃ =ᶠ[𝓝 (x, 0)] h₂ := fun x hx => by
    obtain ⟨η', hη', hδg⟩ := hδ.germ
    have ht : Tendsto (fun q => L q) (𝓝 (x, 0)) (𝓝 (L (x, 0))) := hLs.continuous.continuousAt
    have h1 : ∀ᶠ p in 𝓝 (L (x, 0)), |‖p.1‖ - 1| < η' ∧ ‖p.2‖ < η' := by
      refine (((continuous_fst.norm).sub continuous_const).abs.continuousAt.eventually_lt_const
        ?_).and ((continuous_snd.norm).continuousAt.eventually_lt_const ?_)
      · show |‖(L (x, 0)).1‖ - 1| < η'
        rw [hnL, hx, div_self hc0.ne', sub_self, abs_zero]
        exact hη'
      · simpa [L, sheetFlip_zero] using hη'
    have h2 : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ‖q - (x₀, 0)‖ < η := by
      refine ((continuous_id.sub continuous_const).norm).continuousAt.eventually_lt_const ?_
      simp [Prod.norm_def, hx]
      exact ⟨by linarith, hη⟩
    filter_upwards [ht.eventually h1, h2] with q ⟨hq1, hq2⟩ hq3
    simp only [hh₃]
    split_ifs
    · rw [hδg _ _ hq1 hq2, meridianGerm, ← add_sub_cancel ((x₀, (0 : ℂ))) q, hgerm _ hq3]
      simp [normalGerm, L, hc0.ne']
    · rfl
  have hd₂ : ∀ x : ℂ, ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h₂ (x, 0) := fun x hx =>
    IsLocalDiffeomorphAt.comp (f := fun q => h₁ (τ q)) (g := Φ) _ _
      (IsLocalDiffeomorphAt.comp (f := τ) (g := h₁) _ _
        (isLocalDiffeomorphAt_of_bijective hτs (hτb x)) (by rw [hτcore]; exact hd₁ x hx))
      (Φ.isLocalDiffeomorph _)
  have hcn : Continuous fun q : ℂ × ℂ => ‖q.1 - x₀‖ := (continuous_fst.sub continuous_const).norm
  refine ⟨j, h₃, hj, fun x hx => ?_,
    ⟨min (ε / 8) lo, lt_min (by positivity) hlo0, fun s ρ v hρ hv => ?_⟩, fun x hx => ?_⟩
  · rcases lt_trichotomy ‖x - x₀‖ c with h | h | h
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := L) (g := δ) _ _
          (isLocalDiffeomorphAt_of_bijective hLs (hLb _)) ?_) ?_
      · rw [show L (x, 0) = ((L (x, 0)).1, 0) from Prod.ext rfl (by simp [L, sheetFlip_zero])]
        refine hδ.isLocalDiffeomorphAt _ ?_
        rw [hnL, div_lt_iff₀ hc0]
        linarith
      · filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_lt_const h] with q hq
        exact (if_pos hq).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd₂ x hx) (hside x h).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd₂ x hx) ?_
      filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_const_lt h] with q hq
      exact (if_neg hq.not_gt).symm
  · -- the collar is untouched
    obtain ⟨hρε, hρlo⟩ := lt_min_iff.1 hρ
    obtain ⟨-, hvlo⟩ := lt_min_iff.1 hv
    set x := ((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)
    obtain ⟨hρ1, hρ2⟩ := abs_lt.1 hρε
    have hxn : ‖x‖ = 1 - ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hfar : rΨ ≤ ‖x - x₀‖ := by
      linarith [norm_sub_norm_le x x₀]
    show (if ‖x - x₀‖ < c then δ (L (x, v)) else Φ (h₁ (τ (x, v)))) = _
    rw [if_neg (by linarith), show τ (x, v) = (x, v) by
      simp only [τ]; rw [hΨid _ (by simpa using hfar), add_sub_cancel],
      hcollar s ρ v (by linarith [abs_nonneg ρ])]
    refine hoff 1 _ ?_
    rintro ⟨q, hq, he⟩
    obtain ⟨-, h1⟩ := (hC.eq_iff _ _).1 he
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    have := congrArg Complex.im hn
    simp at this
    linarith [hq.1.2.1, le_abs_self v.re, Complex.abs_re_le_norm v]
  · by_cases hxc : ‖x - x₀‖ < c
    · show (if ‖x - x₀‖ < c then δ (L (x, 0)) else _) ∈ O
      rw [if_pos hxc, show L (x, 0) = ((L (x, 0)).1, 0) from
        Prod.ext rfl (by simp [L, sheetFlip_zero])]
      exact hδ.mem _ (by rw [hnL, div_lt_one hc0]; exact hxc)
    · show (if ‖x - x₀‖ < c then _ else Φ (h₁ (τ (x, 0)))) ∈ O
      rw [if_neg hxc, hτcore]
      refine hΦO _ ((hcore x hx).resolve_right fun h => hxc ?_)
      rw [h.2, sub_self, norm_zero]
      exact hc0

end DiscEmbedding
