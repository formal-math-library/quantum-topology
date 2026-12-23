/-
The parametrix on pairs of points, from a form of angles and a form dual to the zero section.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The parametrix from an angular form

Let `Θ` be a closed form on `M × F` and `ψ` a form with `dψ = -Θ` where the projection of the
second component to the tangent space does not vanish, both supported near a shift that points
into `∂₁M` and out of `∂₂M`.  The cut-off pull-back of `ψ` by the difference of the immersion is a
parametrix of the propagator: its differential off the diagonal extends to a closed smooth form
which vanishes near the pairs with the first point on `∂₁M` or the second on `∂₂M`.

## Main results

* `BVBFV.exists_parametrix_of_angularForm`: the parametrix.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A closed half line of multiples stays away from a point near a position at which it does, if
the multiplied vector does not vanish. -/
theorem eventually_forall_one_le_lt_norm_sub {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : X → F} {x : X} {ε : ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h0 : a x ≠ 0)
    (h : ∀ ρ : ℝ, 1 ≤ ρ → ε < ‖ρ • a x - b x‖) :
    ∀ᶠ x' in 𝓝 x, ∀ ρ : ℝ, 1 ≤ ρ → ε < ‖ρ • a x' - b x'‖ := by
  have hm : 0 < ‖a x‖ / 2 := by positivity
  set R : ℝ := max 1 ((|ε| + ‖b x‖ + 1) / (‖a x‖ / 2))
  have h1 : ∀ᶠ x' in 𝓝 x, ‖a x‖ / 2 < ‖a x'‖ :=
    ha.norm.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ x' in 𝓝 x, ‖b x'‖ < ‖b x‖ + 1 := hb.norm.eventually (Iio_mem_nhds (by linarith))
  have h3 : ∀ᶠ x' in 𝓝 x, ∀ ρ ∈ Icc 1 R, ε < ‖ρ • a x' - b x'‖ := by
    refine (isCompact_Icc (a := (1 : ℝ)) (b := R)).eventually_forall_of_forall_eventually
      fun ρ hρ => ?_
    have hc : ContinuousAt (fun z : X × ℝ => ‖z.2 • a z.1 - b z.1‖) (x, ρ) :=
      ((continuousAt_snd.smul (ha.comp (f := Prod.fst) (x := (x, ρ)) continuousAt_fst)).sub
        (hb.comp (f := Prod.fst) (x := (x, ρ)) continuousAt_fst)).norm
    exact hc.eventually (Ioi_mem_nhds (h ρ hρ.1))
  filter_upwards [h1, h2, h3] with x' e1 e2 e3 ρ hρ
  rcases le_or_gt ρ R with hρR | hρR
  · exact e3 ρ ⟨hρ, hρR⟩
  · have h4 : (|ε| + ‖b x‖ + 1) / (‖a x‖ / 2) < ρ := lt_of_le_of_lt (le_max_right _ _) hρR
    rw [div_lt_iff₀ hm] at h4
    have h5 : ρ * (‖a x‖ / 2) ≤ ρ * ‖a x'‖ := mul_le_mul_of_nonneg_left e1.le (by linarith)
    have h6 : ‖ρ • a x'‖ - ‖b x'‖ ≤ ‖ρ • a x' - b x'‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ ρ by linarith)] at h6
    linarith [le_abs_self ε]

variable {n : ℕ} (P : PolarisedManifold n)

/-- The sign of a chart squares to one. -/
theorem chartSign_mul_self (y : P.M) : chartSign P y * chartSign P y = 1 := by
  classical
  unfold chartSign Manifold.frameSign
  split_ifs <;> norm_num

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The parametrix from an angular form.** -/
theorem exists_parametrix_of_angularForm {e s : P.M → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) (hs : Continuous s)
    (hinj : ∀ x, Function.Injective (mvfderiv (𝓡∂ (n + 1)) e x))
    {pr : P.M → F →L[ℝ] F} (hprc : Continuous pr)
    (hpr : ∀ y u v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) (pr y u) =
      inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) u)
    {ε : ℝ} {O : Set (P.M × P.M)} (hOo : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O)
    (hOu : ∀ q ∈ O, q.1 ≠ q.2 →
      ¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) (e q.1 - e q.2) = 0)
    (hOb : ∀ q ∈ O, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → ∀ ρ : ℝ, 1 ≤ ρ →
      ∀ c : F, (∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e q.2 v) c = 0) →
        ε < ‖ρ • (e q.1 - e q.2) + c - s q.2‖)
    {ψ : (q : P.M × F) → TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q [⋀^Fin n]→L[ℝ] ℝ}
    (hψ : ∀ q : P.M × F, pr q.1 q.2 ≠ 0 → ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q ψ)
      (range ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F))) (extChartAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q q))
    {Θ : (q : P.M × F) → TangentSpace ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) q [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hΘ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) Θ)
    (hΘd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) Θ = 0)
    (hdψ : ∀ q : P.M × F, pr q.1 q.2 ≠ 0 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ψ q = -Θ q)
    (hψ0 : ∀ y u, ψ (y, u) ≠ 0 → ∃ ρ : ℝ, 1 ≤ ρ ∧ ‖ρ • pr y u - pr y (s y)‖ ≤ ε)
    (hΘ0 : ∀ y u, Θ (y, u) ≠ 0 → ‖pr y u - pr y (s y)‖ ≤ ε)
    (Q : P.M → ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F →
      (ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F) [⋀^Fin n]→L[ℝ] ℝ)
    (hQ : ∀ x₀, ContDiffOn ℝ ∞ (Q x₀) {p | p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      pr ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.2.1) p.2.2 ≠ 0})
    (hQeq : ∀ (x₀ : P.M) (p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F),
      p.2.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
      pr ((extChartAt (𝓡∂ (n + 1)) x₀).symm p.2.1) p.2.2 ≠ 0 → 0 < p.1 →
      Q x₀ p = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) (x₀, 0) ψ
        (p.2.1, p.1 • p.2.2)).compContinuousLinearMap
          (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F => (p.2.1, p.1 • p.2.2)) p))
    (hint : ∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1)) × F)
          (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) y y,
              mvfderiv (𝓡∂ (n + 1)) e y (v : EuclideanSpace ℝ (Fin (n + 1))))) (Q y)) =
        chartSign P y) :
    ∃ (η : P.PairForm n) (D : P.PairForm (n + 1)), IsSmoothOnTwoPoints P η ∧
      (∀ q, q.1 ≠ q.2 → (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → η q = 0) ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      (∀ q, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) →
        ∀ᶠ q' in 𝓝 q, D q' = 0) ∧
      ∀ q ∉ O, η q = 0 ∧ D q = 0 := by
  classical
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)) with hII
  set d := pairDifference P e with hd
  have hds : ContMDiff II ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) ∞ d := contMDiff_pairDifference P he
  set Ω : Set (P.M × F) := {q | pr q.1 q.2 ≠ 0}
  have hΩ : ∀ y u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) e y v) u = 0) → (y, u) ∈ Ω :=
    fun y u h h0 => h fun v => by rw [← hpr, show pr y u = 0 from h0, inner_zero_right]
  have hmiss : ∀ q ∈ O, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → ∀ ρ : ℝ, 1 ≤ ρ →
      ε < ‖ρ • pr q.2 (e q.1 - e q.2) - pr q.2 (s q.2)‖ := fun q hq hb ρ hρ => by
    have := hOb q hq hb ρ hρ (pr q.2 (ρ • (e q.1 - e q.2) - s q.2) -
      (ρ • (e q.1 - e q.2) - s q.2)) fun v => by rw [inner_sub_right, hpr, sub_self]
    have h' : ρ • (e q.1 - e q.2) + (pr q.2 (ρ • (e q.1 - e q.2) - s q.2) -
        (ρ • (e q.1 - e q.2) - s q.2)) - s q.2 = pr q.2 (ρ • (e q.1 - e q.2) - s q.2) := by abel
    rwa [h', map_sub, map_smul] at this
  -- the cut-off
  have hdc : IsClosed (diagonal P.M) := isClosed_diagonal
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) II
    hOo.isClosed_compl hdc
    (disjoint_left.2 fun q hq hq' => hq (by
      obtain ⟨a, b⟩ := q
      obtain rfl : a = b := hq'
      exact hdiag a))
  set χ : P.M × P.M → ℝ := ⇑f with hχdef
  have hχ : ContMDiff II 𝓘(ℝ) ∞ χ := f.contMDiff
  have hχO : tsupport χ ⊆ O := fun q hq => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hf0) q h) hq
  have hO : ∀ q ∈ tsupport χ, q.1 ≠ q.2 → d q ∈ Ω := fun q hq hne =>
    hΩ _ _ (hOu q (hχO hq) hne)
  set η : P.PairForm n := cutOffPullback P e χ ψ with hη
  set U₀ : Set (P.M × P.M) := interior {q | χ q = 1} ∩ O
  have hU₀ : IsOpen U₀ := isOpen_interior.inter hOo
  have hdU₀ : ∀ q : P.M × P.M, q.1 = q.2 → q ∈ U₀ := fun q hq =>
    ⟨mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hf1) q hq), by
      obtain ⟨a, b⟩ := q
      obtain rfl : a = b := hq
      exact hdiag a⟩
  set T : P.PairForm (n + 1) :=
    (-1 : ℝ) • Manifold.pullback II ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) d Θ with hT
  set D : P.PairForm (n + 1) := fun q => if q.1 = q.2 then T q else Manifold.extDeriv II η q
    with hD
  have hTs : Manifold.IsSmoothForm II T := (hΘ.pullback hds).const_smul _
  have hne : IsOpen {q : P.M × P.M | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hsep : ∀ q : P.M × P.M, q.1 ≠ q.2 → ∀ᶠ q' in 𝓝 q, D q' = Manifold.extDeriv II η q' :=
    fun q hq => eventually_of_mem (hne.mem_nhds hq) fun q' hq' => if_neg hq'
  -- near the diagonal `D` is minus the pull-back of `Θ`
  have hDU : ∀ q ∈ U₀, D q = T q := by
    intro q hq
    by_cases hqd : q.1 = q.2
    · exact if_pos hqd
    have hΩq : pr (d q).1 (d q).2 ≠ 0 := hΩ _ _ (hOu q hq.2 hqd)
    have hev : ∀ᶠ q' in 𝓝 q, η q' = Manifold.pullback II ((𝓡∂ (n + 1)).prod 𝓘(ℝ, F)) d ψ q' :=
      eventually_of_mem (isOpen_interior.mem_nhds hq.1) fun q' hq' => by
        show χ q' • _ = _
        rw [show χ q' = 1 from interior_subset (s := {p | χ p = 1}) hq', one_smul]
    rw [hD]
    simp only [if_neg hqd]
    rw [Manifold.extDeriv_congr_of_eventuallyEq hev,
      Manifold.extDeriv_pullback_apply (Eventually.of_forall fun q' => hds q')
        ((hψ _ hΩq).differentiableWithinAt (by simp))]
    ext w
    rw [Manifold.pullback_apply, hdψ _ hΩq]
    show -(Θ (d q) _) = (-1 : ℝ) * Manifold.pullback II _ d Θ q w
    rw [Manifold.pullback_apply, neg_one_mul]
  -- off the diagonal the form is smooth
  have hηs : ∀ q : P.M × P.M, q.1 ≠ q.2 → ContDiffWithinAt ℝ ∞ (Manifold.formInChartB II q η)
      (range II) (extChartAt II q q) := fun q hq => by
    refine ((contDiffOn_formInChartB_cutOffPullback P he hχ hψ hO q) _
      ⟨mem_extChartAt_target q, by rw [mem_preimage, extChartAt_to_inv]; exact hq⟩
      ).mono_of_mem_nhdsWithin (inter_mem (extChartAt_target_mem_nhdsWithin q) ?_)
    have hsymm : Tendsto (extChartAt II q).symm (𝓝[range II] (extChartAt II q q)) (𝓝 q) := by
      have := (continuousAt_extChartAt_symm (I := II) q).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hsymm (hne.mem_nhds hq)
  -- where a point is on the distinguished part of the boundary
  have hη0 : ∀ q : P.M × P.M, q.1 ≠ q.2 →
      (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) → ∀ᶠ q' in 𝓝 q, η q' = 0 := by
    intro q hq hb
    by_cases hs' : q ∈ tsupport χ
    · have ha : ContinuousAt (fun q' : P.M × P.M => pr q'.2 (e q'.1 - e q'.2)) q :=
        ((hprc.comp continuous_snd).clm_apply
          ((he.continuous.comp continuous_fst).sub (he.continuous.comp continuous_snd))).continuousAt
      have hb' : ContinuousAt (fun q' : P.M × P.M => pr q'.2 (s q'.2)) q :=
        ((hprc.comp continuous_snd).clm_apply (hs.comp continuous_snd)).continuousAt
      filter_upwards [eventually_forall_one_le_lt_norm_sub ha hb'
        (hΩ _ _ (hOu q (hχO hs') hq)) (hmiss q (hχO hs') hb)] with q' h
      have : ψ (d q') = 0 := by
        by_contra hne0
        obtain ⟨ρ, hρ, hle⟩ := hψ0 _ _ hne0
        exact absurd hle (not_le.2 (h ρ hρ))
      ext w
      show χ q' * Manifold.pullback II _ d ψ q' w = 0
      rw [Manifold.pullback_apply, this]
      exact mul_zero _
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs'] with q' hq'
      show χ q' • _ = 0
      rw [show χ q' = 0 from hq', zero_smul]
  have hD0 : ∀ q : P.M × P.M, (q.1 ∈ P.incl '' P.aPart ∨ q.2 ∈ P.incl '' P.bPart) →
      ∀ᶠ q' in 𝓝 q, D q' = 0 := by
    intro q hb
    by_cases hqd : q.1 = q.2
    · have h1 := hmiss q (hdU₀ q hqd).2 hb 1 le_rfl
      simp only [one_smul] at h1
      have hc : ContinuousAt
          (fun q' : P.M × P.M => ‖pr q'.2 (e q'.1 - e q'.2) - pr q'.2 (s q'.2)‖) q :=
        (((hprc.comp continuous_snd).clm_apply
          ((he.continuous.comp continuous_fst).sub (he.continuous.comp continuous_snd))).sub
          ((hprc.comp continuous_snd).clm_apply (hs.comp continuous_snd))).norm.continuousAt
      filter_upwards [hU₀.mem_nhds (hdU₀ q hqd), hc.eventually (Ioi_mem_nhds h1)] with q' hq' h
      have : Θ (d q') = 0 := by
        by_contra hne0
        exact absurd (hΘ0 _ _ hne0) (not_le.2 h)
      rw [hDU q' hq']
      ext w
      show (-1 : ℝ) * Manifold.pullback II _ d Θ q' w = 0
      rw [Manifold.pullback_apply, this]
      exact mul_zero _
    · filter_upwards [hsep q hqd, eventually_eventually_nhds.2 (hη0 q hqd hb)] with q' h1 h2
      rw [h1, Manifold.extDeriv_congr_of_eventuallyEq (η' := (0 : ℝ) • η)
        (h2.mono fun q'' h => h.trans (zero_smul ℝ (η q'')).symm), Manifold.extDeriv_smul]
      exact zero_smul ℝ _
  have hout : ∀ q ∉ O, η q = 0 ∧ D q = 0 := fun q hq => by
    have hqd : q.1 ≠ q.2 := fun h => hq (hdU₀ q h).2
    have h0 : ∀ᶠ q' in 𝓝 q, η q' = 0 := by
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hf0) q hq] with q' hq'
      show χ q' • _ = 0
      rw [show χ q' = 0 from hq', zero_smul]
    refine ⟨h0.self_of_nhds, ?_⟩
    rw [(hsep q hqd).self_of_nhds, Manifold.extDeriv_congr_of_eventuallyEq (η' := (0 : ℝ) • η)
      (h0.mono fun q'' h => h.trans (zero_smul ℝ (η q'')).symm), Manifold.extDeriv_smul]
    exact zero_smul ℝ _
  refine ⟨η, D, isSmoothOnTwoPoints_cutOffPullback P he hinj hχ hΩ hψ hO
      (fun x₀ => ⟨Q x₀, hQ x₀, hQeq x₀⟩), fun q hq hb => (hη0 q hq hb).self_of_nhds,
    fun y hy => ?_, ?_, ?_, fun q hq => (if_neg hq).symm, hD0, hout⟩
  · have hlim := (tendsto_integral_spherePair_cutOffPullback P he hy (hinj y)
      ((eventually_nhdsSet_iff_forall.1 hf1) (y, y) rfl) (hΩ y) (hQ y).continuousOn
      (hQeq y)).const_mul (chartSign P y)
    rwa [hint y hy, chartSign_mul_self] at hlim
  · refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun q => ?_
    by_cases hq : q.1 = q.2
    · have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := D) (η' := T) q
        (mem_extChartAt_target q) (eventually_of_mem (by
          rw [extChartAt_to_inv]
          exact hU₀.mem_nhds (hdU₀ q hq)) hDU)
      exact (hTs.contDiffWithinAt q).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (mem_range_self _))
    · have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := D)
        (η' := Manifold.extDeriv II η) q (mem_extChartAt_target q)
        (by rw [extChartAt_to_inv]; exact hsep q hq)
      exact (Manifold.contDiffWithinAt_formInChart_extDeriv hne hηs hq).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (mem_range_self _))
  · funext q
    by_cases hq : q.1 = q.2
    · rw [Manifold.extDeriv_congr_of_eqOn hU₀ hDU (hdU₀ q hq), hT, Manifold.extDeriv_smul,
        Manifold.extDeriv_pullback hΘ hds, hΘd, Manifold.pullback_zero, smul_zero]
    · rw [Manifold.extDeriv_congr_of_eventuallyEq (hsep q hq)]
      exact Manifold.extDeriv_extDeriv_apply hne hηs hq

end BVBFV
