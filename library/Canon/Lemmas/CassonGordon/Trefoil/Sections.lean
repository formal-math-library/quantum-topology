/-
Local inverses of the ratio of the Weierstrass functions of the hexagonal torus.
-/
import Canon.Lemmas.CassonGordon.Trefoil.HexAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Local inverses of the slope

The slope `℘ / ℘′` vanishes simply at the three fixed points of the turn and has simple poles at
the three zeros of `℘′`.  One radius serves local inverses at all of them, and every point where
the slope is nonzero and small, or large, is a value of these inverses.

## Main definitions

* `Knot.CassonGordon.Hex.Sections`: the data; `Knot.CassonGordon.Hex.sections`: a choice.
* `Knot.CassonGordon.Hex.nonempty_sections`: there is one.

## Main results

* `Knot.CassonGordon.Hex.nonempty_sections`.
-/

open Set Filter Topology Complex Metric
open scoped PeriodPair Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The class of a complex number in the torus. -/
def classOf (z : ℂ) : FlatTorus 2 := proj (toComplex.symm z)

theorem continuous_classOf : Continuous classOf :=
  Manifold.FlatTorus.continuous_proj.comp toComplex.symm.continuous

theorem isOpenMap_classOf : IsOpenMap classOf :=
  Manifold.FlatTorus.isOpenMap_proj.comp toComplex.symm.toHomeomorph.isOpenMap

theorem classOf_eq_iff {z w : ℂ} : classOf z = classOf w ↔ w - z ∈ hexLattice := by
  simp [classOf, proj_eq_proj_iff]

theorem turn_classOf (z : ℂ) : turn (classOf z) = classOf (omega * z) := by
  rw [classOf, turn_proj, classOf]
  refine congrArg proj (toComplex.injective ?_)
  rw [toComplex_latticeMap_turnMatrix]
  simp

theorem slope_classOf (z : ℂ) : slope (classOf z) = ratio z := by simp [classOf, slope_proj]

theorem classOf_toComplex (x : Plane) : classOf (toComplex x) = proj x := by simp [classOf]

/-- The three fixed points of the turn, in the plane. -/
def fixedLift : Fin 3 → ℂ := ![0, (2 + omega) / 3, -((2 + omega) / 3)]

/-- The three fixed points of the turn. -/
def fixedPoint (j : Fin 3) : FlatTorus 2 := classOf (fixedLift j)

theorem classOf_two_add_omega_div : classOf ((2 + omega) / 3) = cusp := by
  rw [cusp, ← classOf_toComplex]
  refine congrArg classOf ?_
  simp [toComplex_apply]
  ring

theorem fixedPoint_eq : fixedPoint = ![0, cusp, -cusp] := by
  funext j
  fin_cases j
  · simp [fixedPoint, fixedLift, classOf, Manifold.FlatTorus.proj_zero]
  · exact classOf_two_add_omega_div
  · show classOf (-((2 + omega) / 3)) = -cusp
    rw [← classOf_two_add_omega_div, classOf, classOf, map_neg, proj_neg]

theorem turn_fixedPoint (j : Fin 3) : turn (fixedPoint j) = fixedPoint j := by
  rw [fixedPoint_eq]
  fin_cases j <;> simp [turn_zero, turn_cusp, turn_neg]

theorem fixedPoint_injective : Function.Injective fixedPoint := by
  rw [fixedPoint_eq]
  have h1 := cusp_ne_zero
  have h2 := cusp_ne_neg
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem classOf_half : classOf (1 / 2) = halfPoint := by
  rw [halfPoint, ← classOf_toComplex]
  refine congrArg classOf ?_
  simp [toComplex_apply]

theorem slope_ne_zero_iff {p : FlatTorus 2} :
    slope p ≠ 0 ↔ p ≠ 0 ∧ wp p ≠ 0 ∧ wpd p ≠ 0 := by
  refine ⟨fun h => ⟨?_, fun h' => h (by simp [slope, h']), fun h' => h (by simp [slope, h'])⟩,
    fun h => div_ne_zero h.2.1 h.2.2⟩
  rintro rfl
  exact h (by simp [slope, wp, wpd, ← Manifold.FlatTorus.proj_zero (d := 2),
    periodic_eq periods.weierstrassP_add_coe, periodic_eq periods.derivWeierstrassP_add_coe])

theorem continuousAt_slope {p : FlatTorus 2} (hp : p ≠ 0) (hd : wpd p ≠ 0) :
    ContinuousAt slope p :=
  (continuousAt_wp hp).1.div (continuousAt_wp hp).2 hd

theorem isOpen_slope_ne_zero : IsOpen {p : FlatTorus 2 | slope p ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨h0, hw, hd⟩ := slope_ne_zero_iff.1 hp
  exact (continuousAt_slope h0 hd).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hp)

/-- A neighbourhood of a simple zero of an analytic function and an analytic inverse on a
ball about zero. -/
theorem exists_inverse {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (hd : deriv f a ≠ 0)
    (h0 : f a = 0) :
    ∃ (U : Set ℂ) (r : ℝ) (φ : ℂ → ℂ), U ∈ 𝓝 a ∧ 0 < r ∧ φ 0 = a ∧
      AnalyticOnNhd ℂ φ (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, f (φ z) = z) ∧
      ∀ w ∈ U, f w ∈ ball (0 : ℂ) r → φ (f w) = w := by
  let e := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let P := e.toOpenPartialHomeomorph f
  have hφ : AnalyticAt ℂ P.symm 0 := by
    have := hf.analyticAt_localInverse hd
    rwa [h0] at this
  have ha : a ∈ P.source := e.mem_toOpenPartialHomeomorph_source
  have hmem : (0 : ℂ) ∈ P.target := h0 ▸ P.map_source ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (P.open_target.mem_nhds hmem) hφ.eventually_analyticAt)
  refine ⟨P.source, r, P.symm, P.open_source.mem_nhds ha, hr, ?_, fun z hz => (hball hz).2,
    fun z hz => P.right_inv (hball hz).1, fun w hw _ => P.left_inv hw⟩
  rw [← h0]
  exact P.left_inv ha

theorem analyticAt_invRatio : AnalyticAt ℂ (fun z => periods.derivWeierstrassP z / ℘[periods] z)
    (1 / 2) ∧ deriv (fun z => periods.derivWeierstrassP z / ℘[periods] z) (1 / 2) ≠ 0 ∧
    periods.derivWeierstrassP (1 / 2) = 0 ∧ ℘[periods] (1 / 2) ≠ 0 := by
  have hΛ : (1 / 2 : ℂ) ∉ hexLattice := periods.ω₁_div_two_notMem_lattice
  have hd0 : periods.derivWeierstrassP (1 / 2) = 0 := by
    have := wpd_halfPoint
    rwa [← classOf_half, classOf, wpd_proj, ContinuousLinearEquiv.apply_symm_apply] at this
  have hp0 : ℘[periods] (1 / 2) ≠ 0 := by
    have := wp_halfPoint_ne_zero
    rwa [← classOf_half, classOf, wp_proj, ContinuousLinearEquiv.apply_symm_apply] at this
  refine ⟨(periods.analyticOnNhd_derivWeierstrassP _ hΛ).div
    (periods.analyticOnNhd_weierstrassP _ hΛ) hp0, ?_, hd0, hp0⟩
  rw [((differentiableAt_deriv hΛ).hasDerivAt.fun_div (hasDerivAt hΛ) hp0).deriv, hd0]
  simp only [zero_mul, sub_zero]
  exact div_ne_zero (mul_ne_zero ((deriv_ne_zero_or hΛ).resolve_left (not_not.2 hd0)) hp0)
    (pow_ne_zero 2 hp0)

/-- Local inverses of the slope at its zeros and at one of its poles, with one radius. -/
structure Sections where
  /-- The radius. -/
  r : ℝ
  /-- The inverses at the zeros, in the plane. -/
  φ : Fin 3 → ℂ → ℂ
  /-- The inverse of the reciprocal slope at the half period, in the plane. -/
  ψ : ℂ → ℂ
  r_pos : 0 < r
  r_lt_one : r < 1
  φ_zero : ∀ j, φ j 0 = fixedLift j
  ψ_zero : ψ 0 = 1 / 2
  analytic_φ : ∀ j, AnalyticOnNhd ℂ (φ j) (ball 0 r)
  analytic_ψ : AnalyticOnNhd ℂ ψ (ball 0 r)
  ratio_φ : ∀ j, ∀ z ∈ ball (0 : ℂ) r, ratio (φ j z) = z
  ratio_ψ : ∀ z ∈ ball (0 : ℂ) r, ratio (ψ z) = z⁻¹
  φ_mem : ∀ j, ∀ z ∈ ball (0 : ℂ) r,
    φ j z ∈ hexLattice ∨ periods.derivWeierstrassP (φ j z) ≠ 0
  ψ_notMem : ∀ z ∈ ball (0 : ℂ) r, ψ z ∉ hexLattice
  turn_φ : ∀ j, ∀ z ∈ ball (0 : ℂ) r, classOf (omega * φ j z) = classOf (φ j (omega * z))
  small : ∀ p : FlatTorus 2, slope p ≠ 0 → ‖slope p‖ < r → ∃ j, p = classOf (φ j (slope p))
  large : ∀ p : FlatTorus 2, slope p ≠ 0 → r⁻¹ < ‖slope p‖ →
    ∃ k : ℕ, k < 3 ∧ p = turn^[k] (classOf (ψ (omega ^ k / slope p)))

/-- **Such sections exist.** -/
theorem nonempty_sections : Nonempty Sections := by
  classical
  have hz : ∀ j, fixedLift j ∈ hexLattice ∨ ℘[periods] (fixedLift j) = 0 := fun j => by
    have h0 : ℘[periods] ((2 + omega) / 3) = 0 := by
      have := wp_cusp
      rwa [← classOf_two_add_omega_div, classOf, wp_proj,
        ContinuousLinearEquiv.apply_symm_apply] at this
    fin_cases j
    · exact .inl (zero_mem _)
    · exact .inr h0
    · exact .inr ((periods.weierstrassP_neg _).trans h0)
  have hz' : ∀ j, fixedLift j ∈ hexLattice ∨ periods.derivWeierstrassP (fixedLift j) ≠ 0 :=
    fun j => by
      by_cases hl : fixedLift j ∈ hexLattice
      · exact .inl hl
      · refine .inr fun h => g₃_ne_zero ?_
        have := deriv_sq hl
        rw [h, (hz j).resolve_left hl] at this
        simpa using this.symm
  have h0 : ∀ j, ratio (fixedLift j) = 0 := fun j => by
    rcases hz j with h | h
    · have h1 := periods.weierstrassP_coe ⟨_, h⟩
      simp only at h1
      simp [ratio, h1]
    · simp [ratio, h]
  choose U r φ hU hr hφ0 hφa hφr hφl using fun j =>
    exists_inverse (analyticAt_ratio (hz' j)) (deriv_ratio_ne_zero (hz j)) (h0 j)
  obtain ⟨ha, hd, hd0, hp0⟩ := analyticAt_invRatio
  obtain ⟨V, r', ψ, hV, hr', hψ0, hψa, hψr, hψl⟩ := exists_inverse ha hd (by rw [hd0, zero_div])
  have hgood : ∀ j, ∀ᶠ w in 𝓝 (fixedLift j), w ∈ hexLattice ∨ periods.derivWeierstrassP w ≠ 0 := by
    intro j
    by_cases hl : fixedLift j ∈ hexLattice
    · have hev := periods.compl_lattice_sdiff_singleton_mem_nhds (fixedLift j)
      have hlim : Tendsto (fun w : ℂ => w - fixedLift j) (𝓝 (fixedLift j)) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (fixedLift j))).sub_const (fixedLift j)
      have hQ : ∀ᶠ v in 𝓝 (0 : ℂ), -2 + v ^ 3 * periods.derivWeierstrassPExcept 0 v ≠ 0 := by
        have : ContinuousAt (fun v => -2 + v ^ 3 * periods.derivWeierstrassPExcept 0 v) 0 :=
          (analyticAt_const.add ((analyticAt_id.pow 3).mul
            (periods.analyticAt_derivWeierstrassPExcept 0))).continuousAt
        exact this.eventually_ne (by simp)
      filter_upwards [hev, hlim.eventually hQ] with w hw hw'
      by_cases hwl : w = fixedLift j
      · exact .inl (hwl ▸ hl)
      · refine .inr fun h => hw' ?_
        have hne : w - fixedLift j ≠ 0 := sub_ne_zero.2 hwl
        have h1 := (periods.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ (w - fixedLift j)).symm
        rw [show periods.derivWeierstrassP (w - fixedLift j) = periods.derivWeierstrassP w from
          periods.derivWeierstrassP_sub_coe w ⟨_, hl⟩, h] at h1
        field_simp at h1
        linear_combination -h1
    · exact ((differentiableAt_deriv hl).continuousAt.eventually_ne
        ((hz' j).resolve_left hl)).mono fun w hw => .inr hw
  -- the translates of the small neighbourhoods cover a small sublevel set
  have hevφ : ∀ j, ∀ᶠ z in 𝓝 (0 : ℂ), φ j z ∈ U j ∧
      (φ j z ∈ hexLattice ∨ periods.derivWeierstrassP (φ j z) ≠ 0) ∧
      classOf (omega * φ j z) ∈ classOf '' U j := fun j => by
    have hc : ContinuousAt (φ j) 0 := (hφa j 0 (mem_ball_self (hr j))).continuousAt
    have hmem : classOf (omega * φ j 0) ∈ interior (classOf '' U j) := by
      rw [hφ0, ← turn_classOf, show classOf (fixedLift j) = fixedPoint j from rfl, turn_fixedPoint]
      exact mem_interior_iff_mem_nhds.2 (isOpenMap_classOf.image_mem_nhds (hU j))
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), classOf (omega * φ j z) ∈ classOf '' U j :=
      ((continuous_classOf.comp (continuous_const_mul omega)).continuousAt.comp
        hc).preimage_mem_nhds
        (mem_of_superset (isOpen_interior.mem_nhds hmem) interior_subset)
    exact (hc.eventually (by rw [hφ0]; exact hU j)).and
      ((hc.eventually (by rw [hφ0]; exact hgood j)).and h3)
  have hevψ : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∉ hexLattice :=
    (hψa 0 (mem_ball_self hr')).continuousAt.eventually
      (by rw [hψ0]; exact eventually_notMem periods.ω₁_div_two_notMem_lattice)
  -- neighbourhoods of the six points on which the slope is small, or large
  have hnearU : ∀ j, ∃ U' ∈ 𝓝 (fixedLift j), U' ⊆ U j ∧ ∀ w ∈ U', ‖ratio w‖ < 1 := fun j =>
    ⟨_, inter_mem (hU j) ((analyticAt_ratio (hz' j)).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ one_pos)), inter_subset_left, fun w hw => by simpa [h0 j] using hw.2⟩
  choose U' hU' hU'U hU'1 using hnearU
  obtain ⟨V', hV', hV'V, hV'1⟩ : ∃ V' ∈ 𝓝 (1 / 2 : ℂ), V' ⊆ V ∧
      ∀ w ∈ V', ‖periods.derivWeierstrassP w / ℘[periods] w‖ < 1 :=
    ⟨_, inter_mem hV (ha.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos)),
      inter_subset_left, fun w hw => by
        have h := hw.2
        rw [mem_preimage, hd0, zero_div, mem_ball_zero_iff] at h
        exact h⟩
  -- the part of the torus away from the six points
  let O : Set (FlatTorus 2) := (⋃ j, interior (classOf '' U' j)) ∪
    ⋃ k : Fin 3, turn^[(k : ℕ)] '' interior (classOf '' V')
  have hturnOpen : IsOpenMap turn := by
    intro s hs
    rw [show turn '' s = (turn ∘ turn) ⁻¹' s from congrFun (image_eq_preimage_of_inverse
      (f := turn) (g := turn ∘ turn) (fun p => turn_turn_turn p) fun p => turn_turn_turn p) s]
    exact hs.preimage (continuous_turn.comp continuous_turn)
  have hiter : ∀ (k : ℕ) (s : Set (FlatTorus 2)), IsOpen s → IsOpen (turn^[k] '' s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      rw [Function.iterate_succ', image_comp]
      exact hturnOpen _ (ih s hs)
  have hOo : IsOpen O := (isOpen_iUnion fun _ => isOpen_interior).union
    (isOpen_iUnion fun k => hiter _ _ isOpen_interior)
  have hfix : ∀ j, fixedPoint j ∈ O := fun j => .inl (mem_iUnion.2
    ⟨j, mem_interior_iff_mem_nhds.2 (isOpenMap_classOf.image_mem_nhds (hU' j))⟩)
  have hhalf : ∀ k : Fin 3, turn^[(k : ℕ)] halfPoint ∈ O := fun k => .inr (mem_iUnion.2
    ⟨k, _, by
      rw [← classOf_half]
      exact mem_interior_iff_mem_nhds.2 (isOpenMap_classOf.image_mem_nhds hV'), rfl⟩)
  have hne : ∀ p ∉ O, slope p ≠ 0 := fun p hp => by
    have h0' : p ≠ 0 := fun h => hp (by simpa [fixedPoint_eq, h] using hfix 0)
    refine slope_ne_zero_iff.2 ⟨h0', fun h => ?_, fun h => ?_⟩
    · rcases (wp_eq_zero_iff h0').1 h with rfl | rfl
      · exact hp (by simpa [fixedPoint_eq] using hfix 1)
      · exact hp (by simpa [fixedPoint_eq] using hfix 2)
    · rcases (wpd_eq_zero_iff h0').1 h with rfl | rfl | rfl
      · exact hp (hhalf 0)
      · exact hp (hhalf 1)
      · exact hp (hhalf 2)
  obtain ⟨B, hB, hBlow, hBhigh⟩ : ∃ B : ℝ, 1 ≤ B ∧ (∀ p ∉ O, B⁻¹ ≤ ‖slope p‖) ∧
      ∀ p ∉ O, ‖slope p‖ ≤ B := by
    have hc : ContinuousOn slope Oᶜ := fun p hp =>
      (continuousAt_slope (slope_ne_zero_iff.1 (hne p hp)).1
        (slope_ne_zero_iff.1 (hne p hp)).2.2).continuousWithinAt
    obtain ⟨B₁, hB₁⟩ := (hOo.isClosed_compl.isCompact.image_of_continuousOn
      (hc.inv₀ fun p hp => hne p hp)).isBounded.exists_norm_le
    obtain ⟨B₂, hB₂⟩ := (hOo.isClosed_compl.isCompact.image_of_continuousOn
      hc).isBounded.exists_norm_le
    refine ⟨max 1 (max B₁ B₂), le_max_left _ _, fun p hp => ?_, fun p hp => ?_⟩
    · have h1 : ‖(slope p)⁻¹‖ ≤ max 1 (max B₁ B₂) :=
        (hB₁ _ ⟨p, hp, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      rw [norm_inv] at h1
      exact inv_le_of_inv_le₀ (norm_pos_iff.2 (hne p hp)) h1
    · exact (hB₂ _ ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (eventually_all.2 hevφ) hevψ)
  obtain ⟨R, hR0, hRρ, hRr, hRr', hRB, hR1⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧ (∀ j, R ≤ r j) ∧ R ≤ r' ∧
      R ≤ B⁻¹ ∧ R < 1 := by
    refine ⟨min (min ρ r') (min (Finset.univ.inf' Finset.univ_nonempty r) (B⁻¹ / 2)), ?_,
      (min_le_left _ _).trans (min_le_left _ _), fun j => ((min_le_right _ _).trans
        (min_le_left _ _)).trans (Finset.inf'_le r (Finset.mem_univ j)),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · exact lt_min (lt_min hρ hr') (lt_min ((Finset.lt_inf'_iff _).2 fun j _ => hr j)
        (by positivity))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (half_le_self (inv_nonneg.2 (zero_le_one.trans hB)))
    · refine ((min_le_right _ _).trans (min_le_right _ _)).trans_lt ?_
      have := inv_le_one_of_one_le₀ hB
      linarith
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) R → z ∈ ball (0 : ℂ) ρ := fun h =>
    ball_subset_ball hRρ h
  refine ⟨{
    r := R, φ := φ, ψ := ψ, r_pos := hR0, r_lt_one := hR1, φ_zero := hφ0, ψ_zero := hψ0
    analytic_φ := fun j => (hφa j).mono (ball_subset_ball (hRr j))
    analytic_ψ := hψa.mono (ball_subset_ball hRr')
    ratio_φ := fun j z hz => hφr j z (ball_subset_ball (hRr j) hz)
    ratio_ψ := fun z hz => ?_
    φ_mem := fun j z hz => ((hρball (hball hz)).1 j).2.1
    ψ_notMem := fun z hz => (hρball (hball hz)).2
    turn_φ := fun j z hz => ?_
    small := fun p hp hps => ?_
    large := fun p hp hpl => ?_ }⟩
  · have h1 := congrArg (·⁻¹) (hψr z (ball_subset_ball hRr' hz))
    simpa [ratio, inv_div] using h1
  · obtain ⟨w, hw, he⟩ := ((hρball (hball hz)).1 j).2.2
    have h1 : ratio w = omega * z := by
      rw [← slope_classOf, he, ← turn_classOf, slope_turn, slope_classOf,
        hφr j z (ball_subset_ball (hRr j) hz)]
    rw [← he, ← h1, hφl j w hw]
    rw [h1]
    refine ball_subset_ball (hRr j) ?_
    simpa using hz
  · by_cases hO : p ∈ O
    · rcases hO with hO | hO
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hO
        obtain ⟨w, hw, rfl⟩ := interior_subset hj
        rw [slope_classOf] at hps ⊢
        exact ⟨j, by rw [hφl j w (hU'U j hw) (by simpa using hps.trans_le (hRr j))]⟩
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hO
        obtain ⟨w, hw, rfl⟩ := interior_subset hq
        rw [slope_turn_iterate, norm_mul, norm_pow, norm_omega, one_pow, one_mul, slope_classOf]
          at hps
        have h1 : ratio w ≠ 0 := fun h => hp (norm_eq_zero.1 (by
          rw [slope_turn_iterate, norm_mul, norm_pow, norm_omega, one_pow, one_mul, slope_classOf,
            h, norm_zero]))
        have h2 := hV'1 w hw
        rw [← inv_div, norm_inv] at h2
        replace h2 : 1 < ‖ratio w‖ := (inv_lt_one₀ (norm_pos_iff.2 h1)).1 h2
        exact absurd (h2.trans (hps.trans hR1)) (lt_irrefl _)
    · exact absurd (hps.trans_le (hRB.trans (hBlow p hO))) (lt_irrefl _)
  · have hB' : B ≤ R⁻¹ := (le_inv_comm₀ (one_pos.trans_le hB) hR0).2 hRB
    by_cases hO : p ∈ O
    · rcases hO with hO | hO
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hO
        obtain ⟨w, hw, rfl⟩ := interior_subset hj
        rw [slope_classOf] at hpl
        exact absurd ((hpl.trans (hU'1 j w hw)).trans_le (hB.trans hB')) (lt_irrefl _)
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hO
        obtain ⟨w, hw, rfl⟩ := interior_subset hq
        rw [slope_turn_iterate, slope_classOf] at hp hpl ⊢
        refine ⟨k, k.2, ?_⟩
        have h1 : omega ^ (k : ℕ) / (omega ^ (k : ℕ) * ratio w) =
            periods.derivWeierstrassP w / ℘[periods] w := by
          rw [div_mul_eq_div_div, div_self (pow_ne_zero _ omega_ne_zero), one_div, ratio, inv_div]
        rw [h1, hψl w (hV'V hw)]
        refine ball_subset_ball hRr' ?_
        rw [mem_ball_zero_iff, ← inv_div, norm_inv]
        rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul] at hpl
        exact inv_lt_of_inv_lt₀ hR0 hpl
    · exact absurd (hpl.trans_le ((hBhigh p hO).trans hB')) (lt_irrefl _)

/-- A choice of sections. -/
def sections : Sections := Classical.choice nonempty_sections

end Knot.CassonGordon.Hex

end
