/-
The slices of a moving solution with bounded velocity in the second order.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingLimit

/-!
# The slices of a moving solution

Let the velocity `b` of a solution along a path of frames be bounded in the supremum on an
interval off the bad time and square integrable there in the first order.  The connection is then
bounded in the first order.  By the elliptic estimate its second order is bounded by the first
order of `b` and of the coderivative of `S⁻¹ B`, whose derivative in time costs the second order
of `B`, so Grönwall bounds it.

* `FarTopology.InstantonClosed.IsMovingCrossing.exists_formJet_two_le`: the bound.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

/-- A function bounded by a second one of bounded integrals and a multiple of its integral from a
time has bounded integrals from that time. -/
theorem exists_abs_integral_le_of_le_abs_integral {f p : ℝ → ℝ} {c d r L C : ℝ} (hr : r ∈ Ioo c d)
    (hL : 0 ≤ L) (hf : ContinuousOn f (Ioo c d)) (hf0 : ∀ x ∈ Ioo c d, 0 ≤ f x)
    (hp : ContinuousOn p (Ioo c d)) (hp0 : ∀ x ∈ Ioo c d, 0 ≤ p x)
    (hpC : ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d → ∫ x in s..t, p x ≤ C)
    (h : ∀ x ∈ Ioo c d, f x ≤ p x + L * |∫ y in r..x, f y|) :
    ∀ x ∈ Ioo c d, |∫ y in r..x, f y| ≤ Real.exp (L * (d - c)) * C := by
  intro x hx
  rcases le_total r x with hle | hle
  · have hI : Icc r x ⊆ Ioo c d := uIcc_of_le hle ▸ ordConnected_Ioo.uIcc_subset hr hx
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun y hy => hf0 y (hI hy))]
    refine (intervalIntegral_le_of_le_add hle hL (hf.mono hI)
      ((hp.mono hI).intervalIntegrable_of_Icc hle) (fun y hy => hp0 y (hI (Ioo_subset_Icc_self hy)))
      fun y hy => ?_).trans (mul_le_mul ?_ (hpC r x hle hI)
        (intervalIntegral.integral_nonneg hle fun y hy => hp0 y (hI hy)) (Real.exp_pos _).le)
    · refine (h y (hI (Ioo_subset_Icc_self hy))).trans_eq ?_
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hy.1.le fun z hz =>
        hf0 z (hI ⟨hz.1, hz.2.trans hy.2.le⟩))]
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.2, hr.1]) hL)
  · have hI : Icc x r ⊆ Ioo c d := uIcc_of_ge hle ▸ ordConnected_Ioo.uIcc_subset hr hx
    rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hle fun y hy => hf0 y (hI hy))]
    refine (intervalIntegral_le_of_le_add_right hle hL (hf.mono hI)
      ((hp.mono hI).intervalIntegrable_of_Icc hle) (fun y hy => hp0 y (hI (Ioo_subset_Icc_self hy)))
      fun y hy => ?_).trans (mul_le_mul ?_ (hpC x r hle hI)
        (intervalIntegral.integral_nonneg hle fun y hy => hp0 y (hI hy)) (Real.exp_pos _).le)
    · refine (h y (hI (Ioo_subset_Icc_self hy))).trans_eq ?_
      rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hy.2.le fun z hz =>
          hf0 z (hI ⟨hy.1.le.trans hz.1, hz.2⟩))]
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.1, hr.2]) hL)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth path of connections on an open set of times agrees, with its velocity, on each
interval inside it with one on the whole line. -/
theorem exists_smooth_model_Icc {S : Set ℝ} (hS : IsOpen S) {s t : ℝ} (hst : s ≤ t)
    (hI : Icc s t ⊆ S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ r ∈ S, IsConnection (A r)) :
    ∃ Ã : ℝ → Form M, IsSmoothPath Ã ∧ (∀ r, IsConnection (Ã r)) ∧
      ∀ r ∈ Icc s t, Ã r = A r ∧ formVelocity Ã r = formVelocity A r := by
  obtain ⟨δ, hδ, hδS⟩ := isCompact_Icc.exists_cthickening_subset_open hS hI
  let χ : ContDiffBump ((s + t) / 2) :=
    ⟨(t - s) / 2 + δ / 2, (t - s) / 2 + δ, by linarith, by linarith⟩
  set σ : ℝ → ℝ := fun r => (s + t) / 2 + χ r * (r - (s + t) / 2)
  have hσS : ∀ r, σ r ∈ S := fun r => hδS <| by
    have hm : |σ r - (s + t) / 2| ≤ (t - s) / 2 + δ := by
      simp only [σ, add_sub_cancel_left, abs_mul]
      rcases lt_or_ge |r - (s + t) / 2| ((t - s) / 2 + δ) with h | h
      · exact (mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one)).trans h.le
      · rw [χ.zero_of_le_dist (by rwa [Real.dist_eq])]
        simpa using (show 0 ≤ (t - s) / 2 + δ by linarith)
    rw [abs_le] at hm
    refine Metric.mem_cthickening_of_dist_le (σ r) (max s (min t (σ r))) δ _
      ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases max_cases s (min t (σ r)) with h | h <;> rcases min_cases t (σ r) with h' | h' <;>
      constructor <;> linarith [h.1, h.2, h'.1, h'.2, hm.1, hm.2]
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  refine ⟨fun r => A (σ r), fun i => (hA i).comp_contMDiff
    ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) fun p => ⟨hσS p.1, trivial⟩,
    fun r => hA' _ (hσS r), fun r hr => ?_⟩
  have heq : ∀ᶠ z in 𝓝 r, (fun z => A (σ z)) z = A z := by
    filter_upwards [Icc_mem_nhds (show r - δ / 2 < r by linarith) (show r < r + δ / 2 by linarith)]
      with z hz
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only [χ] <;> linarith [hz.1, hz.2, hr.1, hr.2])
    simp only [σ, h1, one_mul, add_sub_cancel]
  exact ⟨heq.self_of_nhds, funext fun i => funext fun x => Filter.EventuallyEq.deriv_eq
    (heq.mono fun z hz => congrFun (congrFun hz i) x)⟩

/-- The coderivative of the trivial connection is additive. -/
theorem covAdjoint_zero_add {e : OrientedFrame o} {u v : Form M} (hu : IsConnection u)
    (hv : IsConnection v) :
    covAdjoint e 0 (u + v) = covAdjoint e 0 u + covAdjoint e 0 v := by
  have h := congrArg Prod.fst (extendedHessian_add e 0
    (u := ((0 : M → ℍ[ℝ]), u)) (v := ((0 : M → ℍ[ℝ]), v))
    ⟨contMDiff_const, fun _ => by simp, hu⟩ ⟨contMDiff_const, fun _ => by simp, hv⟩)
  simpa [extendedHessian] using h

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The coderivative of the trivial connection loses one order. -/
theorem exists_jetNorm_covAdjoint_le (e : OrientedFrame o) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ b : Form M, IsConnection b →
      jetNorm e.toFun k (covAdjoint e 0 b) ≤ C * formJet e (k + 1) b := by
  obtain ⟨B, hB, hB'⟩ := exists_jetNorm_firstOrder_le e.isFrame k
    (Z := fun i _ => hessianSymbol i) (fun _ => contMDiff_const)
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const)
  obtain ⟨C, hC, hC'⟩ := exists_jetNorm_pairVec_le (e := e) (k + 1)
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0
  refine ⟨‖π₀‖ * (B * C), by positivity, fun b hb => ?_⟩
  have hd := isSmoothFamily_covAdjoint_starCovCurl (e := e) (w := fun _ => b)
    fun a => (hb a).1.comp contMDiff_snd
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
      (pairVec ((covAdjoint e 0 b, starCovCurl e 0 b) : Pair M)) :=
    contMDiff_pairVec (contMDiff_slice hd.1 0) fun a => contMDiff_slice (hd.2 a) 0
  rw [show covAdjoint e 0 b = fun x =>
      π₀ (pairVec ((covAdjoint e 0 b, starCovCurl e 0 b) : Pair M) x) from
    funext fun x => by simp [π₀, pairVec]]
  refine (jetNorm_clm_le e.isFrame π₀ k hs).trans ?_
  rw [mul_assoc ‖π₀‖, mul_assoc B, ← systemApply_pairVec fun a => (hb a).1]
  refine mul_le_mul_of_nonneg_left ((hB' _ (contMDiff_pairVec contMDiff_const
    fun a => (hb a).1)).trans (mul_le_mul_of_nonneg_left ?_ hB)) (norm_nonneg _)
  refine (hC' (0 : M → ℍ[ℝ]) _ contMDiff_const fun a => (hb a).1).trans_eq ?_
  rw [jetNorm_zero_fun, zero_add]

variable [T2Space M]

variable {e : OrientedFrame o} {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) {R : ℝ}
  (hR : 0 ≤ R) (hFR : ∀ t, F t = F (max (-R) (min R t))) {G G' : ℝ → Form M → Form M}
  {D : ℝ → Form M → Form M → Form M} {K : ℕ → ℝ} (hG : IsGaugeGradientPath e G G' D K)
  {B : ℝ → Form M} {a b t₀ : ℝ} (hc : IsMovingCrossing e F G B a b t₀)

omit [T2Space M] in
/-- The jet norms of a smooth path of connections and of its velocity are continuous on an open
set of times. -/
theorem continuousOn_formJet {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
    (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
      (S ×ˢ univ))
    (hA' : ∀ r ∈ S, IsConnection (A r)) (e : OrientedFrame o) (k : ℕ) :
    ContinuousOn (fun x => formJet e k (A x)) S ∧
      ContinuousOn (fun x => formJet e k (formVelocity A x)) S := by
  constructor <;> intro x hx <;> obtain ⟨A', h1, -, heq⟩ := exists_smooth_model hS hx hA hA'
  · exact ((continuous_formJet h1 k).continuousAt.congr
      (heq.mono fun y hy => congrArg (formJet e k) hy)).continuousWithinAt
  · refine ((continuous_formJet (isSmoothPath_formVelocity h1) k).continuousAt.congr
      ((eventually_formVelocity_iterate_eq heq 1).mono fun y hy =>
        congrArg (formJet e k) ?_)).continuousWithinAt
    simpa using hy

variable {c d r : ℝ} (hJ : Ioo c d ⊆ Ioo a b \ {t₀}) (hr : r ∈ Ioo c d) {C₁ : ℝ}
  (hb1 : ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d →
    ∫ x in s..t, formJet e 1 (formVelocity B x) ^ 2 ≤ C₁)

include hc hJ hr

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A smooth path on the line that is the solution on the segment to a time from a given one. -/
theorem IsMovingCrossing.exists_segment_model {x : ℝ} (hx : x ∈ Ioo c d) :
    ∃ B' : ℝ → Form M, IsSmoothPath B' ∧ (∀ y, IsConnection (B' y)) ∧ |x - r| ≤ d - c ∧
      uIcc r x ⊆ Ioo c d ∧ ∀ y ∈ uIcc r x, B' y = B y ∧ formVelocity B' y = formVelocity B y := by
  have hsub : uIcc r x ⊆ Ioo c d := ordConnected_Ioo.uIcc_subset hr hx
  obtain ⟨B', h1, h2, h3⟩ := exists_smooth_model_Icc (isOpen_Ioo.sdiff isClosed_singleton)
    (s := min r x) (t := max r x) min_le_max (hsub.trans hJ) hc.contMDiffOn hc.isConnection
  exact ⟨B', h1, h2, abs_le.2 ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.1]⟩, hsub, h3⟩

include hb1

omit hc hJ [CompactSpace M] [T2Space M] in
/-- The integrals of the square of the first order of the velocity from a time. -/
theorem abs_integral_velocity_le {x : ℝ} (hx : x ∈ Ioo c d) :
    |∫ y in r..x, formJet e 1 (formVelocity B y) ^ 2| ≤ C₁ := by
  have hsub : uIcc r x ⊆ Ioo c d := ordConnected_Ioo.uIcc_subset hr hx
  rcases le_total r x with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun y _ => sq_nonneg _)]
    exact hb1 r x h (uIcc_of_le h ▸ hsub)
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg h fun y _ => sq_nonneg _)]
    exact hb1 x r h (uIcc_of_ge h ▸ hsub)

/-- **The first order of the connection is bounded.** -/
theorem IsMovingCrossing.exists_formJet_one_le :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x ∈ Ioo c d, formJet e 1 (B x) ≤ J := by
  obtain ⟨Y, hY, hgrow⟩ := exists_formJet_growth (e := e) 1 (d - c)
  refine ⟨√(Y * (formJet e 1 (B r) ^ 2 + C₁)), Real.sqrt_nonneg _, fun x hx => ?_⟩
  obtain ⟨B', h1, -, hlen, -, heq⟩ := hc.exists_segment_model hJ hr hx
  have h := hgrow B' h1 r x hlen
  rw [(heq x right_mem_uIcc).1, (heq r left_mem_uIcc).1,
    intervalIntegral.integral_congr (g := fun y => formJet e 1 (formVelocity B y) ^ 2)
      fun y hy => by simp only [(heq y hy).2]] at h
  exact Real.le_sqrt_of_sq_le (h.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_integral_velocity_le hr hb1 hx)) hY))

include hF hR hFR hG

/-- **The growth of the coderivative of `S⁻¹ B`**: it costs the second order of `B`. -/
theorem IsMovingCrossing.exists_coderivative_sq_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Ioo c d,
      jetNorm e.toFun 1 (covAdjoint e 0 (matForm (frameStarInv e (F x)) (B x))) ^ 2 ≤
        A * (1 + |∫ y in r..x, formJet e 2 (B y) ^ 2|) := by
  obtain ⟨J₁, hJ₁0, hJ₁⟩ := hc.exists_formJet_one_le hJ hr hb1
  obtain ⟨V, R₀, hV, hR₀, hbd⟩ := hc.exists_bounds
  obtain ⟨U₁, hU₁, hmat₁⟩ := exists_formJet_unmoved_le (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) hR (fun _ _ => hFR) 1
  obtain ⟨w₀, hw₀, hsup⟩ := exists_norm_unmovedVelocity_le (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) hR (fun _ _ => hFR)
  obtain ⟨Y, hY, hgrow⟩ := exists_jetNorm_growth (P := ℍ[ℝ]) e 1 (d - c)
  obtain ⟨N, hN, hcov⟩ := exists_jetNorm_covAdjoint_le e 1
  have hTs : ∀ i j, IsSmoothFamily fun t x => frameStarInv e (F t) x i j :=
    isSmoothFamily_frameStarInv hF
  set Td : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t x i j => timePartial (fun s y => frameStarInv e (F s) y i j) t x
  obtain ⟨U, hU, hmat⟩ := exists_formJet_matForm_le e (isCompact_Icc (a := c) (b := d))
    (T := Td) (fun i j => contMDiff_timeDeriv (hTs i j)) 2
  set Q₀ := 6 * R₀ * U₁
  set Q₁ := 6 * (w₀ * V) * J₁
  have hQ0 : 0 ≤ Q₀ := by positivity
  have hQ1 : 0 ≤ Q₁ := by positivity
  have hNU : 0 ≤ N * U := by positivity
  set a₀ := N * U + Q₀ + Q₁
  set q := fun x => formJet e 1 (formVelocity B x)
  set pr := jetNorm e.toFun 1 (covAdjoint e 0 (matForm (frameStarInv e (F r)) (B r)))
  have hcd : 0 ≤ d - c := by linarith [hr.1, hr.2]
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (abs_integral_velocity_le hr hb1 hr)
  refine ⟨Y * (pr ^ 2 + 3 * a₀ ^ 2 * (d - c + C₁ + 1)), by positivity, fun x hx => ?_⟩
  obtain ⟨B', h1, h1', hlen, hsub, heq⟩ := hc.exists_segment_model hJ hr hx
  set w : ℝ → Form M := fun y => matForm (frameStarInv e (F y)) (B' y) with hwdef
  have hw : IsSmoothPath w := fun i =>
    (contMDiff_finsetSum (t := Finset.univ) fun j _ => (hTs i j).smul (h1 j)).congr fun _ => rfl
  obtain ⟨hu, -⟩ := isSmoothFamily_covAdjoint_starCovCurl (e := e) hw
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity hF h1 h1' (e := e)
  have hvel : ∀ y, formVelocity w y =
      matForm (Td y) (B' y) + unmovedVelocity e F B' y := fun y => by
    funext i z
    refine (HasDerivAt.fun_sum fun j _ => (hasDerivAt_timePartial (hTs i j) y z).smul
      (hasDerivAt_formVelocity h1 y j z)).deriv.trans ?_
    simp [matForm, unmovedVelocity, Td, Finset.sum_add_distrib, add_comm]
  have hd : ∀ y, timePartial (fun s => covAdjoint e 0 (w s)) y =
      covAdjoint e 0 (formVelocity w y) := fun y =>
    funext fun z => ((hasDerivAt_covAdjoint_starCovCurl hw y z).1).deriv
  have hint : ∀ y ∈ uIcc r x, jetNorm e.toFun 1 (covAdjoint e 0 (formVelocity w y)) ^ 2 ≤
      3 * a₀ ^ 2 * (1 + q y ^ 2 + formJet e 2 (B y) ^ 2) := fun y hy => by
    have hyJ := hsub hy
    have hys := hJ hyJ
    have hTd : IsConnection (matForm (Td y) (B' y)) := isConnection_matForm_of_smooth
      (fun i j => contMDiff_slice (contMDiff_timeDeriv (hTs i j)) y) (h1' y)
    have e1 : jetNorm e.toFun 1 (covAdjoint e 0 (matForm (Td y) (B' y))) ≤
        N * (U * formJet e 2 (B y)) := by
      refine (hcov _ hTd).trans (mul_le_mul_of_nonneg_left ?_ hN)
      rw [← (heq y hy).1]
      exact hmat y ⟨hyJ.1.le, hyJ.2.le⟩ _ (h1' y)
    have hflow : ∀ s ∈ Icc y y, formVelocity B' s =
        matForm (frameStar e (F s)) (starCurvature e (B' s) + G s (B' s)) := fun s hs => by
      obtain rfl : s = y := le_antisymm hs.2 hs.1
      rw [(heq s hy).1, (heq s hy).2]
      exact hc.flow s hys
    have e2 : jetNorm e.toFun 1 (covAdjoint e 0 (unmovedVelocity e F B' y)) ≤
        Q₀ * q y + Q₁ := by
      refine (jetNorm_covAdjoint_unmoved_le hF hG h1 h1' hflow (left_mem_Icc.2 le_rfl)
        (Q := 2 * R₀ * (U₁ * q y) + 2 * (w₀ * V) * J₁) fun i j => ?_).trans_eq
          (by simp only [Q₀, Q₁]; ring)
      refine (jetNorm_one_bracket_le (h1' y) (hW' y) hR₀ (mul_nonneg hw₀ hV)
        (fun i z => by rw [(heq y hy).1]; exact (hbd y hys i z).2)
        (hsup 0 rfl B' y V fun i z => by rw [(heq y hy).2]; exact (hbd y hys i z).1) i j).trans ?_
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · refine (hmat₁ 0 rfl y _ (isConnection_formVelocity h1 h1' y)).2.trans_eq ?_
        simp only [(heq y hy).2, q]
      · rw [(heq y hy).1]; exact hJ₁ y hyJ
    have hsum : jetNorm e.toFun 1 (covAdjoint e 0 (formVelocity w y)) ≤
        a₀ * (1 + q y + formJet e 2 (B y)) := by
      rw [hvel, covAdjoint_zero_add hTd (hW' y)]
      obtain ⟨hs1, -⟩ := contMDiff_covAdjoint_and_re (e := e) isConnection_trivial hTd
      obtain ⟨hs2, -⟩ := contMDiff_covAdjoint_and_re (e := e) isConnection_trivial (hW' y)
      refine (jetNorm_add_le e.isFrame 1 hs1 hs2).trans ((add_le_add e1 e2).trans ?_)
      have h2 := formJet_nonneg (e := e) 2 (B y)
      have hq := formJet_nonneg (e := e) 1 (formVelocity B y)
      simp only [a₀, q]
      linear_combination hQ0 + hNU + mul_nonneg hNU hq + mul_nonneg hQ1 hq + mul_nonneg hQ0 h2 +
        mul_nonneg hQ1 h2
    refine (pow_le_pow_left₀ (jetNorm_nonneg _ _) hsum 2).trans ?_
    rw [mul_pow, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    linear_combination sq_nonneg (1 - q y) + sq_nonneg (1 - formJet e 2 (B y)) +
      sq_nonneg (q y - formJet e 2 (B y))
  have h := hgrow _ hu r x hlen
  simp only [hd] at h
  simp only [hwdef, (heq x right_mem_uIcc).1, (heq r left_mem_uIcc).1] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hY
  obtain ⟨hc2, hc1⟩ : ContinuousOn (fun y => formJet e 2 (B y)) (Ioo a b \ {t₀}) ∧
      ContinuousOn q (Ioo a b \ {t₀}) := ⟨(continuousOn_formJet
        (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection e 2).1,
    (continuousOn_formJet
        (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection e 1).2⟩
  have hqi : IntervalIntegrable (fun y => q y ^ 2) volume r x :=
    ((hc1.mono (hsub.trans hJ)).pow 2).intervalIntegrable
  have hFi : IntervalIntegrable (fun y => formJet e 2 (B y) ^ 2) volume r x :=
    ((hc2.mono (hsub.trans hJ)).pow 2).intervalIntegrable
  have hli : IntervalIntegrable
      (fun y => jetNorm e.toFun 1 (covAdjoint e 0 (formVelocity w y)) ^ 2) volume r x :=
    (((continuous_jetNorm e
      (isSmoothFamily_covAdjoint_starCovCurl (e := e) (isSmoothPath_formVelocity hw)).1
      1).pow 2)).intervalIntegrable _ _
  set I := |∫ y in r..x, formJet e 2 (B y) ^ 2|
  have hle : |∫ y in r..x, jetNorm e.toFun 1 (covAdjoint e 0 (formVelocity w y)) ^ 2| ≤
      3 * a₀ ^ 2 * (d - c + C₁ + I) := by
    have hri := ((intervalIntegrable_const (c := (1 : ℝ))).add hqi).add hFi
    have habs : |∫ y in r..x, jetNorm e.toFun 1 (covAdjoint e 0 (formVelocity w y)) ^ 2| ≤
        |∫ y in r..x, 3 * a₀ ^ 2 * (1 + q y ^ 2 + formJet e 2 (B y) ^ 2)| := by
      rcases le_total r x with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun y _ => sq_nonneg _)]
        exact (intervalIntegral.integral_mono_on hle hli (hri.const_mul _)
          fun y hy => hint y (uIcc_of_le hle ▸ hy)).trans (le_abs_self _)
      · rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun y _ => sq_nonneg _),
          intervalIntegral.integral_symm x r, abs_neg]
        exact (intervalIntegral.integral_mono_on hle hli.symm (hri.const_mul _).symm
          fun y hy => hint y (uIcc_of_ge hle ▸ hy)).trans (le_abs_self _)
    refine habs.trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * a₀ ^ 2),
      intervalIntegral.integral_add (intervalIntegrable_const.add hqi) hFi,
      intervalIntegral.integral_add intervalIntegrable_const hqi,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add hlen (abs_integral_velocity_le hr hb1 hx)) le_rfl)) (by positivity)
  have hI0 : 0 ≤ I := abs_nonneg _
  refine (add_le_add le_rfl hle).trans ?_
  simp only [pr]
  linear_combination mul_nonneg (sq_nonneg pr) hI0 +
    mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (sq_nonneg a₀))
      (add_nonneg hcd hC₁)) hI0 +
    mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (sq_nonneg a₀)

/-- **The elliptic estimate at one time.** -/
theorem IsMovingCrossing.exists_formJet_two_le_coderivative :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ x ∈ Ioo c d, formJet e 2 (B x) ≤ γ * (1 + formJet e 1 (formVelocity B x) +
      jetNorm e.toFun 1 (covAdjoint e 0 (matForm (frameStarInv e (F x)) (B x)))) := by
  obtain ⟨J₁, hJ₁0, hJ₁⟩ := hc.exists_formJet_one_le hJ hr hb1
  obtain ⟨V, R₀, -, hR₀, hbd⟩ := hc.exists_bounds
  obtain ⟨E, hE, hell⟩ := exists_formJet_succ_frameStar_le e (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) hR (fun _ _ => hFR) 1
  obtain ⟨U₁, hU₁, hmat₁⟩ := exists_formJet_unmoved_le (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) hR (fun _ _ => hFR) 1
  obtain ⟨U₂, hU₂, hmat₂⟩ := exists_formJet_unmoved_le (F := fun _ => F) hF.const_family
    (isCompact_singleton (x := (0 : ℝ))) hR (fun _ _ => hFR) 2
  have hTs : ∀ i j, IsSmoothFamily fun t x => frameStarInv e (F t) x i j :=
    isSmoothFamily_frameStarInv hF
  have hK1 := hG.nonneg 1
  set S₀ := K 1 + 6 * (2 * R₀ * J₁) + U₁ * J₁
  have hS₀ : 0 ≤ S₀ := by positivity
  set A₀ := U₂ * E * (1 + U₁ + S₀)
  set β := U₂ * E * (K 1 * √J₁)
  refine ⟨2 * A₀ + β ^ 2, by positivity, fun x hx => ?_⟩
  have hxs := hJ hx
  have hBx : IsConnection (B x) := hc.isConnection x hxs
  have hbx : IsConnection (formVelocity B x) := by
    simpa using (hasDerivAt_iterate_on e (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
      hc.isConnection 1 hxs).1
  set v := matForm (frameStarInv e (F x)) (B x)
  have hv : IsConnection v :=
    isConnection_matForm_of_smooth (fun i j => contMDiff_slice (hTs i j) x) hBx
  have hSv : matForm (frameStar e (F x)) v = B x := (matForm_frameStar_symm e (F x) (B x)).2
  have h := hell 0 rfl x v hv
  rw [hSv] at h
  set W := matForm (frameStarInv e (F x)) (formVelocity B x)
  have hW : IsConnection W :=
    isConnection_matForm_of_smooth (fun i j => contMDiff_slice (hTs i j) x) hbx
  have hWeq : W = starCurvature e (B x) + G x (B x) := by
    simp only [W, hc.flow x hxs]
    exact (matForm_frameStar_symm e (F x) _).1
  set T : Form M := fun i z => ⁅B x (i + 1) z, B x (i + 2) z⁆
  have hTj : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T i) := fun i => by
    simp only [T, ← bracketMul_apply]
    exact Manifold.contMDiff_bilin bracketMul (hBx _).1 (hBx _).1
  have hcurl : starCovCurl e 0 (B x) = W - G x (B x) - T := by
    rw [hWeq, add_sub_cancel_right]
    funext i z
    simp [starCovCurl, starCurvature, T, Ring.lie_def]
  have hgs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (G x (B x) i) := fun i =>
    ((hG.isConnection x _ hBx).1 i).1
  have hT : formJet e 1 T ≤ 6 * (2 * R₀ * J₁) := by
    refine (Finset.sum_le_sum (g := fun _ => 2 * (2 * R₀ * J₁)) fun i _ => ?_).trans_eq
      (by simp; ring)
    refine (jetNorm_one_bracket_le hBx hBx hR₀ hR₀ (fun i z => (hbd x hxs i z).2)
      (fun i z => (hbd x hxs i z).2) (i + 1) (i + 2)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hJ₁ x hx) hR₀]
  set X := formJet e 2 (B x)
  have hX : 0 ≤ X := formJet_nonneg _ _
  have hg : formJet e 1 (G x (B x)) ≤ K 1 * (1 + √J₁ * √X) :=
    (hG.jet_one x _ hBx).1.trans (mul_le_mul_of_nonneg_left (by
      rw [Real.sqrt_mul (formJet_nonneg _ _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hJ₁ x hx)) (Real.sqrt_nonneg _))) hK1)
  set q := formJet e 1 (formVelocity B x)
  have hq : 0 ≤ q := formJet_nonneg _ _
  set p := jetNorm e.toFun 1 (covAdjoint e 0 v)
  have hp : 0 ≤ p := jetNorm_nonneg _ _
  have hcj : formJet e 1 (starCovCurl e 0 (B x)) ≤
      U₁ * q + K 1 * (1 + √J₁ * √X) + 6 * (2 * R₀ * J₁) := by
    rw [hcurl]
    refine (formJet_sub_le 1 (fun i => ((hW i).1).sub (hgs i)) hTj).trans (add_le_add ?_ hT)
    exact (formJet_sub_le 1 (fun i => (hW i).1) hgs).trans (add_le_add (hmat₁ 0 rfl x _ hbx).2 hg)
  have hv1 : formJet e 1 v ≤ U₁ * J₁ :=
    (hmat₁ 0 rfl x _ hBx).2.trans (mul_le_mul_of_nonneg_left (hJ₁ x hx) hU₁)
  have hX2 : X ≤ A₀ * (1 + q + p) + β * √X := by
    refine (show X ≤ U₂ * formJet e 2 v by
      simpa only [hSv] using (hmat₂ 0 rfl x _ hv).1).trans ?_
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hcj) hv1) hE)) hU₂).trans ?_
    have hUE : 0 ≤ U₂ * E := mul_nonneg hU₂ hE
    simp only [A₀, β, S₀]
    linear_combination mul_nonneg hUE (mul_nonneg hU₁ hp) + mul_nonneg hUE (mul_nonneg hS₀ hp) +
      mul_nonneg hUE (mul_nonneg hS₀ hq) + mul_nonneg hUE hq + mul_nonneg hUE hU₁ + hUE
  linear_combination 2 * hX2 + Real.sq_sqrt hX + sq_nonneg (√X - β) +
    mul_nonneg (sq_nonneg β) (add_nonneg hq hp)

omit hJ hr hb1 in
/-- **The slices in the second order**: on an interval off the bad time on which the velocity is
square integrable in the first order, the connection is bounded in the first order and in the
second by the first order of the velocity. -/
theorem IsMovingCrossing.exists_formJet_two_le {c d : ℝ} (hcd : c < d)
    (hJ : Ioo c d ⊆ Ioo a b \ {t₀}) {C₁ : ℝ}
    (hb1 : ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d →
      ∫ x in s..t, formJet e 1 (formVelocity B x) ^ 2 ≤ C₁) :
    ∃ C, ∀ x ∈ Ioo c d, formJet e 1 (B x) ≤ C ∧
      formJet e 2 (B x) ≤ C * (1 + formJet e 1 (formVelocity B x)) := by
  set r := (c + d) / 2
  have hr : r ∈ Ioo c d := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  obtain ⟨J₁, hJ₁0, hJ₁⟩ := hc.exists_formJet_one_le hJ hr hb1
  obtain ⟨A, hA, hp⟩ := hc.exists_coderivative_sq_le hF hR hFR hG hJ hr hb1
  obtain ⟨γ, hγ, hell⟩ := hc.exists_formJet_two_le_coderivative hF hR hFR hG hJ hr hb1
  have hS := isOpen_Ioo.sdiff (isClosed_singleton (x := t₀)) (s := Ioo a b)
  have hFc : ContinuousOn (fun x => formJet e 2 (B x) ^ 2) (Ioo c d) :=
    ((continuousOn_formJet hS hc.contMDiffOn hc.isConnection e 2).1.mono hJ).pow 2
  have hqc : ContinuousOn (fun x => formJet e 1 (formVelocity B x) ^ 2) (Ioo c d) :=
    ((continuousOn_formJet hS hc.contMDiffOn hc.isConnection e 1).2.mono hJ).pow 2
  set q := fun x => formJet e 1 (formVelocity B x)
  set α := 3 * γ ^ 2 * (1 + A)
  set L := 3 * γ ^ 2 * A
  have hα : 0 ≤ α := by positivity
  have hL : 0 ≤ L := by positivity
  have key : ∀ x ∈ Ioo c d, formJet e 2 (B x) ^ 2 ≤
      α * (1 + q x ^ 2) + L * |∫ y in r..x, formJet e 2 (B y) ^ 2| := fun x hx => by
    refine (pow_le_pow_left₀ (formJet_nonneg _ _) (hell x hx) 2).trans ?_
    set z := jetNorm e.toFun 1 (covAdjoint e 0 (matForm (frameStarInv e (F x)) (B x)))
    have h3 : (1 + q x + z) ^ 2 ≤ 3 * (1 + q x ^ 2 + z ^ 2) := by
      linear_combination sq_nonneg (1 - q x) + sq_nonneg (1 - z) + sq_nonneg (q x - z)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)).trans ?_
    simp only [α, L]
    linear_combination mul_le_mul_of_nonneg_left (hp x hx) (show 0 ≤ 3 * γ ^ 2 by positivity) +
      mul_nonneg (mul_nonneg (show 0 ≤ 3 * γ ^ 2 by positivity) hA) (sq_nonneg (q x))
  have hbound := exists_abs_integral_le_of_le_abs_integral hr hL hFc (fun x _ => sq_nonneg _)
    (p := fun x => α * (1 + q x ^ 2)) (continuousOn_const.mul (continuousOn_const.add hqc))
    (fun x _ => by positivity) (C := α * ((d - c) + C₁)) (fun s t hst hI => by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((hqc.mono hI).intervalIntegrable_of_Icc hst),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add (by linarith [(hI (left_mem_Icc.2 hst)).1,
        (hI (right_mem_Icc.2 hst)).2]) (hb1 s t hst hI)) hα) key
  set W := α + L * (Real.exp (L * (d - c)) * (α * ((d - c) + C₁)))
  refine ⟨J₁ + √W, fun x hx => ⟨(hJ₁ x hx).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)), ?_⟩⟩
  have hG0 := mul_le_mul_of_nonneg_left (hbound x hx) hL
  have hG1 : 0 ≤ W - α := by
    linarith [mul_nonneg hL (abs_nonneg (∫ y in r..x, formJet e 2 (B y) ^ 2))]
  have hW : 0 ≤ W := by linarith
  have hq : 0 ≤ q x := formJet_nonneg _ _
  have h1 : formJet e 2 (B x) ^ 2 ≤ W * (1 + q x) ^ 2 := by
    linear_combination key x hx + hG0 + 2 * mul_nonneg hW hq + mul_nonneg hG1 (sq_nonneg (q x))
  calc formJet e 2 (B x) ≤ √(W * (1 + q x) ^ 2) := Real.le_sqrt_of_sq_le h1
    _ = √W * (1 + q x) := by rw [Real.sqrt_mul hW, Real.sqrt_sq (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hJ₁0) (by linarith)

end FarTopology.InstantonClosed

end
