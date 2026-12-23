/-
A Banach space of surfaces of coefficients for the contraction of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.CoefficientPath
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Surfaces of coefficients

A contraction is perturbed by a smooth family of perturbations in its parameter `r` and the time
`t`, supported in the rectangle `0 ≤ r ≤ 1`, `|t| ≤ T + 1`.  The sums `∑ λ_k χ_k • a k` over the
summable sequences `a` of perturbations, for products `χ_k` of bumps of rational intervals in the
two variables with small weights `λ_k`, are such families: linear in `a`, zero off the open
rectangle and bounded in every derivative by the norm of `a`.

## Main definitions and results

* `FarTopology.InstantonClosed.surfaceBump`: the bump of a rectangle.
* `FarTopology.InstantonClosed.exists_weight_of_hasCompactSupport`: weights for a sequence of
  bumps.
* `FarTopology.InstantonClosed.coefficientSurface`: the family of a summable sequence, with
  `contDiff_coefficientSurface`.
* `FarTopology.InstantonClosed.eqOn_zero_of_integral_surfaceBump`: the bumps separate functions.
-/

open Set Filter Topology InstantonFloer.Closed MeasureTheory
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

/-- A sequence of smooth functions with compact support has positive weights that bound all of
them in every derivative. -/
theorem exists_weight_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : ℕ → E → ℝ) (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (hs : ∀ k, HasCompactSupport (χ k)) :
    ∃ w : ℕ → ℝ, (∀ k, 0 < w k) ∧ ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ k x,
      ‖iteratedFDeriv ℝ j (fun y => w k * χ k y) x‖ ≤ C := by
  have hbd : ∀ k j : ℕ, ∃ B, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j (χ k) x‖ ≤ B := by
    intro k j
    obtain ⟨B, hB⟩ := (((hχ k).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
        ((hs k).iteratedFDeriv j).norm)
    exact ⟨max B 0, le_max_right _ _, fun x => (hB ⟨x, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbd
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), B k j
  have hS : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ => hB0 k j
  set w : ℕ → ℝ := fun k => (1 + S k)⁻¹
  have hw : ∀ k, 0 < w k := fun k => inv_pos.2 (by linarith [hS k])
  refine ⟨w, hw, fun j => ⟨1 + ∑ k ∈ Finset.range j, w k * B k j,
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (hB0 k j)),
    fun k x => ?_⟩⟩
  rw [show (fun y => w k * χ k y) = w k • χ k from rfl,
    iteratedFDeriv_const_smul_apply ((hχ k).of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (hw k).le]
  refine (mul_le_mul_of_nonneg_left (hB k j x) (hw k).le).trans ?_
  by_cases hk : k < j
  · exact (Finset.single_le_sum (f := fun k => w k * B k j)
      (fun k _ => mul_nonneg (hw k).le (hB0 k j)) (Finset.mem_range.2 hk)).trans
        (le_add_of_nonneg_left zero_le_one)
  · refine le_add_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (hB0 k j))
    have : B k j ≤ S k := Finset.single_le_sum (fun i _ => hB0 k i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hk)))
    rw [inv_mul_le_iff₀ (by linarith [hS k]), mul_one]
    linarith

/-- The bump of a rectangle: that of the first interval at `r` and that of the second at the time
`t` moved from `(-(T + 1), T + 1)` to `(0, 1)`. -/
def surfaceBump (T : ℝ) (q : (ℚ × ℚ) × (ℚ × ℚ)) (p : ℝ × ℝ) : ℝ :=
  timeBump q.1 p.1 * timeBump q.2 ((p.2 + (T + 1)) / (2 * (T + 1)))

/-- The bumps of rectangles are smooth. -/
theorem contDiff_surfaceBump (T : ℝ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    ContDiff ℝ ∞ (surfaceBump T q) :=
  ((contDiff_timeBump _).comp contDiff_fst).mul
    ((contDiff_timeBump _).comp ((contDiff_snd.add contDiff_const).div_const _))

/-- A bump is zero off the unit interval. -/
theorem timeBump_eq_zero_of_notMem (q : ℚ × ℚ) {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) :
    timeBump q t = 0 :=
  timeBump_eq_zero q fun h' =>
    h ⟨(le_max_right _ _).trans_lt h'.1, h'.2.trans_le (min_le_right _ _)⟩

/-- The bumps of rectangles vanish off the open rectangle. -/
theorem surfaceBump_eq_zero (T : ℝ) (q : (ℚ × ℚ) × (ℚ × ℚ)) {p : ℝ × ℝ}
    (h : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-|T + 1|) |T + 1|) : surfaceBump T q p = 0 := by
  by_contra hne
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
  have hu := not_imp_comm.1 (timeBump_eq_zero_of_notMem q.2) h₂
  refine h ⟨not_imp_comm.1 (timeBump_eq_zero_of_notMem q.1) h₁, ?_⟩
  have hT : T + 1 ≠ 0 := fun h0 => by simp [h0] at hu
  have hp : p.2 = (T + 1) * (2 * ((p.2 + (T + 1)) / (2 * (T + 1))) - 1) := by
    rw [mul_sub, ← mul_assoc, mul_comm (T + 1) 2, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hT)]
    ring
  rw [mem_Ioo, ← abs_lt, hp, abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.2 hT)
    (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- The bumps of rectangles have compact support. -/
theorem hasCompactSupport_surfaceBump (T : ℝ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    HasCompactSupport (surfaceBump T q) :=
  HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) fun _ hp =>
    surfaceBump_eq_zero T q fun h =>
      hp (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self h)

/-- **The bumps of rectangles separate** continuous functions on the open rectangle. -/
theorem eqOn_zero_of_integral_surfaceBump {T : ℝ} (hT : 0 < T + 1) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1 ×ˢ Ioo (-(T + 1)) (T + 1)))
    (h : ∀ q, ∫ p, surfaceBump T q p * f p = 0) :
    EqOn f 0 (Ioo 0 1 ×ˢ Ioo (-(T + 1)) (T + 1)) := by
  set R := Ioo (0 : ℝ) 1 ×ˢ Ioo (-(T + 1)) (T + 1)
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  suffices H : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g R → (∀ q, ∫ p, surfaceBump T q p * g p = 0) →
      ∀ p ∈ R, ¬ 0 < g p by
    intro p hp
    refine le_antisymm (not_lt.1 (H f hf h p hp)) ?_
    have := H (fun s => -f s) hf.neg (fun q => by simp [integral_neg, h q]) p hp
    exact le_of_neg_le_neg (by simpa using not_lt.1 this)
  intro g hg h p hp hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((hg.continuousAt (hR.mem_nhds hp)).eventually (lt_mem_nhds hpos)).and (hR.mem_nhds hp))
  set c := 2 * (T + 1) with hc
  have hc0 : 0 < c := mul_pos two_pos hT
  set u := (p.2 + (T + 1)) / c with hu
  -- rational intervals about the point
  have hint : ∀ {x η : ℝ}, 0 < η → x ∈ Ioo (0 : ℝ) 1 → ∃ q : ℚ × ℚ, 0 < timeBump q x ∧
      ∀ y, timeBump q y ≠ 0 → |y - x| < η := by
    intro x η hη hx
    obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show x - η < x by linarith)
    obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn (show x < x + η by linarith)
    refine ⟨(q₁, q₂), mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 (max_lt hq₁' hx.1)))
      (Real.smoothTransition.pos_of_pos (sub_pos.2 (lt_min hq₂ hx.2))), fun y hy => ?_⟩
    obtain ⟨hy₁, hy₂⟩ := not_imp_comm.1 (timeBump_eq_zero (q₁, q₂)) hy
    have := le_max_left (q₁ : ℝ) 0
    have := min_le_left (q₂ : ℝ) 1
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hu01 : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hp.2.1]) hc0, (div_lt_one hc0).2 (by linarith [hp.2.2])⟩
  obtain ⟨q₁, hq₁, hs₁⟩ := hint (half_pos hδ) hp.1
  obtain ⟨q₂, hq₂, hs₂⟩ := hint (div_pos (half_pos hδ) hc0) hu01
  have hin : ∀ x, surfaceBump T (q₁, q₂) x ≠ 0 → dist x p ≤ δ / 2 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    have h₂' := hs₂ _ h₂
    rw [show (x.2 + (T + 1)) / c - u = (x.2 - p.2) / c by rw [hu]; ring, abs_div, abs_of_pos hc0,
      div_lt_div_iff_of_pos_right hc0] at h₂'
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hs₁ _ h₁).le h₂'.le
  have hK : ∀ x ∈ Metric.closedBall p (δ / 2), 0 < g x ∧ x ∈ R := fun x hx =>
    hball ((Metric.mem_closedBall.1 hx).trans_lt (half_lt_self hδ))
  have hzero : ∀ x ∉ Metric.closedBall p (δ / 2), surfaceBump T (q₁, q₂) x * g x = 0 :=
    fun x hx => by rw [not_imp_comm.1 (hin x) (fun h => hx (Metric.mem_closedBall.2 h)), zero_mul]
  have hcont : Continuous fun x => surfaceBump T (q₁, q₂) x * g x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ Metric.closedBall p (δ / 2)
    · exact (contDiff_surfaceBump _ _).continuous.continuousAt.mul
        (hg.continuousAt (hR.mem_nhds (hK x hx).2))
    · exact continuousAt_const.congr (EventuallyEq.symm
        ((Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx : _ ∈ 𝓝 x) |>
          (fun hU => Filter.mem_of_superset hU hzero)))
  refine (ne_of_gt ?_) (h (q₁, q₂))
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
    ((hasCompactSupport_surfaceBump _ _).mul_right) (fun x => ?_) ?_
  · by_cases hx : x ∈ Metric.closedBall p (δ / 2)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _)) (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))) (hK x hx).1.le
    · exact (hzero x hx).ge
  · exact mul_ne_zero (mul_ne_zero hq₁.ne' hq₂.ne') hpos.ne'

/-- An enumeration of the rectangles. -/
def surfaceInterval : ℕ → (ℚ × ℚ) × (ℚ × ℚ) :=
  (exists_surjective_nat ((ℚ × ℚ) × (ℚ × ℚ))).choose

/-- Every rectangle is enumerated. -/
theorem surjective_surfaceInterval : Function.Surjective surfaceInterval :=
  (exists_surjective_nat ((ℚ × ℚ) × (ℚ × ℚ))).choose_spec

/-- The weight of each bump of a rectangle. -/
def surfaceWeight (T : ℝ) : ℕ → ℝ :=
  (exists_weight_of_hasCompactSupport _ (fun k => contDiff_surfaceBump T (surfaceInterval k))
    fun k => hasCompactSupport_surfaceBump T (surfaceInterval k)).choose

/-- The weights are positive and bound the bumps in every derivative. -/
theorem surfaceWeight_spec (T : ℝ) : (∀ k, 0 < surfaceWeight T k) ∧ ∀ j : ℕ, ∃ C, 0 ≤ C ∧
    ∀ k p, ‖iteratedFDeriv ℝ j
      (fun x => surfaceWeight T k * surfaceBump T (surfaceInterval k) x) p‖ ≤ C :=
  (exists_weight_of_hasCompactSupport _ (fun k => contDiff_surfaceBump T (surfaceInterval k))
    fun k => hasCompactSupport_surfaceBump T (surfaceInterval k)).choose_spec

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e) (T : ℝ)

/-- The family over the parameter and the time of a summable sequence of perturbations. -/
def coefficientSurface (a : lp (fun _ : ℕ => P.Element) 1) (p : ℝ × ℝ) : P.Element :=
  ∑' k, (surfaceWeight T k * surfaceBump T (surfaceInterval k) p) • a k

/-- The family vanishes off the open rectangle. -/
theorem coefficientSurface_eq_zero (a : lp (fun _ : ℕ => P.Element) 1) {p : ℝ × ℝ}
    (hp : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-|T + 1|) |T + 1|) : coefficientSurface P T a p = 0 := by
  refine (tsum_congr fun k => ?_).trans tsum_zero
  rw [surfaceBump_eq_zero T _ hp, mul_zero, zero_smul]

/-- **The families are smooth and bounded in every derivative** by the norm of the sequence. -/
theorem contDiff_coefficientSurface [CompleteSpace P.Element] :
    (∀ a, ContDiff ℝ ∞ (coefficientSurface P T a)) ∧ ∀ j : ℕ, ∃ C, 0 ≤ C ∧
      ∀ a p, ‖iteratedFDeriv ℝ j (coefficientSurface P T a) p‖ ≤ C * ‖a‖ := by
  choose C hC0 hC using (surfaceWeight_spec T).2
  have hsum : ∀ a : lp (fun _ : ℕ => P.Element) 1, HasSum (fun k => ‖a k‖) ‖a‖ := fun a => by
    simpa using lp.hasSum_norm (by norm_num) a
  have hf : ∀ (a : lp (fun _ : ℕ => P.Element) 1) (k : ℕ), ContDiff ℝ ∞ fun p =>
      (surfaceWeight T k * surfaceBump T (surfaceInterval k) p) • a k := fun a k =>
    (contDiff_const.mul (contDiff_surfaceBump T _)).smul contDiff_const
  have hv : ∀ (a : lp (fun _ : ℕ => P.Element) 1) (j k : ℕ) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ j
        (fun x => (surfaceWeight T k * surfaceBump T (surfaceInterval k) x) • a k) p‖ ≤
        C j * ‖a k‖ := fun a j k p => by
    set L : ℝ →L[ℝ] P.Element := ContinuousLinearMap.toSpanSingleton ℝ (a k)
    rw [show (fun x => (surfaceWeight T k * surfaceBump T (surfaceInterval k) x) • a k) =
      L ∘ fun x => surfaceWeight T k * surfaceBump T (surfaceInterval k) x from rfl]
    refine (L.norm_iteratedFDeriv_comp_left
      (contDiff_const.mul (contDiff_surfaceBump T _)).contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm (C j)]
    exact mul_le_mul_of_nonneg_left (hC j k p) (norm_nonneg _)
  refine ⟨fun a => contDiff_tsum (hf a) (v := fun j k => C j * ‖a k‖)
    (fun j _ => (hsum a).summable.mul_left _) fun j k p _ => hv a j k p,
    fun j => ⟨C j, hC0 j, fun a p => ?_⟩⟩
  have h := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (hf a) (v := fun j k => C j * ‖a k‖)
    (fun j _ => (hsum a).summable.mul_left _) (fun j k p _ => hv a j k p) (k := j) le_top p
  rw [show coefficientSurface P T a = fun y => ∑' k, (surfaceWeight T k *
    surfaceBump T (surfaceInterval k) y) • a k from rfl, h]
  have hn := (hsum a).summable.mul_left (C j) |>.of_nonneg_of_le (fun k => norm_nonneg _)
    fun k => hv a j k p
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  rw [← (hsum a).tsum_eq, ← tsum_mul_left]
  exact hn.tsum_le_tsum (fun k => hv a j k p) ((hsum a).summable.mul_left _)

/-- The series of a family converges. -/
theorem summable_coefficientSurface [CompleteSpace P.Element]
    (a : lp (fun _ : ℕ => P.Element) 1) (p : ℝ × ℝ) :
    Summable fun k => (surfaceWeight T k * surfaceBump T (surfaceInterval k) p) • a k := by
  obtain ⟨C, -, hC⟩ := (surfaceWeight_spec T).2 0
  have hsum : HasSum (fun k => ‖a k‖) ‖a‖ := by simpa using lp.hasSum_norm (by norm_num) a
  refine Summable.of_norm_bounded (hsum.summable.mul_left C) fun k => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_zero (f := fun x =>
    surfaceWeight T k * surfaceBump T (surfaceInterval k) x)).symm.trans_le (hC k p))
    (norm_nonneg _)

/-- The families are linear in the sequence. -/
theorem coefficientSurface_add_smul [CompleteSpace P.Element]
    (a b : lp (fun _ : ℕ => P.Element) 1) (r : ℝ) (p : ℝ × ℝ) :
    coefficientSurface P T (a + r • b) p =
      coefficientSurface P T a p + r • coefficientSurface P T b p := by
  simp only [coefficientSurface]
  rw [← (summable_coefficientSurface P T b p).tsum_const_smul r,
    ← (summable_coefficientSurface P T a p).tsum_add
      ((summable_coefficientSurface P T b p).const_smul r)]
  refine tsum_congr fun k => ?_
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm]

/-- The family of a sequence with one entry. -/
theorem coefficientSurface_single (k : ℕ) (ρ : P.Element) (p : ℝ × ℝ) :
    coefficientSurface P T (lp.single 1 k ρ) p =
      (surfaceWeight T k * surfaceBump T (surfaceInterval k) p) • ρ := by
  rw [coefficientSurface, tsum_eq_single k fun j hj => by simp [hj]]
  simp

end FarTopology.InstantonClosed

end
