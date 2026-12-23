import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModeIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# The theorem of residues for closed paths in the plane

The integral of a meromorphic function with finitely many poles along a closed path is the sum of
its integrals over small circles round the poles, each counted with the winding number of the path.
So a sum over small circles is the same as an integral along any closed curves that enclose the same
poles.

## Main definitions

* `Checks.PathResidues.IsContour`: the paths along which continuous functions are integrated.
* `Checks.PathResidues.Encloses`: closed paths that enclose the points of one set and none of
  another one.

## Main results

* `Checks.PathResidues.eventually_curveIntegral_eq_sum`: the theorem of residues.
* `Checks.PathResidues.Encloses.eventually_finsum`: closed curves and small circles.
-/

noncomputable section

open Filter Topology Finset MeasureTheory QuantumGroup.GTL
open scoped Real unitInterval

namespace Checks.PathResidues

/-- The path has a derivative at all but countably many times, and it is integrable. Every piecewise
continuously differentiable path is of this kind. -/
structure IsContour {a b : ℂ} (γ : Path a b) : Prop where
  /-- The exceptional times. -/
  countable : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ γ.extend t}.Countable
  /-- The derivative is integrable. -/
  integrable : IntervalIntegrable (deriv γ.extend) volume 0 1

/-- The form `F z dz`. -/
abbrev form (F : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  F z • ContinuousLinearMap.id ℂ ℂ

variable {a b : ℂ} {γ : Path a b} {F G : ℂ → ℂ}

/-- A function that is continuous at the points of the path can be integrated along it. -/
theorem IsContour.intervalIntegrable (hγ : IsContour γ) (hF : ∀ t, ContinuousAt F (γ t)) :
    IntervalIntegrable (fun t => F (γ.extend t) * deriv γ.extend t) volume 0 1 := by
  refine hγ.integrable.continuousOn_mul ?_
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ γ.continuous_extend.continuousAt)
  rw [γ.extend_apply ht]
  exact hF _

/-- Continuous functions are integrable along a contour. -/
theorem IsContour.curveIntegrable (hγ : IsContour γ) (hF : ∀ t, ContinuousAt F (γ t)) :
    CurveIntegrable (form F) γ := by
  refine (hγ.intervalIntegrable hF).congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  simp

/-- The integral of a derivative. -/
theorem IsContour.curveIntegral_eq_sub (hγ : IsContour γ) (hF : ∀ t, ContinuousAt F (γ t))
    (hG : ∀ t, HasDerivAt G (F (γ t)) (γ t)) : ∫ᶜ z in γ, form F z = G b - G a := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => G (γ.extend t))
    (fun t => F (γ.extend t) * deriv γ.extend t) zero_le_one hγ.countable
    (fun t ht => ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := G) (by
      rw [γ.extend_apply ht]
      exact (hG _).continuousAt) γ.continuous_extend.continuousAt))
    (fun t ht => by
      have hd : DifferentiableAt ℝ γ.extend t := by
        by_contra h
        exact ht.2 ⟨ht.1, h⟩
      have hG' := hG ⟨t, Set.Ioo_subset_Icc_self ht.1⟩
      rw [← γ.extend_apply (Set.Ioo_subset_Icc_self ht.1)] at hG'
      simpa [mul_comm, Function.comp_def] using hG'.scomp_of_eq t hd.hasDerivAt rfl)
    (hγ.intervalIntegrable hF)
  simpa using h

/-- A constant factor. -/
theorem curveIntegral_const_mul (c : ℂ) (F : ℂ → ℂ) (γ : Path a b) :
    ∫ᶜ z in γ, form (fun z => c * F z) z = c * ∫ᶜ z in γ, form F z := by
  have e : form (fun z => c * F z) = fun z => c • form F z :=
    funext fun z => mul_smul c (F z) (ContinuousLinearMap.id ℂ ℂ)
  rw [e, curveIntegral_fun_smul, smul_eq_mul]

/-- The claim of the theorem of residues for one function. -/
private def Claim (γ : Path a a) (T : Finset ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ᶜ z in γ, form F z =
    ∑ p ∈ T, (2 * π * Complex.I)⁻¹ * (∫ᶜ z in γ, form (fun z => (z - p)⁻¹) z) * ∮ z in C(p, ε), F z

/-- Small discs round a point that is isolated from a set contain no other point of the set. -/
theorem eventually_closedBall_disjoint {T : Set ℂ} {p : ℂ} (h : ∀ᶠ z in 𝓝[≠] p, z ∉ T) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ z ∈ Metric.closedBall p ε, z ≠ p → z ∉ T := by
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  exact ⟨hε.1, fun z hz => hd z (Metric.closedBall_subset_ball hε.2 hz)⟩

/-- Small circles round the points of a finite set meet it nowhere. -/
theorem eventually_sphere_disjoint (T : Finset ℂ) (p : ℂ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ z ∈ Metric.closedBall p ε, z ≠ p → z ∉ T :=
  eventually_closedBall_disjoint (nhdsNE_le_cofinite p T.finite_toSet.compl_mem_cofinite)

/-- The claim holds for a sum of two functions if it holds for both. -/
private theorem Claim.add {γ : Path a a} {T : Finset ℂ} (hγ : IsContour γ) (hγT : ∀ t, γ t ∉ T)
    (hF : ∀ z ∉ T, ContinuousAt F z) (hG : ∀ z ∉ T, ContinuousAt G z) (hF' : Claim γ T F)
    (hG' : Claim γ T G) : Claim γ T fun z => F z + G z := by
  filter_upwards [hF', hG', T.eventually_all.2 fun p _ => eventually_sphere_disjoint T p]
    with ε h₁ h₂ h₃
  have e : form (fun z => F z + G z) = fun z => form F z + form G z :=
    funext fun z => add_smul (F z) (G z) (ContinuousLinearMap.id ℂ ℂ)
  rw [e, curveIntegral_fun_add (hγ.curveIntegrable fun t => hF _ (hγT t))
    (hγ.curveIntegrable fun t => hG _ (hγT t)), h₁, h₂, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h0, hε⟩ := h₃ p hp
  have hs : ∀ z ∈ Metric.sphere p ε, z ∉ T := fun z hz =>
    hε z (Metric.sphere_subset_closedBall hz) (Metric.ne_of_mem_sphere hz h0.ne')
  rw [circleIntegral.integral_add, mul_add]
  · exact ContinuousOn.circleIntegrable h0.le fun z hz => (hF z (hs z hz)).continuousWithinAt
  · exact ContinuousOn.circleIntegrable h0.le fun z hz => (hG z (hs z hz)).continuousWithinAt

/-- Small circles round a point where a function is analytic. -/
theorem eventually_circleIntegral_eq_zero {p : ℂ} (hF : AnalyticAt ℂ F p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∮ z in C(p, ε), F z = 0 := by
  obtain ⟨r, hr, hd⟩ := hF.exists_ball_analyticOnNhd
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have h : Metric.closedBall p ε ⊆ Metric.ball p r := Metric.closedBall_subset_ball hε.2
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε.1.le
    Set.countable_empty (hd.continuousOn.mono h) fun z hz =>
      (hd z (h (Metric.ball_subset_closedBall hz.1))).differentiableAt

/-- The claim holds for the multiples of the negative powers of `z - p`. -/
private theorem claim_const_mul_zpow {γ : Path a a} {T : Finset ℂ} (hγ : IsContour γ)
    (hγT : ∀ t, γ t ∉ T) {p : ℂ} (hp : p ∈ T) (c : ℂ) (m : ℕ) :
    Claim γ T fun z => c * (z - p) ^ (-((m : ℤ) + 1)) := by
  have hne : ∀ t, γ t - p ≠ 0 := fun t h => hγT t (sub_eq_zero.1 h ▸ hp)
  cases m with
  | zero =>
    filter_upwards [self_mem_nhdsWithin, (T.erase p).eventually_all.2 fun r hr =>
      eventually_circleIntegral_eq_zero (F := fun z => c * (z - p)⁻¹) (p := r)
        (analyticAt_const.fun_mul ((analyticAt_id.sub analyticAt_const).inv
          (sub_ne_zero.2 (ne_of_mem_erase hr))))] with ε hε h
    simp only [CharP.cast_eq_zero, zero_add, zpow_neg_one]
    rw [← add_sum_erase T _ hp, sum_eq_zero fun r hr => by rw [h r hr, mul_zero], add_zero,
      circleIntegral.integral_const_mul, circleIntegral.integral_sub_center_inv _ (ne_of_gt hε)]
    rw [curveIntegral_const_mul c fun z => (z - p)⁻¹]
    have := Complex.two_pi_I_ne_zero
    field_simp
  | succ m =>
    refine Eventually.of_forall fun ε => ?_
    have hm : -(((m + 1 : ℕ) : ℤ) + 1) ≠ -1 := by push_cast; omega
    rw [sum_eq_zero fun r _ => by
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne hm, mul_zero,
        mul_zero]]
    have hm' : (-((m : ℂ) + 1)) ≠ 0 := neg_ne_zero.2 (Nat.cast_add_one_ne_zero m)
    refine (hγ.curveIntegral_eq_sub
      (G := fun z => c * ((z - p) ^ (-((m : ℤ) + 1)) / (-((m : ℂ) + 1)))) (fun t => ?_)
      fun t => ?_).trans (sub_self _)
    · exact continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).zpow₀ _ (.inl (hne t)))
    · have h := (((hasDerivAt_zpow (-((m : ℤ) + 1)) (γ t - p) (.inl (hne t))).comp_sub_const
        (γ t) p).div_const (-((m : ℂ) + 1))).const_mul c
      refine h.congr_deriv ?_
      push_cast
      rw [mul_div_cancel_left₀ _ hm', neg_add' ((m : ℤ) + 1)]

/-- The claim holds for a finite sum of functions if it holds for each. -/
private theorem claim_sum {γ : Path a a} {T : Finset ℂ} (hγ : IsContour γ) (hγT : ∀ t, γ t ∉ T)
    {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, ∀ z ∉ T, ContinuousAt (f i) z)
    (h : ∀ i ∈ s, Claim γ T (f i)) : Claim γ T fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Eventually.of_forall fun ε => ?_
    simp [circleIntegral]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact Claim.add hγ hγT (hf i (mem_insert_self i s))
      (fun z hz => tendsto_finsetSum _ fun j hj => hf j (mem_insert_of_mem hj) z hz)
      (h i (mem_insert_self i s))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)) fun j hj => h j (mem_insert_of_mem hj))

/-- Only the values on the path matter. -/
theorem curveIntegral_congr (h : ∀ t, F (γ t) = G (γ t)) :
    ∫ᶜ z in γ, form F z = ∫ᶜ z in γ, form G z := by
  rw [curveIntegral_eq_intervalIntegral_deriv, curveIntegral_eq_intervalIntegral_deriv]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [form, show F (γ.extend t) = G (γ.extend t) from h _]

/-- The claim depends only on the values of the function off the finite set. -/
private theorem Claim.congr {γ : Path a a} {T : Finset ℂ} (hγT : ∀ t, γ t ∉ T)
    (h : ∀ z ∉ T, F z = G z) (hF : Claim γ T F) : Claim γ T G := by
  have e := curveIntegral_congr fun t => h _ (hγT t)
  filter_upwards [hF, T.eventually_all.2 fun p _ => eventually_sphere_disjoint T p] with ε h₁ h₂
  rw [← e, h₁]
  refine sum_congr rfl fun p hp => congrArg _ ?_
  obtain ⟨h0, hε⟩ := h₂ p hp
  exact circleIntegral.integral_congr h0.le fun z hz =>
    h z (hε z (Metric.sphere_subset_closedBall hz) (Metric.ne_of_mem_sphere hz h0.ne'))

/-- The claim holds for every function that is meromorphic at finitely many points and
differentiable elsewhere. -/
private theorem claim_of_meromorphic {γ : Path a a} (hγ : IsContour γ) (T : Finset ℂ)
    (hγT : ∀ t, γ t ∉ T) (S : Finset ℂ) (hS : S ⊆ T) (hF : ∀ z ∉ S, DifferentiableAt ℂ F z)
    (hF' : ∀ p ∈ S, MeromorphicAt F p) : Claim γ T F := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have hd : Differentiable ℂ F := fun z => hF z (notMem_empty z)
    obtain ⟨G, hG⟩ := hd.isExactOn_univ
    filter_upwards [T.eventually_all.2 fun p _ =>
      eventually_circleIntegral_eq_zero (hd.analyticAt p)] with ε h
    rw [hγ.curveIntegral_eq_sub (fun t => hd.continuous.continuousAt) fun t => hG _ trivial,
      sub_self, sum_eq_zero fun p hp => by rw [h p hp, mul_zero]]
  | insert p S hp ih =>
    obtain ⟨N, hN⟩ := hF' p (mem_insert_self p S)
    set g : ℂ → ℂ := fun z => (z - p) ^ N • F z with hg
    set R : ℂ → ℂ := (Function.swap dslope p)^[N] g
    set P : ℂ → ℂ := fun z => ∑ n ∈ range N, jet g p n * (z - p) ^ (-(((N - 1 - n : ℕ) : ℤ) + 1))
    have hR : AnalyticAt ℂ R p := analyticAt_iterate_dslope hN N
    have hPc : ∀ n, ∀ z, z ≠ p → AnalyticAt ℂ
        (fun z => jet g p n * (z - p) ^ (-(((N - 1 - n : ℕ) : ℤ) + 1))) z := fun n z hz =>
      analyticAt_const.fun_mul ((analyticAt_id.sub analyticAt_const).fun_zpow (sub_ne_zero.2 hz))
    have hP : ∀ z, z ≠ p → AnalyticAt ℂ P z := fun z hz =>
      Finset.analyticAt_fun_sum _ fun n _ => hPc n z hz
    have hFR : ∀ z, z ≠ p → F z = R z + P z := fun z hz => by
      have h0 : z - p ≠ 0 := sub_ne_zero.2 hz
      have h := eq_sum_jet_add g p z N
      refine mul_left_cancel₀ (pow_ne_zero N h0) (Eq.trans h ?_)
      rw [mul_add, add_comm, mul_sum]
      refine congrArg _ (sum_congr rfl fun n hn => ?_)
      have hn' := mem_range.1 hn
      rw [smul_eq_mul, mul_left_comm, mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h0]
      congr 2
      omega
    have hRF : ∀ z, z ≠ p → R =ᶠ[𝓝 z] fun z => F z - P z := fun z hz => by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [hFR w hw, add_sub_cancel_right]
    have hRc : Claim γ T R := by
      refine ih ((subset_insert p S).trans hS) (fun z hz => ?_) fun r hr => ?_
      · rcases eq_or_ne z p with rfl | hzp
        · exact hR.differentiableAt
        · exact ((hF z (by simp [hzp, hz])).sub (hP z hzp).differentiableAt).congr_of_eventuallyEq
            (hRF z hzp)
      · have hrp : r ≠ p := fun h => hp (h ▸ hr)
        exact ((hF' r (mem_insert_of_mem hr)).fun_sub (hP r hrp).meromorphicAt).congr
          ((hRF r hrp).symm.filter_mono nhdsWithin_le_nhds)
    have hpT : p ∈ T := hS (mem_insert_self p S)
    have hnT : ∀ z ∉ T, z ≠ p := fun z hz h => hz (h ▸ hpT)
    have hPs := claim_sum hγ hγT (range N) (fun n _ z hz => (hPc n z (hnT z hz)).continuousAt)
      fun n _ => claim_const_mul_zpow hγ hγT hpT (jet g p n) (N - 1 - n)
    refine (Claim.add hγ hγT (fun z hz => ?_) (fun z hz => (hP z (hnT z hz)).continuousAt) hRc
      hPs).congr hγT fun z hz => (hFR z (hnT z hz)).symm
    exact ((hF z fun h => hz (hS h)).continuousAt.sub (hP z (hnT z hz)).continuousAt).congr
      (hRF z (hnT z hz)).symm

/-- **The theorem of residues** for a closed path in the plane. -/
theorem eventually_curveIntegral_eq_sum {γ : Path a a} (hγ : IsContour γ) (T : Finset ℂ)
    (hγT : ∀ t, γ t ∉ T) (hF : ∀ z ∉ T, DifferentiableAt ℂ F z) (hT : ∀ p ∈ T, MeromorphicAt F p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ᶜ z in γ, form F z = ∑ p ∈ T, (2 * π * Complex.I)⁻¹ *
      (∫ᶜ z in γ, form (fun z => (z - p)⁻¹) z) * ∮ z in C(p, ε), F z :=
  claim_of_meromorphic hγ T hγT T Subset.rfl hF hT

/-- The closed paths `γ j` enclose the points of `A` and none of `B`: their winding numbers add up
to one about the former and to zero about the latter. -/
structure Encloses {ι : Type*} [Fintype ι] {a : ι → ℂ} (γ : ∀ j, Path (a j) (a j)) (A B : Set ℂ) :
    Prop where
  /-- Functions are integrated along the paths. -/
  isContour : ∀ j, IsContour (γ j)
  /-- The paths avoid the points. -/
  notMem : ∀ j t, γ j t ∉ A ∪ B
  /-- The enclosed points. -/
  sum_eq : ∀ p ∈ A, ∑ j, ∫ᶜ z in γ j, form (fun z => (z - p)⁻¹) z = 2 * π * Complex.I
  /-- The other points. -/
  sum_eq_zero : ∀ p ∈ B, ∑ j, ∫ᶜ z in γ j, form (fun z => (z - p)⁻¹) z = 0

/-- **Closed curves and small circles.** If `F` has poles in `Q` and `R` at most, the sum of its
integrals over small circles round the points of `Q` is its integral along any closed curves that
enclose `Q` and none of `R`. -/
theorem Encloses.eventually_finsum {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {γ : ∀ j, Path (a j) (a j)} {A B Q R : Set ℂ} (h : Encloses γ A B) (hQ : Q.Finite)
    (hR : R.Finite) (hQA : Q ⊆ A) (hRB : R ⊆ B) (hF : ∀ z ∉ Q ∪ R, DifferentiableAt ℂ F z)
    (hF' : ∀ p ∈ Q ∪ R, MeromorphicAt F p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ Q, (2 * π * Complex.I)⁻¹ * ∮ z in C(p, ε), F z =
      (2 * π * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form F z := by
  classical
  have hT : ∀ z, z ∈ hQ.toFinset ∪ hR.toFinset ↔ z ∈ Q ∪ R := fun z => by simp
  filter_upwards [eventually_all.2 fun j => eventually_curveIntegral_eq_sum (h.isContour j)
    (hQ.toFinset ∪ hR.toFinset)
    (fun t ht => h.notMem j t (Set.union_subset_union hQA hRB ((hT _).1 ht)))
    (fun z hz => hF z fun h => hz ((hT z).2 h)) fun p hp => hF' p ((hT p).1 hp)] with ε hε
  have hπ := Complex.two_pi_I_ne_zero
  rw [Finset.sum_congr rfl fun j _ => hε j, Finset.sum_comm, Finset.mul_sum,
    finsum_mem_eq_finite_toFinset_sum _ hQ,
    ← Finset.sum_subset Finset.subset_union_left fun p hp hpQ => ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq p (hQA (hQ.mem_toFinset.1 hp)),
      inv_mul_cancel₀ hπ, one_mul]
  · have hpR : p ∈ R := by simpa using (Finset.mem_union.1 hp).resolve_left hpQ
    rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq_zero p (hRB hpR), mul_zero, zero_mul,
      mul_zero]

/-- A circle as a closed path. -/
def circlePath (c : ℂ) (R : ℝ) : Path (c + R) (c + R) where
  toFun t := circleMap c R (2 * π * t)
  source' := by simp [circleMap]
  target' := by simp [circleMap]

/-- The derivative of the circle as a path, at the times between zero and one. -/
theorem hasDerivAt_extend_circlePath (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (circlePath c R).extend (2 * π * deriv (circleMap c R) (2 * π * t)) t := by
  have h := (hasDerivAt_circleMap c R (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (circlePath c R).extend_apply hs

/-- The integral along a circle. -/
theorem curveIntegral_circlePath (F : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    ∫ᶜ z in circlePath c R, form F z = ∮ z in C(c, R), F z := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => deriv (circleMap c R) θ • F (circleMap c R θ)) Real.two_pi_pos.ne'
  rw [mul_zero, mul_one, eq_inv_smul_iff₀ Real.two_pi_pos.ne',
    ← intervalIntegral.integral_smul] at h
  rw [curveIntegral_eq_intervalIntegral_deriv, circleIntegral, ← h]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [(hasDerivAt_extend_circlePath c R ht).deriv,
    (circlePath c R).extend_apply (Set.Ioo_subset_Icc_self ht)]
  simp [circlePath]
  ring

/-- The circle is a path along which continuous functions can be integrated. -/
theorem isContour_circlePath (c : ℂ) (R : ℝ) : IsContour (circlePath c R) where
  countable := by
    convert Set.countable_empty
    refine Set.eq_empty_of_forall_notMem fun t ht => ht.2 ?_
    exact (hasDerivAt_extend_circlePath c R ht.1).differentiableAt
  integrable := by
    refine IntervalIntegrable.congr_ae (f := fun t => 2 * π * deriv (circleMap c R) (2 * π * t))
      (Continuous.intervalIntegrable (by simp only [deriv_circleMap]; fun_prop) 0 1) ?_
    rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hasDerivAt_extend_circlePath c R ht).deriv.symm

/-- Small circles round the points of a finite set enclose it and no point of a closed set disjoint
from it. -/
theorem eventually_encloses {A : Finset ℂ} {B : Set ℂ} (hB : IsClosed B)
    (h : Disjoint (A : Set ℂ) B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Encloses (fun p : A => circlePath (p : ℂ) ε) (A : Set ℂ) B := by
  have hAB : ∀ p ∈ A, ∀ᶠ z in 𝓝[≠] p, z ∉ (A : Set ℂ) ∪ B := fun p hp => by
    filter_upwards [nhdsNE_le_cofinite p A.finite_toSet.compl_mem_cofinite,
      nhdsWithin_le_nhds (hB.isOpen_compl.mem_nhds (Set.disjoint_left.1 h hp))] with z hA hB
    exact not_or.2 ⟨hA, hB⟩
  filter_upwards [A.eventually_all.2 fun p hp => eventually_closedBall_disjoint (hAB p hp),
    self_mem_nhdsWithin] with ε hε (h0 : 0 < ε)
  have hzero : ∀ j ∈ A, ∀ p ∈ (A : Set ℂ) ∪ B, p ≠ j → ∮ z in C(j, ε), (z - p)⁻¹ = 0 := by
    intro j hj p hp hpj
    have hne : ∀ z ∈ Metric.closedBall j ε, z - p ≠ 0 := fun z hz hzp =>
      (hε j hj).2 p (sub_eq_zero.1 hzp ▸ hz) hpj hp
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h0.le
      Set.countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun z hz =>
        (differentiableAt_id.sub_const p).inv (hne z (Metric.ball_subset_closedBall hz.1))
  refine ⟨fun _ => isContour_circlePath _ _, fun j t ht => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hs : circlePath (j : ℂ) ε t ∈ Metric.sphere (j : ℂ) ε :=
      circleMap_mem_sphere (j : ℂ) h0.le _
    exact (hε j j.2).2 _ (Metric.sphere_subset_closedBall hs) (Metric.ne_of_mem_sphere hs h0.ne') ht
  · simp only [curveIntegral_circlePath]
    rw [Fintype.sum_eq_single (⟨p, hp⟩ : A) fun j hj =>
        hzero j j.2 p (.inl hp) fun h => hj (Subtype.ext h.symm),
      circleIntegral.integral_sub_center_inv _ h0.ne']
  · simp only [curveIntegral_circlePath]
    exact sum_eq_zero fun j _ => hzero j j.2 p (.inr hp) fun e =>
      Set.disjoint_left.1 h j.2 (e ▸ hp)

end Checks.PathResidues
