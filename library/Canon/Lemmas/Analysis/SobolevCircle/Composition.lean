/-
Composition of Sobolev functions on the circle with smooth maps.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Product
import Canon.Lemmas.Analysis.SobolevCircle.Derivative
import Canon.Lemmas.Analysis.SobolevCircle.Translation
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Composition of Sobolev functions on the circle with smooth maps

For `s > 1/2` composition with a smooth function is bounded and Lipschitz on bounded sets of
functions of finite energy of order `s`.  Below order one this is seen on translations; from there
on it follows by induction from the chain rule and the product estimate, and passes from smooth
functions to all of them along the partial sums.

## Main results

* `SobolevCircle.exists_energy_comp_le`: composition is bounded.
* `SobolevCircle.exists_energy_comp_sub_le`: composition is Lipschitz.
-/

open MeasureTheory AddCircle Filter
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace SobolevCircle

variable {T : ℝ} [hT : Fact (0 < T)]

variable {ι : Type} [Fintype ι]

/-- The complex function that a real function of a tuple makes of a continuous tuple. -/
def compTuple {f : (ι → ℝ) → ℝ} (hf : Continuous f) (u : C(AddCircle T, ι → ℝ)) :
    C(AddCircle T, ℂ) :=
  ⟨fun x => (f (u x) : ℂ), Complex.continuous_ofReal.comp (hf.comp (map_continuous u))⟩

omit hT [Fintype ι] in
/-- The values of a composition. -/
@[simp] theorem compTuple_apply {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (u : C(AddCircle T, ι → ℝ)) (x : AddCircle T) : compTuple hf u x = (f (u x) : ℂ) := rfl

/-- A component of a continuous tuple, as a complex function. -/
def component (u : C(AddCircle T, ι → ℝ)) (i : ι) : C(AddCircle T, ℂ) :=
  compTuple (continuous_apply i) u

omit hT [Fintype ι] in
/-- The values of a component. -/
@[simp] theorem component_apply (u : C(AddCircle T, ι → ℝ)) (i : ι) (x : AddCircle T) :
    component u i x = (u x i : ℂ) := rfl

/-- Functions of bounded energy of order more than one half are uniformly bounded. -/
theorem exists_norm_le {s : ℝ} (hs : 1 / 2 < s) (R : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ f : C(AddCircle T, ℂ), energy s f ≤ R → ‖f‖ ≤ M := by
  set K := (∑' n : ℤ, ENNReal.ofReal (weight (-s) n)).toNNReal with hK
  refine ⟨NNReal.sqrt (K * R), fun f hf => (ContinuousMap.norm_le _ (NNReal.coe_nonneg _)).2
    fun x => ?_⟩
  have h := (enorm_sq_le_energy hs (ne_top_of_le_ne_top ENNReal.coe_ne_top hf) x).trans
    (mul_le_mul' le_rfl hf)
  rw [← ENNReal.coe_toNNReal (tsum_weight_neg_ne_top hs), ← ENNReal.coe_mul, ← hK,
    show ‖f x‖ₑ = (‖f x‖₊ : ℝ≥0∞) from rfl, ← ENNReal.coe_pow, ENNReal.coe_le_coe] at h
  exact NNReal.coe_le_coe.2 ((NNReal.le_sqrt_iff_sq_le).2 h)

/-- A bound on the energies of the components bounds the tuple. -/
theorem exists_norm_tuple_le {s : ℝ} (hs : 1 / 2 < s) (R : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ u : C(AddCircle T, ι → ℝ), (∀ i, energy s (component u i) ≤ R) →
      ∀ x, ‖u x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_le (T := T) hs R
  refine ⟨M, fun u hu x => (pi_norm_le_iff_of_nonneg M.coe_nonneg).2 fun i => ?_⟩
  simpa using ((component u i).norm_coe_le_norm x).trans (hM _ (hu i))

/-- Composition is bounded below order one. -/
theorem exists_energy_comp_le_of_lt_one {s : ℝ} (hs : 1 / 2 < s) (hs1 : s < 1)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ u : C(AddCircle T, ι → ℝ), (∀ i, energy s (component u i) ≤ R) →
      energy s (compTuple hf.continuous u) ≤ C := by
  obtain ⟨C, hC⟩ := exists_energy_le_of_norm_sub_le (T := T) (s := s) (by linarith) hs1 ι
  obtain ⟨M, hM⟩ := exists_norm_tuple_le (T := T) (ι := ι) hs R
  obtain ⟨L, hL⟩ := (hf.of_le (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : ι → ℝ) M)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ι → ℝ) M).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨C * (Real.toNNReal B ^ 2 + L ^ 2 * (Fintype.card ι * R)),
    fun u hu => ?_⟩
  have hmem : ∀ x, u x ∈ Metric.closedBall (0 : ι → ℝ) M := fun x => by simpa using hM u hu x
  refine (hC (compTuple hf.continuous u) (component u) L fun x y => ?_).trans ?_
  · simp only [compTuple_apply, component_apply, ← Complex.ofReal_sub, Complex.norm_real]
    refine (hL.norm_sub_le (hmem x) (hmem y)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2 fun i => ?_
    exact Finset.single_le_sum (f := fun j => ‖u x j - u y j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  push_cast
  gcongr
  · refine (energy_zero_le _).trans ?_
    rw [← ENNReal.coe_pow, ENNReal.ofReal_le_coe, NNReal.coe_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (ContinuousMap.norm_le _ (NNReal.coe_nonneg _)).2 fun x => by
      simpa [Complex.norm_real] using (hB _ (hmem x)).trans (Real.le_coe_toNNReal B)
  · exact (Finset.sum_le_sum fun i _ => hu i).trans (by simp)

/-- The derivative of a continuously differentiable periodic tuple. -/
def HasPeriodicDeriv (u u' : C(AddCircle T, ι → ℝ)) : Prop :=
  ∀ y : ℝ, HasDerivAt (fun z : ℝ => u z) (u' y) y

/-- Composition is bounded on continuously differentiable tuples at every order. -/
theorem exists_energy_comp_le_of_smooth (k : ℕ) :
    ∀ {s : ℝ}, 1 / 2 < s → s < k + 1 → ∀ {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ≥0),
      ∃ C : ℝ≥0, ∀ u u' : C(AddCircle T, ι → ℝ), HasPeriodicDeriv u u' →
        (∀ i, energy s (component u i) ≤ R) → energy s (compTuple hf.continuous u) ≤ C := by
  classical
  induction k with
  | zero =>
    intro s hs hs1 f hf R
    obtain ⟨C, hC⟩ := exists_energy_comp_le_of_lt_one (T := T) hs (by simpa using hs1) hf R
    exact ⟨C, fun u _ _ hu => hC u hu⟩
  | succ k ih =>
    intro s hs hs1 f hf R
    push_cast at hs1
    by_cases h1 : s < 1
    · exact ih hs (h1.trans_le (by simp)) hf R
    by_cases hk : s < k + 1
    · exact ih hs hk hf R
    set σ := max (3 / 4 : ℝ) (s - 1) with hσ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hσ2 : 1 / 2 < σ := lt_max_of_lt_left (by norm_num)
    have hσk : σ < k + 1 := max_lt (by linarith) (by linarith)
    have hσs : σ ≤ s := max_le (by linarith) (by linarith)
    have hdf : ∀ i, ContDiff ℝ ∞ fun p => fderiv ℝ f p (Pi.single i 1) := fun i =>
      (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    choose C hC using fun i => ih hσ2 hσk (hdf i) R
    obtain ⟨C₀, hC₀⟩ := ih hσ2 hσk hf R
    obtain ⟨P, hP⟩ := exists_energy_mul_le (T := T) hσ2 (t := s - 1)
      (abs_le.2 ⟨by linarith, le_max_right _ _⟩)
    set c := Real.toNNReal ((T / (2 * Real.pi)) ^ 2) with hc
    refine ⟨C₀ + Fintype.card ι * ∑ i, P * C i * R, fun u u' hu hE => ?_⟩
    have hE' : ∀ i, energy σ (component u i) ≤ R := fun i => (energy_mono hσs _).trans (hE i)
    have hcomp : ∀ i (y : ℝ), HasDerivAt (fun z : ℝ => component u i z) (component u' i y) y :=
      fun i y => ((hasDerivAt_pi.1 (hu y)) i).ofReal_comp
    have hder : ∀ y : ℝ, HasDerivAt (fun z : ℝ => compTuple hf.continuous u z)
        ((∑ i, compTuple (hdf i).continuous u * component u' i : C(AddCircle T, ℂ)) y) y := by
      intro y
      refine (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
        (hu y)).ofReal_comp).congr_deriv ?_
      conv_lhs => rw [pi_eq_sum_univ' (u' y)]
      simp [mul_comm]
    rw [energy_eq_add_energy_deriv s _ _ hder]
    push_cast
    refine add_le_add ?_ ?_
    · exact (energy_mono (le_max_right _ _) _).trans (hC₀ u u' hu hE')
    calc _ ≤ ENNReal.ofReal ((T / (2 * Real.pi)) ^ 2) * (Fintype.card ι *
          ∑ i, P * C i * energy (s - 1) (component u' i)) := by
          gcongr
          refine (energy_sum_le _ _ _).trans ?_
          rw [Finset.card_univ]
          gcongr with i
          refine (hP _ _ (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC i u u' hu hE'))).trans ?_
          gcongr
          exact hC i u u' hu hE'
      _ = Fintype.card ι * ∑ i, P * C i *
          (ENNReal.ofReal ((T / (2 * Real.pi)) ^ 2) * energy (s - 1) (component u' i)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        gcongr with i
        refine le_trans ?_ (hE i)
        rw [energy_eq_add_energy_deriv s _ _ (hcomp i)]
        exact le_add_self

/-- **Composition is bounded**: for `s > 1/2` a smooth function of a tuple of functions with
energies of order `s` at most `R` has bounded energy of order `s`. -/
theorem exists_energy_comp_le {s : ℝ} (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (R : ℝ≥0) : ∃ C : ℝ≥0, ∀ u : C(AddCircle T, ι → ℝ), (∀ i, energy s (component u i) ≤ R) →
      energy s (compTuple hf.continuous u) ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt s
  obtain ⟨C, hC⟩ := exists_energy_comp_le_of_smooth (T := T) k hs
    (hk.trans (lt_add_one _)) hf R
  refine ⟨C, fun u hu => ?_⟩
  let v : ℕ → C(AddCircle T, ι → ℝ) := fun N =>
    ⟨fun x i => (partialSum (component u i) N x).re,
      continuous_pi fun i => Complex.continuous_re.comp (map_continuous _)⟩
  have hv : ∀ N i, component (v N) i = partialSum (component u i) N := fun N i => by
    ext x
    exact Complex.conj_eq_iff_re.1 (conj_partialSum (fun y => Complex.conj_ofReal _) N x)
  have htend : Tendsto v atTop (𝓝 u) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    have hi : ∀ i, TendstoUniformly (fun N => ⇑(partialSum (component u i) N))
        (⇑(component u i)) atTop := fun i =>
      (ContinuousMap.tendsto_iff_tendstoUniformly).1 (tendsto_partialSum hs
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (hu i)))
    simp only [Metric.tendstoUniformly_iff] at hi ⊢
    intro ε hε
    filter_upwards [eventually_all.2 fun i => hi i ε hε] with N hN x
    refine (dist_pi_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ (hN i x)
    have := Complex.abs_re_le_norm (component u i x - partialSum (component u i) N x)
    simpa [Complex.dist_eq, Real.dist_eq, v] using this
  have hd : ∀ N, ∃ w, HasPeriodicDeriv (v N) w := by
    intro N
    have hper : Function.Periodic (fun y : ℝ => v N (y : AddCircle T)) T := fun y => by simp
    have hsm : ContDiff ℝ ∞ fun y : ℝ => v N (y : AddCircle T) :=
      contDiff_pi.2 fun i => Complex.reCLM.contDiff.comp (contDiff_partialSum _ N)
    set g := fun y : ℝ => v N (y : AddCircle T) with hg
    have hdper : Function.Periodic (deriv g) T := fun y => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · y) (funext fun z => hper z)
    refine ⟨⟨hdper.lift, Continuous.quotient_liftOn' (hsm.continuous_deriv (by simp)) _⟩,
      fun y => ?_⟩
    exact (hsm.differentiable (by simp) y).hasDerivAt
  refine energy_le_of_tendsto (g := fun N => compTuple hf.continuous (v N))
    (((ContinuousMap.continuous_postcomp
      ⟨fun p => ((f p : ℝ) : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩).tendsto u).comp
        htend) fun N => ?_
  obtain ⟨w, hw⟩ := hd N
  exact hC (v N) w hw fun i => by rw [hv]; exact (energy_partialSum_le _ _ _).trans (hu i)

/-- The pair of two tuples, as a tuple indexed by the disjoint union. -/
def pairTuple (u v : C(AddCircle T, ι → ℝ)) : C(AddCircle T, ι ⊕ ι → ℝ) :=
  ⟨fun x => Sum.elim (u x) (v x), continuous_pi fun j => by
    cases j <;> exact (continuous_apply _).comp (map_continuous _)⟩

/-- The mean of the `i`-th partial derivative of `f` on the segment between two points. -/
def meanPartial [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) (p : ι ⊕ ι → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1,
    fderiv ℝ f ((fun j => p (.inr j)) + r • ((fun j => p (.inl j)) - fun j => p (.inr j)))
      (Pi.single i 1)

/-- The mean partial derivative of a smooth function is smooth. -/
theorem contDiff_meanPartial [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (meanPartial f i) :=
  contDiff_intervalIntegral_of_contDiff (ψ := fun p r => fderiv ℝ f _ (Pi.single i 1))
    (((hf.fderiv_right (m := ∞) le_rfl).comp (by fun_prop)).clm_apply contDiff_const)

omit [Fintype ι] in
/-- On a degenerate segment the mean partial derivative is the partial derivative. -/
theorem meanPartial_self [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) (p : ι → ℝ) :
    meanPartial f i (Sum.elim p p) = fderiv ℝ f p (Pi.single i 1) := by
  simp [meanPartial]

omit hT in
/-- **Hadamard's formula** for the difference of two compositions. -/
theorem compTuple_sub_eq [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (u v : C(AddCircle T, ι → ℝ)) :
    (compTuple hf.continuous u - compTuple hf.continuous v : C(AddCircle T, ℂ)) =
      ∑ i, compTuple (contDiff_meanPartial hf i).continuous (pairTuple u v) *
        component (u - v) i := by
  ext x
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (v x + r • (u x - v x)))
      (fderiv ℝ f (v x + r • (u x - v x)) (u x - v x)) r := fun r =>
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const (u x - v x)).const_add (v x))).congr_deriv (by simp)
  have hcont : ∀ z : ι → ℝ, Continuous fun r : ℝ => fderiv ℝ f (v x + r • (u x - v x)) z :=
    fun z => ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun r _ => hline r) ((hcont _).intervalIntegrable _ _)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  have h2 : f (u x) - f (v x) =
      ∑ i, meanPartial f i (pairTuple u v x) * (u x i - v x i) := by
    have hz : ∀ (A : (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ), A z = ∑ i, z i * A (Pi.single i 1) :=
      fun A z => by conv_lhs => rw [pi_eq_sum_univ' z]; simp
    rw [← h, intervalIntegral.integral_congr fun r _ => hz (fderiv ℝ f (v x + r • (u x - v x)))
      (u x - v x), intervalIntegral.integral_finsetSum fun i _ =>
        ((hcont _).const_mul _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
    rfl
  simpa using congrArg ((↑) : ℝ → ℂ) h2

/-- The energy of a sum of products, with a common bound for the first factors. -/
theorem exists_energy_sum_mul_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C : ℝ≥0, ∀ (a b : ι → C(AddCircle T, ℂ)) (B : ℝ≥0∞), B ≠ ⊤ → (∀ i, energy s (a i) ≤ B) →
      energy s (∑ i, a i * b i : C(AddCircle T, ℂ)) ≤ C * B * ∑ i, energy s (b i) := by
  obtain ⟨P, hP⟩ := exists_energy_mul_le (T := T) hs (t := s) (abs_le.2 ⟨by linarith, le_rfl⟩)
  refine ⟨Fintype.card ι * P, fun a b B hB ha => (energy_sum_le _ _ _).trans ?_⟩
  rw [Finset.card_univ]
  push_cast
  rw [mul_assoc, mul_assoc]
  gcongr
  rw [Finset.mul_sum, Finset.mul_sum]
  gcongr with i
  refine (hP _ _ (ne_top_of_le_ne_top hB (ha i))).trans ?_
  rw [mul_assoc]
  gcongr
  exact ha i

/-- **Composition is Lipschitz**: for `s > 1/2`, on tuples with energies of order `s` at most
`R`, the energy of the difference of the compositions is bounded by those of the differences. -/
theorem exists_energy_comp_sub_le {s : ℝ} (hs : 1 / 2 < s) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ u v : C(AddCircle T, ι → ℝ), (∀ i, energy s (component u i) ≤ R) →
      (∀ i, energy s (component v i) ≤ R) →
      energy s (compTuple hf.continuous u - compTuple hf.continuous v : C(AddCircle T, ℂ)) ≤
        C * ∑ i, energy s (component (u - v) i) := by
  classical
  choose C hC using fun i => exists_energy_comp_le (T := T) hs (contDiff_meanPartial hf i) R
  obtain ⟨P, hP⟩ := exists_energy_sum_mul_le (T := T) (ι := ι) hs
  refine ⟨P * ∑ i, C i, fun u v hu hv => ?_⟩
  rw [compTuple_sub_eq hf u v]
  refine (hP _ _ _ ENNReal.coe_ne_top fun i => (hC i _ ?_).trans
    (ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)))).trans
    (by push_cast; rfl)
  rintro (j | j)
  exacts [hu j, hv j]

/-- **Composition is differentiable**: for `s > 1/2`, the energy of the error of the linear
approximation of a composition is bounded by the square of those of the increment. -/
theorem exists_energy_comp_taylor_le [DecidableEq ι] {s : ℝ} (hs : 1 / 2 < s)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ u h : C(AddCircle T, ι → ℝ), (∀ i, energy s (component u i) ≤ R) →
      (∀ i, energy s (component (u + h) i) ≤ R) →
      energy s (compTuple hf.continuous (u + h) - compTuple hf.continuous u -
          ∑ i, compTuple (((hf.fderiv_right (m := ∞) le_rfl).clm_apply
            (contDiff_const (c := (Pi.single i 1 : ι → ℝ)))).continuous) u * component h i :
          C(AddCircle T, ℂ)) ≤
        C * (∑ i, energy s (component h i)) ^ 2 := by
  choose L hL using fun i => exists_energy_comp_sub_le (T := T) hs (contDiff_meanPartial hf i) R
  obtain ⟨P, hP⟩ := exists_energy_sum_mul_le (T := T) (ι := ι) hs
  refine ⟨P * ∑ i, L i, fun u h hu huh => ?_⟩
  have hfin : ∑ i, energy s (component h i) ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => by
    have e : component h i =
        ∑ b : Bool, cond b (component (u + h) i) (-component u i) := by
      ext x; simp
    rw [e]
    refine ne_top_of_le_ne_top ?_ (energy_sum_le _ _ _)
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.2 fun b _ => ?_)
    cases b
    · rw [cond_false, ContinuousMap.coe_neg, show -⇑(component u i) = (-1 : ℂ) • ⇑(component u i)
        from (neg_one_smul ℂ _).symm, energy_const_smul]
      exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.coe_ne_top (hu i))
    · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (huh i)
  have hw : ∀ j, component (pairTuple (u + h) u - pairTuple u u) j =
      Sum.elim (component h) (fun _ => 0) j := by
    rintro (j | j) <;> ext x <;> simp [pairTuple]
  have heq : compTuple hf.continuous (u + h) - compTuple hf.continuous u -
      ∑ i, compTuple (((hf.fderiv_right (m := ∞) le_rfl).clm_apply
        (contDiff_const (c := (Pi.single i 1 : ι → ℝ)))).continuous) u * component h i =
      ∑ i, (compTuple (contDiff_meanPartial hf i).continuous (pairTuple (u + h) u) -
        compTuple (contDiff_meanPartial hf i).continuous (pairTuple u u)) * component h i := by
    rw [compTuple_sub_eq hf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel_left, sub_mul]
    congr 2
    ext x
    simp [pairTuple, meanPartial_self]
  rw [heq]
  refine (hP _ _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) fun i =>
    (hL i _ _ ?_ ?_).trans (mul_le_mul' (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i))) ?_)).trans
    (le_of_eq (by push_cast; ring))
  · rintro (j | j)
    exacts [huh j, hu j]
  · rintro (j | j) <;> exact hu j
  · simp [hw, Fintype.sum_sum_type]

end SobolevCircle
