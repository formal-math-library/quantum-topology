/-
The Cauchy-Riemann operator with a nondegenerate potential is an isomorphism on the functions on
the cylinder that tend to zero at both ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SlowTurn
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.TestSpace
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.AxisEnd

/-!
# Functions on the cylinder

The fields on the cylinder `ℝ × ℝ/ℤ` are limits of smooth functions that tend to zero at both ends
together with their derivative `∂ₛ + i ∂ₜ`.  With a nondegenerate symmetric potential that depends
on `t` alone the operator is an isomorphism.

## Main definitions

* `FarFloer.Taubes.cylinderEnds`: the ends.
* `FarFloer.Taubes.cylinderSpace`: the fields on the cylinder.

## Main results

* `FarFloer.Taubes.isInvertible_cylinderSpace_operator`
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- The ends of the cylinder. -/
def cylinderEnds : Filter (ℝ × ℝ) := comap (fun q => |q.1|) atTop

theorem eventually_cylinderEnds {p : ℝ × ℝ → Prop} :
    (∀ᶠ q in cylinderEnds, p q) ↔ ∃ R, ∀ q : ℝ × ℝ, R ≤ |q.1| → p q := by
  refine eventually_comap.trans (eventually_atTop.trans ⟨?_, ?_⟩)
  · exact fun ⟨R, hR⟩ => ⟨R, fun q hq => hR _ hq q rfl⟩
  · exact fun ⟨R, hR⟩ => ⟨R, fun r hr q hq => hR q (hq ▸ hr)⟩

theorem tendsto_cylinderEnds {V : Type*} [NormedAddCommGroup V] {g : ℝ × ℝ → V} :
    Tendsto g cylinderEnds (𝓝 0) ↔ ∀ ε > 0, ∃ R, ∀ s t, R ≤ |s| → ‖g (s, t)‖ ≤ ε := by
  rw [cylinderEnds, NormedAddGroup.nhds_zero_basis_norm_lt.tendsto_right_iff]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 (h ε hε))
    exact ⟨R, fun s t hs => (hR _ hs (s, t) rfl).le⟩
  · obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
    refine eventually_comap.2 (eventually_atTop.2 ⟨R, fun r hr q hq => ?_⟩)
    exact (hR q.1 q.2 (hq ▸ hr)).trans_lt (half_lt_self hε)

theorem IsPeriodicField.add {f g : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) (hg : IsPeriodicField g) :
    IsPeriodicField fun s t => f s t + g s t :=
  ⟨hf.smooth.add hg.smooth, fun s t => by
    show f s (t + 1) + g s (t + 1) = _
    rw [hf.periodic s t, hg.periodic s t]⟩

theorem IsPeriodicField.const_mul {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) (c : ℂ) :
    IsPeriodicField fun s t => c * f s t :=
  ⟨contDiff_const.mul hf.smooth, fun s t => by
    show c * f s (t + 1) = _
    rw [hf.periodic s t]⟩

theorem dbarField_const_mul (f : ℝ → ℝ → ℂ) (c : ℂ) (s t : ℝ) :
    dbarField (fun s t => c * f s t) s t = c * dbarField f s t := by
  have h1 : timeDerivative (fun s t => c * f s t) s t = c * timeDerivative f s t :=
    deriv_const_mul_field c
  have h2 : circleDerivative (fun s t => c * f s t) s t = c * circleDerivative f s t :=
    deriv_const_mul_field c
  rw [dbarField, dbarField, h1, h2]
  ring

/-- A smooth function on the cylinder has smooth derivatives. -/
theorem IsPeriodicField.dbarField {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) :
    IsPeriodicField (dbarField f) :=
  hf.timeDerivative.add (hf.circleDerivative.const_mul Complex.I)

theorem timeDerivative_eq_zero {f : ℝ → ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ s ∈ U, ∀ t, f s t = 0) {s : ℝ} (hs : s ∈ U) (t : ℝ) : timeDerivative f s t = 0 := by
  have h1 : (fun s' => f s' t) =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hs] with s' hs' using h s' hs' t
  exact h1.deriv_eq.trans (deriv_const s 0)

theorem dbarField_eq_zero {f : ℝ → ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ s ∈ U, ∀ t, f s t = 0) {s : ℝ} (hs : s ∈ U) (t : ℝ) : dbarField f s t = 0 := by
  have h1 : circleDerivative f s t = 0 := by
    rw [circleDerivative, show f s = fun _ => 0 from funext (h s hs), deriv_const]
  rw [dbarField, timeDerivative_eq_zero hU h hs, h1, mul_zero, add_zero]

/-- The smooth functions on the cylinder with compact support. -/
def cylinderTests : Submodule ℝ (ℝ × ℝ → ℂ) where
  carrier := {f | IsPeriodicField (fun s t => f (s, t)) ∧ ∃ R, ∀ s t, R < |s| → f (s, t) = 0}
  zero_mem' := ⟨⟨contDiff_const, fun _ _ => rfl⟩, 0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, R, hR⟩ ⟨hg, R', hR'⟩
    refine ⟨hf.add hg, max R R', fun s t h => ?_⟩
    rw [Pi.add_apply, hR s t ((le_max_left _ _).trans_lt h),
      hR' s t ((le_max_right _ _).trans_lt h), add_zero]
  smul_mem' := by
    rintro c f ⟨hf, R, hR⟩
    exact ⟨hf.const_mul c, R, fun s t h => by rw [Pi.smul_apply, hR s t h, smul_zero]⟩

/-- The functions on the cylinder with the operator `∂ₛ + i ∂ₜ`. -/
def cylinderSpace : TestSpace (ℝ × ℝ) where
  tests := cylinderTests
  dbar f q := dbarField (fun s t => f (s, t)) q.1 q.2
  exists_bound := by
    rintro f ⟨hf, R, hR⟩
    obtain ⟨C, hC⟩ := hf.exists_bound R
    refine ⟨max C 0, fun q => ?_⟩
    rcases le_or_gt |q.1| R with h | h
    · exact (hC _ _ h).trans (le_max_left _ _)
    · exact (norm_eq_zero.2 (hR _ _ h)).trans_le (le_max_right _ _)
  isLinearMap :=
    ⟨fun f g => funext fun q => GaugeAnalysis.dbarField_add f.2.1 g.2.1 q.1 q.2,
      fun c f => funext fun q => dbarField_const_mul (fun s t => f.1 (s, t)) c q.1 q.2⟩
  dbar_mem := by
    rintro f ⟨hf, R, hR⟩
    exact ⟨hf.dbarField, R, fun s t h => dbarField_eq_zero (isOpen_lt continuous_const
      continuous_abs) (fun s hs t => hR s t hs) h t⟩

theorem cylinderOperator_eq_dbarField (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (f : ℝ → ℝ → ℂ) (s t : ℝ) :
    cylinderOperator S f s t = dbarField f s t + S s t (f s t) := rfl

/-- **Functions that tend to zero** at both ends together with their derivatives are fields. -/
theorem mem_cylinderSpace_fields {w : Bounded (ℝ × ℝ) × Bounded (ℝ × ℝ)}
    (hw : IsPeriodicField fun s t => w.1 (s, t)) (h : Tendsto w.1 cylinderEnds (𝓝 0))
    (h' : Tendsto w.2 cylinderEnds (𝓝 0))
    (hd : ∀ s t, w.2 (s, t) = dbarField (fun s t => w.1 (s, t)) s t) :
    w ∈ cylinderSpace.fields := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_slowCutoff
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := tendsto_cylinderEnds.1 h (ε / 4) (by positivity)
  obtain ⟨R', hR'⟩ := tendsto_cylinderEnds.1 h' (ε / 4) (by positivity)
  obtain ⟨n, hn, hnR, hnR'⟩ : ∃ n : ℕ, 1 / ((n : ℝ) + 1) * ‖w.1‖ ≤ ε / 4 ∧ R ≤ n ∧ R' ≤ n := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ‖w.1‖) atTop (𝓝 (0 * ‖w.1‖)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h1
    exact ((h1.eventually_le_const (by positivity : 0 < ε / 4)).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop R).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop R'))).exists
  obtain ⟨C, hC⟩ := hφ1 n
  have h1 : (fun q : ℝ × ℝ => (φ n q.1 : ℂ) * w.1 q) ∈ cylinderSpace.tests :=
    ⟨GaugeAnalysis.isPeriodicField_axis_mul (hφ n) hw, C, fun s t hs => by simp [hC s hs]⟩
  have h2 : ∀ s, φ n s ∈ Icc (0 : ℝ) 1 := fun s => (hφ0 n s).1
  have h3 : ∀ (f : Bounded (ℝ × ℝ)), (∀ s t, (n : ℝ) ≤ |s| → ‖f (s, t)‖ ≤ ε / 4) → ∀ q,
      ‖f q - φ n q.1 * f q‖ ≤ ε / 4 := fun f hf q => by
    rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (h2 q.1).2)]
    rcases le_total (n : ℝ) |q.1| with h4 | h4
    · exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (h2 q.1).1)).trans
        (hf q.1 q.2 h4)
    · rw [(hφ0 n q.1).2.1 h4, sub_self, zero_mul]
      positivity
  refine ⟨_, ⟨⟨_, h1⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [Prod.norm_def]
  refine max_le ((BoundedMap.norm_le (by positivity)).2 fun q => ?_)
    ((BoundedMap.norm_le (by positivity)).2 fun q => ?_)
  · exact (h3 w.1 (fun s t hs => hR s t (hnR.trans hs)) q).trans (by linarith)
  · have h4 : w.2 q - dbarField (fun s t => (φ n s : ℂ) * w.1 (s, t)) q.1 q.2 =
        w.2 q - φ n q.1 * w.2 q - ((deriv (φ n) q.1 : ℝ) : ℂ) * w.1 q := by
      rw [GaugeAnalysis.dbarField_axis_mul (hφ n) hw, ← hd]
      ring
    refine (congrArg norm h4).trans_le ((norm_sub_le _ _).trans
      ((add_le_add (h3 w.2 (fun s t hs => hR' s t (hnR'.trans hs)) q) ?_).trans_eq
        (by ring : ε / 4 + ε / 4 = ε / 2)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hφ0 n q.1).2.2 (w.1.norm_apply_le q) (norm_nonneg _)
      (by positivity)).trans hn

/-- A smooth bounded potential on the cylinder. -/
structure IsCylinderPotential (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 q.2
  periodic : ∀ s, Function.Periodic (S s) 1
  bounded : ∃ C, ∀ q : ℝ × ℝ, ‖S q.1 q.2‖ ≤ C

namespace IsCylinderPotential

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}

/-- The potential as a part of order zero. -/
def toPotential (h : IsCylinderPotential S) : cylinderSpace.potentials :=
  ⟨.mk (fun q => S q.1 q.2) h.bounded, TestSpace.mem_potentials fun f hf =>
    ⟨⟨h.smooth.clm_apply hf.1.smooth, fun s t => by
      show S s (t + 1) (f (s, t + 1)) = S s t (f (s, t))
      rw [h.periodic s t, show f (s, t + 1) = f (s, t) from hf.1.periodic s t]⟩,
      hf.2.imp fun R hR s t hs => by
        show S s t (f (s, t)) = 0
        rw [hR s t hs, map_zero]⟩⟩

/-- A potential that depends on `t` alone. -/
theorem of_periodic {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1) :
    IsCylinderPotential fun _ => A :=
  ⟨hA.comp contDiff_snd, fun _ => hp, by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨C, fun q => ?_⟩
    obtain ⟨y, hy, h⟩ := hp.exists_mem_Ico₀ one_pos q.2
    exact h ▸ hC y (Ico_subset_Icc_self hy)⟩

end IsCylinderPotential

/-- A bounded solution tends to zero on the side `e = 1` or `e = -1` if the right-hand side does. -/
private theorem exists_forall_norm_le {A : ℝ → ℂ →L[ℝ] ℂ} {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f)
    {B C : ℝ} (hB : ∀ s t, ‖f s t‖ ≤ B)
    (hC : ∀ f, IsPeriodicField f → (∃ B : ℝ, ∀ s t, ‖f s t‖ ≤ B) → ∀ c : ℝ,
      (∀ s t, ‖cylinderOperator (fun _ => A) f s t‖ ≤ c) → ∀ s t, ‖f s t‖ ≤ C * c)
    {e R ε : ℝ} (he : e * e = 1) (hε : 0 < ε)
    (hR : ∀ s t, R ≤ e * s → ‖cylinderOperator (fun _ => A) f s t‖ ≤ ε) :
    ∃ R', ∀ s t, R' ≤ e * s → ‖f s t‖ ≤ C * (2 * ε) := by
  obtain ⟨D, hD, hslow⟩ := exists_abs_deriv_slow_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have he1 : |e| = 1 := by
    have h1 : |e| * |e| = 1 := by rw [← abs_mul, he, abs_one]
    nlinarith [abs_nonneg e]
  obtain ⟨T, hT, hTR, hTD⟩ : ∃ T > 0, 3 * R ≤ T ∧ D / T * B ≤ ε := by
    refine ⟨max 1 (max (3 * R) (D * B / ε)), by positivity,
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← div_le_iff₀' hε]
    exact (le_max_right _ _).trans (le_max_right _ _)
  set φ : ℝ → ℝ := fun s => slowSin T (e * s) with hφ
  have hφs : ContDiff ℝ ∞ φ := (contDiff_slowSin T).comp (contDiff_const.mul contDiff_id)
  have hφ1 : ∀ s, |φ s| ≤ 1 := fun s => abs_slowSin_le T _
  have hφ' : ∀ s, |deriv φ s| ≤ D / T := fun s => by
    have h1 : HasDerivAt φ (deriv (slowSin T) (e * s) * (e * 1)) s :=
      ((contDiff_slowSin T).differentiable (by simp) _).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul e)
    rw [h1.deriv, mul_one, abs_mul, he1, mul_one]
    exact (hslow T hT _).2
  refine ⟨T, fun s t hs => ?_⟩
  have h1 := hC _ (GaugeAnalysis.isPeriodicField_axis_mul hφs hf) ⟨B, fun s t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 s)).trans (hB s t)⟩ (2 * ε) (fun s t => by
      have h2 : cylinderOperator (fun _ => A) (fun s t => (φ s : ℂ) * f s t) s t =
          ((deriv φ s : ℝ) : ℂ) * f s t + (φ s : ℂ) * cylinderOperator (fun _ => A) f s t := by
        rw [cylinderOperator_eq_dbarField, cylinderOperator_eq_dbarField,
          GaugeAnalysis.dbarField_axis_mul hφs hf, mul_add, ← add_assoc]
        congr 1
        exact (A t).map_smul (φ s) (f s t)
      rw [h2, two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hφ' s) (hB s t) (norm_nonneg _) (by positivity)).trans hTD
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rcases le_total R (e * s) with h3 | h3
        · exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 s)).trans (hR s t h3)
        · rw [show φ s = 0 from slowSin_of_le hT (by linarith), abs_zero, zero_mul]
          exact hε.le) s t
  rwa [show φ s = 1 from slowSin_of_ge hT (by linarith), Complex.ofReal_one, one_mul] at h1

variable {A : ℝ → ℂ →L[ℝ] ℂ}

/-- **The operator of a nondegenerate potential is an isomorphism.** -/
theorem isInvertible_cylinderSpace_operator (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1)
    (hs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫) (hn : IsNondegeneratePotential A) :
    (cylinderSpace.operator (IsCylinderPotential.of_periodic hA hp).toPotential).IsInvertible := by
  obtain ⟨C, hC, hsol⟩ := exists_bounded_solution_potential hA hp hs hn
  set a := (IsCylinderPotential.of_periodic hA hp).toPotential
  set L := cylinderSpace.operator a
  have h1 : ∀ w : cylinderSpace.fields, ‖w.1.1‖ ≤ |C| * ‖L w‖ := fun w => by
    refine TestSpace.fields_induction (p := fun w => ‖w.1‖ ≤ |C| * ‖w.2 + act id a.1 w.1‖)
      (isClosed_le continuous_fst.norm (continuous_const.mul (continuous_snd.add
        ((act id a.1).continuous.comp continuous_fst)).norm)) (fun f => ?_) w.2
    refine (BoundedMap.norm_le (by positivity)).2 fun q => ?_
    refine (hC _ f.2.1 (cylinderSpace.exists_bound f.2 |>.imp fun B hB s t => hB (s, t)) _
      (fun s t => ?_) q.1 q.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    exact ((cylinderSpace.graph f).2 + act id a.1 (cylinderSpace.graph f).1).norm_apply_le (s, t)
  have h2 : ∀ w : cylinderSpace.fields, ‖w‖ ≤ ((1 + ‖a.1‖) * (|C| + 1)) * ‖L w‖ := fun w => by
    have h3 : ‖w.1.2‖ ≤ ‖L w‖ + ‖a.1‖ * ‖w.1.1‖ := by
      refine (BoundedMap.norm_le (by positivity)).2 fun q => ?_
      rw [show w.1.2 q = (L w).1 q - a.1 q (w.1.1 q) from (add_sub_cancel_right _ _).symm]
      exact (norm_sub_le _ _).trans (add_le_add ((L w).1.norm_apply_le q)
        ((Coefficient.norm_apply_apply_le a.1 q _).trans
          (mul_le_mul_of_nonneg_left (w.1.1.norm_apply_le q) (norm_nonneg _))))
    rw [Submodule.coe_norm, Prod.norm_def]
    refine max_le ((h1 w).trans ?_) (h3.trans ?_)
    · exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a.1, abs_nonneg C])
        (norm_nonneg _)
    · nlinarith [mul_le_mul_of_nonneg_left (h1 w) (norm_nonneg a.1), norm_nonneg (L w),
        norm_nonneg a.1, mul_nonneg (abs_nonneg C) (norm_nonneg (L w)),
        mul_nonneg (norm_nonneg a.1) (norm_nonneg (L w))]
  have h3 : AntilipschitzWith ⟨(1 + ‖a.1‖) * (|C| + 1), by positivity⟩ L :=
    L.antilipschitz_of_bound h2
  have h4 : IsClosed (Subtype.val '' range L) :=
    TestSpace.isClosed_values.isClosedEmbedding_subtypeVal.isClosedMap _
      (h3.isClosed_range L.uniformContinuous)
  have h5 : ∀ g : cylinderSpace.tests, cylinderSpace.value g ∈ Subtype.val '' range L := fun g => by
    obtain ⟨f, hf, ⟨B, hB⟩, hfg⟩ := hsol _ g.2.1
      (cylinderSpace.exists_bound g.2 |>.imp fun B hB s t => hB (s, t))
    have hg : ∀ s t, dbarField f s t = g.1 (s, t) - A t (f s t) := fun s t =>
      eq_sub_of_add_eq (congrFun₂ hfg s t)
    obtain ⟨R, hR⟩ := g.2.2
    have h6 : Tendsto (fun q : ℝ × ℝ => f q.1 q.2) cylinderEnds (𝓝 0) := by
      refine tendsto_cylinderEnds.2 fun ε hε => ?_
      have h7 : ∀ e : ℝ, e * e = 1 → ∃ R', ∀ s t, R' ≤ e * s → ‖f s t‖ ≤ ε := fun e he => by
        obtain ⟨R', hR'⟩ := exists_forall_norm_le hf hB hC he
          (by positivity : 0 < ε / (2 * (|C| + 1))) (R := R + 1) fun s t hs => by
            rw [hfg]
            refine (norm_eq_zero.2 (hR s t ?_)).trans_le ?_
            · have h9 : |e| * |e| = 1 := by rw [← abs_mul, he, abs_one]
              have h10 := le_abs_self (e * s)
              rw [abs_mul, show |e| = 1 by nlinarith [abs_nonneg e], one_mul] at h10
              linarith
            · positivity
        refine ⟨R', fun s t hs => (hR' s t hs).trans ?_⟩
        rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [le_abs_self C]
      obtain ⟨R₁, h₁⟩ := h7 1 (one_mul 1)
      obtain ⟨R₂, h₂⟩ := h7 (-1) (by norm_num)
      refine ⟨max R₁ R₂, fun s t hs => ?_⟩
      rcases abs_choice s with h | h
      · exact h₁ s t ((le_max_left _ _).trans (hs.trans_eq (by rw [h, one_mul])))
      · exact h₂ s t ((le_max_right _ _).trans (hs.trans_eq (by rw [h, neg_one_mul])))
    set F : Bounded (ℝ × ℝ) := .mk (fun q => f q.1 q.2) ⟨B, fun q => hB _ _⟩
    refine ⟨L ⟨(F, cylinderSpace.value g - act id a.1 F), mem_cylinderSpace_fields hf h6 ?_
      fun s t => (hg s t).symm⟩, ⟨_, rfl⟩, BoundedMap.ext fun q => sub_add_cancel _ _⟩
    refine tendsto_cylinderEnds.2 fun ε hε => ?_
    obtain ⟨R', hR'⟩ := tendsto_cylinderEnds.1 h6 (ε / (‖a.1‖ + 1)) (by positivity)
    refine ⟨max (R + 1) R', fun s t hs => ?_⟩
    change ‖g.1 (s, t) - a.1 (s, t) (f s t)‖ ≤ ε
    rw [hR s t (by linarith [(le_max_left _ _).trans hs]), zero_sub, norm_neg]
    refine (Coefficient.norm_apply_apply_le a.1 _ _).trans ((mul_le_mul_of_nonneg_left
      (hR' s t ((le_max_right _ _).trans hs)) (norm_nonneg _)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a.1]
  have h7 : Function.Surjective L := fun g => by
    obtain ⟨w, ⟨v, rfl⟩, h⟩ := TestSpace.values_induction h4 h5 g.2
    exact ⟨v, Subtype.ext h⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 h3.injective)
    (LinearMap.range_eq_top.2 h7), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end FarFloer.Taubes
