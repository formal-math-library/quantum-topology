/-
Coordinate circles in general position with respect to finitely many curves.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate circles in general position

Almost every circle round the centre of a chart meets a given closed curve in finitely many points
only: the others have a radius that is a critical value of the distance from the centre along the
curve.  Hence finitely many closed curves can be extended by coordinate circles of nearly
prescribed radii, so that any two members still have finitely many points in common.

## Main definitions

* `FloerAnalysis.coordCircle x r`: the circle of radius `r` round `x` in the chart at `x`.
* `FloerAnalysis.IsArrangement g`: simple regular closed curves, two of which have finitely many
  points in common.

## Main results

* `FloerAnalysis.exists_arrangement_sum_coordCircle`: adding circles to an arrangement.
-/

open Set Filter Function Metric MeasureTheory HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The circle of radius `r` round `x` in the chart at `x`. -/
def coordCircle (x : S) (r : ℝ) (z : Circle) : S :=
  (chartAt ℂ x).symm (chartAt ℂ x x + r * z)

section Circle

variable {x : S} {r : ℝ}

/-- The coordinate of a point of a coordinate circle. -/
theorem coordCircle_mem_closedBall (x : S) (hr : 0 ≤ r) (z : Circle) :
    chartAt ℂ x x + r * (z : ℂ) ∈ closedBall (chartAt ℂ x x) r := by
  simp [mem_closedBall, dist_eq_norm, abs_of_nonneg hr, Circle.norm_coe]

/-- A coordinate circle inside the target lies in the source, at distance `r` from the centre. -/
theorem coordCircle_spec (hr : 0 ≤ r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) (z : Circle) :
    coordCircle x r z ∈ (chartAt ℂ x).source ∧
      chartAt ℂ x (coordCircle x r z) = chartAt ℂ x x + r * z :=
  ⟨(chartAt ℂ x).map_target (hb (coordCircle_mem_closedBall x hr z)),
    (chartAt ℂ x).right_inv (hb (coordCircle_mem_closedBall x hr z))⟩

/-- A coordinate circle is simple. -/
theorem injective_coordCircle (hr : 0 < r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    Injective (coordCircle x r) := fun z w h => by
  have h' := congrArg (chartAt ℂ x) h
  rw [(coordCircle_spec hr.le hb z).2, (coordCircle_spec hr.le hb w).2] at h'
  exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h'))

/-- The points of a coordinate circle inside the target. -/
theorem mem_range_coordCircle_iff (hr : 0 < r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) {y : S} :
    y ∈ range (coordCircle x r) ↔
      y ∈ (chartAt ℂ x).source ∧ ‖chartAt ℂ x y - chartAt ℂ x x‖ = r := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(coordCircle_spec hr.le hb z).1, ?_⟩
    rw [(coordCircle_spec hr.le hb z).2]
    simp [abs_of_pos hr, Circle.norm_coe]
  · rintro ⟨hy, hn⟩
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine ⟨⟨(chartAt ℂ x y - chartAt ℂ x x) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    · show (chartAt ℂ x).symm (chartAt ℂ x x + r * ((chartAt ℂ x y - chartAt ℂ x x) / r)) = y
      rw [mul_div_cancel₀ _ hr', add_sub_cancel, (chartAt ℂ x).left_inv hy]

variable [RiemannSurface S]

/-- A coordinate circle is continuously differentiable. -/
theorem contMDiff_coordCircle (hr : 0 ≤ r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => coordCircle x r (Circle.exp θ) := by
  refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := 1) (x := x)).comp_contMDiff ?_ fun θ =>
    hb (coordCircle_mem_closedBall x hr _)
  refine contMDiff_iff_contDiff.2 ?_
  simp only [Circle.coe_exp]
  exact contDiff_const.add
    (contDiff_const.mul (((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp))

/-- The velocity of a coordinate circle does not vanish. -/
theorem velocity_coordCircle_ne_zero (hr : 0 < r)
    (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) (s : Circle) :
    velocity (coordCircle x r) s ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  intro h
  have hd := hasDerivAt_coordVelocity (contMDiff_coordCircle hr.le hb)
    (coordCircle_spec hr.le hb (Circle.exp θ)).1
  rw [show coordVelocity (coordCircle x r) x (Circle.exp θ) = 0 by
    rw [coordVelocity, h]; exact map_zero _] at hd
  have h2 : HasDerivAt (fun φ : ℝ => chartAt ℂ x x + r * Complex.exp (φ * Complex.I))
      ((r : ℂ) * (Complex.exp (θ * Complex.I) * (1 * Complex.I))) θ :=
    ((((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).cexp).const_mul (r : ℂ)).const_add _
  have he := hd.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun φ => by
    simp [(coordCircle_spec hr.le hb (Circle.exp φ)).2, Circle.coe_exp]))
  simp [hr.ne'] at he

end Circle

variable [RiemannSurface S]

/-- The squares of the radii at which a circle round `x` touches the closed curve `c`. -/
def touchingValues (c : Circle → S) (x : S) : Set ℝ :=
  (fun θ : ℝ => ‖chartAt ℂ x (c (Circle.exp θ)) - chartAt ℂ x x‖ ^ 2) ''
    {θ : ℝ | c (Circle.exp θ) ∈ (chartAt ℂ x).source ∧
      HasDerivAt (fun θ : ℝ => ‖chartAt ℂ x (c (Circle.exp θ)) - chartAt ℂ x x‖ ^ 2) 0 θ}

omit [RiemannSurface S] in
/-- Almost no circle touches a given curve. -/
theorem volume_touchingValues (c : Circle → S) (x : S) : volume (touchingValues c x) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    (fun θ hθ => ?_) fun θ _ => ?_
  · refine HasFDerivWithinAt.congr_fderiv hθ.2.hasFDerivAt.hasFDerivWithinAt ?_
    ext
    simp
  · simp [ContinuousLinearMap.det]

/-- A circle whose radius is not touching meets a closed curve in finitely many points. -/
theorem finite_inter_coordCircle {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {x : S} {r : ℝ}
    (hr : 0 < r) (hb : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (hreg : r ^ 2 ∉ touchingValues c x) :
    (range c ∩ range (coordCircle x r)).Finite := by
  set φ := chartAt ℂ x
  set N : ℝ → ℝ := fun θ => ‖φ (c (Circle.exp θ)) - φ x‖ ^ 2 with hN
  set K : Set ℝ := {θ | c (Circle.exp θ) ∈ range (coordCircle x r)} ∩ Icc 0 (2 * π)
  have hclosed : IsClosed {θ : ℝ | c (Circle.exp θ) ∈ range (coordCircle x r)} := by
    have hcirc : Continuous (coordCircle x r) :=
      φ.continuousOn_symm.comp_continuous (by fun_prop) fun z =>
        hb (coordCircle_mem_closedBall x hr.le z)
    exact (isCompact_range hcirc).isClosed.preimage hc.continuous
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (hclosed.inter isClosed_Icc)
    inter_subset_right
  have hdisc : ∀ θ ∈ K, ∀ᶠ a in 𝓝[≠] θ, a ∉ K := fun θ hθ => by
    obtain ⟨hs, hn⟩ := (mem_range_coordCircle_iff hr hb).1 hθ.1
    have hd : HasDerivAt N _ θ := ((hasDerivAt_coordVelocity hc hs).sub_const (φ x)).norm_sq
    have hne := fun h0 => hreg ⟨θ, ⟨hs, hd.congr_deriv h0⟩, by simp only at hn ⊢; rw [hn]⟩
    refine (hd.eventually_ne hne (c := r ^ 2)).mono fun a ha haK => ha ?_
    obtain ⟨-, hn'⟩ := (mem_range_coordCircle_iff hr hb).1 haK.1
    simp only [hN, φ] at hn' ⊢
    rw [hn']
  have hfin : K.Finite := hK.finite ⟨by
    refine discreteTopology_subtype_iff.2 fun θ hθ => ?_
    rw [inf_principal_eq_bot]
    exact hdisc θ hθ⟩
  refine (hfin.image fun θ => c (Circle.exp θ)).subset ?_
  rintro y ⟨⟨z, rfl⟩, hy⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨θ', hθ', he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos θ
  exact ⟨θ', ⟨by simp only [mem_ofPred_eq, ← he]; exact hy, Ico_subset_Icc_self hθ'⟩,
    congrArg c he.symm⟩

/-- Simple regular closed curves, two of which have finitely many points in common. -/
structure IsArrangement {ι : Type*} (g : ι → Circle → S) : Prop where
  /-- The curves are simple. -/
  injective : ∀ i, Injective (g i)
  /-- The curves are continuously differentiable. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g i (Circle.exp θ)
  /-- The velocity does not vanish. -/
  velocity_ne_zero : ∀ i s, velocity (g i) s ≠ 0
  /-- Two curves have finitely many points in common. -/
  finite_inter : Pairwise fun i j => (range (g i) ∩ range (g j)).Finite

omit [RiemannSurface S] in
/-- The curves of an arrangement are continuous. -/
theorem IsArrangement.continuous {ι : Type*} {g : ι → Circle → S} (hg : IsArrangement g) (i : ι) :
    Continuous (g i) :=
  isQuotientMap_exp.continuous_iff.2 (hg.contMDiff i).continuous

/-- An arrangement may be added to by a circle of almost any radius. -/
theorem IsArrangement.exists_radius {ι : Type*} [Finite ι] {g : ι → Circle → S}
    (hg : IsArrangement g) (x : S) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : closedBall (chartAt ℂ x x) (2 * ρ) ⊆ (chartAt ℂ x).target) :
    ∃ r ∈ Ioo ρ (2 * ρ), ∀ i, (range (g i) ∩ range (coordCircle x r)).Finite := by
  have hnull : volume (⋃ i, touchingValues (g i) x) = 0 :=
    measure_iUnion_null fun i => volume_touchingValues (g i) x
  have hne : ¬ Ioo (ρ ^ 2) ((2 * ρ) ^ 2) ⊆ ⋃ i, touchingValues (g i) x := fun h => by
    have h0 := measure_mono_null h hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    nlinarith
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.1 hne
  have hv0 : 0 < v := lt_trans (by positivity) hv.1
  refine ⟨√v, ⟨(Real.lt_sqrt hρ.le).2 hv.1, (Real.sqrt_lt' (by positivity)).2 hv.2⟩, fun i => ?_⟩
  refine finite_inter_coordCircle (hg.contMDiff i) (Real.sqrt_pos.2 hv0)
    ((closedBall_subset_closedBall ?_).trans hb) ?_
  · exact ((Real.sqrt_lt' (by positivity)).2 hv.2).le
  · rw [Real.sq_sqrt hv0.le]
    exact fun h => hv' (mem_iUnion.2 ⟨i, h⟩)

/-- Coordinate circles of nearly prescribed radii may be added to an arrangement. -/
theorem exists_arrangement_sum_coordCircle {ι : Type*} [Finite ι] {g : ι → Circle → S}
    (hg : IsArrangement g) {n : ℕ} (x : Fin n → S) (ρ : Fin n → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hb : ∀ k, closedBall (chartAt ℂ (x k) (x k)) (2 * ρ k) ⊆ (chartAt ℂ (x k)).target) :
    ∃ r : Fin n → ℝ, (∀ k, r k ∈ Ioo (ρ k) (2 * ρ k)) ∧
      IsArrangement (Sum.elim g fun k => coordCircle (x k) (r k)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun k => k.elim0, ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | k); exacts [hg.injective i, k.elim0]
    · rintro (i | k); exacts [hg.contMDiff i, k.elim0]
    · rintro (i | k); exacts [hg.velocity_ne_zero i, k.elim0]
    · rintro (i | k) (j | l) h
      · exact hg.finite_inter fun e => h (congrArg Sum.inl e)
      · exact l.elim0
      · exact k.elim0
      · exact k.elim0
  | succ n ih =>
    obtain ⟨r, hr, harr⟩ := ih (fun k => x k.castSucc) (fun k => ρ k.castSucc)
      (fun k => hρ _) fun k => hb _
    obtain ⟨r', hr', hfin⟩ := harr.exists_radius (x (Fin.last n)) (hρ _) (hb _)
    have hr'0 : 0 < r' := (hρ _).trans hr'.1
    have hb' : closedBall (chartAt ℂ (x (Fin.last n)) (x (Fin.last n))) r' ⊆
        (chartAt ℂ (x (Fin.last n))).target :=
      (closedBall_subset_closedBall hr'.2.le).trans (hb _)
    refine ⟨Fin.snoc r r', fun k => ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [hr', hr]
    · rintro (i | k)
      · exact harr.injective (Sum.inl i)
      · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp only [Sum.elim_inr, Fin.snoc_last,
          Fin.snoc_castSucc]
        exacts [injective_coordCircle hr'0 hb', harr.injective (Sum.inr k)]
    · rintro (i | k)
      · exact harr.contMDiff (Sum.inl i)
      · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp only [Sum.elim_inr, Fin.snoc_last,
          Fin.snoc_castSucc]
        exacts [contMDiff_coordCircle hr'0.le hb', harr.contMDiff (Sum.inr k)]
    · rintro (i | k)
      · exact harr.velocity_ne_zero (Sum.inl i)
      · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp only [Sum.elim_inr, Fin.snoc_last,
          Fin.snoc_castSucc]
        exacts [velocity_coordCircle_ne_zero hr'0 hb', harr.velocity_ne_zero (Sum.inr k)]
    · rintro (i | k) (j | l) h
      · exact hg.finite_inter fun e => h (congrArg Sum.inl e)
      · induction l using Fin.lastCases with
        | last => simpa using hfin (Sum.inl i)
        | cast l => simpa using harr.finite_inter (Sum.inl_ne_inr (a := i) (b := l))
      · induction k using Fin.lastCases with
        | last => simpa [inter_comm] using hfin (Sum.inl j)
        | cast k => simpa using harr.finite_inter (Sum.inr_ne_inl (a := j) (b := k))
      · induction k using Fin.lastCases with
        | last =>
          induction l using Fin.lastCases with
          | last => exact absurd rfl h
          | cast l => simpa [inter_comm] using hfin (Sum.inr l)
        | cast k =>
          induction l using Fin.lastCases with
          | last => simpa using hfin (Sum.inr k)
          | cast l =>
            simpa using harr.finite_inter (show Sum.inr k ≠ Sum.inr l from fun e => h
              (by rw [Sum.inr.inj e]))

end FloerAnalysis
