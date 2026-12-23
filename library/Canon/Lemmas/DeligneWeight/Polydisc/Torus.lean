/-
Rotations of a punctured polydisc and closed forms on it.
-/
import Canon.Lemmas.DeligneWeight.Polydisc.Cylinder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closed forms on a punctured polydisc, averaged over rotations

Let `U` be a polydisc about `x` without the hyperplanes `z_i = 0` for `i ∈ S`, where `x_i = 0` for
`i ∈ S`.  The rotations of the coordinates in `S` act on `U`, and each closed form on `U` of
positive degree is an invariant one plus the exterior derivative of a smooth form.

## Main results

* `FurtherNotions.DeligneWeight.exists_invariant`
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k : ℕ} {S : Finset (Fin d)} {x : Fin d → ℂ} {r : ℝ}

/-! ### The punctured polydisc -/

/-- The points of the polydisc of radius `r` about `x` off the hyperplanes `z_i = 0` for `i ∈ S`. -/
def puncturedPolydisc (S : Finset (Fin d)) (x : Fin d → ℂ) (r : ℝ) : Set (Fin d → ℂ) :=
  {z | z ∈ ball x r ∧ ∀ i ∈ S, z i ≠ 0}

theorem isOpen_puncturedPolydisc : IsOpen (puncturedPolydisc S x r) := by
  have h : puncturedPolydisc S x r = ball x r ∩ ⋂ i ∈ S, {z : Fin d → ℂ | z i ≠ 0} := by
    ext z
    simp [puncturedPolydisc]
  rw [h]
  exact isOpen_ball.inter (isOpen_biInter_finset fun i _ =>
    isOpen_ne_fun (continuous_apply i) continuous_const)

/-! ### Forms which are invariant under multiplications of the coordinates -/

/-- The multiplication of the coordinates by those of `s`. -/
def scaling (s : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (ContinuousLinearMap.mul ℂ (Fin d → ℂ) s).restrictScalars ℝ

@[simp] theorem scaling_apply (s v : Fin d → ℂ) : scaling s v = s * v := rfl

theorem continuous_scaling : Continuous (scaling (d := d)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).continuous.comp
    (ContinuousLinearMap.mul ℂ (Fin d → ℂ)).continuous

theorem scaling_mul (s t : Fin d → ℂ) : scaling (s * t) = (scaling s).comp (scaling t) := by
  ext v
  simp [mul_assoc]

/-- The multiplication of the coordinates by those of `s` keeps the set `U` and the form `β` on
it. -/
def IsInvariantUnder (U : Set (Fin d → ℂ)) (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (s : Fin d → ℂ) : Prop :=
  ∀ z ∈ U, s * z ∈ U ∧ (β (s * z)).compContinuousLinearMap (scaling s) = β z

theorem IsInvariantUnder.mul {U : Set (Fin d → ℂ)}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} {s t : Fin d → ℂ}
    (hs : IsInvariantUnder U β s) (ht : IsInvariantUnder U β t) : IsInvariantUnder U β (s * t) := by
  intro z hz
  obtain ⟨h1, h2⟩ := ht z hz
  obtain ⟨h3, h4⟩ := hs _ h1
  rw [mul_assoc]
  refine ⟨h3, ?_⟩
  rw [← h2, ← h4, scaling_mul]
  rfl

theorem IsInvariantUnder.one {U : Set (Fin d → ℂ)}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} : IsInvariantUnder U β 1 := by
  intro z hz
  rw [one_mul]
  refine ⟨hz, ?_⟩
  ext v
  exact congrArg (β z) (funext fun i => one_mul (v i))

/-! ### The mean over the rotations of one coordinate -/

/-- The rotation of the coordinate `j` by `t` full turns. -/
def turn (j : Fin d) (t : ℝ) : Fin d → ℂ :=
  Pi.mulSingle j (Complex.exp (2 * Real.pi * t * Complex.I))

theorem turn_add (j : Fin d) (s t : ℝ) : turn j (s + t) = turn j s * turn j t := by
  rw [turn, turn, turn, ← Pi.mulSingle_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem turn_one (j : Fin d) : turn j 1 = 1 := by
  rw [turn, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, Pi.mulSingle_one]

theorem norm_turn_apply (j i : Fin d) (t : ℝ) : ‖turn j t i‖ = 1 := by
  rw [turn, Pi.mulSingle_apply]
  split_ifs
  · rw [show 2 * (Real.pi : ℂ) * t * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · exact norm_one

theorem contDiff_turn (j : Fin d) : ContDiff ℝ ∞ (turn j) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i = j
  · subst hi
    simpa [turn] using
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  · simpa [turn, Pi.mulSingle_apply, hi] using contDiff_const

theorem continuous_turn (j : Fin d) : Continuous (turn j) :=
  (contDiff_turn j).continuous

theorem contDiff_turn_mul (j : Fin d) :
    ContDiff ℝ ∞ fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1 :=
  ((contDiff_turn j).comp contDiff_snd).mul contDiff_fst

theorem turn_mul_mem (hS : ∀ i ∈ S, x i = 0) {j : Fin d} (hj : j ∈ S) (t : ℝ) {z : Fin d → ℂ}
    (hz : z ∈ puncturedPolydisc S x r) : turn j t * z ∈ puncturedPolydisc S x r := by
  refine ⟨?_, fun i hi => mul_ne_zero (norm_ne_zero_iff.1 (by simp [norm_turn_apply])) (hz.2 i hi)⟩
  have hr : 0 < r := dist_nonneg.trans_lt hz.1
  have h1 := (dist_pi_lt_iff hr).1 hz.1
  refine (dist_pi_lt_iff hr).2 fun i => ?_
  by_cases hi : i = j
  · subst hi
    have := h1 i
    rw [hS i hj, dist_zero_right] at this ⊢
    rwa [Pi.mul_apply, norm_mul, norm_turn_apply, one_mul]
  · simpa [turn, Pi.mulSingle_apply, hi] using h1 i

/-- **The mean over the rotations of one coordinate.**  A closed form on the punctured polydisc is,
up to the exterior derivative of a smooth form, invariant under the rotations of the coordinate `j`,
and it keeps all the invariances that it has. -/
theorem exists_mean (hS : ∀ i ∈ S, x i = 0) {j : Fin d} (hj : j ∈ S)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ ∞ β (puncturedPolydisc S x r))
    (hc : ∀ z ∈ puncturedPolydisc S x r, extDeriv β z = 0) :
    ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) ∧
      (∀ t, IsInvariantUnder (puncturedPolydisc S x r) (β + extDeriv η) (turn j t)) ∧
      ∀ s, IsInvariantUnder (puncturedPolydisc S x r) β s →
        IsInvariantUnder (puncturedPolydisc S x r) (β + extDeriv η) s := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  have hmem : ∀ t, ∀ z ∈ U, turn j t * z ∈ U := fun t z hz => turn_mul_mem hS hj t hz
  have hfd : ∀ (t : ℝ) (z : Fin d → ℂ), fderiv ℝ (fun y => turn j t * y) z = scaling (turn j t) :=
    fun t z => (scaling (turn j t)).fderiv
  obtain ⟨η, hη, hd⟩ := exists_extDeriv_eq_mean_sub (H := fun y => turn j y.2 * y.1) (k := k)
    (β := β) hU (hU.prod isOpen_univ) hU (fun z hz t _ => ⟨hz, mem_univ t⟩)
    (contDiff_turn_mul j).contDiffOn (fun y hy => hmem _ _ hy.1) hβ hc
  set g : (Fin d → ℂ) → ℝ → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ := fun z t =>
    (β (turn j t * z)).compContinuousLinearMap (scaling (turn j t))
  have hmean : ∀ z ∈ U, (β + extDeriv η) z = ∫ t in (0 : ℝ)..1, g z t := by
    intro z hz
    have h0 : turn j 0 = 1 := by simp [turn]
    have h1 := (IsInvariantUnder.one (U := U) (β := β) z hz).2
    have h2 := hd z hz
    simp only [hfd] at h2
    rw [Pi.add_apply, h2, h0, h1, add_sub_cancel]
  have hg : ∀ z ∈ U, Continuous (g z) := by
    intro z hz
    have h1 : Continuous fun t : ℝ => turn j t * z := (continuous_turn j).mul continuous_const
    have h2 : Continuous fun t : ℝ => scaling (turn j t) :=
      continuous_scaling.comp (continuous_turn j)
    have h3 : Continuous fun p : ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => p.1.compContinuousLinearMap p.2 :=
      Manifold.contDiff_alternating_compContinuousLinearMap.continuous
    exact h3.comp ((hβ.continuousOn.comp_continuous h1 fun t => hmem t z hz).prodMk h2)
  have hcomp : ∀ z ∈ U, ∀ s, (∫ t in (0 : ℝ)..1, g z t).compContinuousLinearMap (scaling s) =
      ∫ t in (0 : ℝ)..1, (g z t).compContinuousLinearMap (scaling s) := fun z hz s =>
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℂ) (ι := Fin (k + 1))
      (scaling s)).intervalIntegral_comp_comm ((hg z hz).intervalIntegrable 0 1)).symm
  refine ⟨η, hη, fun s z hz => ⟨hmem s z hz, ?_⟩, fun s hs z hz => ⟨(hs z hz).1, ?_⟩⟩
  · rw [hmean _ (hmem s z hz), hmean z hz, hcomp _ (hmem s z hz)]
    have h1 : ∀ t, (g (turn j s * z) t).compContinuousLinearMap (scaling (turn j s)) =
        g z (t + s) := fun t => by
      simp only [g, turn_add, scaling_mul, mul_assoc]
      rfl
    have h2 : Function.Periodic (g z) 1 := fun t => by
      simp only [g, turn_add, turn_one, mul_one]
    simp only [h1]
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) s,
      h2.intervalIntegral_add_eq s 0, zero_add]
  · rw [hmean _ (hs z hz).1, hmean z hz, hcomp _ (hs z hz).1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show (g (s * z) t).compContinuousLinearMap (scaling s) = g z t
    have h1 := (hs _ (hmem t z hz)).2
    simp only [g]
    rw [← h1, show turn j t * (s * z) = s * (turn j t * z) by ring]
    ext v
    refine congrArg (β _) (funext fun i => ?_)
    show turn j t * (s * v i) = s * (turn j t * v i)
    ring

/-! ### Forms which are invariant under all rotations -/

/-- A closed form plus the exterior derivative of a smooth one is closed. -/
theorem extDeriv_add_extDeriv {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U)
    {β : E → E [⋀^Fin (k + 1)]→L[ℝ] G} {η : E → E [⋀^Fin k]→L[ℝ] G} (hβ : ContDiffOn ℝ ∞ β U)
    (hη : ContDiffOn ℝ ∞ η U) {z : E} (hz : z ∈ U) (hc : extDeriv β z = 0) :
    extDeriv (β + extDeriv η) z = 0 := by
  rw [extDeriv_add ((hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz))
    (((contDiffOn_extDeriv_of_isOpen hU hη).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz)), hc,
    extDeriv_extDeriv_apply (hη.contDiffAt (hU.mem_nhds hz)) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out), add_zero]

/-- **Closed forms on a punctured polydisc are invariant under the rotations** up to the exterior
derivative of a smooth form. -/
theorem exists_invariant (hS : ∀ i ∈ S, x i = 0)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ ∞ β (puncturedPolydisc S x r))
    (hc : ∀ z ∈ puncturedPolydisc S x r, extDeriv β z = 0) :
    ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) ∧
      ∀ s : Fin d → ℂ, (∀ i, ‖s i‖ = 1) → (∀ i ∉ S, s i = 1) →
        IsInvariantUnder (puncturedPolydisc S x r) (β + extDeriv η) s := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  have key : ∀ S' ⊆ S, ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ, ContDiffOn ℝ ∞ η U ∧
      ∀ j ∈ S', ∀ t, IsInvariantUnder U (β + extDeriv η) (turn j t) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact fun _ => ⟨0, contDiffOn_const, by simp⟩
    | insert j S' _ ih =>
      intro hj
      obtain ⟨η, hη, h⟩ := ih ((Finset.subset_insert _ _).trans hj)
      obtain ⟨η', hη', h1, h2⟩ := exists_mean hS (hj (Finset.mem_insert_self _ _))
        (hβ.add (contDiffOn_extDeriv_of_isOpen hU hη)) fun z hz =>
          extDeriv_add_extDeriv hU hβ hη hz (hc z hz)
      refine ⟨η + η', hη.add hη', fun i hi t => ?_⟩
      have h3 : IsInvariantUnder U (β + extDeriv η + extDeriv η') (turn i t) := by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h1 t
        · exact h2 _ (h i hi t)
      intro z hz
      have h4 : ∀ w ∈ U, (β + extDeriv (η + η')) w = (β + extDeriv η + extDeriv η') w := by
        intro w hw
        rw [Pi.add_apply, extDeriv_add ((hη.differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds hw)) ((hη'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hw))]
        exact (add_assoc _ _ _).symm
      rw [h4 _ (h3 z hz).1, h4 z hz]
      exact h3 z hz
  obtain ⟨η, hη, h⟩ := key S subset_rfl
  refine ⟨η, hη, fun s hs1 hs => ?_⟩
  have h1 : s = ∏ j ∈ S, turn j (Complex.arg (s j) / (2 * Real.pi)) := by
    funext i
    rw [Finset.prod_apply]
    have h2 : ∀ j ∈ S, turn j (Complex.arg (s j) / (2 * Real.pi)) i = if i = j then s i else 1 := by
      intro j _
      rw [turn, Pi.mulSingle_apply]
      split_ifs with hij
      · subst hij
        have h3 := Complex.norm_mul_exp_arg_mul_I (s i)
        rw [hs1, Complex.ofReal_one, one_mul] at h3
        conv_rhs => rw [← h3]
        congr 2
        push_cast
        field_simp
      · rfl
    rw [Finset.prod_congr rfl h2, Finset.prod_ite_eq]
    split_ifs with hi
    · rfl
    · exact hs i hi
  rw [h1]
  exact Finset.prod_induction _ (IsInvariantUnder U (β + extDeriv η)) (fun _ _ => .mul) .one
    fun j hj => h j hj _

end FurtherNotions.DeligneWeight
