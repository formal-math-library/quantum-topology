/-
The integer winding number of a flow on a code drawn in the plane.
-/
import Canon.Lemmas.Diagram.Raw.FlowDisc
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Instances.Int

/-!
# The winding number of a flow

The winding sum of a flow on a drawn code, divided by `2πi`, is an integer at every point off the
arcs that carry the flow, whether or not other arcs pass there.  It is constant on preconnected
sets missing these arcs and vanishes far away.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.arcSet`: the arc that starts at a dart.
* `Diagram.RawPD.ComplexDrawing.windingNumber`: the winding number of a function on the darts.
* `Diagram.RawPD.ComplexDrawing.windingNumber_eq_of_isPreconnected`,
  `Diagram.RawPD.ComplexDrawing.eventually_windingNumber_eq_zero`: its properties for a flow.
-/

open Set Bornology Filter

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The arc that starts at a dart along which the strand leaves its crossing. -/
def arcSet (d : P.Dart) : Set ℂ :=
  A.curve (A.comp d) '' uIcc (A.par d) (A.par d + A.step d)

/-- The winding number of an integer function on the darts about a point. -/
def windingNumber (z : P.Dart → ℤ) (q : ℂ) : ℤ :=
  round (A.windingSum z q / (2 * Real.pi * Complex.I)).re

theorem windingNumber_eq {z : P.Dart → ℤ} {q : ℂ} {n : ℤ}
    (h : A.windingSum z q = n * (2 * Real.pi * Complex.I)) : A.windingNumber z q = n := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [windingNumber, h, mul_div_assoc, div_self hpi, mul_one, Complex.intCast_re, round_intCast]

variable {A} {z : P.Dart → ℤ}

theorem curve_mem_arcSet {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Icc 0 (A.step d)) :
    A.curve (A.comp d) (A.par d + θ) ∈ A.arcSet d := by
  refine mem_image_of_mem _ ?_
  rw [uIcc_of_le (le_add_of_nonneg_right (hθ.1.trans hθ.2))]
  exact ⟨le_add_of_nonneg_right hθ.1, add_le_add le_rfl hθ.2⟩

/-- The winding sum of a flow is an integer multiple of `2πi` off the arcs that carry it. -/
theorem windingSum_eq_windingNumber (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {q : ℂ}
    (hq : ∀ d, o.out d = true → z d ≠ 0 → q ∉ A.arcSet d) :
    A.windingSum z q = A.windingNumber z q * (2 * Real.pi * Complex.I) := by
  classical
  set L : P.Dart → ℂ := fun d => Complex.log (A.point d - q) with hL
  have hLc : ∀ (c : P.Crossing) (i : ZMod 4), L (c, i) = L (c, 0) := fun c i => by
    simp only [hL, A.point_eq c i]
  have hstep : ∀ d, ∃ n : ℤ, o.out d = true → z d ≠ 0 →
      A.arcIntegral d q = L (P.edge d) - L d + n * (2 * Real.pi * Complex.I) := by
    intro d
    by_cases hd : o.out d = true ∧ z d ≠ 0
    · have hq' := hq d hd.1 hd.2
      have hpos := A.step_pos d hd.1
      have hp₀ : A.point d - q ≠ 0 := sub_ne_zero.2 fun h => hq' (h ▸ by
        simpa [point] using curve_mem_arcSet (A := A) (d := d) (θ := 0)
          ⟨le_rfl, hpos.le⟩)
      have hp₁ : A.point (P.edge d) - q ≠ 0 := sub_ne_zero.2 fun h => hq' (h ▸
        A.curve_add_step hd.1 ▸ curve_mem_arcSet ⟨hpos.le, le_rfl⟩)
      have h1 : Complex.exp (A.arcIntegral d q) * (A.point d - q) = A.point (P.edge d) - q := by
        rw [← A.curve_add_step hd.1]
        exact LogIntegral.exp_integral_mul (A.hasDerivAt (A.comp d)) (A.continuous_velocity _)
          fun t ht h => hq' (h ▸ mem_image_of_mem _ ht)
      simp only [hL]
      rw [← Complex.exp_log hp₀, ← Complex.exp_log hp₁, ← Complex.exp_add] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, fun _ _ => by linear_combination hn⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hd⟩
  choose n hn using hstep
  have hsum0 : ∑ d, (if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) = 0 := by
    have h1 : ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) =
        ∑ d, (if o.out d = true then 0 else -((z d : ℂ) * L d)) := by
      rw [← Equiv.sum_comp P.edgePerm]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (if o.out (P.edge d) = true then (z (P.edge d) : ℂ) * L (P.edge (P.edge d)) else 0) = _
      rw [o.out_edge, P.edge_edge, hz]
      cases o.out d <;> simp
    have h2 : ∑ d, (if o.out d = true then (z d : ℂ) * (L (P.edge d) - L d) else 0) =
        ∑ d, (if o.out d = true then (z d : ℂ) * L (P.edge d) else 0) -
          ∑ d, (if o.out d = true then (z d : ℂ) * L d else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [h2, h1, ← Finset.sum_sub_distrib]
    have h3 : ∀ d, ((if o.out d = true then (0 : ℂ) else -((z d : ℂ) * L d)) -
        (if o.out d = true then (z d : ℂ) * L d else 0)) = -((z d : ℂ) * L d) := by
      intro d
      split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_neg_distrib, neg_eq_zero, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    calc ∑ i : ZMod 4, (z (c, i) : ℂ) * L (c, i)
        = (∑ i : ZMod 4, (z (c, i) : ℂ)) * L (c, 0) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hLc c i]
      _ = 0 := by rw [← Int.cast_sum, hc c, Int.cast_zero, zero_mul]
  have key : A.windingSum z q =
      ((∑ d, if o.out d = true then z d * n d else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [windingSum, Int.cast_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hsum0
    by_cases hd : o.out d = true
    · by_cases hzd : z d = 0
      · simp [hd, hzd]
      · simp only [hd, if_true]
        rw [hn d hd hzd]
        push_cast
        ring
    · simp [hd]
  rw [A.windingNumber_eq key]
  exact key

/-- The winding number of a flow is constant on preconnected sets missing the arcs that carry
it. -/
theorem windingNumber_eq_of_isPreconnected (hz : ∀ d, z (P.edge d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : ∀ d, o.out d = true → z d ≠ 0 → Disjoint S (A.arcSet d)) {x y : ℂ} (hx : x ∈ S)
    (hy : y ∈ S) : A.windingNumber z x = A.windingNumber z y := by
  have hcont : ContinuousOn (A.windingSum z) S := by
    unfold windingSum
    refine continuousOn_finsetSum _ fun d _ => ?_
    split_ifs with hd
    · by_cases hzd : z d = 0
      · simpa [hzd] using continuousOn_const
      · refine continuousOn_const.mul ?_
        exact (LogIntegral.continuousOn_integral (A.continuous_curve (A.comp d))
          (A.continuous_velocity (A.comp d)) _ _).mono fun q hq hq' =>
            (hsub d hd hzd).le_bot ⟨hq, hq'⟩
    · exact continuousOn_const
  have heq : ∀ q ∈ S,
      (A.windingSum z q / (2 * Real.pi * Complex.I)).re = (A.windingNumber z q : ℝ) := by
    intro q hq
    rw [windingSum_eq_windingNumber hz hc fun d hd hzd hq' => (hsub d hd hzd).le_bot ⟨hq, hq'⟩,
      mul_div_assoc, div_self (by simp [Real.pi_ne_zero]), mul_one, Complex.intCast_re]
  have hcast : ContinuousOn (fun q => (A.windingNumber z q : ℝ)) S :=
    (Complex.continuous_re.comp_continuousOn (hcont.div_const _)).congr fun q hq => (heq q hq).symm
  exact hS.constant ((Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff).2 hcast) hx hy

/-- Far away the winding numbers of all flows vanish. -/
theorem eventually_windingNumber_eq_zero : ∀ᶠ q in cobounded ℂ, ∀ z : P.Dart → ℤ,
    (∀ d, z (P.edge d) = -z d) → (∀ c, ∑ i : ZMod 4, z (c, i) = 0) → A.windingNumber z q = 0 := by
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun d =>
    (isCompact_uIcc (a := A.par d) (b := A.par d + A.step d)).image
      (A.continuous_curve (A.comp d))).isBounded.subset_closedBall (0 : ℂ))
  filter_upwards [(Metric.isBounded_closedBall : IsBounded (Metric.closedBall (0 : ℂ) R))] with
    q hq z hz hc
  refine A.windingNumber_eq (n := 0) ?_
  rw [Int.cast_zero, zero_mul]
  refine A.windingSum_eq_zero_of_notMem_closedBall z hz hc (fun d hd _ t ht => ?_) hq
  refine hR (mem_iUnion_of_mem d (mem_image_of_mem _ ?_))
  rwa [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d hd).le)]

end Diagram.RawPD.ComplexDrawing

end
