import Canon.Topology.Grassmannian
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Transport of normal vectors along a homotopy of planes

Along a homotopy of planes over a compact space of parameters a vector normal to the plane is
carried along: it is projected in small steps, so never to zero, and brought back to its length.

## Main results

* `CobordismProgram.Theta.exists_normalTransport`: the transported vector, of the same length,
  constant where the planes are constant.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Theta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A non-zero vector scaled to a given length varies continuously, also where that length
vanishes. -/
theorem continuous_rescale {P : Type*} [TopologicalSpace P] {r : P → ℝ} {v : P → E}
    (hr : Continuous r) (hv : Continuous v) (hr0 : ∀ x, 0 ≤ r x)
    (hne : ∀ x, r x ≠ 0 → v x ≠ 0) :
    Continuous fun x => (r x * ‖v x‖⁻¹) • v x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : r x = 0
  · have hle : ∀ y, ‖(r y * ‖v y‖⁻¹) • v y‖ ≤ r y := fun y => by
      rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg (hr0 y), mul_assoc]
      exact mul_le_of_le_one_right (hr0 y) (inv_mul_le_one (a := ‖v y‖))
    rw [ContinuousAt, hx, zero_mul, zero_smul]
    exact squeeze_zero_norm hle (by simpa [hx] using hr.tendsto x)
  · exact ((hr.continuousAt.mul (hv.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 (hne x hx)))).smul
      hv.continuousAt)

variable [FiniteDimensional ℝ E] {d : ℕ} {K : Type*} [PseudoMetricSpace K] [CompactSpace K]

/-- A vector normal to the first plane of a homotopy is carried along it, keeping its length and
staying fixed where the planes do. -/
theorem exists_normalTransport (R : C(K × I, RealGrassmannian d E)) (v₀ : C(K, E))
    (h₀ : ∀ k, (R (k, 0)).1 (v₀ k) = 0) :
    ∃ w : C(K × I, E), (∀ z, (R z).1 (w z) = 0) ∧ (∀ z, ‖w z‖ = ‖v₀ z.1‖) ∧
      (∀ k, w (k, 0) = v₀ k) ∧
      ∀ k, (∀ t, R (k, t) = R (k, 0)) → ∀ t, w (k, t) = v₀ k := by
  -- the projections onto the normal spaces
  let P : K × I → E →L[ℝ] E := fun z => 1 - (R z).1
  have hP : Continuous P := continuous_const.sub (continuous_subtype_val.comp R.continuous)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hP) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  -- the times of the steps
  let τ : ℕ → I → I := fun j t => projIcc 0 1 zero_le_one (min (t : ℝ) (j / (n + 1)))
  have hτ : ∀ j, Continuous (τ j) := fun j => by fun_prop
  have hτ0 : ∀ t, τ 0 t = 0 := fun t => by
    simp only [τ, Nat.cast_zero, zero_div]
    rw [min_eq_right t.2.1]
    exact projIcc_left _
  have hτ1 : ∀ t, τ (n + 1) t = t := fun t => by
    simp only [τ, Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity : (n : ℝ) + 1 ≠ 0), min_eq_left t.2.2, projIcc_val]
  have hdist : ∀ j t, dist (τ (j + 1) t) (τ j t) < δ := fun j t => by
    refine lt_of_le_of_lt ((abs_projIcc_sub_projIcc _).trans ?_) hn
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [← sub_div, show ((j + 1 : ℕ) : ℝ) - j = 1 by push_cast; ring,
      abs_of_nonneg (by positivity)]
  -- the vector after every step
  let v : ℕ → K × I → E := fun j z =>
    Nat.rec (v₀ z.1) (fun i w => P (z.1, τ (i + 1) z.2) w) j
  have hv : ∀ j, Continuous (v j) := fun j => by
    induction j with
    | zero => exact v₀.continuous.comp continuous_fst
    | succ j ih =>
      exact (hP.comp (continuous_fst.prodMk ((hτ _).comp continuous_snd))).clm_apply ih
  have hstart : ∀ k, P (k, 0) (v₀ k) = v₀ k := fun k => by
    change v₀ k - (R (k, 0)).1 (v₀ k) = v₀ k
    rw [h₀, sub_zero]
  have hfix : ∀ (j : ℕ) (z : K × I), P (z.1, τ j z.2) (v j z) = v j z := fun j z => by
    rcases j with _ | j
    · rw [hτ0]
      exact hstart z.1
    · exact congrArg (fun T : E →L[ℝ] E => T (v j z))
        ((R (z.1, τ (j + 1) z.2)).2.1.one_sub.isIdempotentElem.eq)
  have hne : ∀ (j : ℕ) (z : K × I), v₀ z.1 ≠ 0 → v j z ≠ 0 := fun j z h0 => by
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro h1
      change P (z.1, τ (j + 1) z.2) (v j z) = 0 at h1
      have hlt := hclose (a := (z.1, τ (j + 1) z.2)) (b := (z.1, τ j z.2)) (by
        rw [Prod.dist_eq]
        simp [hdist j z.2])
      rw [dist_eq_norm] at hlt
      have hle := (P (z.1, τ (j + 1) z.2) - P (z.1, τ j z.2)).le_opNorm (v j z)
      rw [sub_apply, h1, hfix, zero_sub, norm_neg] at hle
      nlinarith [norm_pos_iff.2 ih]
  let w : K × I → E := fun z => (‖v₀ z.1‖ * ‖v (n + 1) z‖⁻¹) • v (n + 1) z
  have hw : Continuous w := continuous_rescale (continuous_norm.comp (hv 0)) (hv (n + 1))
    (fun _ => norm_nonneg _) fun z hz => hne (n + 1) z (norm_ne_zero_iff.1 hz)
  have hstill : ∀ k t, v (n + 1) (k, t) = v₀ k → w (k, t) = v₀ k := fun k t h => by
    simp only [w, h]
    by_cases h0 : v₀ k = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  have hconst : ∀ k, (∀ t, R (k, t) = R (k, 0)) → ∀ j t, v j (k, t) = v₀ k := fun k hk j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro t
      change P (k, τ (j + 1) t) (v j (k, t)) = _
      rw [ih t, show P (k, τ (j + 1) t) = P (k, 0) by simp only [P, hk]]
      exact hstart k
  have hzero : ∀ j k, v j (k, 0) = v₀ k := fun j k => by
    induction j with
    | zero => rfl
    | succ j ih =>
      change P (k, τ (j + 1) 0) (v j (k, 0)) = _
      rw [ih, show τ (j + 1) 0 = 0 from Subtype.ext (by simp [τ, projIcc])]
      exact hstart k
  refine ⟨⟨w, hw⟩, fun z => ?_, fun z => ?_, fun k => hstill k 0 (hzero (n + 1) k),
    fun k hk t => hstill k t (hconst k hk (n + 1) t)⟩
  · have h := hfix (n + 1) z
    rw [hτ1] at h
    change v (n + 1) z - (R z).1 (v (n + 1) z) = v (n + 1) z at h
    rw [sub_eq_self] at h
    change (R z).1 (w z) = 0
    rw [map_smul, h, smul_zero]
  · change ‖w z‖ = _
    simp only [w, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc]
    by_cases h0 : v₀ z.1 = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne (n + 1) z h0)), mul_one]

end CobordismProgram.Theta
