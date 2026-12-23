/-
The covering transformations of the Lawrence–Krammer cover as contour integrals (Bigelow).
-/
import Canon.Braid.Homological.Cover
import Canon.Lemmas.Topology.LogChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bigelow's homomorphism by contour integrals

Bigelow writes a loop of pairs of points of the disc with punctures `p_j` as `{α₁, α₂}` for two
arcs and defines `φ = q ^ a * t ^ b` with `a` the sum of the integrals of `dz / (z - p_j)` along
both arcs, divided by `2πi`, and `b` the integral of `dz / z` along `α₁ - α₂`, divided by `πi`.  The
covering space of the Lawrence–Krammer representation belongs to the kernel of `φ`.  Here every lift
of the loop to the covering space of the library ends at `q ^ a * t ^ b` times its beginning.

## Main results

* `logChange_eq_integral`: the change of the logarithm along a smooth arc.
* `exists_deck_eq_integral`: lifts to the covering space.
-/

open Set Braid
open scoped unitInterval Real

noncomputable section

namespace Checks.LKIntegrals

/-- The logarithm of a continuously differentiable curve without zeros changes by the integral of
its logarithmic derivative. -/
theorem logChange_eq_integral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    Complex.logChange (fun t : I => f t) = ∫ t in (0 : ℝ)..1, deriv f t / f t := by
  have hopen : IsOpen {t | f t ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  have hc : ContinuousOn (fun t => deriv f t / f t) {t | f t ≠ 0} :=
    (hf.continuous_deriv le_rfl).continuousOn.div hf.continuous.continuousOn fun _ h => h
  have hint : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, deriv f x / f x) (deriv f t / f t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono fun x hx => h0 x (by
        rw [uIcc_of_le ht.1] at hx
        exact ⟨hx.1, hx.2.trans ht.2⟩)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter hopen t (h0 t ht)) (hc.continuousAt (hopen.mem_nhds (h0 t ht)))
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1,
      f t * Complex.exp (-∫ x in (0 : ℝ)..t, deriv f x / f x) = f 0 := fun t ht => by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
        (fun t => f t * Complex.exp (-∫ x in (0 : ℝ)..t, deriv f x / f x)) 0 t := fun t ht => by
      refine ((hf.differentiable one_ne_zero t).hasDerivAt.mul (hint t ht).neg.cexp).congr_deriv ?_
      field_simp [h0 t ht]
      ring
    simpa using constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) t ht
  have hz := h0 0 (left_mem_Icc.2 zero_le_one)
  rw [Complex.logChange_eq
    (ℓ := fun t : I => Complex.log (f 0) + ∫ x in (0 : ℝ)..t, deriv f x / f x)]
  · simp
  · exact continuous_const.add (continuous_iff_continuousAt.2 fun t =>
      (hint t t.2).continuousAt.comp continuous_subtype_val.continuousAt)
  · intro t
    rw [Complex.exp_add, Complex.exp_log hz, ← hconst t t.2, mul_assoc, ← Complex.exp_add]
    simp

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- **The covering transformation at the end of a loop, by integrals.**  Let two smooth arcs `α₁`
and `α₂` of the punctured disc form a loop `{α₁, α₂}` of pairs of distinct points.  Then
`a = (2πi)⁻¹ ∑ (∫_{α₁} dz / (z - p) + ∫_{α₂} dz / (z - p))`, summed over the punctures `p`, and
`b = (πi)⁻¹ ∫_{α₁ - α₂} dz / z` are integers, and every lift of the loop to the covering space ends
at `q ^ a * t ^ b` times its beginning. -/
theorem exists_deck_eq_integral {α₁ α₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 α₁) (h₂ : ContDiff ℝ 1 α₂)
    {w : I → orderedConfig P} (hw : ∀ s, ((w s).1.1 : ℂ) = α₁ s ∧ ((w s).1.2 : ℂ) = α₂ s)
    (Γ : C(I, LKCover P)) (hΓ : ∀ s, LKCover.proj P (Γ s) = Quotient.mk (swapSetoid P) (w s))
    (hloop : LKCover.proj P (Γ 1) = LKCover.proj P (Γ 0)) :
    ∃ a b : ℤ,
      (a : ℂ) = (2 * π * Complex.I)⁻¹ * ∑ p ∈ P, ((∫ s in (0 : ℝ)..1, deriv α₁ s / (α₁ s - p)) +
        ∫ s in (0 : ℝ)..1, deriv α₂ s / (α₂ s - p)) ∧
      (b : ℂ) = (π * Complex.I)⁻¹ *
        ∫ s in (0 : ℝ)..1, (deriv α₁ s - deriv α₂ s) / (α₁ s - α₂ s) ∧
      Γ 1 = LKCover.deck P (Multiplicative.ofAdd (a, b)) (Γ 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := LKCover.exists_deckFun_eq P (Γ 0) (Γ 1) hloop.symm
  have hu : Continuous fun s => (Γ s).1.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp Γ.continuous
  have hv : Continuous fun s => (Γ s).1.2.2 :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp Γ.continuous
  have hu1 : (Γ 1).1.2.1 - (Γ 0).1.2.1 = a * (2 * π * Complex.I) := by
    rw [← hab]
    exact add_sub_cancel_left _ _
  have hv1 : (Γ 1).1.2.2 - (Γ 0).1.2.2 = b * (2 * π * Complex.I) := by
    rw [← hab]
    exact add_sub_cancel_left _ _
  have hproj : ∀ s, (Γ s).1.1 = Quotient.mk (swapSetoid P) (w s) := hΓ
  have hne : ∀ s : I, ∀ p ∈ P, α₁ s - p ≠ 0 ∧ α₂ s - p ≠ 0 := fun s p hp =>
    ⟨sub_ne_zero.2 fun h => (w s).2.1 ⟨p, hp, ((hw s).1.trans h).symm⟩,
      sub_ne_zero.2 fun h => (w s).2.2.1 ⟨p, hp, ((hw s).2.trans h).symm⟩⟩
  have hne' : ∀ s : I, α₁ s - α₂ s ≠ 0 := fun s =>
    sub_ne_zero.2 fun h => (w s).2.2.2 (Subtype.ext ((hw s).1.trans (h.trans (hw s).2.symm)))
  have hc₁ : ∀ c : ℂ, Continuous fun s : I => α₁ s - c := fun c =>
    (h₁.continuous.comp continuous_subtype_val).sub continuous_const
  have hc₂ : ∀ c : ℂ, Continuous fun s : I => α₂ s - c := fun c =>
    (h₂.continuous.comp continuous_subtype_val).sub continuous_const
  have hc : Continuous fun s : I => α₁ s - α₂ s := by fun_prop
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨a, b, ?_, ?_, hab.symm⟩
  · have h := Complex.logChange_eq hu (γ := fun s => ∏ p ∈ P, ((α₁ s - p) * (α₂ s - p))) fun s => by
      rw [(Γ s).2.1, hproj, ← (hw s).1, ← (hw s).2]
      rfl
    rw [hu1, Complex.logChange_prod P (fun p s => (α₁ s - p) * (α₂ s - p))
      (fun p _ => (hc₁ p).mul (hc₂ p)) fun p hp s =>
        mul_ne_zero (hne s p hp).1 (hne s p hp).2] at h
    rw [eq_inv_mul_iff_mul_eq₀ (by simp [hpi]), mul_comm, ← h]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Complex.logChange_mul (hc₁ p) (fun s => (hne s p hp).1) (hc₂ p) fun s => (hne s p hp).2,
      logChange_eq_integral (f := fun t => α₁ t - p) (h₁.sub contDiff_const)
        fun t ht => (hne ⟨t, ht⟩ p hp).1,
      logChange_eq_integral (f := fun t => α₂ t - p) (h₂.sub contDiff_const)
        fun t ht => (hne ⟨t, ht⟩ p hp).2]
    simp only [deriv_sub_const]
  · have h := Complex.logChange_eq hv (γ := fun s => (α₁ s - α₂ s) * (α₁ s - α₂ s)) fun s => by
      rw [(Γ s).2.2, hproj, ← (hw s).1, ← (hw s).2, ← sq]
      rfl
    rw [hv1, Complex.logChange_mul hc hne' hc hne',
      logChange_eq_integral (f := fun t => α₁ t - α₂ t) (h₁.sub h₂) fun t ht => hne' ⟨t, ht⟩] at h
    rw [eq_inv_mul_iff_mul_eq₀ (by simp [hpi])]
    have hd : ∀ t, deriv (fun t => α₁ t - α₂ t) t = deriv α₁ t - deriv α₂ t := fun t =>
      deriv_fun_sub (h₁.differentiable one_ne_zero t) (h₂.differentiable one_ne_zero t)
    simp only [hd] at h
    linear_combination -h / 2

end Checks.LKIntegrals
