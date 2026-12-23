/-
The two halves of the circle between two marked points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Annulus.CirclePoints
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.SolidTorusExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Halves of the circle

An arc of the circle becomes the upper half after a homeomorphism, and a map of the circle that
keeps both halves in place has degree one.

## Main results

* `CyclicSurgery.exists_homeomorph_upper`: the arc made the upper half.
* `CyclicSurgery.degree_eq_one_of_halves`: a map that keeps the halves.
-/

open Set Function Topology Real
open scoped unitInterval

namespace CyclicSurgery

/-- A point of the circle on the real axis is `1` or `exp π`. -/
theorem eq_one_or_eq_exp_pi {z : Circle} (h : (z : ℂ).im = 0) : z = 1 ∨ z = Circle.exp π := by
  have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h1
    linarith
  rcases sq_eq_one_iff.1 (show (z : ℂ).re ^ 2 = 1 by rw [h] at hn; simpa using hn) with hr | hr
  · exact .inl (Circle.ext (Complex.ext (by simpa using hr) (by simpa using h)))
  · refine .inr (Circle.ext ?_)
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    exact Complex.ext (by simpa using hr) (by simpa using h)

/-- **An arc as the upper half.** -/
theorem exists_homeomorph_upper (u : C(I, Circle)) (hu : Injective u) :
    ∃ ρ : Circle ≃ₜ Circle, ρ (u 0) = 1 ∧ ρ (u 1) = Circle.exp π ∧
      ρ '' range u = {z : Circle | 0 ≤ (z : ℂ).im} := by
  obtain ⟨ρ₀, h0, h1⟩ :=
    Manifold3.SeifertIsotopy.exists_homeomorph_circle_apply (hu.ne (zero_ne_one (α := I)))
  let s : Set I := {t | t ≠ 0 ∧ t ≠ 1}
  have hs : IsPreconnected s := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' s = Ioo (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨t.2.1.lt_of_ne fun e => ht0 (Subtype.ext e.symm),
          t.2.2.lt_of_ne fun e => ht1 (Subtype.ext e)⟩
      · intro ht
        exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨fun e => ht.1.ne' (congrArg Subtype.val e),
          fun e => ht.2.ne (congrArg Subtype.val e)⟩, rfl⟩
    rw [e]
    exact isPreconnected_Ioo
  have hne : ∀ t ∈ s, (ρ₀ (u t) : ℂ).im ≠ 0 := fun t ht h => by
    rcases eq_one_or_eq_exp_pi h with e | e
    · exact ht.1 (hu (ρ₀.injective (e.trans h0.symm)))
    · exact ht.2 (hu (ρ₀.injective (e.trans h1.symm)))
  -- one of the two halves holds the arc
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : Circle ≃ₜ Circle, ρ (u 0) = 1 ∧ ρ (u 1) = Circle.exp π ∧
      ∀ t ∈ s, 0 < (ρ (u t) : ℂ).im := by
    rcases SolidTorusExtension.lt_or_gt_of_isPreconnected hs
        (f := fun t => (ρ₀ (u t) : ℂ).im) (by fun_prop) hne with h | h
    · refine ⟨ρ₀.trans (Homeomorph.inv Circle), ?_, ?_, fun t ht => ?_⟩
      · simp [h0]
      · rw [Homeomorph.trans_apply, h1, Homeomorph.coe_inv, ← Circle.exp_neg]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · simpa [Circle.coe_inv_eq_conj] using h t ht
    · exact ⟨ρ₀, h0, h1, h⟩
  refine ⟨ρ, hρ0, hρ1, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    show 0 ≤ (ρ (u t) : ℂ).im
    by_cases ht0 : t = 0
    · simp [ht0, hρ0]
    by_cases ht1 : t = 1
    · simp [ht1, hρ1, Circle.coe_exp, Complex.exp_pi_mul_I]
    exact (hρ t ⟨ht0, ht1⟩).le
  · have hb := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at hb
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : I)) (mem_univ 0)
      (f := fun t => (ρ (u t) : ℂ).re) (by fun_prop)
      (show (z : ℂ).re ∈ Icc _ _ by simpa [hρ0, hρ1, Circle.coe_exp, Complex.exp_pi_mul_I] using hb)
    refine ⟨u t, mem_range_self t, Circle.ext (Complex.ext ht ?_)⟩
    have hz' : 0 ≤ (z : ℂ).im := hz
    have hge : 0 ≤ (ρ (u t) : ℂ).im := by
      by_cases ht0 : t = 0
      · simp [ht0, hρ0]
      by_cases ht1 : t = 1
      · simp [ht1, hρ1, Circle.coe_exp, Complex.exp_pi_mul_I]
      exact (hρ t ⟨ht0, ht1⟩).le
    have e1 := Circle.normSq_coe z
    have e2 := Circle.normSq_coe (ρ (u t))
    rw [Complex.normSq_apply] at e1 e2
    rw [show (ρ (u t) : ℂ).re = (z : ℂ).re from ht] at e2
    exact (mul_self_inj hge hz').1 (by linarith)

/-- **A map that keeps the two halves has degree one.** -/
theorem degree_eq_one_of_halves (f : C(Circle, Circle)) (h0 : f 1 = 1)
    (h1 : f (Circle.exp π) = Circle.exp π)
    (hup : ∀ z : Circle, 0 ≤ (z : ℂ).im → 0 ≤ (f z : ℂ).im)
    (hdown : ∀ z : Circle, (z : ℂ).im ≤ 0 → (f z : ℂ).im ≤ 0) : Circle.degree f = 1 := by
  let q : Circle → Circle := fun z => f z * z⁻¹
  have hq : ∀ z, (q z : ℂ) ∈ Complex.slitPlane := fun z => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => ?_, Circle.coe_ne_zero _⟩
    have hqz : q z = Circle.exp π := by rw [← harg, Circle.exp_arg]
    have e : f z = Circle.exp π * z := by
      rw [← hqz]
      exact (inv_mul_cancel_right (f z) z).symm
    have hne : z ≠ f z := fun hz => by
      have := congrArg (fun w : Circle => (w : ℂ)) (hz.trans e)
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
      exact Circle.coe_ne_zero z (by linear_combination this / 2)
    have him : (f z : ℂ).im = -(z : ℂ).im := by
      rw [e]
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    have hz0 : (z : ℂ).im = 0 := by
      rcases le_total 0 (z : ℂ).im with h | h
      · linarith [hup z h]
      · linarith [hdown z h]
    rcases eq_one_or_eq_exp_pi hz0 with rfl | rfl
    · exact hne h0.symm
    · exact hne h1.symm
  have hqc : Continuous fun z => (q z : ℂ) := by fun_prop
  have hφ : Continuous fun z => Complex.arg (q z : ℂ) :=
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (f := fun z => (q z : ℂ)) (Complex.continuousAt_arg (hq z)) hqc.continuousAt
  have hhom : (ContinuousMap.id Circle).Homotopic f :=
    ⟨{ toFun := fun p => Circle.exp ((p.1 : ℝ) * Complex.arg (q p.2 : ℂ)) * p.2
       continuous_toFun := (Circle.exp.continuous.comp ((continuous_subtype_val.comp
         continuous_fst).mul (hφ.comp continuous_snd))).mul continuous_snd
       map_zero_left := fun z => by simp
       map_one_left := fun z => by
         rw [Set.Icc.coe_one, one_mul, Circle.exp_arg]
         exact inv_mul_cancel_right (f z) z }⟩
  rw [← Circle.degree_eq_of_homotopic hhom, Circle.degree_id]

end CyclicSurgery
