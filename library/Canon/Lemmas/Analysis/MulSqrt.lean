/-
The function `x ↦ x * √x` on the real line: continuously differentiable, not twice differentiable
at `0`, not even from the right.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The function `x * √x`

The function `x ↦ x * √x` is `0` on the negative half line and has the derivative `3/2 * √x` at
every point.  So it is continuously differentiable, and it is not twice differentiable at `0` from
the right.  A consequence: when a map `g` of the line is of class `C²`, and
`s ↦ g (c * (s + (s - a) * √(s - a)))` is again of class `C²` to the right of `a`, the derivative
of `g` vanishes at the image of `a`.
-/

open Filter Asymptotics Topology Set
open scoped ContDiff

namespace Real

/-- The derivative of `x * √x` at `x` is `3/2 * √x`. -/
theorem hasDerivAt_mul_sqrt (x : ℝ) : HasDerivAt (fun y : ℝ => y * √y) (3 / 2 * √x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sqrt_eq_zero_of_nonpos hx.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [sqrt_eq_zero_of_nonpos (le_of_lt hy), mul_zero]
  · rw [sqrt_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => √h) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using continuous_sqrt.tendsto 0
    refine ((isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO h1).congr (fun h => ?_) fun h => ?_
    · simp
    · simp
  · have h := (hasDerivAt_id x).mul (hasDerivAt_sqrt hx.ne')
    have h3 : 1 * √x + id x * (1 / (2 * √x)) = 3 / 2 * √x := by
      have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
      have hxx : x = √x * √x := (mul_self_sqrt hx.le).symm
      rw [id]
      nth_rewrite 2 [hxx]
      field_simp
      ring
    rwa [h3] at h

/-- The function `x * √x` is continuously differentiable. -/
theorem contDiff_one_mul_sqrt : ContDiff ℝ 1 fun x : ℝ => x * √x := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_mul_sqrt x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => x * √x) = fun x => 3 / 2 * √x from
    funext fun x => (hasDerivAt_mul_sqrt x).deriv]
  fun_prop

/-- When `g` is of class `C²` and `g (c * (s + (s - a) * √(s - a)))` is of class `C²` in `s` to the
right of `a`, the derivative of `g` vanishes at the image `c * a` of `a`. -/
theorem fderiv_eq_zero_of_comp_mul_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : ℝ → E} {a c : ℝ} (hc : c ≠ 0) (hg : ContDiffAt ℝ 2 g (c * a))
    (hh : ContDiffWithinAt ℝ 2 h (Ici a) a)
    (hgh : ∀ᶠ s in 𝓝[>] a, h s = g (c * (s + (s - a) * √(s - a)))) :
    fderiv ℝ g (c * a) = 0 := by
  set r : ℝ → ℝ := fun s => c * (s + (s - a) * √(s - a)) with hr
  have hra : r a = c * a := by simp [hr]
  have hr' : ∀ s, HasDerivAt r (c * (1 + 3 / 2 * √(s - a))) s := fun s =>
    ((hasDerivAt_id s).add ((hasDerivAt_mul_sqrt (s - a)).comp_sub_const s a)).const_mul c
  -- the derivatives of `g` near `c * a`
  have hg1 : ∀ᶠ x in 𝓝 (c * a), HasFDerivAt g (fderiv ℝ g x) x := by
    filter_upwards [hg.eventually (by simp)] with x hx
    exact (hx.differentiableAt (by simp)).hasFDerivAt
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) (r a) := by
    rw [hra]
    exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  -- the derivatives of `h` to the right of `a`
  obtain ⟨u, hu, h', hh', hd⟩ : ∃ u ∈ 𝓝[Ici a] a, ∃ h' : ℝ → ℝ →L[ℝ] E,
      (∀ s ∈ u, HasFDerivWithinAt h (h' s) u s) ∧ DifferentiableWithinAt ℝ h' (Ici a) a := by
    obtain ⟨u, hu, -, h', hh', hd⟩ :=
      (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 1) (by simp)).1
        (by rwa [one_add_one_eq_two])
    rw [insert_eq_of_mem self_mem_Ici] at hu
    exact ⟨u, hu, h', hh', (hd.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hu⟩
  -- on `t ↦ a + t²` the two sides have the derivatives `0` and `3/2 * c • g'` at `0`
  have hq : HasDerivAt (fun t : ℝ => a + t ^ 2) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add a).congr_deriv (by simp)
  have hφ : HasDerivWithinAt (fun t : ℝ => h' (a + t ^ 2)) 0 (Ici 0) 0 :=
    ((show DifferentiableWithinAt ℝ h' (Ici a) (a + 0 ^ 2) by
      simpa using hd).hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
      (hq.hasDerivWithinAt (s := Ici 0))
      fun t _ => mem_Ici.2 (by nlinarith [sq_nonneg t])).congr_deriv (by simp)
  have hψ : HasDerivWithinAt (fun t : ℝ => (c * (1 + 3 / 2 * t)) • fderiv ℝ g (r (a + t ^ 2)))
      ((c * (3 / 2)) • fderiv ℝ g (c * a)) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r (a + t ^ 2)) 0 0 :=
      (HasDerivAt.comp (0 : ℝ) (h₂ := r) (h := fun t => a + t ^ 2) (hr' (a + 0 ^ 2))
        hq).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (r (a + t ^ 2))) 0 0 :=
      ((show DifferentiableAt ℝ (fderiv ℝ g) (r (a + 0 ^ 2)) by
        simpa using hg2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_deriv (by simp)
    have h3 : HasDerivAt (fun t : ℝ => c * (1 + 3 / 2 * t)) (c * (3 / 2)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2)).const_add 1).const_mul c).congr_deriv (by simp)
    exact ((h3.smul h2).congr_deriv (by simp [hra])).hasDerivWithinAt
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      h' (a + t ^ 2) = (c * (1 + 3 / 2 * t)) • fderiv ℝ g (r (a + t ^ 2)) := by
    have hs : ∀ᶠ s in 𝓝[>] a, h' s = (c * (1 + 3 / 2 * √(s - a))) • fderiv ℝ g (r s) := by
      obtain ⟨o, ho, hao, hou⟩ := mem_nhdsWithin.1 hu
      have hr0 : ∀ᶠ s in 𝓝[>] a, HasFDerivAt g (fderiv ℝ g (r s)) (r s) :=
        ((hr' a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rwa [hra])
      filter_upwards [eventually_eventually_nhdsWithin.2 hgh, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hao), hr0] with s h1 hsa hso hgs
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hsa)] at h1
      have hus : u ∈ 𝓝 s :=
        mem_of_superset ((ho.inter isOpen_Ioi).mem_nhds ⟨hso, hsa⟩)
          ((inter_subset_inter_right _ Ioi_subset_Ici_self).trans hou)
      have h2 := ((hh' s (mem_of_mem_nhds hus)).hasFDerivAt hus).unique
        ((hgs.comp s (hr' s).hasFDerivAt).congr_of_eventuallyEq h1)
      rw [h2]
      ext
      simp
    have ht : Tendsto (fun t : ℝ => a + t ^ 2) (𝓝[>] 0) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mem_Ioi.2 (by have := pow_pos (mem_Ioi.1 ht) 2; linarith)
    filter_upwards [ht.eventually hs, self_mem_nhdsWithin] with t h1 ht0
    rw [h1, add_sub_cancel_left, sqrt_sq (le_of_lt ht0)]
  have h0 : h' (a + 0 ^ 2) = (c * (1 + 3 / 2 * 0)) • fderiv ℝ g (r (a + 0 ^ 2)) :=
    tendsto_nhds_unique_of_eventuallyEq
      (hφ.continuousWithinAt.mono Ioi_subset_Ici_self)
      (hψ.continuousWithinAt.mono Ioi_subset_Ici_self) heq
  have h1 : (fun t : ℝ => h' (a + t ^ 2)) =ᶠ[𝓝[≥] 0]
      fun t => (c * (1 + 3 / 2 * t)) • fderiv ℝ g (r (a + t ^ 2)) := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact eventually_sup.2 ⟨h0, heq⟩
  have h2 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hφ
    (hψ.congr_of_eventuallyEq h1 h0)
  exact (smul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero hc (by norm_num))

end Real
