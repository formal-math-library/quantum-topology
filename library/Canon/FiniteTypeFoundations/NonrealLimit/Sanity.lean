/-
Tests of limits from flattenings of non-real shape.
-/
import Canon.FiniteTypeFoundations.NonrealLimit
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers

/-!
# Tests of limits from flattenings of non-real shape

* `isLimitFromNonreal_logParam`: at a real shape the log-parameters are the limits of themselves.
* `isLimitFromNonreal_extendedRogers`: so is the extended Rogers dilogarithm.
* `isLimitFromNonreal_zero_on_nonreal`: values at real shapes play no part.
* `IsLimitFromNonreal.unique`, `not_isLimitFromNonreal_logParam_add_one`: one limit only.
* `not_isLimitFromNonreal_log`: the principal logarithm of the shape has no limit at `-1`.
* `isLimitFromNonreal_of_im_ne_zero`: at a non-real shape a limit is the value.
-/

noncomputable section

open Complex Filter
open scoped Real Topology

namespace FiniteTypeFoundations.NonrealLimitSanity

open FlattenedBloch

variable {X : Type*} [TopologicalSpace X]

/-- A flattening of shape `-1` with integers `p`, `q`. -/
def negOne (p q : ℤ) : Flattening :=
  ⟨⟨-1, by norm_num, by norm_num⟩, p, q⟩

/-- A flattening of shape `i` with integers `p`, `q`. -/
def atI (p q : ℤ) : Flattening :=
  ⟨⟨Complex.I, Complex.I_ne_zero, fun h => by simpa using congrArg Complex.im h⟩, p, q⟩

/-- At a non-real shape the log-parameters are their own limits: there both count, not the first
alone, as the integer `q` moves the second. -/
theorem isLimitFromNonreal_logParam_atI :
    IsLimitFromNonreal (fun G => G.logParam 1) (atI 0 0) ((atI 0 0).logParam 1) := by
  refine ⟨(neBot_of_le (le_inf (tendsto_iff_comap.1 (tendsto_pure_pure _ _ |>.mono_right
    (pure_le_nhds _))) (by simp [atI]) : pure (atI 0 0) ≤ _)).ne, ?_⟩
  exact ((continuous_snd.tendsto _).comp tendsto_comap).mono_left inf_le_left

/-- At a flattening of real shape each of the first two log-parameters is its own limit. -/
theorem isLimitFromNonreal_logParam (F : Flattening) (hF : F.z.1.im = 0) :
    IsLimitFromNonreal (fun G => G.logParam 0) F (F.logParam 0) ∧
      IsLimitFromNonreal (fun G => G.logParam 1) F (F.logParam 1) :=
  ⟨⟨nonReal_neBot F hF, ((continuous_fst.tendsto _).comp tendsto_comap).mono_left inf_le_left⟩,
    ⟨nonReal_neBot F hF, ((continuous_snd.tendsto _).comp tendsto_comap).mono_left inf_le_left⟩⟩

/-- At a flattening of real shape the extended Rogers dilogarithm is the limit of its values at
non-real shapes. -/
theorem isLimitFromNonreal_extendedRogers (F : Flattening) (hF : F.z.1.im = 0) :
    IsLimitFromNonreal extendedRogers F (extendedRogers F) :=
  ⟨nonReal_neBot F hF, (continuousAt_extendedRogers F).mono_left inf_le_left⟩

/-- The values at real shapes play no part: a function that is `0` off the real line has limit
`0` at a real shape where its value is `1`. -/
theorem isLimitFromNonreal_zero_on_nonreal :
    IsLimitFromNonreal (fun G : Flattening => if G.z.1.im = 0 then (1 : ℝ) else 0)
      (negOne 0 0) 0 := by
  refine ⟨nonReal_neBot _ (by simp [negOne]), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with G hG
  rw [if_neg hG]

/-- There is at most one limit. -/
theorem IsLimitFromNonreal.unique [T2Space X] {f : Flattening → X} {F : Flattening} {L L' : X}
    (h : IsLimitFromNonreal f F L) (h' : IsLimitFromNonreal f F L') : L = L' := by
  have := neBot_iff.2 h.1
  exact tendsto_nhds_unique h.2 h'.2

/-- A wrong value is no limit. -/
theorem not_isLimitFromNonreal_logParam_add_one (F : Flattening) (hF : F.z.1.im = 0) :
    ¬ IsLimitFromNonreal (fun G => G.logParam 0) F (F.logParam 0 + 1) := fun h =>
  one_ne_zero (add_left_cancel
    ((IsLimitFromNonreal.unique h (isLimitFromNonreal_logParam F hF).1).trans (add_zero _).symm))

/-- The flattening of shape `-1 + s i` with integers `p` and `0`. -/
def nearNegOne (p : ℤ) (s : ℝ) : Flattening :=
  ⟨⟨-1 + s * Complex.I, fun h => by simpa using congrArg Complex.re h,
    fun h => by have := congrArg Complex.re h; norm_num at this⟩, p, 0⟩

/-- Below the cut the sheet `p = 2` tends to `(-1; 0, 0)`, and `log z` to `-π i` along it. -/
theorem tendsto_below :
    Tendsto (nearNegOne 2) (𝓝[<] 0)
        (((𝓝 ((negOne 0 0).logParam 0, (negOne 0 0).logParam 1)).comap
          fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓ 𝓟 {G | G.z.1.im ≠ 0}) ∧
      Tendsto (fun s => log (nearNegOne 2 s).z.1) (𝓝[<] 0) (𝓝 (-(π * I))) := by
  have hz : Tendsto (fun s : ℝ => (-1 + s * I : ℂ)) (𝓝[<] 0) (𝓝 (-1)) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ => (-1 + s * I : ℂ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  have hl : Tendsto (fun s : ℝ => log (-1 + s * I)) (𝓝[<] 0) (𝓝 (-(π * I))) := by
    have h := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (-1 : ℂ)) (by simp)
      (by simp)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simpa using hs))
    simpa [Function.comp_def] using h
  refine ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩, hl⟩
  · have h1 : Tendsto (fun s : ℝ => -log (1 - (-1 + s * I))) (𝓝[<] 0) (𝓝 (-log (1 - -1))) :=
      ((hz.const_sub 1).clog (mem_slitPlane_iff.2 (Or.inl (by norm_num)))).neg
    have h0 : Tendsto (fun s : ℝ => log (-1 + s * I) + 2 * π * I) (𝓝[<] 0) (𝓝 (π * I)) := by
      simpa [show -(π * I : ℂ) + 2 * π * I = π * I by ring] using hl.add_const ((2 : ℂ) * π * I)
    simpa [Function.comp_def, nearNegOne, negOne, Flattening.logParam, log_neg_one]
      using h0.prodMk_nhds h1
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simpa [nearNegOne] using hs.ne

/-- Above the cut the sheet `p = 0` tends to `(-1; 0, 0)`, and `log z` to `π i` along it. -/
theorem tendsto_above :
    Tendsto (nearNegOne 0) (𝓝[>] 0)
        (((𝓝 ((negOne 0 0).logParam 0, (negOne 0 0).logParam 1)).comap
          fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓ 𝓟 {G | G.z.1.im ≠ 0}) ∧
      Tendsto (fun s => log (nearNegOne 0 s).z.1) (𝓝[>] 0) (𝓝 (π * I)) := by
  have hz : Tendsto (fun s : ℝ => (-1 + s * I : ℂ)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ => (-1 + s * I : ℂ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hl : Tendsto (fun s : ℝ => log (-1 + s * I)) (𝓝[>] 0) (𝓝 (π * I)) := by
    have h := (continuousWithinAt_log_of_re_neg_of_im_zero (z := (-1 : ℂ)) (by simp)
      (by simp)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simpa using hs.le))
    simpa [log_neg_one, Function.comp_def] using h
  refine ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩, hl⟩
  · have h1 : Tendsto (fun s : ℝ => -log (1 - (-1 + s * I))) (𝓝[>] 0) (𝓝 (-log (1 - -1))) :=
      ((hz.const_sub 1).clog (mem_slitPlane_iff.2 (Or.inl (by norm_num)))).neg
    simpa [Function.comp_def, nearNegOne, negOne, Flattening.logParam, log_neg_one]
      using hl.prodMk_nhds h1
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simpa [nearNegOne] using hs.ne'

/-- The principal logarithm of the shape has no limit at `-1`: it tends to `-π i` from below and to
`π i` from above. -/
theorem not_isLimitFromNonreal_log (L : ℂ) :
    ¬ IsLimitFromNonreal (fun G => log G.z.1) (negOne 0 0) L := fun h => by
  have hu := tendsto_nhds_unique (h.2.comp tendsto_below.1) tendsto_below.2
  have ha := tendsto_nhds_unique (h.2.comp tendsto_above.1) tendsto_above.2
  have := congrArg Complex.im (hu.symm.trans ha)
  simp at this
  linarith [Real.pi_pos]

/-- At a non-real shape a limit in a Hausdorff space is the value. -/
theorem isLimitFromNonreal_of_im_ne_zero [T2Space X] {f : Flattening → X} {F : Flattening} {L : X}
    (hF : F.z.1.im ≠ 0) (h : IsLimitFromNonreal f F L) : L = f F := by
  have hpure : pure F ≤ ((𝓝 (F.logParam 0, F.logParam 1)).comap
      fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓ 𝓟 {G | G.z.1.im ≠ 0} :=
    le_inf (tendsto_iff_comap.1 (by simp [Tendsto])) (by simpa using hF)
  exact tendsto_nhds_unique (h.2.mono_left hpure) (tendsto_pure_nhds f F)

end FiniteTypeFoundations.NonrealLimitSanity

end
