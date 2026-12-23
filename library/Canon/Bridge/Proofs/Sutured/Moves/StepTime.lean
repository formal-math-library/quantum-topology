/-
The time between two regions with its value, and the symmetric profile of a cut.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.StepTime

/-!
# Times of steps

The time made from a function with steps from one down to zero along the orbits is the length of
a half window less the integral of the function over the window.  For the symmetric step centred
at `a` it is `-a`.

## Main definitions

* `Sutured.Moves.levelProfile`: an odd monotone profile that is constant outside `[-1, 1]`.
* `Sutured.Moves.symStep`: the symmetric step from one down to zero.

## Main results

* `Sutured.Moves.exists_time_with_value`: the time and its value.
* `Sutured.Moves.integral_symStep`: the integral of the symmetric step.
-/

open Set Filter Function Real MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon

/-- The profile of a cut as a function of the time: `-1/2` up to `-1` and `1/2` from `1` on. -/
def levelProfile (t : ℝ) : ℝ := smoothTransition ((t + 1) / 2) - 1 / 2

/-- The profile is smooth. -/
theorem contDiff_levelProfile : ContDiff ℝ ∞ levelProfile :=
  (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub contDiff_const

/-- The profile before `-1`. -/
theorem levelProfile_of_le {t : ℝ} (ht : t ≤ -1) : levelProfile t = -(1 / 2) := by
  rw [levelProfile, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The profile after `1`. -/
theorem levelProfile_of_ge {t : ℝ} (ht : 1 ≤ t) : levelProfile t = 1 / 2 := by
  rw [levelProfile, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The profile is monotone. -/
theorem monotone_levelProfile : Monotone levelProfile := fun s t hst =>
  sub_le_sub_right (smoothTransition.monotone (by linarith)) _

/-- The profile vanishes at zero. -/
theorem levelProfile_zero : levelProfile 0 = 0 := by
  rw [levelProfile, zero_add, smoothTransition_half, sub_self]

/-- The profile vanishes only at zero. -/
theorem eq_zero_of_levelProfile {t : ℝ} (h : levelProfile t = 0) : t = 0 := by
  rcases le_or_gt t (-1) with h1 | h1
  · rw [levelProfile_of_le h1] at h; norm_num at h
  rcases le_or_gt 1 t with h2 | h2
  · rw [levelProfile_of_ge h2] at h; norm_num at h
  have h3 := smoothTransition_strictMonoOn.injOn (x₁ := (t + 1) / 2) (x₂ := 1 / 2)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
    (by rw [smoothTransition_half]; exact sub_eq_zero.1 h)
  linarith

/-- The profile has the sign of the time. -/
theorem levelProfile_neg_iff {t : ℝ} : levelProfile t < 0 ↔ t < 0 := by
  refine ⟨fun h => not_le.1 fun ht => ?_, fun ht => ?_⟩
  · linarith [monotone_levelProfile ht, levelProfile_zero]
  · exact lt_of_le_of_ne ((monotone_levelProfile ht.le).trans_eq levelProfile_zero)
      fun h => ht.ne (eq_zero_of_levelProfile h)

/-- The slope of the profile at zero is one. -/
theorem hasDerivAt_levelProfile : HasDerivAt levelProfile 1 0 := by
  have h : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2
  have h2 := (smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h (by norm_num)).sub_const (1 / 2)
  exact h2.congr_deriv (by norm_num)

/-- The symmetric step: one up to `-1`, zero from `1` on. -/
def symStep (u : ℝ) : ℝ := smoothTransition ((1 - u) / 2)

/-- The step is smooth. -/
theorem contDiff_symStep : ContDiff ℝ ∞ symStep :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2)

/-- The step before `-1`. -/
theorem symStep_of_le {u : ℝ} (hu : u ≤ -1) : symStep u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The step after `1`. -/
theorem symStep_of_ge {u : ℝ} (hu : 1 ≤ u) : symStep u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The integral of the symmetric step centred at `a` over a window about it. -/
theorem integral_symStep {a R : ℝ} (h₁ : -R ≤ a - 1) (h₂ : a + 1 ≤ R) :
    ∫ u in (-R)..R, symStep (u - a) = R + a := by
  have hI : ∫ u in (-1 : ℝ)..1, symStep u = 1 := by
    have hc := contDiff_symStep.continuous
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (f := symStep)
    have e : ∀ u : ℝ, symStep (-u) = 1 - symStep u := fun u => by
      rw [symStep, symStep, show (1 - -u) / 2 = 1 - (1 - u) / 2 by ring, smoothTransition_one_sub]
    simp only [e, neg_neg] at h
    rw [intervalIntegral.integral_sub (intervalIntegrable_const)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    linarith
  rw [intervalIntegral.integral_comp_sub_right (fun u => symStep u) a,
    intervalIntegral_eq_of_step contDiff_symStep.continuous (R := 1) (by linarith) (by linarith)
      (fun u hu => symStep_of_le hu) (fun u hu => symStep_of_ge hu), hI]
  ring

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {φ : ℝ → P → P} {X : P → EuclideanSpace ℝ (Fin n)}

/-- A function with steps from one down to zero along the orbits of an open set gives a smooth
time on it, whose value at a point is half the length of a window less the integral over it. -/
theorem exists_time_with_value [LocallyCompactSpace P] (hφ : IsFlowOf φ X) {g : P → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {D : Set P} (hD : IsOpen D)
    (hstep : ∀ C, IsCompact C → C ⊆ D → ∃ R, ∀ x ∈ C, ∀ u, R ≤ u →
      g (φ u x) = 0 ∧ g (φ (-u) x) = 1) :
    ∃ τ : P → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ τ D ∧ (∀ x ∈ D, ∀ s, τ (φ s x) = τ x + s) ∧
      ∀ x R, (∀ u, R ≤ u → g (φ u x) = 0 ∧ g (φ (-u) x) = 1) →
        τ x = R - ∫ u in (-R)..R, g (φ u x) := by
  let window : ℝ → P → ℝ := fun T x => T - ∫ u in (-T)..T, g (φ u x)
  have hgc : ∀ x, Continuous fun u => g (φ u x) := fun x =>
    hg.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  let τ : P → ℝ := fun x => limUnder atTop fun T => window T x
  have hval : ∀ {x : P} {R : ℝ}, (∀ u, R ≤ u → g (φ u x) = 0 ∧ g (φ (-u) x) = 1) →
      ∀ s, τ (φ s x) = window R x + s := by
    intro x R hR s
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop (R + |s|)] with T hT
    have e : ∫ u in (-T)..T, g (φ u (φ s x)) = ∫ u in (-T + s)..(T + s), g (φ u x) := by
      rw [← intervalIntegral.integral_comp_add_right (fun u => g (φ u x)) s]
      simp only [hφ.map_add]
    change window R x + s = T - _
    rw [e, intervalIntegral_eq_of_step (hgc x) (R := R)
      (by linarith [le_abs_self s]) (by linarith [neg_abs_le s])
      (fun u hu => by simpa using (hR (-u) (by linarith)).2)
      (fun u hu => (hR u hu).1)]
    simp only [window]
    ring
  have hval0 : ∀ {x : P} {R : ℝ}, (∀ u, R ≤ u → g (φ u x) = 0 ∧ g (φ (-u) x) = 1) →
      τ x = window R x := fun hR => by simpa [hφ.map_zero] using hval hR 0
  refine ⟨τ, fun x hx => ?_, fun x hx t => ?_, fun x R hR => hval0 hR⟩
  · obtain ⟨C, hC, hCD, hCc⟩ := local_compact_nhds (hD.mem_nhds hx)
    obtain ⟨R, hR⟩ := hstep C hCc hCD
    have hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (window R) := contMDiff_const.sub
      (contMDiff_intervalIntegral (F := fun q => g (φ q.1 q.2)) (hg.comp hφ.contMDiff) (-R) R)
    exact (hs.contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset hC fun y hy => hval0 (hR y hy))).contMDiffWithinAt
  · obtain ⟨R, hR⟩ := hstep {x} isCompact_singleton (singleton_subset_iff.2 hx)
    rw [hval (hR x rfl) t, hval0 (hR x rfl)]

end Sutured.Moves
