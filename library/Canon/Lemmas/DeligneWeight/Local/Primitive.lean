/-
Primitives of forms with logarithmic poles near a point.
-/
import Canon.Lemmas.DeligneWeight.Local.Homotopy
import Canon.Lemmas.DeligneWeight.Log.LogMap
import Canon.Lemmas.DeligneWeight.Log.Residue
import Canon.Lemmas.DeligneWeight.Polydisc.Germ

/-!
# The Poincaré lemma for logarithmic forms

Let `ω` be a form with logarithmic poles near the point `x`, at most `m` at a time, whose exterior
derivative has at most `l` poles at a time.  Then up to a form with at most `l` poles `ω` is the sum
of a logarithmic form with constant coefficients, in the coordinates that vanish at `x`, and the
exterior derivative of a logarithmic form with at most `m` poles.  For negative `l` this describes
the closed logarithmic forms, and for `l = m - 1` the cohomology of the forms with `m` poles modulo
those with fewer poles.

## Main results

* `FurtherNotions.DeligneWeight.IsLogAt.exists_sub_extDeriv_sub_constLogForm`
* `FurtherNotions.DeligneWeight.IsLogAt.exists_sub_constLogForm`: the same in degree zero.
-/

open ContinuousAlternatingMap Metric Set Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d n : ℕ} {T : Finset (Fin d)} {x : Fin d → ℂ} {m l : ℤ}

/-- Logarithmic forms remain logarithmic when hyperplanes that do not pass through the point are
added or left out. -/
theorem IsLogAt.of_eventually_ne_zero {T' : Finset (Fin d)}
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ} (h : IsLogAt T m ω x)
    (h0 : ∀ᶠ z in 𝓝 x, (∀ i ∈ T', z i ≠ 0) → ∀ i ∈ T, z i ≠ 0) : IsLogAt T' m ω x := by
  have h1 := IsLogAt.pullback (isLogMapAt (g := id) (Eventually.of_forall fun _ =>
    differentiableAt_id) h0) h
  refine h1.congr (Eventually.of_forall fun z _ => ?_)
  ext v
  simp

/-- The form with given coefficients. -/
theorem isLogCoeffAt_constLogForm {g : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z ∧ ∀ (v : Fin n → Fin d → ℂ) (S : Finset (Fin n)),
      m < S.card → (∀ j ∈ S, anchor T z (v j) = 0) → g z v = 0) :
    IsLogCoeffAt T m (fun z => constLogForm T (g z) z) g x :=
  hg.mono fun z hz => ⟨hz.1, fun h v => by
    rw [constLogForm_apply]
    simp only [frame_anchor h], hz.2⟩

/-- The case in which all hyperplanes pass through the point. -/
theorem exists_sub_extDeriv_sub_constLogForm_of_eq_zero (hx : ∀ i ∈ T, x i = 0)
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ} (hω : IsLogAt T m ω x)
    (hd : IsLogAt T l (extDeriv ω) x) :
    ∃ f : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ, f.compContinuousLinearMap (coordinates T) = f ∧
      (m < n + 1 → f = 0) ∧ ∃ u : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ, IsLogAt T m u x ∧
        IsLogAt T l (fun z => ω z - extDeriv u z - constLogForm T f z) x := by
  obtain ⟨f, hf⟩ := hω
  obtain ⟨f', hf'⟩ := hd
  have hff' : frameDeriv T f =ᶠ[𝓝 x] f' := IsLogCoeffAt.eventuallyEq (IsLogCoeffAt.extDeriv hf) hf'
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.and hf').and hff')
  have hd : DifferentiableOn ℂ f (ball x r) := fun z hz => (hb z hz).1.1.1.differentiableWithinAt
  have hd' : DifferentiableOn ℂ f' (ball x r) := fun z hz => (hb z hz).1.2.1.differentiableWithinAt
  have hball : ∀ᶠ z in 𝓝 x, z ∈ ball x (r / 2) := ball_mem_nhds x (half_pos hr)
  have hu : IsLogCoeffAt T m (fun z => constLogForm T (radialHomotopy T x f z) z)
      (radialHomotopy T x f) x :=
    isLogCoeffAt_constLogForm (hball.mono fun z hz =>
      ⟨(hasFDerivAt_radialHomotopy hd hz).differentiableAt, fun v S hS h =>
        radialHomotopy_apply_eq_zero hd hx (fun z hz => (hb z hz).1.1.2.2) hz v S hS h⟩)
  refine ⟨(f x).compContinuousLinearMap (coordinates T), ?_, fun hm => ?_, _, ⟨_, hu⟩,
    radialHomotopy T x f', ?_⟩
  · ext v
    refine congrArg (f x) (funext fun j => funext fun i => ?_)
    by_cases hi : i ∈ T <;> simp [coordinates_apply, hi]
  · ext v
    refine (hb x (mem_ball_self hr)).1.1.2.2 _ Finset.univ (by simpa using hm) fun j _ => ?_
    ext i
    by_cases hi : i ∈ T <;> simp [anchor_apply, coordinates_apply, hi, hx]
  · filter_upwards [hball, hu.extDeriv] with z hz hz'
    refine ⟨(hasFDerivAt_radialHomotopy hd' hz).differentiableAt, fun h v => ?_, fun v S hS h =>
      radialHomotopy_apply_eq_zero hd' hx (fun z hz => (hb z hz).1.2.2.2) hz v S hS h⟩
    have h1 := DFunLike.congr_fun (frameDeriv_radialHomotopy_add hx hd hz) v
    rw [radialHomotopy_congr (fun z hz => (hb z hz).2) hz] at h1
    have h2 : frameDeriv T (radialHomotopy T x f) z v + radialHomotopy T x f' z v =
        f z v - f x (fun j => coordinates T (v j)) := h1
    have h3 := (hb z (ball_subset_ball (by linarith) hz)).1.1.2.1 h v
    have h4 : constLogForm T ((f x).compContinuousLinearMap (coordinates T)) z
        (fun j => anchor T z (v j)) = f x fun j => coordinates T (v j) := by
      rw [constLogForm_apply]
      simp only [frame_anchor h]
      rfl
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply, h3, hz'.2.1 h, h4]
    linear_combination -h2

/-- The case of degree zero in which all hyperplanes pass through the point. -/
theorem exists_sub_constLogForm_of_eq_zero (hx : ∀ i ∈ T, x i = 0)
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ} (hω : IsLogAt T m ω x)
    (hd : IsLogAt T l (extDeriv ω) x) :
    ∃ f : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ, (m < 0 → f = 0) ∧
      IsLogAt T l (fun z => ω z - constLogForm T f z) x := by
  obtain ⟨f, hf⟩ := hω
  obtain ⟨f', hf'⟩ := hd
  have hff' : frameDeriv T f =ᶠ[𝓝 x] f' := IsLogCoeffAt.eventuallyEq (IsLogCoeffAt.extDeriv hf) hf'
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.and hf').and hff')
  have hd : DifferentiableOn ℂ f (ball x r) := fun z hz => (hb z hz).1.1.1.differentiableWithinAt
  have hd' : DifferentiableOn ℂ f' (ball x r) := fun z hz => (hb z hz).1.2.1.differentiableWithinAt
  have hball : ∀ᶠ z in 𝓝 x, z ∈ ball x (r / 2) := ball_mem_nhds x (half_pos hr)
  refine ⟨f x, fun hm => ?_, radialHomotopy T x f', ?_⟩
  · ext v
    exact (hb x (mem_ball_self hr)).1.1.2.2 v ∅ (by simpa using hm) fun j hj => by simp at hj
  · filter_upwards [hball] with z hz
    refine ⟨(hasFDerivAt_radialHomotopy hd' hz).differentiableAt, fun h v => ?_, fun v S hS h =>
      radialHomotopy_apply_eq_zero hd' hx (fun z hz => (hb z hz).1.2.2.2) hz v S hS h⟩
    rw [← radialHomotopy_congr (fun z hz => (hb z hz).2) hz,
      radialHomotopy_frameDeriv_zero hx hd hz]
    refine congrArg₂ (· - ·) ((hb z (ball_subset_ball (by linarith) hz)).1.1.2.1 h v) ?_
    exact congrArg (f x) (Subsingleton.elim _ _)

/-- The hyperplanes that do not pass through the point do not matter. -/
theorem isLogAt_filter_iff {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ} :
    IsLogAt (T.filter fun i => x i = 0) m ω x ↔ IsLogAt T m ω x := by
  refine ⟨fun h => h.of_eventually_ne_zero (Eventually.of_forall fun z hz i hi =>
    hz i (Finset.mem_filter.1 hi).1), fun h => h.of_eventually_ne_zero ?_⟩
  have h1 : ∀ᶠ z in 𝓝 x, ∀ i ∈ T, x i ≠ 0 → z i ≠ 0 := (Finset.eventually_all T).2 fun i _ => by
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun z h => absurd hi h
    · exact ((continuous_apply i).continuousAt.eventually_ne hi).mono fun z h _ => h
  filter_upwards [h1] with z hz h0 i hi
  by_cases hxi : x i = 0
  · exact h0 i (Finset.mem_filter.2 ⟨hi, hxi⟩)
  · exact hz i hi hxi

/-- **The Poincaré lemma for logarithmic forms**, in positive degree. -/
theorem IsLogAt.exists_sub_extDeriv_sub_constLogForm
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ} (hω : IsLogAt T m ω x)
    (hd : IsLogAt T l (_root_.extDeriv ω) x) :
    ∃ f : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ,
      f.compContinuousLinearMap (coordinates (T.filter fun i => x i = 0)) = f ∧
      (m < n + 1 → f = 0) ∧ ∃ u : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ, IsLogAt T m u x ∧
        IsLogAt T l (fun z => ω z - _root_.extDeriv u z - constLogForm T f z) x := by
  obtain ⟨f, hf, hf0, u, hu, h⟩ := exists_sub_extDeriv_sub_constLogForm_of_eq_zero
    (fun i hi => (Finset.mem_filter.1 hi).2) (isLogAt_filter_iff.2 hω) (isLogAt_filter_iff.2 hd)
  refine ⟨f, hf, hf0, u, isLogAt_filter_iff.1 hu, isLogAt_filter_iff.1 ?_⟩
  simpa only [constLogForm_eq_of_subset (Finset.filter_subset _ T) hf] using h

/-- **The Poincaré lemma for logarithmic forms** of degree zero. -/
theorem IsLogAt.exists_sub_constLogForm {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ}
    (hω : IsLogAt T m ω x) (hd : IsLogAt T l (_root_.extDeriv ω) x) :
    ∃ f : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ, (m < 0 → f = 0) ∧
      IsLogAt T l (fun z => ω z - constLogForm T f z) x := by
  obtain ⟨f, hf0, h⟩ := exists_sub_constLogForm_of_eq_zero (fun i hi => (Finset.mem_filter.1 hi).2)
    (isLogAt_filter_iff.2 hω) (isLogAt_filter_iff.2 hd)
  refine ⟨f, hf0, isLogAt_filter_iff.1 ?_⟩
  have hf : f.compContinuousLinearMap (coordinates (T.filter fun i => x i = 0)) = f := by
    ext v
    exact congrArg f (Subsingleton.elim _ _)
  simpa only [constLogForm_eq_of_subset (Finset.filter_subset _ T) hf] using h

end FurtherNotions.DeligneWeight
