/-
Planar models of lunes and the charts by which they are attached below a chord.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.HalfPlaneRegion
import Canon.Lemmas.BorderedFloer.CurveFloer.PlaneSqueeze
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Planar models of lunes

A model of a lune from the time `s` to the time `t` of a transverse line `ℓ` is a plane region of
the closed half plane over the interval between the two crossings, bounded by an arc `u` that has
the times of `ℓ` as parameters, with an immersion that is the identity near the interval and takes
`u` to `ℓ`.

A model for the reflected line is attached below a chord of a face by a chart: the model is
squeezed into a thin vertical strip, without change near the chord, and reflected.

## Main definitions

* `BorderedFloer.CurveFloer.IsLuneModel`: models of lunes.
* `BorderedFloer.CurveFloer.IsChordChart`: charts below chords.

## Main results

* `BorderedFloer.CurveFloer.IsLuneModel.exists_chordChart`: every model has thin chord charts.
-/

open Complex Set Filter FloerAnalysis.CPT
open scoped Topology ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The segment of the axis from `a` to `b`. -/
def axisSegment (a b : ℝ) : Set ℂ := {z | z.im = 0 ∧ z.re ∈ Icc a b}

/-- The segment of the axis is compact. -/
theorem isCompact_axisSegment (a b : ℝ) : IsCompact (axisSegment a b) := by
  have h : axisSegment a b = Complex.ofReal '' Icc a b := by
    ext z
    refine ⟨fun hz => ⟨z.re, hz.2, Complex.ext (by simp) (by simp [hz.1])⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using hr⟩
  rw [h]
  exact isCompact_Icc.image continuous_ofReal

/-- A planar model of a lune from the time `s` to the time `t` of the line `ℓ`: the arc `u` bounds
with the interval between the crossings the region `R` of the half plane, and the immersion `f` of
the region is the identity near the interval and takes `u` to `ℓ`. -/
structure IsLuneModel (ℓ : ℝ → ℂ) (s t : ℝ) (u : ℝ → ℂ) (f : ℂ → ℂ) (R : Set ℂ) : Prop where
  start_im : (ℓ s).im = 0
  end_im : (ℓ t).im = 0
  re_lt : (ℓ s).re < (ℓ t).re
  contDiff_arc : ContDiff ℝ ∞ u
  injOn_arc : InjOn u (uIcc s t)
  deriv_arc_ne : ∀ τ ∈ uIcc s t, deriv u τ ≠ 0
  arc_im_pos : ∀ τ ∈ uIoo s t, 0 < (u τ).im
  arc_eq_start : u =ᶠ[𝓝 s] ℓ
  arc_eq_end : u =ᶠ[𝓝 t] ℓ
  isCompact : IsCompact R
  subset_closedUpper : R ⊆ closedUpper
  mem_axis : ∀ z : ℂ, z.im = 0 → (z ∈ R ↔ z.re ∈ Icc (ℓ s).re (ℓ t).re)
  image_subset : u '' uIcc s t ⊆ R
  mem_nhds : ∀ z ∈ R, z ∉ u '' uIcc s t → R ∈ 𝓝[closedUpper] z
  contDiff_map : ContDiff ℝ ∞ f
  planeDet_pos : ∀ z ∈ R, 0 < planeDet (fderiv ℝ f z)
  map_arc : ∀ τ ∈ uIcc s t, f (u τ) = ℓ τ
  map_eq_self : ∀ᶠ z in 𝓝ˢ (axisSegment (ℓ s).re (ℓ t).re), f z = z
  map_subset : ∀ C : Set ℂ, Convex ℝ C → IsClosed C → ℓ '' uIcc s t ⊆ C → f '' R ⊆ C

/-- A chart that attaches the model `f` on `R` of the reflected line below the chord `[a, b]`:
`S` puts the region into the strip of width `w` round the chord, by a reflection at heights below
`h / 3`, and `g` is the immersion read there, the identity near the chord. -/
structure IsChordChart (a b w h : ℝ) (S S' g f : ℂ → ℂ) (R : Set ℂ) : Prop where
  height_pos : 0 < h
  width_pos : 0 < w
  contDiff_chart : ContDiff ℝ ∞ S
  contDiff_chartInv : ContDiff ℝ ∞ S'
  leftInverse : ∀ z, S' (S z) = z
  rightInverse : ∀ z, S (S' z) = z
  chart_im : ∀ z, (S z).im = -z.im
  chart_eq_neg : ∀ z : ℂ, z.im ≤ h / 3 → S z = -z
  chart_re_mem : ∀ z ∈ R, (S z).re ∈ Ioo (a - w) (b + w)
  contDiff_map : ContDiff ℝ ∞ g
  map_chart : ∀ z, g (S z) = -f z
  planeDet_pos : ∀ z ∈ R, 0 < planeDet (fderiv ℝ g (S z))
  map_eq_self : ∀ z : ℂ, z.re ∈ Icc (a - w) (b + w) → z.im ∈ Ioo (-(h / 3)) (h / 3) → g z = z

/-- The determinant of a composite of smooth maps. -/
theorem planeDet_fderiv_comp {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (G z))
    (hG : DifferentiableAt ℝ G z) :
    planeDet (fderiv ℝ (F ∘ G) z) = planeDet (fderiv ℝ F (G z)) * planeDet (fderiv ℝ G z) := by
  rw [fderiv_comp z hF hG, planeDet_comp]

/-- The reflection through the origin has determinant one. -/
theorem planeDet_fderiv_neg (z : ℂ) : planeDet (fderiv ℝ (fun v : ℂ => -v) z) = 1 := by
  rw [fderiv_fun_neg, fderiv_fun_id]
  simp [planeDet]

variable {ℓ : ℝ → ℂ} {s t : ℝ} {u : ℝ → ℂ} {f : ℂ → ℂ} {R : Set ℂ}

/-- Near the interval the map of a model is the identity on a rectangle, and low points of the
region lie over a slightly wider interval. -/
theorem IsLuneModel.exists_collar (hM : IsLuneModel ℓ s t u f R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w h : ℝ, 0 < w ∧ w ≤ δ ∧ 0 < h ∧
      (∀ z : ℂ, z.re ∈ Icc ((ℓ s).re - w) ((ℓ t).re + w) → |z.im| < h → f z = z) ∧
      ∀ z ∈ R, z.im < h → z.re ∈ Ioo ((ℓ s).re - w) ((ℓ t).re + w) := by
  set a := (ℓ s).re with ha
  set b := (ℓ t).re with hb
  obtain ⟨U, hUo, hKU, hUf⟩ := eventually_nhdsSet_iff_exists.1 hM.map_eq_self
  obtain ⟨r, hr, hrU⟩ := (isCompact_axisSegment a b).exists_thickening_subset_open hUo hKU
  set w := min δ (r / 3) with hw
  have hw0 : 0 < w := lt_min hδ (by linarith)
  have hfU : ∀ z : ℂ, z.re ∈ Icc (a - w) (b + w) → |z.im| < r / 3 → f z = z := fun z hz hzi => by
    refine hUf z (hrU ?_)
    rw [Metric.mem_thickening_iff]
    refine ⟨((max a (min z.re b) : ℝ) : ℂ), ⟨by simp, ?_⟩, ?_⟩
    · have hab : a ≤ b := hM.re_lt.le
      simp [hab]
    · rw [dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |z.re - max a (min z.re b)| ≤ w := by
        rw [abs_le, max_def, min_def]
        split_ifs <;> constructor <;> linarith [hz.1, hz.2, hM.re_lt]
      have hwr : w ≤ r / 3 := min_le_right _ _
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      linarith
  set K := R ∩ {z : ℂ | z.re ≤ a - w ∨ b + w ≤ z.re} with hK
  have hKc : IsCompact K := hM.isCompact.inter_right
    ((isClosed_le continuous_re continuous_const).union
      (isClosed_le continuous_const continuous_re))
  obtain ⟨h, hh, hh'⟩ : ∃ h : ℝ, 0 < h ∧ ∀ z ∈ K, h ≤ z.im := by
    refine hKc.exists_forall_le' continuous_im.continuousOn fun z hz => ?_
    refine lt_of_le_of_ne (hM.subset_closedUpper hz.1) fun h0 => ?_
    have := (hM.mem_axis z h0.symm).1 hz.1
    rcases hz.2 with h1 | h1 <;> linarith [this.1, this.2]
  refine ⟨w, min h (r / 3), hw0, min_le_left _ _, lt_min hh (by linarith),
    fun z hz hzi => hfU z hz (hzi.trans_le (min_le_right _ _)), fun z hz hzi => ?_⟩
  have hnK : z ∉ K := fun hzK => (hzi.trans_le (min_le_left _ _)).not_ge (hh' z hzK)
  simp only [hK, mem_inter_iff, hz, true_and, mem_ofPred_eq, not_or, not_le] at hnK
  exact ⟨hnK.1, hnK.2⟩

/-- A model of the reflected line is attached below its chord by a chart in an arbitrarily thin
strip. -/
theorem IsLuneModel.exists_chordChart (hM : IsLuneModel (fun τ => -ℓ τ) s t u f R) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (w h : ℝ) (S S' g : ℂ → ℂ), w ≤ δ ∧
      IsChordChart (ℓ t).re (ℓ s).re w h S S' g f R := by
  obtain ⟨w, h, hw, hwδ, hh, hid, hlow⟩ := hM.exists_collar hδ
  simp only [neg_re] at hid hlow
  have hab : (ℓ t).re < (ℓ s).re := by simpa using hM.re_lt
  set m : ℝ := (-(ℓ s).re + -(ℓ t).re) / 2 with hm
  set d : ℝ := ((ℓ s).re - (ℓ t).re) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  obtain ⟨B, hB⟩ := hM.isCompact.bddAbove_image
    (f := fun z : ℂ => |z.re - m|) ((continuous_re.sub continuous_const).abs.continuousOn)
  set ε : ℝ := d / (max B d + 1) with hε
  have hmax : d ≤ max B d := le_max_right _ _
  have hε0 : 0 < ε := div_pos hd0 (by linarith)
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by linarith)]; linarith
  set μ := squeezeProfile h ε with hμ
  have hμs : ContDiff ℝ ∞ μ := contDiff_squeezeProfile
  have hμ0 : ∀ y, 0 < μ y := fun y => hε0.trans_le (le_squeezeProfile hε1)
  set ν : ℝ → ℝ := fun y => (μ y)⁻¹ with hν
  have hνs : ContDiff ℝ ∞ ν := hμs.inv fun y => (hμ0 y).ne'
  set S : ℂ → ℂ := fun z => -squeeze m μ z with hS
  set S' : ℂ → ℂ := fun z => squeeze m ν (-z) with hS'
  have hSS : ∀ z, S' (S z) = z := fun z => by
    simp only [hS, hS', neg_neg]
    exact squeeze_inv_squeeze (hμ0 _).ne'
  have hS's : ContDiff ℝ ∞ S' := (contDiff_squeeze hνs).comp contDiff_neg
  refine ⟨w, h, S, S', fun z => -f (S' z), hwδ,
    { height_pos := hh
      width_pos := hw
      contDiff_chart := (contDiff_squeeze hμs).neg
      contDiff_chartInv := hS's
      leftInverse := hSS
      rightInverse := fun z => by
        simp only [hS, hS']
        rw [squeeze_squeeze_inv (hμ0 _).ne', neg_neg]
      chart_im := fun z => by simp [hS]
      chart_eq_neg := fun z hz => by
        simp only [hS]
        rw [squeeze_eq_self (squeezeProfile_eq_one hh hz)]
      chart_re_mem := fun z hz => ?_
      contDiff_map := (hM.contDiff_map.comp hS's).neg
      map_chart := fun z => by simp [hSS]
      planeDet_pos := fun z hz => ?_
      map_eq_self := fun z hz hzi => ?_ }⟩
  · have hre : (S z).re = -(m + (z.re - m) * μ z.im) := by simp [hS]
    suffices |(z.re - m) * μ z.im| < d + w by
      rw [hre]
      obtain ⟨h1, h2⟩ := abs_lt.1 this
      constructor <;> simp only [hm, hd] at * <;> linarith
    rw [abs_mul, abs_of_pos (hμ0 _)]
    rcases lt_or_ge z.im h with hzi | hzi
    · have hzr := hlow z hz hzi
      have h1 : |z.re - m| < d + w := by
        rw [abs_lt]
        constructor <;> simp only [hm, hd] <;> linarith [hzr.1, hzr.2]
      calc |z.re - m| * μ z.im ≤ |z.re - m| * 1 :=
            mul_le_mul_of_nonneg_left (squeezeProfile_le_one hε1) (abs_nonneg _)
        _ < d + w := by linarith
    · rw [hμ, squeezeProfile_eq_eps hh (by linarith)]
      have h1 : |z.re - m| ≤ max B d := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
      calc |z.re - m| * ε ≤ max B d * ε := mul_le_mul_of_nonneg_right h1 hε0.le
        _ ≤ d := by
          rw [hε, mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
        _ < d + w := by linarith
  · have hSz : S' (S z) = z := hSS z
    have e1 : (fun z => -f (S' z)) = (fun v : ℂ => -v) ∘ (f ∘ S') := rfl
    have e2 : S' = squeeze m ν ∘ (fun v : ℂ => -v) := rfl
    rw [e1, planeDet_fderiv_comp (F := fun v : ℂ => -v) differentiableAt_id.neg
        (((hM.contDiff_map.comp hS's).differentiable (by simp)) _),
      planeDet_fderiv_neg, one_mul,
      planeDet_fderiv_comp (hM.contDiff_map.differentiable (by simp) _)
        ((hS's.differentiable (by simp)) _), e2,
      planeDet_fderiv_comp (F := squeeze m ν) (G := fun v : ℂ => -v)
        ((contDiff_squeeze hνs).differentiable (by simp) _) differentiableAt_id.neg,
      planeDet_fderiv_neg, mul_one, planeDet_fderiv_squeeze hνs]
    refine mul_pos ?_ (inv_pos.2 (hμ0 _))
    show 0 < planeDet (fderiv ℝ f (S' (S z)))
    rw [hSz]
    exact hM.planeDet_pos z hz
  · have hn : (-z).im ≤ h / 3 := by
      rw [neg_im]
      linarith [hzi.1]
    have hS'z : S' z = -z := by
      simp only [hS']
      refine squeeze_eq_self ?_
      show (squeezeProfile h ε (-z).im)⁻¹ = 1
      rw [squeezeProfile_eq_one hh hn, inv_one]
    show -f (S' z) = z
    rw [hS'z, hid (-z) ?_ ?_, neg_neg]
    · rw [neg_re]
      constructor <;> linarith [hz.1, hz.2]
    · rw [neg_im, abs_neg, abs_lt]
      constructor <;> linarith [hzi.1, hzi.2]

end BorderedFloer.CurveFloer
