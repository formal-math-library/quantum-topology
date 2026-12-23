/-
The surface of cans and bands near the arcs over the boxes.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.BandShare
import Canon.Knot.StateSurface.Proofs.Model.OverSection
import Canon.Knot.StateSurface.Proofs.Model.UnderSection

/-!
# Sections of cans and bands along the arcs

Near the overcrossing arc of a box the surface of cans and bands is below the arc and meets each
lateral line once.  Near the undercrossing arc, in the slanted sections, it is the graph over the
non-negative levels `A η - 2 v u` of the slanted frame.  At the ends of the arcs the walls are
vertical over the state circles, so both are unions of a piece of the band and a piece of a wall.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_unique_over`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_exists_wall_over`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_unique_under`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_exists_wall_under`
-/

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- Up to the end of the arc the graph of a corner is at the share of that end. -/
theorem cornerGraph_eq_share {s v : ℝ} (hsv : s * v = |v|) (hv : 0 < |v|) (h1 : |v| ≤ 1) :
    cornerGraph s v = -((|v|⁻¹ - 1) * v) := by
  rw [cornerGraph, hsv, max_eq_left (sub_nonneg.2 h1)]
  have hv' : v ≠ 0 := abs_pos.1 hv
  have hs : s = |v| / v := by rw [eq_div_iff hv']; exact hsv
  rw [hs]
  field_simp
  rw [sq_abs]

/-- Up to the end of the arc the line of a corner is at the share of that end. -/
theorem cornerLine_eq_share {s u : ℝ} (hsu : s * u = |u|) (hu : 0 < |u|) (h1 : |u| ≤ 1) :
    cornerLine s u = -((|u|⁻¹ - 1) * u) := by
  rw [cornerLine, min_eq_left (sub_nonpos.2 h1)]
  have hu' : u ≠ 0 := abs_pos.1 hu
  have hs : s = |u| / u := by rw [eq_div_iff hu']; exact hsu
  rw [hs]
  field_simp
  rw [sq_abs]
  ring

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} {X : BoxSystem D}

/-- Inside the corner segments there are no state circles. -/
theorem eventually_not_mem_stateCurves (x : D.crossings) {q₀ : ℝ × ℝ}
    (h : |q₀.1| + |q₀.2| < 1) : ∀ᶠ q in 𝓝 q₀, X.box x q ∉ X.stateCurves := by
  filter_upwards [((show Continuous fun q : ℝ × ℝ => |q.1| + |q.2| by fun_prop).continuousAt
    (x := q₀)).eventually_lt_const h] with q hq hmem
  exact hq.ne (StateDiscs.abs_add_abs_eq_one_of_mem x hq.le hmem)

namespace StateDiscs

variable (S : X.StateDiscs) {δ ε : ℝ}

/-- In a box above the floors the surface is the walls and the band. -/
theorem mem_canSurface_box (hε : 0 < ε) (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) {z : ℝ}
    (hz : -3 * ε < z) :
    lift (X.box x p) z ∈ S.canSurface δ hε ↔
      (X.box x p ∈ X.stateCurves ∧ z ≤ 0) ∨
        lift (X.box x p) z ∈
          band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  rw [S.mem_canSurface_iff hε]
  constructor
  · rintro (⟨hq, hz'⟩ | ⟨j, -, hz'⟩ | ⟨y, hy⟩)
    · exact Or.inl ⟨hq, hz'.2⟩
    · linarith [S.depth_nonneg j (X.box x p)]
    · by_cases hyx : y = x
      · exact Or.inr (hyx ▸ hy)
      · obtain ⟨s, hs, e, he, heq⟩ := hy
        exact absurd (lift_inj.1 heq).1 fun hc => disjoint_left.1 (X.disjoint_box hyx)
          ⟨_, square_subset_wide ⟨⟨by nlinarith [hs.1, hs.2, he.1, he.2],
            by nlinarith [hs.1, hs.2, he.1, he.2]⟩, by nlinarith [hs.1, hs.2, he.1, he.2],
            by nlinarith [hs.1, hs.2, he.1, he.2]⟩, rfl⟩ ⟨p, hp, hc⟩
  · rintro (⟨hq, hz'⟩ | h)
    exacts [Or.inl ⟨hq, hz.le, hz'⟩, Or.inr (Or.inr ⟨x, h⟩)]

/-- Near a point of the overcrossing arc the surface is a piece of the band and, at its ends, of
a wall over the line of the corner. -/
theorem eventually_cases_over (hε : 0 < ε) (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ}
    (h₀ : |u₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      lift (X.box x (p.1, p.2.1)) p.2.2 ∈ S.canSurface δ hε →
        (∃ τ ∈ Icc (0 : ℝ) (1 / 4), |p.1| * (1 + τ) ≤ 1 ∧ p.2.1 = -(τ * p.1) ∧
            p.2.2 = δ * profile p.1 - bandDrop δ 1 p.1 τ) ∨
          (|u₀| = 1 ∧ 1 / 2 < u₀ * p.1 ∧ p.2.1 = cornerLine u₀ p.1 ∧ p.2.2 ≤ 0) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h₀
  have hc2 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have hwall : ∀ᶠ q in 𝓝 ((u₀, 0) : ℝ × ℝ), X.box x q ∈ X.stateCurves →
      |u₀| = 1 ∧ 1 / 2 < u₀ * q.1 ∧ q.2 = cornerLine u₀ q.1 := by
    rcases h₀.lt_or_eq with h | h
    · exact (eventually_not_mem_stateCurves x (q₀ := (u₀, 0)) (by simpa using h)).mono
        fun q hq hm => absurd hm hq
    · have hs : u₀ = 1 ∨ u₀ = -1 := (abs_eq zero_le_one).1 h
      have hsq : u₀ * u₀ = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
      filter_upwards [X.eventually_stateCurves_over x h.ge (by linarith) hs
        (by rw [hsq, h]), ((show Continuous fun q : ℝ × ℝ => u₀ * q.1 by fun_prop).continuousAt
          (x := ((u₀, 0) : ℝ × ℝ))).eventually_const_lt
          (show (1 : ℝ) / 2 < u₀ * (u₀, (0 : ℝ)).1 by simp only; linarith)] with q hq hq' hm
      exact ⟨h, hq', hq.1 hm⟩
  have hz : ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ), -3 * ε < p.2.2 :=
    continuous_snd.snd.continuousAt.eventually_const_lt
      (lt_of_lt_of_le (by linarith) (mul_nonneg hδ.le (profile_nonneg u₀)))
  filter_upwards [X.eventually_band_over x hδ h₀, hc2.continuousAt.eventually hwall, hz,
    hc2.continuousAt.eventually (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show ((u₀, 0) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
        ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))] with p hb hw hz' hp hm
  rcases (S.mem_canSurface_box hε x hp hz').1 hm with ⟨hc, hle⟩ | h
  · exact Or.inr ⟨(hw hc).1, (hw hc).2.1, (hw hc).2.2, hle⟩
  · exact Or.inl (hb h)

/-- Near the overcrossing arc the surface is below it and has one point on each lateral line. -/
theorem eventually_unique_over (hε : 0 < ε) (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ}
    (h₀ : |u₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((u₀, 0, 0, δ * profile u₀) : ℝ × ℝ × ℝ × ℝ),
      lift (X.box x (p.1, p.2.1)) p.2.2.2 ∈ S.canSurface δ hε →
        p.2.2.2 ≤ δ * profile p.1 ∧
          (lift (X.box x (p.1, p.2.2.1)) p.2.2.2 ∈ S.canSurface δ hε → p.2.1 = p.2.2.1) := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.2.2) := by fun_prop
  filter_upwards [h1.continuousAt.eventually (S.eventually_cases_over hε hδ x h₀),
    h2.continuousAt.eventually (S.eventually_cases_over hε hδ x h₀)] with ⟨u, v, v', z⟩ e1 e2 hm
  simp only at e1 e2 hm ⊢
  have hc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a point of the band in the plane is on the line of the corner
  have hcross : ∀ τ w, τ ∈ Icc (0 : ℝ) (1 / 4) → |u| * (1 + τ) ≤ 1 → w = -(τ * u) →
      z = δ * profile u - bandDrop δ 1 u τ → |u₀| = 1 → 1 / 2 < u₀ * u → z ≤ 0 →
      w = cornerLine u₀ u := by
    intro τ w hτ hle hw hz hu₀ hu hz0
    have habs : u₀ * u = |u| := by
      rw [← abs_of_pos (show 0 < u₀ * u by linarith), abs_mul, hu₀, one_mul]
    have hpos : 0 < |u| := by rw [← habs]; linarith
    have hend : |u| * (1 + τ) = 1 := by
      refine hle.antisymm (not_lt.1 fun hlt => ?_)
      have hp := mul_pos hδ (profile_pos (u := u * (1 + 1 * τ))
        (by rwa [one_mul, abs_mul, abs_of_pos (by linarith [hτ.1] : 0 < 1 + τ)]))
      have hq : 0 < 1 - 2 * τ / (1 + 1 * τ) := by
        rw [sub_pos, div_lt_one (by linarith [hτ.1])]
        linarith [hτ.2]
      rw [bandDrop, sub_sub_cancel] at hz
      nlinarith
    rw [cornerLine_eq_share habs hpos (by nlinarith [hτ.1]), hw,
      show τ = |u|⁻¹ - 1 by field_simp; linarith]
  refine ⟨?_, fun hm' => ?_⟩
  · rcases e1 hm with ⟨τ, hτ, -, -, hz⟩ | ⟨-, -, -, hz⟩
    · linarith [bandDrop_nonneg (v := u) hδ hc hτ]
    · exact hz.trans (mul_nonneg hδ.le (profile_nonneg u))
  · rcases e1 hm with ⟨τ, hτ, hle, hv, hz⟩ | ⟨hu₀, hu, hv, hz⟩ <;>
      rcases e2 hm' with ⟨τ', hτ', hle', hv', hz'⟩ | ⟨hu₀', hu', hv', hz'⟩
    · rcases lt_trichotomy τ τ' with h | rfl | h
      · rcases eq_or_ne u 0 with rfl | hu0
        · rw [hv, hv', mul_zero, mul_zero]
        have := (bandDrop_le (v := u) hδ hc hτ.1 h hτ'.2).2
          (by rw [one_mul]; nlinarith [abs_pos.2 hu0])
        linarith
      · rw [hv, hv']
      · rcases eq_or_ne u 0 with rfl | hu0
        · rw [hv, hv', mul_zero, mul_zero]
        have := (bandDrop_le (v := u) hδ hc hτ'.1 h hτ.2).2
          (by rw [one_mul]; nlinarith [abs_pos.2 hu0])
        linarith
    · rw [hv']; exact hcross τ v hτ hle hv hz hu₀' hu' hz'
    · rw [hv]; exact (hcross τ' v' hτ' hle' hv' hz' hu₀ hu hz).symm
    · rw [hv, hv']

/-- Below the overcrossing arc each short lateral line meets the surface. -/
theorem eventually_exists_wall_over (hε : 0 < ε) (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ}
    (h₀ : |u₀| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), 0 ≤ p.2 → ∃ v, |v| ≤ ρ ∧
      lift (X.box x (p.1, v)) (δ * profile p.1 - p.2) ∈ S.canSurface δ hε := by
  have hpc := contDiff_profile.continuous
  have hc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hband : ∀ {u τ z}, 0 ≤ τ → |u| * (1 + τ) ≤ 1 → z = δ * profile u - bandDrop δ 1 u τ →
      lift (X.box x (u, -(τ * u))) z ∈ S.canSurface δ hε := fun hτ h hz =>
    (S.mem_canSurface_iff hε).2 (Or.inr (Or.inr ⟨x, hz ▸ X.band_over_mem x hτ h⟩))
  -- the shares up to a bound give all drops up to the drop there
  have hivt : ∀ u r T, 0 ≤ r → T ∈ Icc (0 : ℝ) (1 / 4) → r ≤ bandDrop δ 1 u T →
      ∃ τ ∈ Icc 0 T, bandDrop δ 1 u τ = r := fun u r T hr hT hrT => by
    refine intermediate_value_Icc hT.1 (fun τ hτ => ?_) ⟨by rwa [bandDrop_zero], hrT⟩
    exact (ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => bandDrop δ p.1 p.2.1 p.2.2)
      (f := fun τ : ℝ => ((1 : ℝ), u, τ)) (continuousAt_bandDrop (by
        simp only [one_mul]; linarith [hτ.1])) (by fun_prop)).continuousWithinAt
  rcases h₀.lt_or_eq with h | h
  · set T := min (min (1 / 4) ((1 - |u₀|) / 2)) (ρ / 2) with hT
    have hT0 : 0 < T := lt_min (lt_min (by norm_num) (by linarith)) (half_pos hρ)
    have hT4 : T ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hT1 : T ≤ (1 - |u₀|) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hpos : 0 < bandDrop δ 1 u₀ T := by
      simpa using (bandDrop_le (v := u₀) hδ hc le_rfl hT0 hT4).2 (by simpa using h)
    have hd : ContinuousAt (fun p : ℝ × ℝ => bandDrop δ 1 p.1 T) (u₀, 0) :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => bandDrop δ p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ℝ => ((1 : ℝ), p.1, T))
        (continuousAt_bandDrop (by simp only [one_mul]; linarith)) (by fun_prop)
    filter_upwards [continuous_snd.continuousAt.eventually_lt hd (by simpa using hpos),
      ((show Continuous fun p : ℝ × ℝ => |p.1| * (1 + T) by fun_prop).continuousAt
        (x := ((u₀, 0) : ℝ × ℝ))).eventually_lt_const
        (show |(u₀, (0 : ℝ)).1| * (1 + T) < 1 by simp only; nlinarith [abs_nonneg u₀])]
      with ⟨u, r⟩ hr hu hr0
    obtain ⟨τ, hτ, hτr⟩ := hivt u r T hr0 ⟨hT0.le, hT4⟩ hr.le
    have hu1 : |u| * (1 + τ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
      (by linarith [hτ.2]) (abs_nonneg u)) hu.le
    refine ⟨-(τ * u), ?_, hband hτ.1 hu1 (by simp only; rw [hτr])⟩
    rw [abs_neg, abs_mul, abs_of_nonneg hτ.1]
    have : |u| ≤ 1 := by nlinarith [abs_nonneg u, hτ.1]
    nlinarith [hτ.1, hτ.2, min_le_right (min (1 / 4) ((1 - |u₀|) / 2)) (ρ / 2)]
  · have hs : u₀ = 1 ∨ u₀ = -1 := (abs_eq zero_le_one).1 h
    have hsq : u₀ * u₀ = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
    have hev : ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), |(|p.1| - 1)| < min ρ (1 / 5) ∧
        -3 * ε < δ * profile p.1 - p.2 := by
      refine (Continuous.continuousAt (by fun_prop)).eventually_lt_const
        (by simp [h, hρ]) |>.and ((Continuous.continuousAt (by fun_prop)).eventually_const_lt ?_)
      simp only [profile_eq_zero h.ge, mul_zero, sub_zero]
      linarith
    have hwall : ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ),
        X.box x (p.1, cornerLine u₀ p.1) ∈ X.stateCurves := by
      have hc' : Continuous fun p : ℝ × ℝ => (p.1, cornerLine u₀ p.1) :=
        continuous_fst.prodMk ((lipschitzWith_cornerLine hs).continuous.comp continuous_fst)
      filter_upwards [(hc'.tendsto' (u₀, 0) (u₀, 0) (by simp [cornerLine, h])).eventually
        (X.eventually_stateCurves_over x h.ge (by linarith) hs (by rw [hsq, h]))] with p hp
      exact hp.2 rfl
    filter_upwards [hev, hwall] with ⟨u, r⟩ ⟨hu, hz⟩ hw hr0
    simp only at hu hz hw ⊢
    obtain ⟨hu1, hu2⟩ := abs_lt.1 (hu.trans_le (min_le_right _ _))
    by_cases hcase : |u| ≤ 1 ∧ r ≤ δ * profile u
    · have hpos : 0 < |u| := by linarith
      have hT : |u|⁻¹ - 1 ∈ Icc (0 : ℝ) (1 / 4) := by
        constructor
        · rw [sub_nonneg, one_le_inv₀ hpos]; exact hcase.1
        · rw [sub_le_iff_le_add, inv_le_comm₀ hpos (by norm_num)]; norm_num; linarith
      obtain ⟨τ, hτ, hτr⟩ := hivt u r _ hr0 hT (by
        rw [bandDrop_of_end zero_le_one hT.1 (by rw [one_mul]; field_simp; linarith)]
        exact hcase.2)
      have hle : |u| * (1 + τ) ≤ 1 := by
        calc |u| * (1 + τ) ≤ |u| * (1 + (|u|⁻¹ - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u); linarith [hτ.2]
          _ = 1 := by field_simp; ring
      refine ⟨-(τ * u), ?_, hband hτ.1 hle (by rw [hτr])⟩
      rw [abs_neg, abs_mul, abs_of_nonneg hτ.1]
      nlinarith [min_le_left ρ (1 / 5), neg_le_abs (|u| - 1)]
    · refine ⟨cornerLine u₀ u, ?_, (S.mem_canSurface_iff hε).2 (Or.inl ⟨hw, hz.le, ?_⟩)⟩
      · rw [cornerLine, abs_mul, h, one_mul]
        rcases le_total (|u| - 1) 0 with h' | h'
        · rw [min_eq_left h']; linarith [min_le_left ρ (1 / 5)]
        · rw [min_eq_right h', abs_zero]; exact hρ.le
      · rcases not_and_or.1 hcase with h' | h'
        · rw [profile_eq_zero (not_le.1 h').le, mul_zero]; linarith
        · linarith

variable {P : ℝ≥0}

/-- Near a point of the undercrossing arc the surface is, in the slanted sections, a piece of the
band and, at the ends of the arc, of a wall over the graph of the corner. -/
theorem eventually_cases_under (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε) (x : D.crossings) {v₀ : ℝ}
    (h₀ : |v₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((v₀, 0, 0) : ℝ × ℝ × ℝ),
      lift (X.box x (p.2.1, p.1 + slant p.1 * p.2.1)) (-(δ * profile p.1) + p.2.2) ∈
          S.canSurface δ hε →
        (∃ τ ∈ Icc (0 : ℝ) (1 / 4), |p.1| * (1 + (1 - slant p.1) * τ) ≤ 1 ∧
            p.2.1 = -(τ * p.1) ∧ p.2.2 = bandDrop δ (1 - slant p.1) p.1 τ) ∨
          (|v₀| = 1 ∧ 4 / 5 < v₀ * p.1 ∧ v₀ * p.1 < 5 / 4 ∧ p.2.1 = cornerGraph v₀ p.1 ∧
            p.2.2 ≤ δ * profile p.1) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h₀
  have hsc : Continuous slant := by unfold slant ramp; fun_prop
  have hpc := contDiff_profile.continuous
  have hc2 : Continuous fun p : ℝ × ℝ × ℝ => (p.2.1, p.1 + slant p.1 * p.2.1) := by fun_prop
  have hwall : ∀ᶠ p in 𝓝 ((v₀, 0, 0) : ℝ × ℝ × ℝ),
      X.box x (p.2.1, p.1 + slant p.1 * p.2.1) ∈ X.stateCurves →
        |v₀| = 1 ∧ 4 / 5 < v₀ * p.1 ∧ v₀ * p.1 < 5 / 4 ∧ p.2.1 = cornerGraph v₀ p.1 := by
    rcases h₀.lt_or_eq with h | h
    · exact ((hc2.tendsto' (v₀, 0, 0) (0, v₀) (by simp)).eventually
        (eventually_not_mem_stateCurves x (q₀ := (0, v₀)) (by simpa using h))).mono
          fun p hp hm => absurd hm hp
    · have hs : v₀ = 1 ∨ v₀ = -1 := (abs_eq zero_le_one).1 h
      have hsq : v₀ * v₀ = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
      obtain ⟨j, σ, κ, -, -, hj, hside, -⟩ :=
        S.exists_axisSide x (s := v₀) (v₀ := v₀) hs hsq.ge (by linarith)
      have hoth : ∀ᶠ q in 𝓝 (X.box x (0, v₀)), ∀ k, k ≠ j → q ∉ S.circle k :=
        eventually_all.2 fun k => by
          by_cases hk : k = j
          · exact Eventually.of_forall fun q hq => absurd hk hq
          · exact Filter.mem_of_superset
              (((isCompact_sphere (0 : ℂ) 1).image (S.param k).continuous).isClosed
                |>.isOpen_compl.mem_nhds fun hc => disjoint_left.1 (S.disjoint hk) hc hj)
              fun q hq _ => hq
      have hnear : ∀ᶠ v in 𝓝 v₀, 4 / 5 < v₀ * v ∧ v₀ * v < 5 / 4 :=
        ((continuous_const.mul continuous_id).continuousAt.eventually_const_lt
          (show (4 : ℝ) / 5 < v₀ * v₀ by linarith)).and
        ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
          (show v₀ * v₀ < (5 : ℝ) / 4 by linarith))
      have hc1 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
      filter_upwards [(hc1.tendsto' (v₀, 0, 0) (v₀, 0) rfl).eventually hside,
        (((X.continuous_box x).comp hc2).tendsto' (v₀, 0, 0) (X.box x (0, v₀))
          (by simp)).eventually hoth,
        continuous_fst.continuousAt.eventually hnear] with ⟨v, u, η⟩ hsd ho hv hm
      simp only [Function.comp_apply] at hsd ho hv hm ⊢
      have h34 : 3 / 4 ≤ |v| := by
        have := abs_mul v₀ v
        rw [h, one_mul, abs_of_pos (show 0 < v₀ * v by linarith)] at this
        linarith
      rw [slant_eq_zero h34, zero_mul, add_zero] at hm ho
      rw [← S.iUnion_eq] at hm
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      have hkj : k = j := by by_contra hne; exact ho k hne hk
      exact ⟨h, hv.1, hv.2, hsd.2.1 (hkj ▸ hk)⟩
  have hz : ∀ᶠ p in 𝓝 ((v₀, 0, 0) : ℝ × ℝ × ℝ), -3 * ε < -(δ * profile p.1) + p.2.2 :=
    (Continuous.continuousAt (by fun_prop)).eventually_const_lt
      (by simp only; nlinarith [profile_le_one v₀])
  filter_upwards [X.eventually_band_under x hδ h₀, hwall, hz,
    hc2.continuousAt.eventually (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show ((0 : ℝ), v₀ + slant v₀ * 0) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
        ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))] with p hb hw hz' hp hm
  rcases (S.mem_canSurface_box hε x hp hz').1 hm with ⟨hc, hle⟩ | h
  · obtain ⟨e1, e2, e3, e4⟩ := hw hc
    exact Or.inr ⟨e1, e2, e3, e4, by linarith⟩
  · exact Or.inl (hb h)

/-- On a wall at the end of an undercrossing arc the level is at least that of the end of the
band, and that only at this end. -/
theorem wall_level {s v η : ℝ} (hP : LipschitzWith P profile) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : |s| = 1) (hv : 4 / 5 < s * v) (hv' : s * v < 5 / 4) (hη : η ≤ δ * profile v) :
    0 ≤ frameA δ (1 / (8 * (P + 1))) v * η - 2 * v * cornerGraph s v ∧
      ∀ τ, 0 ≤ τ → |v| * (1 + (1 - slant v) * τ) ≤ 1 →
        frameA δ (1 / (8 * (P + 1))) v * η - 2 * v * cornerGraph s v =
          frameA δ (1 / (8 * (P + 1))) v * bandDrop δ (1 - slant v) v τ + 2 * v ^ 2 * τ →
        -(τ * v) = cornerGraph s v ∧ bandDrop δ (1 - slant v) v τ = η := by
  have habs : s * v = |v| := by
    rw [← abs_of_pos (show 0 < s * v by linarith), abs_mul, hs, one_mul]
  rw [habs] at hv hv'
  have ha : frameA δ (1 / (8 * ((P : ℝ) + 1))) v < 0 := frameA_neg (by positivity) (by linarith)
  have hsl : slant v = 0 := slant_eq_zero (by linarith)
  set a := frameA δ (1 / (8 * ((P : ℝ) + 1))) v with hadef
  have hwall := mul_le_mul_of_nonpos_left hη ha.le
  rcases le_or_gt |v| 1 with h1 | h1
  · set T := |v|⁻¹ - 1 with hT
    have hT0 : 0 ≤ T := by rw [hT, sub_nonneg, one_le_inv₀ (by linarith)]; exact h1
    have hT4 : T ≤ 1 / 4 := by
      rw [hT, sub_le_iff_le_add, inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    have hend : bandDrop δ (1 - slant v) v T = δ * profile v := by
      refine bandDrop_of_end (by rw [hsl]; norm_num) hT0 ?_
      rw [hsl, sub_zero, one_mul, hT, add_sub_cancel, mul_inv_cancel₀ (by linarith)]
    have hlvl : ∀ τ, 0 ≤ τ → τ ≤ T → a * bandDrop δ (1 - slant v) v τ + 2 * v ^ 2 * τ ≤
        a * (δ * profile v) + 2 * v ^ 2 * T := fun τ h0 hle => by
      rcases hle.eq_or_lt with rfl | h
      · rw [hend]
      · rw [← hend]
        exact (level_lt hP hδ hδ1 hv'.le h0 h hT4).le
    have hg : cornerGraph s v = -(T * v) := cornerGraph_eq_share habs (by linarith) h1
    rw [hg]
    refine ⟨?_, fun τ h0 hle heq => ?_⟩
    · have := hlvl 0 le_rfl hT0
      rw [bandDrop_zero, mul_zero, mul_zero, add_zero] at this
      linarith
    · have hτT : τ ≤ T := by
        rw [hsl, sub_zero, one_mul] at hle
        rw [hT, le_sub_iff_add_le, add_comm, inv_eq_one_div, le_div_iff₀ (by linarith), mul_comm]
        exact hle
      have hτ : τ = T := by
        refine hτT.eq_or_lt.resolve_right fun h => ?_
        have h' := level_lt hP hδ hδ1 hv'.le h0 h hT4
        rw [hend] at h'
        linarith
      subst hτ
      rw [hend] at heq ⊢
      exact ⟨rfl, (mul_left_cancel₀ ha.ne (by linarith)).symm⟩
  · have hg : cornerGraph s v = 0 := cornerGraph_eq_zero (habs ▸ h1.le)
    rw [profile_eq_zero h1.le, mul_zero] at hwall
    rw [hg]
    refine ⟨by linarith, fun τ h0 hle => ?_⟩
    rw [hsl, sub_zero, one_mul] at hle
    nlinarith

/-- Near the undercrossing arc, in the slanted sections, the surface is over the non-negative
levels and has one point on each. -/
theorem eventually_unique_under (hP : LipschitzWith P profile) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδε : δ < ε) (x : D.crossings) {v₀ : ℝ} (h₀ : |v₀| ≤ 1) :
    ∀ᶠ p in 𝓝 ((v₀, 0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ),
      lift (X.box x (p.2.1, p.1 + slant p.1 * p.2.1)) (-(δ * profile p.1) + p.2.2.2.1) ∈
          S.canSurface δ hε →
        0 ≤ frameA δ (1 / (8 * (P + 1))) p.1 * p.2.2.2.1 - 2 * p.1 * p.2.1 ∧
          (lift (X.box x (p.2.2.1, p.1 + slant p.1 * p.2.2.1))
              (-(δ * profile p.1) + p.2.2.2.2) ∈ S.canSurface δ hε →
            frameA δ (1 / (8 * (P + 1))) p.1 * p.2.2.2.1 - 2 * p.1 * p.2.1 =
              frameA δ (1 / (8 * (P + 1))) p.1 * p.2.2.2.2 - 2 * p.1 * p.2.2.1 →
            p.2.1 = p.2.2.1 ∧ p.2.2.2.1 = p.2.2.2.2) := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2.1) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.2.2.2) := by fun_prop
  filter_upwards [h1.continuousAt.eventually (S.eventually_cases_under hε hδ hδε x h₀),
    h2.continuousAt.eventually (S.eventually_cases_under hε hδ hδε x h₀),
    (continuous_fst.abs.continuousAt (x := ((v₀, 0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ × ℝ)))
      |>.eventually_lt_const (show |v₀| < 5 / 4 by linarith)] with ⟨v, u, u', η, η'⟩ e1 e2 hv hm
  simp only at e1 e2 hv hm ⊢
  set a := frameA δ (1 / (8 * ((P : ℝ) + 1))) v
  have hc : 1 - slant v ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨g0, g1⟩ := ramp_mem (3 - 4 * |v|)
    exact ⟨sub_nonneg.2 g1, sub_le_self _ g0⟩
  have hband : ∀ τ, a * bandDrop δ (1 - slant v) v τ - 2 * v * -(τ * v) =
      a * bandDrop δ (1 - slant v) v τ + 2 * v ^ 2 * τ := fun τ => by ring
  refine ⟨?_, fun hm' heq => ?_⟩
  · rcases e1 hm with ⟨τ, hτ, -, rfl, rfl⟩ | ⟨hs, hs1, hs2, rfl, hη⟩
    · rw [hband]
      rcases hτ.1.eq_or_lt with rfl | h
      · simp
      · have := level_lt hP hδ hδ1 hv.le le_rfl h hτ.2
        rw [bandDrop_zero, mul_zero, mul_zero, add_zero] at this
        exact this.le
    · exact (wall_level hP hδ hδ1 hs hs1 hs2 hη).1
  · rcases e1 hm with ⟨τ, hτ, hle, rfl, rfl⟩ | ⟨hs, hs1, hs2, rfl, hη⟩ <;>
      rcases e2 hm' with ⟨τ', hτ', hle', rfl, rfl⟩ | ⟨hs', hs1', hs2', rfl, hη'⟩
    · rw [hband, hband] at heq
      rcases lt_trichotomy τ τ' with h | rfl | h
      · exact absurd heq (level_lt hP hδ hδ1 hv.le hτ.1 h hτ'.2).ne
      · exact ⟨rfl, rfl⟩
      · exact absurd heq (level_lt hP hδ hδ1 hv.le hτ'.1 h hτ.2).ne'
    · rw [hband] at heq
      exact (wall_level hP hδ hδ1 hs' hs1' hs2' hη').2 τ hτ.1 hle heq.symm
    · rw [hband] at heq
      obtain ⟨g1, g2⟩ := (wall_level hP hδ hδ1 hs hs1 hs2 hη).2 τ' hτ'.1 hle' heq
      exact ⟨g1.symm, g2.symm⟩
    · have ha : a < 0 := frameA_neg (by positivity) (by
        have := abs_mul v₀ v
        rw [hs, one_mul, abs_of_pos (show 0 < v₀ * v by linarith)] at this
        linarith)
      exact ⟨rfl, mul_left_cancel₀ ha.ne (by linarith)⟩

/-- Near the undercrossing arc each small non-negative level is taken near the arc. -/
theorem eventually_exists_wall_under (hP : LipschitzWith P profile) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (x : D.crossings) {v₀ : ℝ} (h₀ : |v₀| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 ((v₀, 0) : ℝ × ℝ), 0 ≤ p.2 → ∃ u η, |u| ≤ ρ ∧ |η| ≤ ρ ∧
      lift (X.box x (u, p.1 + slant p.1 * u)) (-(δ * profile p.1) + η) ∈ S.canSurface δ hε ∧
        frameA δ (1 / (8 * (P + 1))) p.1 * η - 2 * p.1 * u = p.2 := by
  have hpc := contDiff_profile.continuous
  have hsc : Continuous slant := by unfold slant ramp; fun_prop
  set a := frameA δ (1 / (8 * ((P : ℝ) + 1))) with hadef
  have hac : Continuous a := by rw [hadef]; unfold frameA slant fade ramp; fun_prop
  have hc : ∀ v, 1 - slant v ∈ Icc (0 : ℝ) 1 := fun v => by
    obtain ⟨g0, g1⟩ := ramp_mem (3 - 4 * |v|)
    exact ⟨sub_nonneg.2 g1, sub_le_self _ g0⟩
  -- the shares up to a small bound give all levels up to the level there
  have hivt : ∀ v ℓ T, |v| ≤ 5 / 4 → 0 ≤ ℓ → T ∈ Icc (0 : ℝ) (1 / 4) →
      (2 * (P : ℝ) + 3) * T ≤ ρ → |v| * (1 + (1 - slant v) * T) ≤ 1 →
      ℓ ≤ a v * bandDrop δ (1 - slant v) v T + 2 * v ^ 2 * T →
      ∃ u η, |u| ≤ ρ ∧ |η| ≤ ρ ∧
        lift (X.box x (u, v + slant v * u)) (-(δ * profile v) + η) ∈ S.canSurface δ hε ∧
          a v * η - 2 * v * u = ℓ := by
    intro v ℓ T hv hℓ hT hTρ hle hlT
    have hcont : ContinuousOn
        (fun τ => a v * bandDrop δ (1 - slant v) v τ + 2 * v ^ 2 * τ) (Icc 0 T) := by
      refine (ContinuousOn.const_smul (M := ℝ) (fun τ hτ => ?_) (a v)).add (by fun_prop)
      exact (ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => bandDrop δ p.1 p.2.1 p.2.2)
        (f := fun τ : ℝ => (1 - slant v, v, τ)) (continuousAt_bandDrop (by
          simp only; nlinarith [(hc v).1, hτ.1])) (by fun_prop)).continuousWithinAt
    obtain ⟨τ, hτ, hτℓ⟩ := intermediate_value_Icc hT.1 hcont
      (show ℓ ∈ Icc _ _ from ⟨by simp only [bandDrop_zero]; linarith, hlT⟩)
    simp only at hτℓ
    have hτ4 : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, hτ.2.trans hT.2⟩
    refine ⟨-(τ * v), bandDrop δ (1 - slant v) v τ, ?_, ?_, (S.mem_canSurface_iff hε).2
      (Or.inr (Or.inr ⟨x, ?_⟩)), by linear_combination hτℓ⟩
    · rw [abs_neg, abs_mul, abs_of_nonneg hτ.1]
      nlinarith [hτ.1, hτ.2, P.2, abs_nonneg v]
    · rw [abs_of_nonneg (bandDrop_nonneg hδ (hc v) hτ4)]
      have := bandDrop_sub_le hP hδ1 (hc v) (show |v| ≤ 2 by linarith) le_rfl hτ.1 hτ4.2
      rw [bandDrop_zero, sub_zero, sub_zero] at this
      nlinarith [hτ.1, hτ.2, P.2]
    · rw [mul_neg, ← sub_eq_add_neg]
      refine X.band_under_mem x ?_ ⟨hτ.1, hτ4.2.trans (by norm_num)⟩ ?_
      · exact ⟨by linarith [(hc v).2], by linarith [(hc v).1]⟩
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)) hle
        nlinarith [(hc v).1, hτ.2]
  rcases h₀.lt_or_eq with h | h
  · set T := min (min (1 / 4) ((1 - |v₀|) / 2)) (ρ / (2 * P + 3)) with hT
    have hT0 : 0 < T := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
    have hT4 : T ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hT1 : T ≤ (1 - |v₀|) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hTρ : (2 * (P : ℝ) + 3) * T ≤ ρ := by
      have := min_le_right (min (1 / 4) ((1 - |v₀|) / 2)) (ρ / (2 * P + 3))
      rw [← hT, le_div_iff₀ (by positivity)] at this
      linarith
    have hpos : 0 < a v₀ * bandDrop δ (1 - slant v₀) v₀ T + 2 * v₀ ^ 2 * T := by
      have := level_lt hP hδ hδ1 (show |v₀| ≤ 5 / 4 by linarith) le_rfl hT0 hT4
      rwa [bandDrop_zero, mul_zero, mul_zero, add_zero] at this
    have hd : ContinuousAt (fun p : ℝ × ℝ => bandDrop δ (1 - slant p.1) p.1 T) (v₀, 0) :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => bandDrop δ p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ℝ => (1 - slant p.1, p.1, T))
        (continuousAt_bandDrop (by simp only; nlinarith [(hc v₀).1])) (by fun_prop)
    have hl : ContinuousAt
        (fun p : ℝ × ℝ => a p.1 * bandDrop δ (1 - slant p.1) p.1 T + 2 * p.1 ^ 2 * T) (v₀, 0) :=
      ((hac.comp continuous_fst).continuousAt.mul hd).add (by fun_prop)
    filter_upwards [continuous_snd.continuousAt.eventually_lt hl (by simpa using hpos),
      ((show Continuous fun p : ℝ × ℝ => |p.1| * (1 + (1 - slant p.1) * T) by
        fun_prop).continuousAt (x := ((v₀, 0) : ℝ × ℝ))).eventually_lt_const
        (show |(v₀, (0 : ℝ)).1| * (1 + (1 - slant v₀) * T) < 1 by
          simp only; nlinarith [abs_nonneg v₀, (hc v₀).1, (hc v₀).2,
            mul_le_of_le_one_left hT0.le (hc v₀).2]),
      (continuous_fst.abs.continuousAt (x := ((v₀, 0) : ℝ × ℝ))).eventually_lt_const
        (show |v₀| < 5 / 4 by linarith)] with ⟨v, ℓ⟩ hl' hle hv hℓ
    exact hivt v ℓ T hv.le hℓ ⟨hT0.le, hT4⟩ hTρ hle.le hl'.le
  · have hs : v₀ = 1 ∨ v₀ = -1 := (abs_eq zero_le_one).1 h
    have hsq : v₀ * v₀ = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
    obtain ⟨j, σ, κ, -, -, -, hside, -⟩ :=
      S.exists_axisSide x (s := v₀) (v₀ := v₀) hs hsq.ge (by linarith)
    have hgc := (lipschitzWith_cornerGraph hs).continuous
    have hg0 : cornerGraph v₀ v₀ = 0 := cornerGraph_eq_zero hsq.ge
    have ha0 : a v₀ ≠ 0 := (frameA_neg (by positivity) (by linarith)).ne
    have hdiv : ContinuousAt
        (fun p : ℝ × ℝ => (p.2 + 2 * p.1 * cornerGraph v₀ p.1) / a p.1) (v₀, 0) :=
      ((continuous_snd.add (((continuous_const.mul continuous_fst)).mul
        (hgc.comp continuous_fst))).continuousAt).div (hac.comp continuous_fst).continuousAt ha0
    have hev : ∀ᶠ p in 𝓝 ((v₀, 0) : ℝ × ℝ),
        (4 / 5 < v₀ * p.1 ∧ v₀ * p.1 < 5 / 4 ∧ (2 * (P : ℝ) + 3) * |(|p.1|⁻¹ - 1)| < ρ) ∧
        |cornerGraph v₀ p.1| < ρ ∧ |(p.2 + 2 * p.1 * cornerGraph v₀ p.1) / a p.1| < min ρ ε ∧
        δ * profile p.1 < ε := by
      refine ((Continuous.continuousAt (by fun_prop)).eventually_const_lt (by simp [hsq]; norm_num)
        |>.and ((Continuous.continuousAt (by fun_prop)).eventually_lt_const
          (by simp [hsq]; norm_num) |>.and ((continuousAt_const.mul
            (((continuous_abs.comp continuous_fst).continuousAt.inv₀ (by simp [h])).sub
              continuousAt_const).abs).eventually_lt_const (by simp [h, hρ])))).and
        (((hgc.comp continuous_fst).abs.continuousAt.eventually_lt_const (by simp [hg0, hρ])).and
        ((hdiv.abs.eventually_lt_const (by simp [hg0, hρ, hε])).and
        ((Continuous.continuousAt (by fun_prop)).eventually_lt_const
          (by simp [profile_eq_zero h.ge, hε]))))
    filter_upwards [hev, (continuous_fst.tendsto' ((v₀, 0) : ℝ × ℝ) v₀ rfl).eventually
      (((continuous_id.prodMk hgc).tendsto' v₀ (v₀, 0) (by simp [hg0])).eventually hside)]
      with ⟨v, ℓ⟩ ⟨⟨hv1, hv2, hT⟩, hg, hη, hpv⟩ hwall hℓ
    simp only [id_eq] at hv1 hv2 hT hg hη hpv hwall ⊢
    have habs : v₀ * v = |v| := by
      rw [← abs_of_pos (show 0 < v₀ * v by linarith), abs_mul, h, one_mul]
    rw [habs] at hv1 hv2
    have hsl : slant v = 0 := slant_eq_zero (by linarith)
    have ha : a v < 0 := frameA_neg (by positivity) (by linarith)
    by_cases hcase : |v| ≤ 1 ∧ ℓ ≤ a v * (δ * profile v) + 2 * v ^ 2 * (|v|⁻¹ - 1)
    · have hT0 : 0 ≤ |v|⁻¹ - 1 := by
        rw [sub_nonneg, one_le_inv₀ (by linarith)]; exact hcase.1
      rw [abs_of_nonneg hT0] at hT
      refine hivt v ℓ _ hv2.le hℓ ⟨hT0, ?_⟩ hT.le ?_ ?_
      · rw [sub_le_iff_le_add, inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
      · rw [hsl, sub_zero, one_mul, add_sub_cancel, mul_inv_cancel₀ (by linarith)]
      · rw [bandDrop_of_end (by rw [hsl]; norm_num) hT0 (by
          rw [hsl, sub_zero, one_mul, add_sub_cancel, mul_inv_cancel₀ (by linarith)])]
        exact hcase.2
    · set η := (ℓ + 2 * v * cornerGraph v₀ v) / a v with hηdef
      have hlev : a v * η = ℓ + 2 * v * cornerGraph v₀ v := mul_div_cancel₀ _ ha.ne
      have hle : η ≤ δ * profile v := by
        refine le_of_not_gt fun hlt => ?_
        have h' := mul_lt_mul_of_neg_left hlt ha
        rcases le_or_gt |v| 1 with h1 | h1
        · refine hcase ⟨h1, ?_⟩
          rw [hlev, cornerGraph_eq_share habs (by linarith) h1] at h'
          linarith
        · rw [hlev, cornerGraph_eq_zero (habs ▸ h1.le), profile_eq_zero h1.le] at h'
          linarith
      refine ⟨cornerGraph v₀ v, η, hg.le, hη.le.trans (min_le_left _ _), ?_, by linarith⟩
      rw [hsl, zero_mul, add_zero, S.mem_canSurface_iff hε]
      refine Or.inl ⟨S.circle_subset j (hwall.2.2 trivial), ?_, by linarith⟩
      obtain ⟨g1, g2⟩ := abs_lt.1 (hη.trans_le (min_le_right _ _))
      linarith

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface

end
