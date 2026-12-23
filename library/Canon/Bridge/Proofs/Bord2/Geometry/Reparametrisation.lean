/-
Reparametrisations of the line used to compactify Moore bordisms.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Reparametrisations of the line for compactified Moore bordisms

A Moore bordism is compactified by carrying the time axis onto `(0, 1)` with the sigmoid.  On any
bounded interval of times this is the restriction of a diffeomorphism of the whole line which
differs from the identity by a bounded amount, a *normaliser*; so all constructions can be made
with diffeomorphisms of the line and of the plane.

Composites and gluings of compactified bordisms use *seams*: increasing maps of the line which are
the identity on one side and which carry an end of `[0, 1]` to the image of a finite time `L`, in
such a way that two collars of profile `t / (1 + 2 t)` meet in a linear bicollar, and *shifts*,
which translate a half line of times and fix the late times.

## Main definitions

* `Bridge.Bord2.IsNormaliser r E`: `E` extends the sigmoid on `[-r, r]`.

## Main results

* `Bridge.Bord2.exists_isNormaliser`, `exists_seamGerm`, `exists_seam`, `exists_shift`.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Bridge.Bord2

open MonotoneInterpolation BordismB

/-- A continuous function which differs from the identity by constants outside a bounded interval
differs from it by a bounded amount. -/
theorem exists_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ}
    (ha : ∀ t, t ≤ a → f t = t + c) (hb : ∀ t, b ≤ t → f t = t + d) :
    ∃ C, ∀ t, |f t - t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => f t - t) (hf.sub continuous_id).continuousOn
  refine ⟨max C (max |c| |d|), fun t => ?_⟩
  rcases le_or_gt t a with h | h
  · rw [ha t h, add_sub_cancel_left]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rcases le_or_gt b t with h' | h'
  · rw [hb t h', add_sub_cancel_left]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (hC t ⟨h.le, h'.le⟩).trans (le_max_left _ _)

/-- A continuous function at bounded distance from the identity is onto. -/
theorem surjective_of_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ t, |f t - t| ≤ C) : Function.Surjective f :=
  hf.surjective
    (tendsto_atTop_mono (fun t => show t - C ≤ f t by linarith [(abs_le.1 (hC t)).1])
      (tendsto_atTop_add_const_right _ (-C) tendsto_id))
    (tendsto_atBot_mono (fun t => show f t ≤ t + C by linarith [(abs_le.1 (hC t)).2])
      (tendsto_atBot_add_const_right _ C tendsto_id))

/-- The sigmoid is smooth. -/
theorem contDiff_sigmoid_infty : ContDiff ℝ ∞ sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- The sigmoid has positive derivative. -/
theorem deriv_sigmoid_pos (t : ℝ) : 0 < deriv sigmoid t := by
  rw [deriv_sigmoid]
  exact mul_pos (sigmoid_pos t) (sub_pos.2 (sigmoid_lt_one t))

/-- The sigmoid is nowhere steeper than the identity. -/
theorem sigmoid_sub_le {s t : ℝ} (h : s ≤ t) : sigmoid t - sigmoid s ≤ t - s := by
  have hmono : Monotone fun x => x - sigmoid x :=
    monotone_of_deriv_nonneg (differentiable_id.sub differentiable_sigmoid) fun x => by
      have : HasDerivAt (fun y => y - sigmoid y) (1 - sigmoid x * (1 - sigmoid x)) x :=
        (hasDerivAt_id x).sub (hasDerivAt_sigmoid x)
      rw [this.deriv]
      nlinarith [sigmoid_pos x, sigmoid_lt_one x]
  have := hmono h
  simp only at this
  linarith

/-- A diffeomorphism of the line at bounded distance from the identity which is the sigmoid on
`[-r, r]`. -/
structure IsNormaliser (r : ℝ) (E : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ E
  deriv_pos : ∀ t, 0 < deriv E t
  eq_sigmoid : ∀ t ∈ Icc (-r) r, E t = sigmoid t
  exists_bound : ∃ C, ∀ t, |E t - t| ≤ C

namespace IsNormaliser

variable {r : ℝ} {E : ℝ → ℝ} (h : IsNormaliser r E)

include h

/-- A normaliser is one for every smaller bound. -/
theorem mono {r' : ℝ} (hr : r' ≤ r) : IsNormaliser r' E :=
  ⟨h.contDiff, h.deriv_pos,
    fun t ht => h.eq_sigmoid t ⟨by linarith [ht.1], by linarith [ht.2]⟩, h.exists_bound⟩

/-- A normaliser is onto. -/
theorem surjective : Function.Surjective E :=
  let ⟨_, hC⟩ := h.exists_bound
  surjective_of_abs_sub_le h.contDiff.continuous hC

/-- A normaliser is strictly increasing. -/
theorem strictMono : StrictMono E :=
  strictMono_of_deriv_pos h.deriv_pos

/-- A normaliser as a homeomorphism of the line. -/
def homeo : ℝ ≃ₜ ℝ :=
  homeomorph E h.deriv_pos h.surjective

/-- The homeomorphism of a normaliser is the normaliser. -/
@[simp]
theorem homeo_apply (t : ℝ) : h.homeo t = E t := rfl

/-- The homeomorphism of a normaliser is smooth. -/
theorem contDiff_homeo : ContDiff ℝ ∞ h.homeo :=
  h.contDiff

/-- The inverse of the homeomorphism of a normaliser is smooth. -/
theorem contDiff_homeo_symm : ContDiff ℝ ∞ h.homeo.symm :=
  contDiff_homeomorph_symm h.contDiff h.deriv_pos h.surjective

end IsNormaliser

/-- Normalisers exist for every bound. -/
theorem exists_isNormaliser (r : ℝ) : ∃ E, IsNormaliser r E := by
  set R := max r 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hline : ∀ (c t : ℝ), 0 < deriv (fun t => t + c) t := fun c t => by simp
  obtain ⟨ψ, hψ, hψd, hψ₀, hψ₁⟩ := exists_contDiff_deriv_pos_of_le
    (a := -R - 2) (b := -R - 1) (by linarith) (f₀ := fun t => t + -1) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (contDiff_id.add contDiff_const).contDiffOn
    contDiff_sigmoid_infty.contDiffOn (fun t _ => hline _ t) (fun t _ => deriv_sigmoid_pos t)
    fun t ht => by linarith [sigmoid_pos t, ht.2]
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := exists_contDiff_deriv_pos_of_le
    (a := R + 1) (b := R + 2) (by linarith) (f₁ := fun t => t + 1) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hψ.contDiffOn
    (contDiff_id.add contDiff_const).contDiffOn (fun t _ => hψd t) (fun t _ => hline _ t)
    fun t ht => by rw [hψ₁ t (by linarith [ht.1])]; linarith [sigmoid_lt_one t, ht.1]
  refine ⟨φ, hφ, hφd, fun t ht => ?_, exists_abs_sub_le hφ.continuous (a := -R - 2) (c := -1)
    (fun t ht => ?_) hφ₁⟩
  · have := le_max_left r 0
    rw [hφ₀ t (by linarith [ht.2]), hψ₁ t (by linarith [ht.1])]
  · rw [hφ₀ t (by linarith), hψ₀ t ht]

/-- A diffeomorphism of the line at bounded distance from the identity which undoes the profile
of collars near `0`. -/
theorem exists_seamGerm : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
    (∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), g t = collarProfileInv t) ∧ g 0 = 0 ∧
      ∃ C, ∀ t, |g t - t| ≤ C := by
  have hline : ∀ (c t : ℝ), 0 < deriv (fun t => t + c) t := fun c t => by simp
  obtain ⟨ψ, hψ, hψd, hψ₀, hψ₁⟩ := exists_contDiff_deriv_pos_of_le
    (a := 1 / 8) (b := 1 / 6) (by norm_num) (f₁ := fun t => t + 2) isOpen_Iio isOpen_univ
    (Iic_subset_Iio.2 (show (1 / 6 : ℝ) < 1 / 2 by norm_num)) (subset_univ _)
    contDiffOn_collarProfileInv
    (contDiff_id.add contDiff_const).contDiffOn (fun t ht => deriv_collarProfileInv_pos ht)
    (fun t _ => hline _ t) fun t ht => by
      rw [collarProfileInv, div_le_iff₀ (by linarith [ht.2])]
      nlinarith [ht.1, ht.2]
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := exists_contDiff_deriv_pos_of_le
    (a := -(1 / 4)) (b := -(1 / 8)) (by norm_num) (f₀ := fun t => t + -1) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (contDiff_id.add contDiff_const).contDiffOn
    hψ.contDiffOn (fun t _ => hline _ t) (fun t _ => hψd t) fun t ht => by
      rw [hψ₀ t (by linarith [ht.2]), collarProfileInv, le_div_iff₀ (by linarith [ht.2])]
      nlinarith [ht.1, ht.2]
  have heq : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), φ t = collarProfileInv t := fun t ht => by
    rw [hφ₁ t ht.1, hψ₀ t ht.2]
  refine ⟨φ, hφ, hφd, heq, ?_, exists_abs_sub_le hφ.continuous (b := 1 / 6) (d := 2) hφ₀
    fun t ht => ?_⟩
  · rw [heq 0 ⟨by norm_num, by norm_num⟩, collarProfileInv]
    simp
  · rw [hφ₁ t (by linarith), hψ₁ t ht]

/-- The derivative of a mixture of two functions by a switch is positive when both derivatives
are and the first function is below the second where the switch moves. -/
theorem deriv_switch_mix_pos {f g : ℝ → ℝ} {a b t f' g' : ℝ} (hab : a < b)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hf' : 0 < f') (hg' : 0 < g')
    (hle : t ∈ Icc a b → f t ≤ g t) :
    0 < deriv (fun x => (1 - switch a b x) * f x + switch a b x * g x) t := by
  have hs : HasDerivAt (switch a b) (deriv (switch a b) t) t :=
    hasDerivAt_of_contDiff (contDiff_switch a b) t
  rw [((((hasDerivAt_const t (1 : ℝ)).fun_sub hs).fun_mul hf).fun_add (hs.fun_mul hg)).deriv]
  have h0 := switch_nonneg a b t
  have h1 := switch_le_one a b t
  have hkey : 0 ≤ deriv (switch a b) t * (g t - f t) := by
    by_cases ht : t ∈ Icc a b
    · exact mul_nonneg (deriv_switch_nonneg hab t) (sub_nonneg.2 (hle ht))
    · have : deriv (switch a b) t = 0 := by
        rcases not_and_or.1 ht with h | h
        · have he : switch a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [gt_mem_nhds (not_le.1 h)] with x hx using switch_of_le hab hx.le
          rw [he.deriv_eq, deriv_const]
        · have he : switch a b =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds (not_le.1 h)] with x hx using switch_of_ge hab hx.le
          rw [he.deriv_eq, deriv_const]
      simp [this]
  rcases le_or_gt (switch a b t) (1 / 2) with hh | hh
  · nlinarith [mul_pos (show (0 : ℝ) < 1 - switch a b t by linarith) hf', mul_nonneg h0 hg'.le]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - switch a b t by linarith) hf'.le,
      mul_pos (show (0 : ℝ) < switch a b t by linarith) hg']

/-- A smooth family of seams.  For every time `L` with `|L| ≤ D` the map `α (L, ·)` is increasing,
at bounded distance from the identity, the identity up to the image of `L - η`, and near `1` it is
`x ↦ E (L - g (1 - x))`, which carries `1` to the image of `L`. -/
theorem exists_seam {E g : ℝ → ℝ} {r D η : ℝ} (hE : IsNormaliser r E) (hr : |D| + 1 ≤ r)
    (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t) (hg0 : g 0 = 0)
    (hgC : ∃ C, ∀ t, |g t - t| ≤ C) (hη : 0 < η) :
    ∃ (α : ℝ × ℝ → ℝ) (ρ C : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ α ∧ ∀ L, |L| ≤ D →
      (∀ x, 0 < deriv (fun y => α (L, y)) x) ∧ (∀ x, |α (L, x) - x| ≤ C) ∧
      (∀ x, x ≤ sigmoid (L - η) → α (L, x) = x) ∧
      ∀ x, 1 - ρ ≤ x → α (L, x) = E (L - g (1 - x)) := by
  rcases lt_or_ge D 0 with hD | hD
  · exact ⟨fun p => p.2, 1, 0, one_pos, contDiff_snd,
      fun L hL => absurd (lt_of_le_of_lt hL hD) (not_lt.2 (abs_nonneg L))⟩
  rw [abs_of_nonneg hD] at hr
  -- the gap between the images of `L - η` and `L` is bounded below
  obtain ⟨L₀, hL₀, hmin⟩ := (isCompact_Icc (a := -D) (b := D)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) (f := fun L => sigmoid L - sigmoid (L - η))
    (contDiff_sigmoid_infty.continuous.sub (contDiff_sigmoid_infty.continuous.comp
      (continuous_id.sub continuous_const))).continuousOn
  set γ := sigmoid L₀ - sigmoid (L₀ - η)
  have hγ : 0 < γ := sub_pos.2 (sigmoid_strictMono (by linarith))
  have hgap : ∀ L, |L| ≤ D → γ ≤ sigmoid L - sigmoid (L - η) := fun L hL => hmin (abs_le.1 hL)
  -- the width of the part near `1`
  have hgmono : StrictMono g := strictMono_of_deriv_pos hgd
  obtain ⟨ρ, hρ, hρ1, hρg⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ 1 - sigmoid D ∧
      g (2 * ρ) ≤ min (γ / 3) 1 := by
    have hs : (0 : ℝ) < 1 - sigmoid D := sub_pos.2 (sigmoid_lt_one D)
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), g (2 * x) < min (γ / 3) 1 :=
      (hg.continuous.comp (continuous_const.mul continuous_id)).continuousAt.eventually_lt
        continuousAt_const (by simp [hg0, hγ])
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * x < 1 - sigmoid D :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hs)
    obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    exact ⟨x, hx, hx2.le, hx1.le⟩
  have ha1 : ∀ L : ℝ, 0 < 1 - sigmoid (L - η) := fun L => sub_pos.2 (sigmoid_lt_one _)
  set slope : ℝ → ℝ :=
    fun L => (sigmoid L - sigmoid (L - η) - 2 * γ / 3) / (1 - sigmoid (L - η))
  set mid : ℝ × ℝ → ℝ :=
    fun p => sigmoid (p.1 - η) + γ / 3 + slope p.1 * (p.2 - sigmoid (p.1 - η))
  set χ₀ : ℝ × ℝ → ℝ := fun p => switch 0 (γ / 8) (p.2 - sigmoid (p.1 - η))
  set χ₁ : ℝ → ℝ := switch (1 - 2 * ρ) (1 - ρ)
  set inner : ℝ × ℝ → ℝ := fun p => (1 - χ₀ p) * p.2 + χ₀ p * mid p
  set α : ℝ × ℝ → ℝ := fun p => (1 - χ₁ p.2) * inner p + χ₁ p.2 * E (p.1 - g (1 - p.2))
  have hsig : ContDiff ℝ ∞ fun p : ℝ × ℝ => sigmoid (p.1 - η) :=
    contDiff_sigmoid_infty.comp (contDiff_fst.sub contDiff_const)
  have hmid : ContDiff ℝ ∞ mid :=
    (hsig.add contDiff_const).add
      ((((contDiff_sigmoid_infty.comp contDiff_fst).sub hsig).sub contDiff_const |>.div
        (contDiff_const.sub hsig) fun p => (ha1 p.1).ne').mul (contDiff_snd.sub hsig))
  have hχ₀ : ContDiff ℝ ∞ χ₀ := (contDiff_switch _ _).comp (contDiff_snd.sub hsig)
  have hχ₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ₁ p.2 := (contDiff_switch _ _).comp contDiff_snd
  have hinner : ContDiff ℝ ∞ inner :=
    ((contDiff_const.sub hχ₀).mul contDiff_snd).add (hχ₀.mul hmid)
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => E (p.1 - g (1 - p.2)) :=
    hE.contDiff.comp (contDiff_fst.sub (hg.comp (contDiff_const.sub contDiff_snd)))
  have hα : ContDiff ℝ ∞ α := ((contDiff_const.sub hχ₁).mul hinner).add (hχ₁.mul hG)
  have hρ' : 1 - 2 * ρ < 1 - ρ := by linarith
  have hγ8 : (0 : ℝ) < γ / 8 := by positivity
  have hstart : ∀ L, |L| ≤ D → ∀ x, x ≤ sigmoid (L - η) → α (L, x) = x := fun L hL x hx => by
    have h1 : x ≤ 1 - 2 * ρ := by
      linarith [sigmoid_le (show L - η ≤ D by linarith [(abs_le.1 hL).2])]
    simp [α, inner, χ₀, χ₁, switch_of_le hρ' h1, switch_of_le hγ8 (sub_nonpos.2 hx)]
  have hend : ∀ L, ∀ x, 1 - ρ ≤ x → α (L, x) = E (L - g (1 - x)) := fun L x hx => by
    simp [α, χ₁, switch_of_ge hρ' hx]
  -- a common bound on the distance from the identity
  obtain ⟨C₁, hC₁⟩ := hE.exists_bound
  obtain ⟨C₂, hC₂⟩ := hgC
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -D) (b := D)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun p => α p - p.2) (hα.continuous.sub continuous_snd).continuousOn
  refine ⟨α, ρ, max C (C₁ + C₂ + |D| + 1), hρ, hα, fun L hL =>
    ⟨fun x => ?_, fun x => ?_, hstart L hL, hend L⟩⟩
  · -- the derivative is positive
    have hslope : 0 < slope L := div_pos (by linarith [hgap L hL]) (ha1 L)
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hm : ∀ y, HasDerivAt (fun y => mid (L, y)) (slope L) y := fun y => by
      simpa [mid] using (((hasDerivAt_id y).sub_const (sigmoid (L - η))).const_mul
        (slope L)).const_add (sigmoid (L - η) + γ / 3)
    have hswitch : ∀ y, switch (sigmoid (L - η)) (sigmoid (L - η) + γ / 8) y = χ₀ (L, y) :=
      fun y => by simp [χ₀, switch]
    have hin : ∀ y, HasDerivAt (fun z => inner (L, z)) (deriv (fun z => inner (L, z)) y) y :=
      fun y => ((hinner.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) y).hasDerivAt
    have hinpos : 0 < deriv (fun z => inner (L, z)) x := by
      have := deriv_switch_mix_pos (lt_add_of_pos_right (sigmoid (L - η)) hγ8) hid (hm x) one_pos
        hslope fun hy => by
          simp only [mid]
          nlinarith [hy.1, hy.2]
      simpa [inner, hswitch] using this
    have hgd' : HasDerivAt (fun y => E (L - g (1 - y)))
        (deriv E (L - g (1 - x)) * (deriv g (1 - x))) x := by
      refine ((hasDerivAt_of_contDiff hE.contDiff (L - g (1 - x))).comp x
        (((hasDerivAt_of_contDiff hg (1 - x)).comp x
          ((hasDerivAt_id x).const_sub 1)).const_sub L)).congr_deriv ?_
      ring
    refine deriv_switch_mix_pos hρ' (hin x) hgd' hinpos (mul_pos (hE.deriv_pos _) (hgd _))
      fun hy => ?_
    -- the middle part lies below the end
    obtain ⟨hy₁, hy₂⟩ := hy
    have hc : sigmoid L ≤ sigmoid D := sigmoid_le (abs_le.1 hL).2
    have h8 : sigmoid (L - η) + γ / 8 ≤ x := by linarith [hgap L hL]
    have hinnereq : inner (L, x) = mid (L, x) := by
      simp [inner, χ₀, switch_of_ge hγ8 (show γ / 8 ≤ x - sigmoid (L - η) by linarith)]
    have hmidle : mid (L, x) ≤ sigmoid L - γ / 3 := by
      simp only [mid, slope]
      have hx1 : x - sigmoid (L - η) ≤ 1 - sigmoid (L - η) := by linarith
      calc sigmoid (L - η) + γ / 3 + (sigmoid L - sigmoid (L - η) - 2 * γ / 3) /
            (1 - sigmoid (L - η)) * (x - sigmoid (L - η))
          ≤ sigmoid (L - η) + γ / 3 + (sigmoid L - sigmoid (L - η) - 2 * γ / 3) /
            (1 - sigmoid (L - η)) * (1 - sigmoid (L - η)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hx1
              (div_nonneg (by linarith [hgap L hL]) (ha1 L).le)) _
        _ = sigmoid L - γ / 3 := by
            rw [div_mul_cancel₀ _ (ha1 L).ne']
            ring
    have hy0 : 0 ≤ g (1 - x) := by
      rw [← hg0]
      exact hgmono.monotone (by linarith)
    have hy3 : g (1 - x) ≤ min (γ / 3) 1 :=
      (hgmono.monotone (show 1 - x ≤ 2 * ρ by linarith)).trans hρg
    have hEeq : E (L - g (1 - x)) = sigmoid (L - g (1 - x)) :=
      hE.eq_sigmoid _ ⟨by linarith [(abs_le.1 hL).1, hy3.trans (min_le_right _ _)],
        by linarith [(abs_le.1 hL).2]⟩
    rw [hinnereq, hEeq]
    linarith [sigmoid_sub_le (show L - g (1 - x) ≤ L by linarith),
      hy3.trans (min_le_left _ _)]
  · -- the distance from the identity
    rcases le_or_gt x (sigmoid (L - η)) with h | h
    · rw [hstart L hL x h, sub_self, abs_zero]
      refine le_trans ?_ (le_max_right _ _)
      linarith [(abs_nonneg (E 0 - 0)).trans (hC₁ 0), (abs_nonneg (g 0 - 0)).trans (hC₂ 0),
        abs_nonneg D]
    rcases le_or_gt x 1 with h' | h'
    · exact (hC (L, x) ⟨abs_le.1 hL, (sigmoid_pos _).le.trans h.le, h'⟩).trans (le_max_left _ _)
    · rw [hend L x (by linarith)]
      refine le_trans ?_ (le_max_right _ _)
      have e1 := abs_le.1 (hC₁ (L - g (1 - x)))
      have e2 := abs_le.1 (hC₂ (1 - x))
      rw [abs_le, abs_of_nonneg hD]
      have e3 := abs_le.1 hL
      constructor <;> linarith

/-- A smooth family of shifts.  For every `L` with `|L| ≤ D` the map `P (L, ·)` is increasing, the
translation by `L` of the times up to `R` and the identity of the late times. -/
theorem exists_shift (D R : ℝ) :
    ∃ (P : ℝ × ℝ → ℝ) (R' : ℝ), R < R' ∧ ContDiff ℝ ∞ P ∧ ∀ L, |L| ≤ D →
      (∀ t, 0 < deriv (fun s => P (L, s)) t) ∧ (∀ t, |P (L, t) - t| ≤ D) ∧
      (∀ t, t ≤ R → P (L, t) = t + L) ∧ ∀ t, R' ≤ t → P (L, t) = t := by
  set w := 4 * (|D| + 1)
  have hw : 0 < w := by positivity
  refine ⟨fun p => p.2 + p.1 * (1 - switch R (R + w) p.2), R + w, by linarith,
    contDiff_snd.add (contDiff_fst.mul
      (contDiff_const.sub ((contDiff_switch _ _).comp contDiff_snd))),
    fun L hL => ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · have hsw : HasDerivAt (switch R (R + w))
        (deriv smoothTransition ((t - R) / (R + w - R)) * (1 / (R + w - R))) t :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const R).div_const (R + w - R))
    have hP : HasDerivAt (fun s => s + L * (1 - switch R (R + w) s))
        (1 + L * (0 - deriv smoothTransition ((t - R) / (R + w - R)) * (1 / (R + w - R)))) t :=
      (hasDerivAt_id t).add (((hasDerivAt_const t (1 : ℝ)).sub hsw).const_mul L)
    rw [hP.deriv, add_sub_cancel_left]
    set d := deriv smoothTransition ((t - R) / w)
    have hd0 : 0 ≤ d := smoothTransition.monotone.deriv_nonneg
    have hd2 : d ≤ 2 := Canon.deriv_smoothTransition_le_two _
    have hq : L * (d * (1 / w)) ≤ 1 / 2 := by
      calc L * (d * (1 / w)) ≤ |L| * (2 * (1 / w)) :=
            mul_le_mul (le_abs_self L) (mul_le_mul_of_nonneg_right hd2 (by positivity))
              (by positivity) (abs_nonneg L)
        _ ≤ (|D| + 1) * (2 * (1 / w)) := mul_le_mul_of_nonneg_right
            (by linarith [le_abs_self D]) (by positivity)
        _ = 1 / 2 := by simp only [w]; field_simp; ring
    linarith
  · rw [add_sub_cancel_left, abs_mul]
    calc |L| * |1 - switch R (R + w) t| ≤ |L| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)
          rw [abs_le]
          constructor <;> linarith [switch_nonneg R (R + w) t, switch_le_one R (R + w) t]
      _ ≤ D := by simpa using hL
  · simp [switch_of_le (show R < R + w by linarith) ht]
  · simp [switch_of_ge (show R < R + w by linarith) ht]

end Bridge.Bord2
