import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Braid.GridProfile

/-!
# The rectilinear closed braid of a word: radii and coordinates

The strand `a` of the rectilinear closed braid of a word `w` (see
`Canon.Lemmas.Braid.GridPosition`) is, at the angle `θ` of the first turn, the point of the
rectangular profile `Braid.GridProfile.profR` at this angle divided by the inverse scale
`Braid.GridPosition.scale w NP a θ` of the strand.  This file defines the radius of the strands
at all angles and computes the coordinates of the strands: on the vertical parts, where the
scale is constant, they are those of the profile; on the jogs the abscissa is the inverse of
the scale, up to the factor `kappa` in the outward steps.

## Main definitions

* `Braid.GridPosition.radius w NP a θ`: the radius of the strand `a` at the angle `θ`.

## Main results

* `Braid.GridPosition.contDiff_radius`, `radius_pos`, `radius_add_two_pi`, `radius_eq`: the
  radius is smooth, positive, turns into the radius of the next strand after a full turn, and
  is given by the profile and the scale on the first turn.
* `Braid.GridPosition.col_of_le`, …, `row_of_ge`: the abscissas and ordinates of the parts in
  terms of the inverse levels.
* `Braid.GridPosition.scale_of_between`, `scale_middle`, `scale_of_succ`: the inverse scale
  between two jogs.
* `Braid.GridPosition.radius_mul_cos`, `radius_mul_sin`: the coordinates of a strand on the first
  turn; `eventually_radius_eq`, `eventually_radius_eq_zero`, `deriv_radius_mul_cos`,
  `deriv_radius_mul_sin`: their derivatives where the scale is locally constant.
* `Braid.GridPosition.radius_mul_cos_P`, …, `deriv_radius_mul_cos_M`: the coordinates and the
  derivative of the abscissa on the right-hand side of the picture, where the jogs take place.
-/

open scoped ContDiff Topology

namespace Braid

namespace GridPosition

variable {n : ℕ}

/-! ### The loop of configurations -/

/-- The coefficient of `cos θ` in the inverse radius of the strand `a` on the first turn. -/
noncomputable def rhoA (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (θ : ℝ) : ℝ :=
  scale w NP a θ * GridProfile.profA (kappa n NP w.length) θ

/-- The coefficient of `sin θ` in the inverse radius of the strand `a` on the first turn. -/
noncomputable def rhoB (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (θ : ℝ) : ℝ :=
  scale w NP a θ * GridProfile.profB (kappa n NP w.length) θ

/-- The radius of the strand `a` of the rectilinear closed braid of the word `w` at the angle
`θ`. -/
noncomputable def radius (w : List (Fin (n - 1) × Bool)) (NP : ℕ) (a : Fin n) (θ : ℝ) : ℝ :=
  (monodromyExtend (strandPerm w) (rhoA w NP) a θ * Real.cos θ +
    monodromyExtend (strandPerm w) (rhoB w NP) a θ * Real.sin θ)⁻¹

section Radius

variable (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- The angle of the slope `4 / 5` is positive. -/
theorem arctan_four_fifths_pos : 0 < Real.arctan (4 / 5) := Real.arctan_pos.2 (by norm_num)

/-- The angle of the slope `4 / 5` is less than `π / 4`. -/
theorem arctan_four_fifths_lt : Real.arctan (4 / 5) < Real.pi / 4 := by
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono (by norm_num)

/-- The angle of the slope `1 / 2` is less than that of the slope `4 / 5`. -/
theorem arctan_half_lt_four_fifths : Real.arctan (1 / 2) < Real.arctan (4 / 5) :=
  Real.arctan_strictMono (by norm_num)

/-- Before the turn the coefficient of `cos θ` is the first inverse level of the strand. -/
theorem rhoA_of_nonpos (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h : θ ≤ 0) :
    rhoA w NP a θ = invLev w NP 0 a := by
  unfold rhoA
  rw [scale_of_le_first w hNP a (h.trans (jlo_pos w (Nat.zero_le _) a).le),
    GridProfile.profA_of_le (kappa_pos _ _ _) (h.trans arctan_four_fifths_pos.le), mul_one]

/-- Before the turn the coefficient of `sin θ` vanishes. -/
theorem rhoB_of_nonpos (a : Fin n) {θ : ℝ} (h : θ ≤ 0) : rhoB w NP a θ = 0 := by
  unfold rhoB
  rw [GridProfile.profB_of_le (kappa_pos _ _ _) (h.trans arctan_four_fifths_pos.le), mul_zero]

/-- After the turn the coefficient of `cos θ` is the first inverse level of the strand that
continues the strand. -/
theorem rhoA_of_ge (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h : 2 * Real.pi ≤ θ) :
    rhoA w NP a θ = invLev w NP 0 (strandPerm w a) := by
  unfold rhoA
  rw [scale_of_ge_last w hNP a ((jhi_lt_two_pi w a).le.trans h),
    GridProfile.profA_of_ge (kappa_pos _ _ _) (by linarith [arctan_four_fifths_pos]),
    ← invLev_last, mul_one_div]

/-- After the turn the coefficient of `sin θ` vanishes. -/
theorem rhoB_of_ge (a : Fin n) {θ : ℝ} (h : 2 * Real.pi ≤ θ) : rhoB w NP a θ = 0 := by
  unfold rhoB
  rw [GridProfile.profB_of_ge (kappa_pos _ _ _) (by linarith [arctan_four_fifths_pos]), mul_zero]

/-- The coefficient of `cos θ` is a smooth function of the angle. -/
theorem contDiff_rhoA (a : Fin n) : ContDiff ℝ ∞ (rhoA w NP a) :=
  (contDiff_scale w NP a).mul (GridProfile.contDiff_profA _)

/-- The coefficient of `sin θ` is a smooth function of the angle. -/
theorem contDiff_rhoB (a : Fin n) : ContDiff ℝ ∞ (rhoB w NP a) :=
  (contDiff_scale w NP a).mul (GridProfile.contDiff_profB _)

/-- The inverse radius at any angle, in terms of the first turn. -/
theorem inv_radius_eq (a : Fin n) (θ : ℝ) :
    monodromyExtend (strandPerm w) (rhoA w NP) a θ * Real.cos θ +
      monodromyExtend (strandPerm w) (rhoB w NP) a θ * Real.sin θ =
    scale w NP ((strandPerm w ^ turns θ) a) (θ - turns θ * (2 * Real.pi)) *
      GridProfile.profR (kappa n NP w.length) (θ - turns θ * (2 * Real.pi)) := by
  unfold monodromyExtend rhoA rhoB GridProfile.profR
  rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  ring

/-- An angle minus its full turns lies in `[0, 2π)`. -/
theorem sub_turns_mem (θ : ℝ) : θ - turns θ * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := (turns_eq_iff (θ := θ) (k := turns θ)).1 rfl
  constructor <;> linarith

/-- The inverse radius of a strand is positive. -/
theorem inv_radius_pos (hNP : NP ≤ w.length) (a : Fin n) (θ : ℝ) :
    0 < monodromyExtend (strandPerm w) (rhoA w NP) a θ * Real.cos θ +
      monodromyExtend (strandPerm w) (rhoB w NP) a θ * Real.sin θ := by
  rw [inv_radius_eq]
  have h := sub_turns_mem θ
  exact mul_pos (scale_pos w hNP _ _)
    (GridProfile.profR_pos (kappa_pos _ _ _) ⟨h.1, h.2.le⟩)

/-- Radii are positive. -/
theorem radius_pos (hNP : NP ≤ w.length) (a : Fin n) (θ : ℝ) : 0 < radius w NP a θ :=
  inv_pos.2 (inv_radius_pos w hNP a θ)

/-- The radius of a strand is a smooth function of the angle. -/
theorem contDiff_radius (hNP : NP ≤ w.length) (a : Fin n) : ContDiff ℝ ∞ (radius w NP a) := by
  have hA : ContDiff ℝ ∞ (monodromyExtend (strandPerm w) (rhoA w NP) a) :=
    contDiff_monodromyExtend (contDiff_rhoA w) (fun b => invLev w NP 0 b)
      (fun b θ hθ => rhoA_of_nonpos w hNP b hθ) (fun b θ hθ => rhoA_of_ge w hNP b hθ) a
  have hB : ContDiff ℝ ∞ (monodromyExtend (strandPerm w) (rhoB w NP) a) :=
    contDiff_monodromyExtend (contDiff_rhoB w) (fun _ => 0)
      (fun b θ hθ => rhoB_of_nonpos w b hθ) (fun b θ hθ => rhoB_of_ge w b hθ) a
  exact ((hA.mul Real.contDiff_cos).add (hB.mul Real.contDiff_sin)).inv
    fun θ => (inv_radius_pos w hNP a θ).ne'

/-- After a full turn the radius of a strand is the radius of the strand that continues it. -/
theorem radius_add_two_pi (a : Fin n) (θ : ℝ) :
    radius w NP a (θ + 2 * Real.pi) = radius w NP (strandPerm w a) θ := by
  unfold radius
  rw [monodromyExtend_add_two_pi, monodromyExtend_add_two_pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- On the first turn the radius of a strand is the inverse of the product of its inverse scale
and the inverse radius of the profile. -/
theorem radius_eq (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    radius w NP a θ =
      (scale w NP a θ * GridProfile.profR (kappa n NP w.length) θ)⁻¹ := by
  unfold radius
  rw [monodromyExtend_of_mem_Icc (fun b => by
      rw [rhoA_of_ge w hNP b le_rfl, rhoA_of_nonpos w hNP _ le_rfl]) a hθ,
    monodromyExtend_of_mem_Icc (fun b => by
      rw [rhoB_of_ge w b le_rfl, rhoB_of_nonpos w _ le_rfl]) a hθ]
  unfold rhoA rhoB GridProfile.profR
  congr 1
  ring

/-- On the first turn the radial order of the strands is the opposite of the order of their
inverse scales. -/
theorem radius_lt_of_scale_lt (hNP : NP ≤ w.length) {a b : Fin n} {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) (h : scale w NP a θ < scale w NP b θ) :
    radius w NP b θ < radius w NP a θ := by
  rw [radius_eq w hNP a hθ, radius_eq w hNP b hθ]
  have hp := GridProfile.profR_pos (kappa_pos n NP w.length) hθ
  exact inv_strictAnti₀ (mul_pos (scale_pos w hNP a θ) hp) (mul_lt_mul_of_pos_right h hp)

end Radius

/-! ### Abscissas and ordinates of the parts -/

section Values

variable (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- The abscissa of the vertical part before the jog of an inward step, or before the top side of
the closing rectangle, is the inverse of the inverse level of the strand in this epoch. -/
theorem col_of_le {u : ℕ} (hu : u ≤ NP) (a : Fin n) :
    col w NP a u = (invLev w NP u a)⁻¹ := by
  unfold col colExp invLev
  rw [if_neg (by omega), if_pos hu, one_mul, zpow_neg]

/-- The abscissa of the left side of the closing rectangle. -/
theorem col_bottom (a : Fin n) : col w NP a (NP + 1) = -(invLev w NP NP a)⁻¹ := by
  unfold col colExp invLev
  rw [if_pos rfl, if_neg (by omega), if_pos rfl, zpow_neg]
  ring

/-- The abscissa of the vertical part before the jog of an outward step. -/
theorem col_of_ge {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    col w NP a (k + 2) = kappa n NP w.length * (invLev w NP k a)⁻¹ := by
  unfold col colExp invLev kappa
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), one_mul, Nat.add_sub_cancel,
    sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]

/-- The abscissa of the first vertical part of the strand that continues the strand `a`. -/
theorem col_zero_strandPerm (a : Fin n) :
    col w NP (strandPerm w a) 0 =
      kappa n NP w.length * (invLev w NP (w.length + 1) a)⁻¹ := by
  rw [col_of_le w (Nat.zero_le _), ← invLev_last w NP a, inv_div, div_eq_mul_inv]

/-- The ordinate of the jog of an inward step. -/
theorem row_of_lt {u : ℕ} (hu : u < NP) (a : Fin n) :
    row w NP a u = (2 : ℝ) ^ rowExp w NP u a := by
  unfold row rowExpOf
  rw [if_pos hu.le, if_pos hu, one_mul]

/-- The ordinate of the top side of the closing rectangle. -/
theorem row_top (a : Fin n) : row w NP a NP = (invLev w NP NP a)⁻¹ := by
  unfold row rowExpOf invLev
  rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, one_mul, zpow_neg]

/-- The ordinate of the bottom side of the closing rectangle. -/
theorem row_bottom (a : Fin n) :
    row w NP a (NP + 1) = -(kappa n NP w.length * (invLev w NP NP a)⁻¹) := by
  unfold row rowExpOf invLev kappa
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, sub_eq_add_neg,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
  ring

/-- The ordinate of the jog of an outward step. -/
theorem row_of_ge {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    row w NP a (k + 2) = -(kappa n NP w.length * (2 : ℝ) ^ rowExp w NP k a) := by
  unfold row rowExpOf kappa
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    Nat.add_sub_cancel, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The slope at the beginning of a jog, divided by the old inverse level, is the ordinate of
the jog. -/
theorem two_zpow_loExp_div (k : ℕ) (a : Fin n) :
    (2 : ℝ) ^ loExp w NP k a / invLev w NP k a = (2 : ℝ) ^ rowExp w NP k a := by
  unfold loExp invLev
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp

/-- The slope at the end of a jog, divided by the new inverse level, is the ordinate of the
jog. -/
theorem two_zpow_hiExp_div (k : ℕ) (a : Fin n) :
    (2 : ℝ) ^ hiExp w NP k a / invLev w NP (k + 1) a = (2 : ℝ) ^ rowExp w NP k a := by
  unfold hiExp invLev
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp

/-- The tangent of `2π - x` is the opposite of the tangent of `x`. -/
theorem tan_two_pi_sub (x : ℝ) : Real.tan (2 * Real.pi - x) = -Real.tan x := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_two_pi_sub,
    Real.cos_two_pi_sub, neg_div]

/-- The slope at the beginning of the jog of an inward step. -/
theorem tan_jlo_of_lt {k : ℕ} (hk : k < NP) (a : Fin n) :
    Real.tan (jlo w NP k a) = (2 : ℝ) ^ loExp w NP k a := by
  rw [jlo_of_lt w hk, Real.tan_arctan]

/-- The slope at the end of the jog of an inward step. -/
theorem tan_jhi_of_lt {k : ℕ} (hk : k < NP) (a : Fin n) :
    Real.tan (jhi w NP k a) = (2 : ℝ) ^ hiExp w NP k a := by
  rw [jhi_of_lt w hk, Real.tan_arctan]

/-- The slope at the beginning of the jog of an outward step. -/
theorem tan_jlo_of_le {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    Real.tan (jlo w NP k a) = -(2 : ℝ) ^ loExp w NP k a := by
  rw [jlo_of_le w hk, tan_two_pi_sub, Real.tan_arctan]

/-- The slope at the end of the jog of an outward step. -/
theorem tan_jhi_of_le {k : ℕ} (hk : NP ≤ k) (a : Fin n) :
    Real.tan (jhi w NP k a) = -(2 : ℝ) ^ hiExp w NP k a := by
  rw [jhi_of_le w hk, tan_two_pi_sub, Real.tan_arctan]

end Values

/-! ### The inverse scale between two jogs -/

section Arcs

variable (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- After its jogs of the steps before `k` and before its jog of the step `k` a strand is at
the inverse level of the epoch `k`. -/
theorem scale_of_between (hNP : NP ≤ w.length) {k : ℕ} (hk : k ≤ w.length) (a : Fin n) {θ : ℝ}
    (h1 : ∀ k' < k, jhi w NP k' a ≤ θ) (h2 : θ ≤ jlo w NP k a) :
    scale w NP a θ = invLev w NP k a := by
  rw [scale_eq w hNP hk a h1, stepA_of_le w hNP hk a h2, stepB_of_le w hNP hk a h2]
  · ring
  · intro k' hkk' hk'
    have h3 := jhi_lt_jlo_of_lt w hNP hkk' hk' a a
    have h4 := jlo_lt_jhi w hNP hk a
    linarith

/-- Between its jogs of the steps `k` and `k + 1` a strand is at the inverse level of the epoch
`k + 1`. -/
theorem scale_of_succ (hNP : NP ≤ w.length) {k : ℕ} (hk : k + 1 ≤ w.length) (a : Fin n) {θ : ℝ}
    (h1 : jhi w NP k a ≤ θ) (h2 : θ ≤ jlo w NP (k + 1) a) :
    scale w NP a θ = invLev w NP (k + 1) a := by
  refine scale_of_between w hNP hk a (fun k' hk' => ?_) h2
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | rfl
  · have h3 := jhi_lt_jlo_of_lt w hNP h (by omega) a a
    have h4 := jlo_lt_jhi w hNP (show k ≤ w.length by omega) a
    linarith
  · exact h1

/-- Between the jogs of the inward steps and the jogs of the outward steps a strand is at the
inverse level of the epoch `NP`. -/
theorem scale_middle (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h1 : Real.arctan (1 / 2) ≤ θ)
    (h2 : θ ≤ 2 * Real.pi - Real.arctan (1 / 2)) : scale w NP a θ = invLev w NP NP a :=
  scale_of_between w hNP hNP a (fun _ hk' => (jhi_le_of_lt w hk' a).trans h1)
    (h2.trans (le_jlo_of_le w le_rfl hNP a))

/-- The first horizontal part of a strand begins before its jog of the step `0`, or is this
jog. -/
theorem ulo_zero_le (hNP : NP ≤ w.length) (a : Fin n) : ulo w NP a 0 ≤ jlo w NP 0 a := by
  rcases Nat.eq_zero_or_pos NP with rfl | h
  · rw [ulo_top]
    have h1 := le_jlo_of_le w (le_refl 0) (Nat.zero_le _) a
    have h2 := arctan_half_lt
    linarith [Real.pi_pos]
  · rw [ulo_of_lt w h]

/-- Up to the beginning of its first horizontal part a strand is at its first inverse level. -/
theorem scale_of_le_ulo_zero (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (h : θ ≤ ulo w NP a 0) : scale w NP a θ = invLev w NP 0 a :=
  scale_of_le_first w hNP a (h.trans (ulo_zero_le w hNP a))

/-- On the vertical part that precedes the horizontal part number `u + 1 ≤ NP`, ends included,
a strand is at the inverse level of the epoch `u + 1`. -/
theorem scale_of_over_P (hNP : NP ≤ w.length) (a : Fin n) {u : ℕ} (hu : u + 1 ≤ NP) {θ : ℝ}
    (h1 : uhi w NP a u ≤ θ) (h2 : θ ≤ ulo w NP a (u + 1)) :
    scale w NP a θ = invLev w NP (u + 1) a := by
  rw [uhi_of_lt w (show u < NP by omega)] at h1
  refine scale_of_succ w hNP (by omega) a h1 ?_
  rcases Nat.eq_or_lt_of_le hu with rfl | h
  · rw [ulo_top] at h2
    have h3 := le_jlo_of_le w (le_refl (u + 1)) hNP a
    have h4 := arctan_half_lt
    linarith [Real.pi_pos]
  · rwa [ulo_of_lt w h] at h2

/-- On the vertical part that precedes the jog of the outward step `k`, ends included, a strand
is at the inverse level of the epoch `k`. -/
theorem scale_of_over_M (hNP : NP ≤ w.length) (a : Fin n) {k : ℕ} (hk : NP ≤ k)
    (hk' : k ≤ w.length) {θ : ℝ} (h1 : uhi w NP a (k + 1) ≤ θ) (h2 : θ ≤ ulo w NP a (k + 2)) :
    scale w NP a θ = invLev w NP k a := by
  rw [ulo_of_ge w hk] at h2
  refine scale_of_between w hNP hk' a (fun k' hkk' => ?_) h2
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [uhi_bottom] at h1
    have h3 := jhi_le_of_lt w hkk' a
    have h4 := arctan_half_lt
    linarith [Real.pi_pos]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [uhi_of_ge w (show NP ≤ j by omega)] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkk' with h' | rfl
    · have h3 := jhi_lt_jlo_of_lt w hNP h' (by omega) a a
      have h4 := jlo_lt_jhi w hNP (show j ≤ w.length by omega) a
      linarith
    · exact h1

end Arcs

/-! ### The coordinates of a strand -/

section Coordinates

variable (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- The abscissa of a strand on the first turn: the abscissa of the profile divided by the
inverse scale. -/
theorem radius_mul_cos (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    radius w NP a θ * Real.cos θ = (scale w NP a θ)⁻¹ *
      (Real.cos θ / GridProfile.profR (kappa n NP w.length) θ) := by
  rw [radius_eq w hNP a hθ, mul_inv]
  ring

/-- The ordinate of a strand on the first turn: the ordinate of the profile divided by the
inverse scale. -/
theorem radius_mul_sin (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    radius w NP a θ * Real.sin θ = (scale w NP a θ)⁻¹ *
      (Real.sin θ / GridProfile.profR (kappa n NP w.length) θ) := by
  rw [radius_eq w hNP a hθ, mul_inv]
  ring

/-- Near an angle inside an interval of the first turn on which the inverse scale of a strand
is constant, the radius of the strand is that of the profile divided by this constant. -/
theorem eventually_radius_eq (hNP : NP ≤ w.length) (a : Fin n) {α β c θ : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ 2 * Real.pi) (hc : ∀ t ∈ Set.Ioo α β, scale w NP a t = c)
    (hθ : θ ∈ Set.Ioo α β) :
    ∀ᶠ t in 𝓝 θ, radius w NP a t =
      (c * GridProfile.profR (kappa n NP w.length) t)⁻¹ := by
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
  rw [radius_eq w hNP a ⟨hα.trans ht.1.le, ht.2.le.trans hβ⟩, hc t ht]

/-- Near the angle `0`, on both sides, the radius of a strand is that of the profile divided by
the first inverse level of the strand. -/
theorem eventually_radius_eq_zero (hNP : NP ≤ w.length) (a : Fin n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), radius w NP a t =
      (invLev w NP 0 a * GridProfile.profR (kappa n NP w.length) t)⁻¹ := by
  set b := (strandPerm w).symm a with hb
  have hba : strandPerm w b = a := by simp [hb]
  have h1 : jhi w NP w.length b - 2 * Real.pi < 0 := by
    linarith [jhi_lt_two_pi (NP := NP) (k := w.length) w b]
  have h2 := ulo_zero_pos w hNP a
  have h3 := ulo_zero_le w hNP a
  have h4 := jlo_lt_jhi w hNP (Nat.zero_le _) a
  have h5 := jhi_lt_two_pi (NP := NP) (k := 0) w a
  have h6 := le_jlo_of_le w hNP le_rfl b
  have h7 := jlo_lt_jhi w hNP le_rfl b
  have h8 := arctan_half_lt_four_fifths
  have h10 := arctan_half_lt
  have h11 := Real.pi_pos
  filter_upwards [Ioo_mem_nhds h1 h2] with t ht
  rcases le_or_gt 0 t with h0 | h0
  · rw [radius_eq w hNP a ⟨h0, by linarith [ht.2]⟩, scale_of_le_ulo_zero w hNP a ht.2.le]
  · have h9 : radius w NP a t = radius w NP b (t + 2 * Real.pi) := by
      rw [radius_add_two_pi, hba]
    rw [h9, radius_eq w hNP b ⟨by linarith [ht.1], by linarith⟩,
      scale_of_ge_last w hNP b (by linarith [ht.1]),
      GridProfile.profR_of_ge (kappa_pos _ _ _) (by linarith [ht.1]),
      GridProfile.profR_of_le (kappa_pos _ _ _) (h0.le.trans arctan_four_fifths_pos.le),
      Real.cos_add_two_pi, ← hba, ← invLev_last w NP b]
    congr 1
    ring

/-- The derivative of the abscissa of a strand where its radius is locally that of the profile
divided by a constant. -/
theorem deriv_radius_mul_cos {a : Fin n} {c θ : ℝ}
    (h : ∀ᶠ t in 𝓝 θ, radius w NP a t =
      (c * GridProfile.profR (kappa n NP w.length) t)⁻¹) :
    deriv (fun t => radius w NP a t * Real.cos t) θ =
      c⁻¹ * deriv (fun t => Real.cos t / GridProfile.profR (kappa n NP w.length) t) θ := by
  have h' : (fun t => radius w NP a t * Real.cos t) =ᶠ[𝓝 θ] fun t =>
      c⁻¹ * (Real.cos t / GridProfile.profR (kappa n NP w.length) t) := by
    filter_upwards [h] with t ht
    rw [ht, mul_inv]
    ring
  rw [h'.deriv_eq, deriv_const_mul_field]

/-- The derivative of the ordinate of a strand where its radius is locally that of the profile
divided by a constant. -/
theorem deriv_radius_mul_sin {a : Fin n} {c θ : ℝ}
    (h : ∀ᶠ t in 𝓝 θ, radius w NP a t =
      (c * GridProfile.profR (kappa n NP w.length) t)⁻¹) :
    deriv (fun t => radius w NP a t * Real.sin t) θ =
      c⁻¹ * deriv (fun t => Real.sin t / GridProfile.profR (kappa n NP w.length) t) θ := by
  have h' : (fun t => radius w NP a t * Real.sin t) =ᶠ[𝓝 θ] fun t =>
      c⁻¹ * (Real.sin t / GridProfile.profR (kappa n NP w.length) t) := by
    filter_upwards [h] with t ht
    rw [ht, mul_inv]
    ring
  rw [h'.deriv_eq, deriv_const_mul_field]

/-- The cosine is positive on the right-hand side of the picture, above the horizontal axis. -/
theorem cos_pos_of_le_arctan {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.arctan (4 / 5)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [arctan_four_fifths_lt, Real.pi_pos]⟩

/-- The cosine is positive on the right-hand side of the picture, below the horizontal axis. -/
theorem cos_pos_of_ge_arctan {θ : ℝ} (h0 : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ)
    (h1 : θ ≤ 2 * Real.pi) : 0 < Real.cos θ := by
  rw [← Real.cos_sub_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [arctan_four_fifths_lt, Real.pi_pos],
    by linarith [Real.pi_pos]⟩

/-- On the right-hand side of the picture, above the horizontal axis, the abscissa of a strand
is the inverse of its inverse scale. -/
theorem radius_mul_cos_P (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.arctan (4 / 5)) :
    radius w NP a θ * Real.cos θ = (scale w NP a θ)⁻¹ := by
  rw [radius_mul_cos w hNP a ⟨h0, by linarith [arctan_four_fifths_lt, Real.pi_pos]⟩,
    GridProfile.profR_of_le (kappa_pos _ _ _) h1, div_self (cos_pos_of_le_arctan h0 h1).ne',
    mul_one]

/-- On the right-hand side of the picture, above the horizontal axis, the ordinate of a strand
is the slope divided by its inverse scale. -/
theorem radius_mul_sin_P (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.arctan (4 / 5)) :
    radius w NP a θ * Real.sin θ = Real.tan θ / scale w NP a θ := by
  rw [radius_mul_sin w hNP a ⟨h0, by linarith [arctan_four_fifths_lt, Real.pi_pos]⟩,
    GridProfile.profR_of_le (kappa_pos _ _ _) h1, Real.tan_eq_sin_div_cos]
  ring

/-- On the right-hand side of the picture, below the horizontal axis, the abscissa of a strand
is `kappa` times the inverse of its inverse scale. -/
theorem radius_mul_cos_M (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (h0 : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    radius w NP a θ * Real.cos θ = kappa n NP w.length * (scale w NP a θ)⁻¹ := by
  have hc := (cos_pos_of_ge_arctan h0 h1).ne'
  have hκ := (kappa_pos n NP w.length).ne'
  rw [radius_mul_cos w hNP a ⟨by linarith [arctan_four_fifths_lt, Real.pi_pos], h1⟩,
    GridProfile.profR_of_ge (kappa_pos _ _ _) h0]
  field_simp

/-- On the right-hand side of the picture, below the horizontal axis, the ordinate of a strand
is `kappa` times the slope divided by its inverse scale. -/
theorem radius_mul_sin_M (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (h0 : 2 * Real.pi - Real.arctan (4 / 5) ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    radius w NP a θ * Real.sin θ = kappa n NP w.length * (Real.tan θ / scale w NP a θ) := by
  have hc := (cos_pos_of_ge_arctan h0 h1).ne'
  have hκ := (kappa_pos n NP w.length).ne'
  have hs := (scale_pos w hNP a θ).ne'
  rw [radius_mul_sin w hNP a ⟨by linarith [arctan_four_fifths_lt, Real.pi_pos], h1⟩,
    GridProfile.profR_of_ge (kappa_pos _ _ _) h0, Real.tan_eq_sin_div_cos]
  field_simp

/-- The derivative of the abscissa of a strand on the right-hand side of the picture, above the
horizontal axis. -/
theorem deriv_radius_mul_cos_P (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < Real.arctan (4 / 5)) :
    deriv (fun t => radius w NP a t * Real.cos t) θ =
      -deriv (scale w NP a) θ / scale w NP a θ ^ 2 := by
  have h' : (fun t => radius w NP a t * Real.cos t) =ᶠ[𝓝 θ] fun t => (scale w NP a t)⁻¹ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact radius_mul_cos_P w hNP a ht.1.le ht.2.le
  rw [h'.deriv_eq]
  exact deriv_inv'' ((contDiff_scale w NP a).differentiable (by simp)).differentiableAt
    (scale_pos w hNP a θ).ne'

/-- The derivative of the abscissa of a strand on the right-hand side of the picture, below the
horizontal axis. -/
theorem deriv_radius_mul_cos_M (hNP : NP ≤ w.length) (a : Fin n) {θ : ℝ}
    (h0 : 2 * Real.pi - Real.arctan (4 / 5) < θ) (h1 : θ < 2 * Real.pi) :
    deriv (fun t => radius w NP a t * Real.cos t) θ =
      -(kappa n NP w.length * deriv (scale w NP a) θ) / scale w NP a θ ^ 2 := by
  have h' : (fun t => radius w NP a t * Real.cos t) =ᶠ[𝓝 θ] fun t =>
      kappa n NP w.length * (scale w NP a t)⁻¹ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact radius_mul_cos_M w hNP a ht.1.le ht.2.le
  have h2 : deriv (fun t => (scale w NP a t)⁻¹) θ =
      -deriv (scale w NP a) θ / scale w NP a θ ^ 2 :=
    deriv_inv'' ((contDiff_scale w NP a).differentiable (by simp)).differentiableAt
      (scale_pos w hNP a θ).ne'
  rw [h'.deriv_eq, deriv_const_mul_field, h2]
  ring

end Coordinates

end GridPosition

end Braid
