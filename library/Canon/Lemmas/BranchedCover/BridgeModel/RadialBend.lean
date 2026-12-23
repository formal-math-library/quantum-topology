/-
Radial piecewise linear homeomorphisms of a punctured normed space.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bending radii

The function `bend lo a b hi` of a radius is linear between `lo`, `a` and `hi`, fixes all radii
outside `[lo, hi]` and carries `a` to `b`.  Its inverse exchanges `a` and `b`.  Applied to the
distance from a centre, with `a` depending continuously on a parameter, it gives a homeomorphism
that moves one sphere of variable radius onto another.

## Main results

* `BranchedCover.BridgeModel.bend`, `bend_apply_self`, `bend_bend`, `bend_lt_bend`.
* `BranchedCover.BridgeModel.exists_homeomorph_radial`: the homeomorphism of the space with a
  parameter.
-/

open Set Function

noncomputable section

namespace BranchedCover.BridgeModel

/-- The radius function that is linear between `lo`, `a`, `hi`, the identity outside, and `b`
at `a`. -/
def bend (lo a b hi r : ℝ) : ℝ :=
  r + (b - a) * max 0 (min ((r - lo) / (a - lo)) ((hi - r) / (hi - a)))

variable {lo a b hi r r' : ℝ}

theorem bend_apply_self (hla : lo < a) (hah : a < hi) : bend lo a b hi a = b := by
  have h1 : (a - lo) / (a - lo) = 1 := div_self (sub_pos.2 hla).ne'
  have h2 : (hi - a) / (hi - a) = 1 := div_self (sub_pos.2 hah).ne'
  rw [bend, h1, h2]
  norm_num

theorem bend_of_le (hla : lo < a) (h : r ≤ lo) : bend lo a b hi r = r := by
  have h1 : (r - lo) / (a - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [bend, max_eq_left ((min_le_left _ _).trans h1), mul_zero, add_zero]

theorem bend_of_ge (hah : a < hi) (h : hi ≤ r) : bend lo a b hi r = r := by
  have h1 : (hi - r) / (hi - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [bend, max_eq_left ((min_le_right _ _).trans h1), mul_zero, add_zero]

theorem bend_left (hla : lo < a) (hah : a < hi) (h₁ : lo ≤ r) (h₂ : r ≤ a) :
    bend lo a b hi r = lo + (b - lo) * ((r - lo) / (a - lo)) := by
  have h0 : 0 < a - lo := sub_pos.2 hla
  have h3 : (r - lo) / (a - lo) ≤ 1 := (div_le_one h0).2 (by linarith)
  have h4 : 1 ≤ (hi - r) / (hi - a) := (one_le_div (sub_pos.2 hah)).2 (by linarith)
  rw [bend, min_eq_left (h3.trans h4), max_eq_right (div_nonneg (by linarith) h0.le)]
  field_simp
  ring

theorem bend_right (hla : lo < a) (hah : a < hi) (h₁ : a ≤ r) (h₂ : r ≤ hi) :
    bend lo a b hi r = hi + (b - hi) * ((hi - r) / (hi - a)) := by
  have h0 : 0 < hi - a := sub_pos.2 hah
  have h3 : (hi - r) / (hi - a) ≤ 1 := (div_le_one h0).2 (by linarith)
  have h4 : 1 ≤ (r - lo) / (a - lo) := (one_le_div (sub_pos.2 hla)).2 (by linarith)
  rw [bend, min_eq_right (h3.trans h4), max_eq_right (div_nonneg (by linarith) h0.le)]
  field_simp
  ring

/-- Exchanging `a` and `b` gives the inverse. -/
theorem bend_bend (hla : lo < a) (hah : a < hi) (hlb : lo < b) (hbh : b < hi) (r : ℝ) :
    bend lo b a hi (bend lo a b hi r) = r := by
  rcases le_total r lo with h | h
  · rw [bend_of_le hla h, bend_of_le hlb h]
  rcases le_total hi r with h' | h'
  · rw [bend_of_ge hah h', bend_of_ge hbh h']
  rcases le_total r a with hr | hr
  · have h0 : 0 < a - lo := sub_pos.2 hla
    have h0' : 0 < b - lo := sub_pos.2 hlb
    have e1 : 0 ≤ (r - lo) / (a - lo) := div_nonneg (by linarith) h0.le
    have e2 : (r - lo) / (a - lo) ≤ 1 := (div_le_one h0).2 (by linarith)
    rw [bend_left hla hah h hr, bend_left hlb hbh (by nlinarith) (by nlinarith)]
    field_simp
    ring
  · have h0 : 0 < hi - a := sub_pos.2 hah
    have h0' : 0 < hi - b := sub_pos.2 hbh
    have e1 : 0 ≤ (hi - r) / (hi - a) := div_nonneg (by linarith) h0.le
    have e2 : (hi - r) / (hi - a) ≤ 1 := (div_le_one h0).2 (by linarith)
    rw [bend_right hla hah hr h', bend_right hlb hbh (by nlinarith) (by nlinarith)]
    field_simp
    ring

theorem continuous_bend_uncurry {X : Type*} [TopologicalSpace X] {A B f : X → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hf : Continuous f) (h₁ : ∀ x, lo < A x)
    (h₂ : ∀ x, A x < hi) : Continuous fun x => bend lo (A x) (B x) hi (f x) := by
  refine hf.add ((hB.sub hA).mul (continuous_const.max (Continuous.min ?_ ?_)))
  · exact (hf.sub continuous_const).div (hA.sub continuous_const) fun x =>
      (sub_pos.2 (h₁ x)).ne'
  · exact (continuous_const.sub hf).div (continuous_const.sub hA) fun x =>
      (sub_pos.2 (h₂ x)).ne'

/-- A bent radius keeps its order. -/
theorem bend_lt_bend (hla : lo < a) (hah : a < hi) (hlb : lo < b) (hbh : b < hi) (h : r < r') :
    bend lo a b hi r < bend lo a b hi r' := by
  have hc : Continuous fun r => bend lo a b hi r :=
    continuous_bend_uncurry continuous_const continuous_const continuous_id (fun _ => hla)
      fun _ => hah
  have hinj : Injective fun r => bend lo a b hi r :=
    LeftInverse.injective (bend_bend hla hah hlb hbh)
  rcases hc.strictMono_of_inj hinj with hm | hm
  · exact hm h
  · exfalso
    have h1 : bend lo a b hi a < bend lo a b hi lo := hm hla
    rw [bend_apply_self hla hah, bend_of_le hla le_rfl] at h1
    linarith

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]

/-- The radial map: the distance from `c` is bent, the direction is kept. -/
def radialBend (lo hi : ℝ) (c : E) (A B : P → ℝ) (x : E × P) : E × P :=
  (c + (bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ / ‖x.1 - c‖) • (x.1 - c), x.2)

variable {c : E} {A B : P → ℝ}

theorem bend_nonneg (hlo : 0 ≤ lo) (hla : lo < a) (hah : a < hi) (hlb : lo < b) (hbh : b < hi)
    (hr : 0 ≤ r) : 0 ≤ bend lo a b hi r := by
  rcases hr.lt_or_eq with h | h
  · have := bend_lt_bend hla hah hlb hbh h
    rw [bend_of_le hla hlo] at this
    exact this.le
  · rw [← h, bend_of_le hla hlo]

omit [TopologicalSpace P] in
theorem norm_radialBend_sub (hlo : 0 ≤ lo) (hlA : ∀ u, lo < A u) (hAh : ∀ u, A u < hi)
    (hlB : ∀ u, lo < B u) (hBh : ∀ u, B u < hi) (x : E × P) :
    ‖(radialBend lo hi c A B x).1 - c‖ = bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ := by
  rw [radialBend, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg
    (bend_nonneg hlo (hlA _) (hAh _) (hlB _) (hBh _) (norm_nonneg _)) (norm_nonneg _))]
  rcases eq_or_ne ‖x.1 - c‖ 0 with h | h
  · rw [h, bend_of_le (hlA _) hlo, mul_zero]
  · field_simp

theorem continuous_radialBend (hlo : 0 ≤ lo) (hA : Continuous A) (hB : Continuous B)
    (hlA : ∀ u, lo < A u) (hAh : ∀ u, A u < hi) (hlB : ∀ u, lo < B u) (hBh : ∀ u, B u < hi) :
    Continuous (radialBend lo hi c A B) := by
  refine Continuous.prodMk (continuous_const.add ?_) continuous_snd
  have hn : Continuous fun x : E × P => ‖x.1 - c‖ :=
    (continuous_fst.sub continuous_const).norm
  have hb : Continuous fun x : E × P => bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ :=
    continuous_bend_uncurry (hA.comp continuous_snd) (hB.comp continuous_snd) hn
      (fun x => hlA _) fun x => hAh _
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases h0 : ‖x₀.1 - c‖ = 0
  · -- at the centre the bent radius tends to zero
    have h2 : Filter.Tendsto (fun x : E × P => bend lo (A x.2) (B x.2) hi ‖x.1 - c‖)
        (nhds x₀) (nhds 0) := by
      have := hb.tendsto x₀
      rwa [h0, bend_of_le (hlA _) hlo] at this
    show Filter.Tendsto _ (nhds x₀) (nhds _)
    beta_reduce
    rw [norm_eq_zero.1 h0, smul_zero]
    refine squeeze_zero_norm (fun x => ?_) h2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg
      (bend_nonneg hlo (hlA _) (hAh _) (hlB _) (hBh _) (norm_nonneg _)) (norm_nonneg _))]
    rcases eq_or_ne ‖x.1 - c‖ 0 with h | h
    · rw [h, bend_of_le (hlA _) hlo, zero_div, zero_mul]
    · rw [div_mul_cancel₀ _ h]
  · exact (hb.continuousAt.div hn.continuousAt h0).smul
      (continuous_fst.sub continuous_const).continuousAt

/-- **Bending radii about a centre** is a homeomorphism of the space with the parameter. -/
theorem exists_homeomorph_radial (lo hi : ℝ) (hlo : 0 ≤ lo) (c : E) (hA : Continuous A)
    (hB : Continuous B) (hlA : ∀ u, lo < A u) (hAh : ∀ u, A u < hi) (hlB : ∀ u, lo < B u)
    (hBh : ∀ u, B u < hi) :
    ∃ Θ : (E × P) ≃ₜ (E × P),
      (∀ x, (Θ x).2 = x.2) ∧
      (∀ x, ‖(Θ x).1 - c‖ = bend lo (A x.2) (B x.2) hi ‖x.1 - c‖) ∧
      ∀ x, ‖x.1 - c‖ ≤ lo ∨ hi ≤ ‖x.1 - c‖ → Θ x = x := by
  have hinv : ∀ {A B : P → ℝ}, (∀ u, lo < A u) → (∀ u, A u < hi) → (∀ u, lo < B u) →
      (∀ u, B u < hi) → ∀ x, radialBend lo hi c B A (radialBend lo hi c A B x) = x := by
    intro A B hlA hAh hlB hBh x
    have hnorm := norm_radialBend_sub (c := c) hlo hlA hAh hlB hBh x
    refine Prod.ext ?_ rfl
    show c + (bend lo (B x.2) (A x.2) hi ‖(radialBend lo hi c A B x).1 - c‖ /
      ‖(radialBend lo hi c A B x).1 - c‖) • ((radialBend lo hi c A B x).1 - c) = x.1
    rw [hnorm, bend_bend (hlA _) (hAh _) (hlB _) (hBh _), radialBend, add_sub_cancel_left,
      smul_smul]
    rcases eq_or_ne ‖x.1 - c‖ 0 with h | h
    · rw [norm_eq_zero.1 h, smul_zero, add_zero, sub_eq_zero.1 (norm_eq_zero.1 h)]
    · have hne : bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ ≠ 0 := by
        have := bend_lt_bend (hlA x.2) (hAh x.2) (hlB x.2) (hBh x.2)
          ((norm_nonneg (x.1 - c)).lt_of_ne (Ne.symm h))
        rw [bend_of_le (hlA _) hlo] at this
        exact this.ne'
      rw [show ‖x.1 - c‖ / bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ *
        (bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ / ‖x.1 - c‖) = 1 by field_simp, one_smul,
        add_sub_cancel]
  refine ⟨⟨⟨radialBend lo hi c A B, radialBend lo hi c B A, hinv hlA hAh hlB hBh,
    hinv hlB hBh hlA hAh⟩, continuous_radialBend hlo hA hB hlA hAh hlB hBh,
    continuous_radialBend hlo hB hA hlB hBh hlA hAh⟩, fun x => rfl,
    norm_radialBend_sub hlo hlA hAh hlB hBh, fun x hx => Prod.ext ?_ rfl⟩
  have hbx : bend lo (A x.2) (B x.2) hi ‖x.1 - c‖ = ‖x.1 - c‖ :=
    hx.elim (bend_of_le (hlA _)) (bend_of_ge (hAh _))
  show c + (_ / _) • (x.1 - c) = x.1
  rw [hbx]
  rcases eq_or_ne ‖x.1 - c‖ 0 with h | h
  · rw [norm_eq_zero.1 h, smul_zero, add_zero, sub_eq_zero.1 (norm_eq_zero.1 h)]
  · rw [div_self h, one_smul, add_sub_cancel]

end BranchedCover.BridgeModel
