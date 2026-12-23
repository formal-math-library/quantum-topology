import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Cyclically ordered points of the projective line and the orientations of the circle

The projective line is a circle: the line at the angle `θ` is the point of the circle at the angle
`2 θ`.  Each orientation of the circle is a circular order, and a finite sequence of points is
compatible with it when its points are distinct and any three of them, in the order of their
indices, are met in that order.  A sequence is `FockGoncharov.IsCyclicallyOrdered` exactly when it
is compatible with one of the two orientations.

## Main results

* `Checks.CircularOrder.isInPositiveOrder_iff_sbtw`: positive order and Mathlib's circular order of
  the circle.
* `Checks.CircularOrder.isCyclicallyOrdered_iff_sbtw`: the two orientations.
* `Checks.CircularOrder.circlePoint_surjective`: every point of the line has an angle, so that the
  criteria apply to all sequences.
-/

namespace Checks.CircularOrder

open FockGoncharov
open scoped LinearAlgebra.Projectivization

/-- Three angles within a half turn of the first, doubled, are in circular order exactly when they
increase. -/
theorem sbtw_two_mul_iff {a b c : ℝ} (hb : b ∈ Set.Ico a (a + Real.pi))
    (hc : c ∈ Set.Ico a (a + Real.pi)) :
    sbtw ((2 * a : ℝ) : Real.Angle) (2 * b : ℝ) (2 * c : ℝ) ↔ a < b ∧ b < c := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have key : btw ((2 * a : ℝ) : Real.Angle) (2 * c : ℝ) (2 * b : ℝ) ↔
      toIcoMod hp (2 * a) (2 * c) ≤ toIocMod hp (2 * a) (2 * b) :=
    QuotientAddGroup.btw_coe_iff (hp' := ⟨hp⟩)
  rw [sbtw_iff_not_btw, btw_cyclic, key, not_le,
    (toIcoMod_eq_self hp).2 ⟨by linarith [hc.1], by linarith [hc.2]⟩]
  rcases hb.1.eq_or_lt with h | h
  · subst h
    rw [toIocMod_apply_left]
    constructor
    · intro h'
      linarith [hc.2]
    · exact fun h' => absurd h'.1 (lt_irrefl _)
  · rw [(toIocMod_eq_self hp).2 ⟨by linarith, by linarith [hb.2]⟩]
    exact ⟨fun h' => ⟨h, by linarith⟩, fun h' => by linarith [h'.2]⟩

/-- Two lines of the plane agree exactly when their angles, doubled, do. -/
theorem circlePoint_eq_iff {a b : ℝ} :
    circlePoint a = circlePoint b ↔ ((2 * a : ℝ) : Real.Angle) = (2 * b : ℝ) := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub, circlePoint, circlePoint,
    Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c * Real.sin b = Real.sin a := congrFun hc 0
    have h1 : c * Real.cos b = Real.cos a := congrFun hc 1
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1
      (show Real.sin (a - b) = 0 by rw [Real.sin_sub, ← h0, ← h1]; ring)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    obtain rfl : a = b + k * Real.pi := by linarith
    refine ⟨(-1) ^ k, funext fun i => ?_⟩
    fin_cases i
    · simp [Real.sin_add_int_mul_pi]
    · simp [Real.cos_add_int_mul_pi]

/-- Every line of the plane has an angle. -/
theorem circlePoint_surjective : Function.Surjective circlePoint := by
  refine Projectivization.ind fun v hv => ?_
  obtain ⟨r, φ, -, h0, h1⟩ := GarsideBaxter.Anosov.exists_eq_smul_sin_cos hv
  refine ⟨φ, ((Projectivization.mk_eq_mk_iff' ℝ _ _ hv _).2 ⟨r, funext fun i => ?_⟩).symm⟩
  fin_cases i
  exacts [h0.symm, h1.symm]

/-- Points of the projective line are in positive order exactly when they are distinct and any
three of them, in the order of their indices, are in the circular order of the circle. -/
theorem isInPositiveOrder_iff_sbtw {n : ℕ} (θ : Fin n → ℝ) :
    IsInPositiveOrder (fun i => circlePoint (θ i)) ↔
      Function.Injective (fun i => circlePoint (θ i)) ∧ ∀ i j k, i < j → j < k →
        sbtw ((2 * θ i : ℝ) : Real.Angle) (2 * θ j : ℝ) (2 * θ k : ℝ) := by
  constructor
  · rintro ⟨φ, hφ, hspan, hx⟩
    have hx' : ∀ i, ((2 * θ i : ℝ) : Real.Angle) = (2 * φ i : ℝ) := fun i =>
      circlePoint_eq_iff.1 (hx i)
    refine ⟨fun i j hij => hφ.injective ?_, fun i j k hij hjk => ?_⟩
    · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (((hx' i).symm.trans (circlePoint_eq_iff.1 hij)).trans (hx' j))
      have h1 : (k : ℝ) < 1 := by nlinarith [hspan j i, Real.pi_pos]
      have h2 : (-1 : ℝ) < k := by nlinarith [hspan i j, Real.pi_pos]
      obtain rfl : k = 0 := by
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      simp at hk
      linarith
    · rw [hx', hx', hx']
      exact (sbtw_two_mul_iff ⟨(hφ hij).le, hspan i j⟩ ⟨(hφ (hij.trans hjk)).le, hspan i k⟩).2
        ⟨hφ hij, hφ hjk⟩
  · rintro ⟨hinj, h⟩
    rcases n with _ | n
    · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    set φ : Fin (n + 1) → ℝ := fun i => toIcoMod Real.pi_pos (θ 0) (θ i) with hφ
    have hφ0 : φ 0 = θ 0 := toIcoMod_apply_left _ _
    have hmem : ∀ i, φ i ∈ Set.Ico (φ 0) (φ 0 + Real.pi) := fun i => by
      rw [hφ0]
      exact toIcoMod_mem_Ico _ _ _
    have hx : ∀ i, ((2 * θ i : ℝ) : Real.Angle) = (2 * φ i : ℝ) := fun i => by
      refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨toIcoDiv Real.pi_pos (θ 0) (θ i), ?_⟩
      have e := self_sub_toIcoDiv_zsmul Real.pi_pos (θ 0) (θ i)
      rw [zsmul_eq_mul] at e
      simp only [hφ]
      linarith
    simp only [hx] at h
    have hpos : ∀ i, 0 < i → φ 0 < φ i := fun i hi =>
      lt_of_le_of_ne (hmem i).1 fun e => hi.ne (hinj (circlePoint_eq_iff.2 (by rw [hx, hx, e])))
    refine ⟨φ, fun i j hij => ?_, fun i j => by linarith [(hmem i).1, (hmem j).2],
      fun i => circlePoint_eq_iff.2 (hx i)⟩
    rcases (Fin.zero_le i).eq_or_lt with h0 | h0
    · exact h0 ▸ hpos j (h0 ▸ hij)
    · exact ((sbtw_two_mul_iff (hmem i) (hmem j)).1 (h 0 i j h0 hij)).2

/-- **Cyclically ordered points.** Distinct points of the projective line are cyclically ordered
exactly when their order is compatible with one of the two orientations of the circle: any three of
them, in the order of their indices, are in the circular order of the circle, or any three are in
the opposite one. -/
theorem isCyclicallyOrdered_iff_sbtw {n : ℕ} (θ : Fin n → ℝ) :
    IsCyclicallyOrdered (fun i => circlePoint (θ i)) ↔
      Function.Injective (fun i => circlePoint (θ i)) ∧
        ((∀ i j k, i < j → j < k →
          sbtw ((2 * θ i : ℝ) : Real.Angle) (2 * θ j : ℝ) (2 * θ k : ℝ)) ∨
        ∀ i j k, i < j → j < k →
          sbtw ((2 * θ k : ℝ) : Real.Angle) (2 * θ j : ℝ) (2 * θ i : ℝ)) := by
  rw [and_or_left]
  refine or_congr (isInPositiveOrder_iff_sbtw θ) ((isInPositiveOrder_iff_sbtw (θ ∘ Fin.rev)).trans
    (and_congr ?_ ?_))
  · exact Function.Injective.of_comp_iff' (fun i => circlePoint (θ i)) Fin.rev_bijective
  · refine ⟨fun h i j k hij hjk => ?_, fun h i j k hij hjk => ?_⟩
    · simpa using h k.rev j.rev i.rev (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij)
    · exact h k.rev j.rev i.rev (Fin.rev_lt_rev.2 hjk) (Fin.rev_lt_rev.2 hij)

end Checks.CircularOrder
