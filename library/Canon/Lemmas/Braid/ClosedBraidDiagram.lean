import Canon.Lemmas.Braid.StrandCrossing
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet

/-!
# The plane diagram of a closed braid

Seen from above, a closed braid of a word is in general position: its vertical projection is an
immersed curve that turns around the axis, and two of its points lie over each other exactly
where, half way through a letter of the word, the two strands that the letter exchanges are at
the same distance from the axis. The projection is therefore a plane diagram, with one crossing
for every letter of the word.

A point of a closed braid is described by the strand of the word on which it lies
(`Braid.ClosedBraid.lapStrand`) and by its depth in the braid (`Braid.ClosedBraid.lapDepth`).

## Main results

* `Braid.IsClosedBraidFrom.vertProj_eq_and_not_sameParam_iff`: the pairs of points of a closed
  braid that lie over each other.
* `Braid.IsClosedBraidFrom.planeDet_deriv_neg`: at such a pair, the tangent of the strand that
  moves towards the axis, followed by the tangent of the strand that moves away from it, is a
  negative pair.
* `Braid.IsClosedBraidFrom.planeDiagram`: the plane diagram of a closed braid, and
  `Braid.IsClosedBraidFrom.isProjectionOf_planeDiagram`.
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-! ### The strand and the depth at an angle -/

/-- The strand of the word `w` on which the closed strand of the slot `k` lies at the angle `θ`:
after each full turn the closed strand goes on along the strand of the slot in which it has
arrived. -/
noncomputable def lapStrand (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) : Fin n :=
  (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) k

/-- The depth in the braid of the word `w` that corresponds to the angle `θ`: a full turn is the
whole depth of the braid. -/
noncomputable def lapDepth (w : List (Fin (n - 1) × Bool)) (θ : ℝ) : ℝ :=
  w.length * Int.fract (θ / (2 * Real.pi))

/-- The position of a closed strand, in terms of the strand of the word on which it lies and of
the depth. -/
theorem strandPos_eq_pagePos (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    strandPos w k θ = pagePos n (strand w (lapStrand w k θ) (lapDepth w θ)) :=
  rfl

/-- Angles that differ by full turns correspond to the same depth. -/
theorem lapDepth_add_int_mul (w : List (Fin (n - 1) × Bool)) (θ : ℝ) (a : ℤ) :
    lapDepth w (θ + a * (2 * Real.pi)) = lapDepth w θ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : (θ + a * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + a := by
    field_simp
  rw [lapDepth, lapDepth, h, Int.fract_add_intCast]

/-- After `a` full turns a closed strand lies on the strand of the slot in which it has
arrived. -/
theorem lapStrand_add_int_mul (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) (a : ℤ) :
    lapStrand w k (θ + a * (2 * Real.pi)) = lapStrand w ((strandPerm w ^ a) k) θ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : (θ + a * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + a := by
    field_simp
  rw [lapStrand, lapStrand, h, Int.floor_add_intCast, zpow_add, Equiv.Perm.mul_apply]

/-- The depth is not negative. -/
theorem lapDepth_nonneg (w : List (Fin (n - 1) × Bool)) (θ : ℝ) : 0 ≤ lapDepth w θ :=
  mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)

/-! ### Points over each other in cylindrical coordinates -/

/-- Two points at positive distance from the axis lie over each other exactly when they are at
the same distance from the axis and their angles differ by full turns. -/
theorem vertProj_cyl_eq_iff {p p' : ℝ × ℝ} {θ θ' : ℝ} (hp : 0 < p.1) (hp' : 0 < p'.1) :
    Diagram.vertProj (cyl p θ) = Diagram.vertProj (cyl p' θ') ↔
      p.1 = p'.1 ∧ ∃ a : ℤ, θ - θ' = a * (2 * Real.pi) := by
  constructor
  · intro h
    have h3 : cyl (p.1, 0) θ = cyl (p'.1, 0) θ' :=
      Diagram.eq_of_vertProj_eq_of_apply_two_eq h rfl
    obtain ⟨h4, h5⟩ := cyl_eq_cyl (p := (p.1, 0)) (p' := (p'.1, 0)) hp hp' h3
    exact ⟨(Prod.mk.inj h4).1, h5⟩
  · rintro ⟨h1, a, ha⟩
    have hθ : θ = θ' + a * (2 * Real.pi) := by linarith
    have h3 : cyl (p.1, 0) θ = cyl (p'.1, 0) θ' := by
      rw [hθ, cyl_add_int_mul_two_pi, h1]
    exact (congrArg Diagram.vertProj h3 : _)

/-! ### The radial speed at a crossing -/

/-- Half way through a letter the distance from the axis of a closed strand changes, as a
function of the time, at the rate determined by the speed of the first coordinate of the strand
of the word on which it lies. -/
theorem hasDerivAt_strandPos_fst (w : List (Fin (n - 1) × Bool)) (k : Fin n) (d : ℝ) {s : ℝ}
    (l : Fin w.length) (hl : lapDepth w (d * s) = l + 1 / 2) {v : ℝ}
    (hv : HasDerivAt (fun u => (strand w (lapStrand w k (d * s)) u).re) v (l + 1 / 2)) :
    HasDerivAt (fun t => (strandPos w k (d * t)).1) (-(v * (w.length * (d / (2 * Real.pi)))))
      s := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlen : (0 : ℝ) < w.length := by
    have : 0 < w.length := lt_of_le_of_lt (Nat.zero_le _) l.isLt
    exact_mod_cast this
  set q : ℤ := ⌊d * s / (2 * Real.pi)⌋ with hq
  have hfr : (w.length : ℝ) * (d * s / (2 * Real.pi) - q) = l + 1 / 2 := hl
  have h1 : (q : ℝ) < d * s / (2 * Real.pi) := by
    by_contra hcon
    have hle : d * s / (2 * Real.pi) - q ≤ 0 := by linarith [not_lt.1 hcon]
    have h0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h2 : d * s / (2 * Real.pi) < q + 1 := Int.lt_floor_add_one _
  have hev : (fun t => (strandPos w k (d * t)).1) =ᶠ[nhds s] fun t =>
      (n : ℝ) - (strand w (lapStrand w k (d * s))
        (w.length * (d * t / (2 * Real.pi) - q))).re := by
    have hcont : ContinuousAt (fun t : ℝ => d * t / (2 * Real.pi)) s := by fun_prop
    have hmem : Set.Ioo (q : ℝ) (q + 1) ∈ nhds (d * s / (2 * Real.pi)) := Ioo_mem_nhds h1 h2
    filter_upwards [hcont.preimage_mem_nhds hmem] with t ht
    have hfl : ⌊d * t / (2 * Real.pi)⌋ = q := by
      rw [Int.floor_eq_iff]
      exact ⟨ht.1.le, ht.2⟩
    simp only [strandPos, pagePos, lapStrand, hfl, ← hq, Int.fract]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hin : HasDerivAt (fun t : ℝ => (w.length : ℝ) * (d * t / (2 * Real.pi) - q))
      (w.length * (d / (2 * Real.pi))) s := by
    have h3 := ((((hasDerivAt_id s).const_mul d).div_const (2 * Real.pi)).sub_const
      (q : ℝ)).const_mul (w.length : ℝ)
    simpa using h3
  have hv' : HasDerivAt (fun u => (strand w (lapStrand w k (d * s)) u).re) v
      ((w.length : ℝ) * (d * s / (2 * Real.pi) - q)) := by
    rw [hfr]
    exact hv
  exact (hv'.comp s hin).const_sub (n : ℝ)

/-- At a crossing the closed strand that comes from the left slot of the letter approaches the
axis: its distance from the axis has the derivative `-(d * w.length / 2)` with respect to the
time, where `d` is the angular speed. -/
theorem hasDerivAt_strandPos_fst_left (w : List (Fin (n - 1) × Bool)) (k : Fin n) (d : ℝ)
    {s : ℝ} (l : Fin w.length) (hl : lapDepth w (d * s) = l + 1 / 2)
    (hsl : (strandPerm (w.take l) (lapStrand w k (d * s))).val = (w.get l).1.val) :
    HasDerivAt (fun t => (strandPos w k (d * t)).1) (-(d * w.length / 2)) s := by
  have h := hasDerivAt_strandPos_fst w k d l hl (hasDerivAt_strand_re_left w _ l hsl)
  have e : -(Real.pi * (w.length * (d / (2 * Real.pi)))) = -(d * w.length / 2) := by
    field_simp
  rw [e] at h
  exact h

/-- At a crossing the closed strand that comes from the right slot of the letter moves away
from the axis: its distance from the axis has the derivative `d * w.length / 2` with respect to
the time, where `d` is the angular speed. -/
theorem hasDerivAt_strandPos_fst_right (w : List (Fin (n - 1) × Bool)) (k : Fin n) (d : ℝ)
    {s : ℝ} (l : Fin w.length) (hl : lapDepth w (d * s) = l + 1 / 2)
    (hsl : (strandPerm (w.take l) (lapStrand w k (d * s))).val = (w.get l).1.val + 1) :
    HasDerivAt (fun t => (strandPos w k (d * t)).1) (d * w.length / 2) s := by
  have h := hasDerivAt_strandPos_fst w k d l hl (hasDerivAt_strand_re_right w _ l hsl)
  have e : -(-Real.pi * (w.length * (d / (2 * Real.pi)))) = d * w.length / 2 := by
    field_simp
  rw [e] at h
  exact h

end ClosedBraid

namespace IsClosedBraidFrom

open ClosedBraid Diagram

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The period of the base slot of a component is positive. -/
theorem period_pos (_ : IsClosedBraidFrom w f L) (c : Fin m) :
    (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
  exact_mod_cast minimalPeriod_pos (strandPerm w) (f c)

/-- A point of a closed braid, in terms of the strand of the word on which it lies and of its
depth. -/
theorem apply_eq_cyl (h : IsClosedBraidFrom w f L) (c : Fin m) (t : ℝ) :
    L c t = cyl (pagePos n (strand w
        (lapStrand w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
        (lapDepth w (Function.minimalPeriod (strandPerm w) (f c) * t))))
      (Function.minimalPeriod (strandPerm w) (f c) * t) :=
  h.2 c t

/-- The height of a point of a closed braid. -/
theorem apply_two (h : IsClosedBraidFrom w f L) (c : Fin m) (t : ℝ) :
    L c t 2 = -(strand w (lapStrand w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
      (lapDepth w (Function.minimalPeriod (strandPerm w) (f c) * t))).im := by
  rw [h.apply_eq_cyl c t]
  rfl

/-- **Points of a closed braid over each other.** Two points of a closed braid have the same
vertical projection exactly when their angles differ by full turns and the strands of the word
on which they lie have, at their common depth, the same first coordinate. -/
theorem vertProj_eq_iff (h : IsClosedBraidFrom w f L) (i j : Fin m) (s t : ℝ) :
    vertProj (L i s) = vertProj (L j t) ↔
      (∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
        Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi)) ∧
      (strand w (lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s))
          (lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s))).re =
        (strand w (lapStrand w (f j) (Function.minimalPeriod (strandPerm w) (f j) * t))
          (lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s))).re := by
  have hp : ∀ (c : Fin m) (t : ℝ), 0 < (pagePos n (strand w
      (lapStrand w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
      (lapDepth w (Function.minimalPeriod (strandPerm w) (f c) * t)))).1 := fun c t =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w (f c) _)
  rw [h.apply_eq_cyl i s, h.apply_eq_cyl j t, vertProj_cyl_eq_iff (hp i s) (hp j t)]
  have key : ∀ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
      Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi) →
      lapDepth w (Function.minimalPeriod (strandPerm w) (f j) * t) =
        lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s) := by
    intro a ha
    have : Function.minimalPeriod (strandPerm w) (f i) * s =
        Function.minimalPeriod (strandPerm w) (f j) * t + a * (2 * Real.pi) := by linarith
    rw [this, lapDepth_add_int_mul]
  simp only [pagePos]
  constructor
  · rintro ⟨h1, a, ha⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [key a ha] at h1
    linarith
  · rintro ⟨⟨a, ha⟩, h1⟩
    refine ⟨?_, a, ha⟩
    rw [key a ha]
    linarith

/-- Two parameters are the same point of a closed braid exactly when their angles differ by full
turns and they lie on the same strand of the word. -/
theorem sameParam_iff (h : IsClosedBraidFrom w f L) (i j : Fin m) (s t : ℝ) :
    SameParam i j s t ↔
      (∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
        Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi)) ∧
      lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s) =
        lapStrand w (f j) (Function.minimalPeriod (strandPerm w) (f j) * t) := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    have hs : s = t + k * (2 * Real.pi) := by linarith
    have hang : Function.minimalPeriod (strandPerm w) (f i) * s =
        Function.minimalPeriod (strandPerm w) (f i) * t +
          ((Function.minimalPeriod (strandPerm w) (f i) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hs]
      push_cast
      ring
    refine ⟨⟨Function.minimalPeriod (strandPerm w) (f i) * k, by rw [hang]; ring⟩, ?_⟩
    rw [hang, lapStrand_add_int_mul]
    congr 1
    rw [zpow_mul, zpow_natCast]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply _ _) k
  · rintro ⟨⟨a, ha⟩, hk⟩
    have hang : Function.minimalPeriod (strandPerm w) (f i) * s =
        Function.minimalPeriod (strandPerm w) (f j) * t + a * (2 * Real.pi) := by linarith
    have hd : lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s) =
        lapDepth w (Function.minimalPeriod (strandPerm w) (f j) * t) := by
      rw [hang, lapDepth_add_int_mul]
    have hL : L i s = L j t := by
      rw [h.apply_eq_cyl i s, h.apply_eq_cyl j t, hk, hd, hang, cyl_add_int_mul_two_pi]
    exact L.injective hL

/-- **The crossings of a closed braid, seen from above.** Two distinct points of a closed braid
of the word `w` lie over each other exactly when their angles differ by full turns, their
common depth is half way through a letter of `w`, and the strands of the word on which they lie
occupy, at the top of this letter, the two slots that it exchanges. -/
theorem vertProj_eq_and_not_sameParam_iff (h : IsClosedBraidFrom w f L) (i j : Fin m)
    (s t : ℝ) :
    vertProj (L i s) = vertProj (L j t) ∧ ¬ SameParam i j s t ↔
      (∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
        Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi)) ∧
      ∃ l : Fin w.length,
        lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s) = l + 1 / 2 ∧
        ((strandPerm (w.take l) (lapStrand w (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * s))).val = (w.get l).1.val ∧
            (strandPerm (w.take l) (lapStrand w (f j)
              (Function.minimalPeriod (strandPerm w) (f j) * t))).val = (w.get l).1.val + 1 ∨
          (strandPerm (w.take l) (lapStrand w (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * s))).val = (w.get l).1.val + 1 ∧
            (strandPerm (w.take l) (lapStrand w (f j)
              (Function.minimalPeriod (strandPerm w) (f j) * t))).val = (w.get l).1.val) := by
  rw [h.vertProj_eq_iff, h.sameParam_iff]
  constructor
  · rintro ⟨⟨ha, hre⟩, hns⟩
    have hne : lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s) ≠
        lapStrand w (f j) (Function.minimalPeriod (strandPerm w) (f j) * t) :=
      fun hk => hns ⟨ha, hk⟩
    exact ⟨ha, (strand_re_eq_iff w hne _).1 hre⟩
  · rintro ⟨ha, l, hl, hsl⟩
    have hne : lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s) ≠
        lapStrand w (f j) (Function.minimalPeriod (strandPerm w) (f j) * t) := by
      intro hk
      rw [hk] at hsl
      rcases hsl with hsl | hsl <;> omega
    exact ⟨⟨ha, (strand_re_eq_iff w hne _).2 ⟨l, hl, hsl⟩⟩, fun hsp => hne hsp.2⟩

/-! ### The tangents at a crossing -/

/-- Two points of a closed braid whose angles differ by full turns are at the same depth. -/
theorem lapDepth_eq_of_angle (_ : IsClosedBraidFrom w f L) {i j : Fin m} {s t : ℝ}
    (ha : ∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
      Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi)) :
    lapDepth w (Function.minimalPeriod (strandPerm w) (f j) * t) =
      lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s) := by
  obtain ⟨a, ha⟩ := ha
  have : Function.minimalPeriod (strandPerm w) (f i) * s =
      Function.minimalPeriod (strandPerm w) (f j) * t + a * (2 * Real.pi) := by linarith
  rw [this, lapDepth_add_int_mul]

/-- **The sign of a crossing of a closed braid.** At a crossing, half way through a letter, the
tangent of the projection of the strand that comes from the left slot of the letter, followed
by the tangent of the projection of the strand that comes from the right slot, is a negative
pair: the determinant is `-(r * d * d' * w.length)`, where `r` is the distance from the axis
and `d`, `d'` are the angular speeds of the two components. -/
theorem planeDet_deriv_neg (h : IsClosedBraidFrom w f L) {i j : Fin m} {s t : ℝ}
    (ha : ∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f i) * s -
      Function.minimalPeriod (strandPerm w) (f j) * t = a * (2 * Real.pi))
    (l : Fin w.length)
    (hl : lapDepth w (Function.minimalPeriod (strandPerm w) (f i) * s) = l + 1 / 2)
    (hi : (strandPerm (w.take l) (lapStrand w (f i)
      (Function.minimalPeriod (strandPerm w) (f i) * s))).val = (w.get l).1.val)
    (hj : (strandPerm (w.take l) (lapStrand w (f j)
      (Function.minimalPeriod (strandPerm w) (f j) * t))).val = (w.get l).1.val + 1) :
    planeDet (vertProj (deriv (L i) s)) (vertProj (deriv (L j) t)) < 0 := by
  have hl' : lapDepth w (Function.minimalPeriod (strandPerm w) (f j) * t) = l + 1 / 2 := by
    rw [h.lapDepth_eq_of_angle ha, hl]
  have hA := h.period_pos i
  have hB := h.period_pos j
  set A : ℝ := ((Function.minimalPeriod (strandPerm w) (f i) : ℕ) : ℝ) with hAdef
  set B : ℝ := ((Function.minimalPeriod (strandPerm w) (f j) : ℕ) : ℝ) with hBdef
  have hW : (0 : ℝ) < w.length := by
    have : 0 < w.length := lt_of_le_of_lt (Nat.zero_le _) l.isLt
    exact_mod_cast this
  have hfi : L i = fun t : ℝ => cyl (strandPos w (f i) (A * t)) (A * t) := funext (h.2 i)
  have hfj : L j = fun t : ℝ => cyl (strandPos w (f j) (B * t)) (B * t) := funext (h.2 j)
  have hri := (hasDerivAt_strandPos_fst_left w (f i) A l hl hi).deriv
  have hrj := (hasDerivAt_strandPos_fst_right w (f j) B l hl' hj).deriv
  obtain ⟨xi, yi⟩ := deriv_cyl_apply (contDiff_strandPos w (f i)) A s
  obtain ⟨xj, yj⟩ := deriv_cyl_apply (contDiff_strandPos w (f j)) B t
  rw [hri] at xi yi
  rw [hrj] at xj yj
  have hRi : (strandPos w (f i) (A * s)).1 = (n : ℝ) - ((w.get l).1.val + 1 / 2) := by
    rw [strandPos_eq_pagePos, hl]
    simp only [pagePos]
    rw [strand_mid_re w _ l (Or.inl hi)]
  have hRj : (strandPos w (f j) (B * t)).1 = (n : ℝ) - ((w.get l).1.val + 1 / 2) := by
    rw [strandPos_eq_pagePos, hl']
    simp only [pagePos]
    rw [strand_mid_re w _ l (Or.inr hj)]
  have hR : (0 : ℝ) < (n : ℝ) - ((w.get l).1.val + 1 / 2) := by
    rw [← hRi]
    exact lt_of_lt_of_le one_pos (one_le_strandPos_fst w (f i) _)
  obtain ⟨a, ha⟩ := ha
  have hang : A * s = B * t + a * (2 * Real.pi) := by linarith
  have hcos : Real.cos (A * s) = Real.cos (B * t) := by
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (A * s) = Real.sin (B * t) := by
    rw [hang, Real.sin_add_int_mul_two_pi]
  rw [hRi, hcos, hsin] at xi yi
  rw [hRj] at xj yj
  have hcs := Real.cos_sq_add_sin_sq (B * t)
  have hdet : planeDet (vertProj (deriv (L i) s)) (vertProj (deriv (L j) t)) =
      -(((n : ℝ) - ((w.get l).1.val + 1 / 2)) * A * B * w.length) := by
    have e0 : ∀ v : EuclideanSpace ℝ (Fin 3), vertProj v 0 = v 0 := fun v => by simp [vertProj]
    have e1 : ∀ v : EuclideanSpace ℝ (Fin 3), vertProj v 1 = v 1 := fun v => by simp [vertProj]
    rw [planeDet, e0, e1, e0, e1, hfi, hfj, xi, yi, xj, yj]
    linear_combination (-(((n : ℝ) - ((w.get l).1.val + 1 / 2)) * A * B * w.length)) * hcs
  rw [hdet]
  have : 0 < ((n : ℝ) - ((w.get l).1.val + 1 / 2)) * A * B * w.length := by positivity
  linarith

/-! ### General position -/

/-- The vertical projection of a closed braid is an immersed curve. -/
theorem vertProj_deriv_ne_zero (h : IsClosedBraidFrom w f L) (c : Fin m) (t : ℝ) :
    vertProj (deriv (L c) t) ≠ 0 := by
  intro h0
  have hpos := IsClosedBraid.angular_velocity_pos ⟨f, h⟩ c t
  have e0 : deriv (L c) t 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    simpa [vertProj] using this
  have e1 : deriv (L c) t 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simpa [vertProj] using this
  rw [e0, e1] at hpos
  simp at hpos

/-- Two distinct points of a closed braid that lie over each other have linearly independent
tangents in the projection. -/
theorem linearIndependent_deriv (h : IsClosedBraidFrom w f L) (i j : Fin m) (s t : ℝ)
    (he : vertProj (L i s) = vertProj (L j t)) (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
  obtain ⟨ha, l, hl, hsl⟩ := (h.vertProj_eq_and_not_sameParam_iff i j s t).1 ⟨he, hne⟩
  apply linearIndependent_of_planeDet_ne_zero
  rcases hsl with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact (h.planeDet_deriv_neg ha l hl hi hj).ne
  · have ha' : ∃ a : ℤ, Function.minimalPeriod (strandPerm w) (f j) * t -
        Function.minimalPeriod (strandPerm w) (f i) * s = a * (2 * Real.pi) := by
      obtain ⟨a, ha⟩ := ha
      exact ⟨-a, by push_cast; linarith⟩
    have hl' : lapDepth w (Function.minimalPeriod (strandPerm w) (f j) * t) = l + 1 / 2 := by
      rw [h.lapDepth_eq_of_angle ha, hl]
    have hneg := h.planeDet_deriv_neg ha' l hl' hj hi
    rw [planeDet_swap] at hneg
    intro h0
    rw [h0] at hneg
    simp at hneg

/-- No three distinct points of a closed braid lie over each other. -/
theorem no_triple (h : IsClosedBraidFrom w f L) (i j k : Fin m) (s t u : ℝ)
    (h1 : vertProj (L i s) = vertProj (L j t)) (h2 : vertProj (L j t) = vertProj (L k u)) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  obtain ⟨ha1, hre1⟩ := (h.vertProj_eq_iff i j s t).1 h1
  obtain ⟨ha3, hre3⟩ := (h.vertProj_eq_iff i k s u).1 (h1.trans h2)
  obtain ⟨ha2, -⟩ := (h.vertProj_eq_iff j k t u).1 h2
  have ne1 : lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s) ≠
      lapStrand w (f j) (Function.minimalPeriod (strandPerm w) (f j) * t) :=
    fun e => n1 ((h.sameParam_iff i j s t).2 ⟨ha1, e⟩)
  have ne3 : lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s) ≠
      lapStrand w (f k) (Function.minimalPeriod (strandPerm w) (f k) * u) :=
    fun e => n3 ((h.sameParam_iff i k s u).2 ⟨ha3, e⟩)
  exact n2 ((h.sameParam_iff j k t u).2 ⟨ha2, eq_of_strand_re_eq w ne1 ne3 hre1 hre3⟩)

/-! ### The plane diagram -/

/-- The plane diagram of a closed braid: its vertical projection, the higher strand passing over
at every crossing. -/
noncomputable def planeDiagram (h : IsClosedBraidFrom w f L) : PlaneDiagram m :=
  PlaneDiagram.ofLink L h.vertProj_deriv_ne_zero h.linearIndependent_deriv h.no_triple

/-- The curves of the plane diagram of a closed braid are the vertical projections of its
components. -/
theorem planeDiagram_apply (h : IsClosedBraidFrom w f L) (c : Fin m) (t : ℝ) :
    h.planeDiagram c t = vertProj (L c t) :=
  rfl

/-- The plane diagram of a closed braid is the vertical projection of the closed braid. -/
theorem isProjectionOf_planeDiagram (h : IsClosedBraidFrom w f L) :
    h.planeDiagram.IsProjectionOf L :=
  PlaneDiagram.isProjectionOf_ofLink L _ _ _

/-- The plane diagram of a closed braid is a diagram of the closed braid. -/
theorem isDiagramOf_planeDiagram (h : IsClosedBraidFrom w f L) :
    h.planeDiagram.IsDiagramOf L :=
  PlaneDiagram.isDiagramOf_ofLink L _ _ _

/-! ### The points of a closed braid on a given strand -/

/-- Every strand of the word carries, at every angle, a point of the closed braid: there is a
parameter on some component whose angle differs from `θ` by full turns and that lies on the
strand `κ` of the word. -/
theorem exists_param (h : IsClosedBraidFrom w f L) (κ : Fin n) (θ : ℝ) :
    ∃ (c : Fin m) (t : ℝ),
      (∃ a : ℤ, θ - Function.minimalPeriod (strandPerm w) (f c) * t = a * (2 * Real.pi)) ∧
      lapStrand w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t) = κ := by
  obtain ⟨c, ⟨e, he⟩, -⟩ := h.1 κ
  have hd := (h.period_pos c).ne'
  refine ⟨c, (θ + ((e - ⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)) /
    Function.minimalPeriod (strandPerm w) (f c), ⟨⌊θ / (2 * Real.pi)⌋ - e, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ hd]
    push_cast
    ring
  · rw [mul_div_cancel₀ _ hd, lapStrand_add_int_mul, lapStrand, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← he]
    congr 2
    ring

end IsClosedBraidFrom

end Braid
