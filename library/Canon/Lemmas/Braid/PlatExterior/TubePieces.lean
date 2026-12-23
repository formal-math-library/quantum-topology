/-
The cylinders that make up the tubes of the exterior of the trivial plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Manifold

/-!
# Half tubes

Above and below the middle level every tube of the exterior of the empty word is a straight
cylinder over a free end or a bent cylinder over a pair.  `arc m P u s` follows such a cylinder
from the point `P + u` of the middle level, `s` running through `[0, 1]`; its second coordinate
is the distance from that level.

## Main definitions

* `Braid.PlatExterior.loopPoint`, `Braid.PlatExterior.arc`.

## Main results

* `Braid.PlatExterior.arc_inj`: the cylinders meet only in their ends.
* `Braid.PlatExterior.exists_arc_eq`, `Braid.PlatExterior.exists_straightFun_arc_eq_zero`: they
  make up the part of the boundary off the walls of the box.
-/

noncomputable section

open Set Real
open scoped ComplexConjugate

namespace Braid

namespace PlatExterior

variable {m r i j P Q : ℕ} {u u' : ℂ} {s s' : ℝ}

/-- The angle of the bend of a bent cylinder. -/
def bendAngle (s : ℝ) : ℝ :=
  π * max 0 (min 1 (2 * s - 1 / 2))

/-- The distance from the middle level along a bent cylinder of radius `ρ` of the bend. -/
def bendDepth (ρ s : ℝ) : ℝ :=
  min 1 (min (4 * s) (4 * (1 - s))) + ρ * sin (bendAngle s)

/-- The point of the cylinder of the pair `i` which starts at its second place. -/
def loopPoint (m i : ℕ) (u : ℂ) (s : ℝ) : ℂ × ℝ :=
  (⟨pairCentre m i + (1 / 2 + u.re) * cos (bendAngle s), u.im⟩, bendDepth (1 / 2 + u.re) s)

/-- The point of the cylinder which starts at the place `P`. -/
def arc (m P : ℕ) (u : ℂ) (s : ℝ) : ℂ × ℝ :=
  if P < m then ((P : ℂ) + u, 2 * s)
  else if (P - m) % 2 = 0 then loopPoint m ((P - m) / 2) (-conj u) (1 - s)
  else loopPoint m ((P - m) / 2) u s

/-- The angle of a bend lies between `0` and `π`. -/
theorem bendAngle_mem (s : ℝ) : bendAngle s ∈ Icc 0 π := by
  refine ⟨mul_nonneg pi_pos.le (le_max_left _ _), ?_⟩
  have h : max 0 (min 1 (2 * s - 1 / 2)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
  simpa [bendAngle] using mul_le_mul_of_nonneg_left h pi_pos.le

/-- The sine of the angle of a bend is non-negative. -/
theorem sin_bendAngle_nonneg (s : ℝ) : 0 ≤ sin (bendAngle s) :=
  sin_nonneg_of_nonneg_of_le_pi (bendAngle_mem s).1 (bendAngle_mem s).2

/-- The three parts of a bent cylinder. -/
theorem bend_cases (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s ≤ 1 / 4 ∧ bendAngle s = 0 ∧ min 1 (min (4 * s) (4 * (1 - s))) = 4 * s) ∨
      (s ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ bendAngle s = π * (2 * s - 1 / 2) ∧
        min 1 (min (4 * s) (4 * (1 - s))) = 1) ∨
      (3 / 4 ≤ s ∧ bendAngle s = π ∧ min 1 (min (4 * s) (4 * (1 - s))) = 4 * (1 - s)) := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases le_or_gt s (1 / 4) with h1 | h1
  · refine Or.inl ⟨h1, ?_, ?_⟩
    · rw [bendAngle, min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
    · rw [min_eq_left (by linarith : 4 * s ≤ 4 * (1 - s)), min_eq_right (by linarith)]
  rcases lt_or_ge s (3 / 4) with h2 | h2
  · refine Or.inr (Or.inl ⟨⟨h1, h2⟩, ?_, ?_⟩)
    · rw [bendAngle, min_eq_right (by linarith), max_eq_right (by linarith)]
    · exact min_eq_left (le_min (by linarith) (by linarith))
  · refine Or.inr (Or.inr ⟨h2, ?_, ?_⟩)
    · rw [bendAngle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · rw [min_eq_right (by linarith : 4 * (1 - s) ≤ 4 * s), min_eq_right (by linarith)]

/-- Both coordinates of a vector of length `1/8` are at most `1/8` in absolute value. -/
theorem norm_eighth_bounds (hu : ‖u‖ = 1 / 8) : |u.re| ≤ 1 / 8 ∧ |u.im| ≤ 1 / 8 :=
  ⟨hu ▸ Complex.abs_re_le_norm u, hu ▸ Complex.abs_im_le_norm u⟩

/-- A bent cylinder starts at the second place of its pair. -/
theorem loopPoint_zero (m i : ℕ) (u : ℂ) :
    loopPoint m i u 0 = (((m + 2 * i + 1 : ℕ) : ℂ) + u, 0) := by
  have h : bendAngle 0 = 0 := by
    rw [bendAngle, min_eq_right (by norm_num), max_eq_left (by norm_num), mul_zero]
  refine Prod.ext ?_ ?_
  · refine Complex.ext ?_ ?_
    · simp [loopPoint, h, pairCentre]; ring
    · simp [loopPoint]
  · simp [loopPoint, bendDepth, h]

/-- A bent cylinder ends at the first place of its pair with the vector reflected. -/
theorem loopPoint_one (m i : ℕ) (u : ℂ) :
    loopPoint m i u 1 = (((m + 2 * i : ℕ) : ℂ) + -conj u, 0) := by
  have h : bendAngle 1 = π := by
    rw [bendAngle, min_eq_left (by norm_num), max_eq_right zero_le_one, mul_one]
  refine Prod.ext ?_ ?_
  · refine Complex.ext ?_ ?_
    · simp [loopPoint, h, pairCentre]; ring
    · simp [loopPoint]
  · simp [loopPoint, bendDepth, h]

/-- A bent cylinder is continuous in vector and parameter. -/
theorem continuous_loopPoint (m i : ℕ) :
    Continuous fun p : ℂ × ℝ => loopPoint m i p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℝ => bendAngle p.2 := by unfold bendAngle; fun_prop
  have h2 : Continuous fun p : ℂ × ℝ =>
      Complex.equivRealProdCLM.symm
        (pairCentre m i + (1 / 2 + p.1.re) * cos (bendAngle p.2), p.1.im) := by fun_prop
  have h3 : Continuous fun p : ℂ × ℝ => bendDepth (1 / 2 + p.1.re) p.2 := by
    unfold bendDepth
    fun_prop
  refine (h2.prodMk h3).congr fun p => Prod.ext ?_ rfl
  exact Complex.ext (by simp [loopPoint]) (by simp [loopPoint])

/-- A half tube is continuous in vector and parameter. -/
theorem continuous_arc (m P : ℕ) : Continuous fun p : ℂ × ℝ => arc m P p.1 p.2 := by
  unfold arc
  split_ifs
  · fun_prop
  · exact (continuous_loopPoint m _).comp (f := fun p : ℂ × ℝ => (-conj p.1, 1 - p.2))
      (by fun_prop)
  · exact continuous_loopPoint m _

/-- A bent cylinder has distance at most `13/8` from the middle level and meets it only at its
ends. -/
theorem loopPoint_snd_bounds (hu : ‖u‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (loopPoint m i u s).2 ∧ (loopPoint m i u s).2 ≤ 13 / 8 ∧
      ((loopPoint m i u s).2 = 0 → s = 0 ∨ s = 1) := by
  obtain ⟨h1, -⟩ := norm_eighth_bounds hu
  rw [abs_le] at h1
  have h2 := sin_bendAngle_nonneg s
  have h3 := sin_le_one (bendAngle s)
  have h4 : 0 ≤ min 1 (min (4 * s) (4 * (1 - s))) :=
    le_min zero_le_one (le_min (by linarith [hs.1]) (by linarith [hs.2]))
  have h5 := min_le_left 1 (min (4 * s) (4 * (1 - s)))
  simp only [loopPoint, bendDepth]
  refine ⟨by nlinarith, by nlinarith, fun h => ?_⟩
  rcases bend_cases s hs with ⟨-, g1, g2⟩ | ⟨-, -, g2⟩ | ⟨-, g1, g2⟩
  · rw [g1, g2, sin_zero] at h
    exact Or.inl (by linarith)
  · rw [g2] at h
    nlinarith
  · rw [g1, g2, sin_pi] at h
    exact Or.inr (by linarith)

/-- A bent cylinder has the distance `1 / 2 + u.re` from the axis of its pair. -/
theorem loopRadius_loopPoint (hu : ‖u‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ × ℝ}
    (hq : q.1 = (loopPoint m i u s).1) (hz : |q.2| = (loopPoint m i u s).2) :
    loopRadius m i q = 1 / 2 + u.re := by
  obtain ⟨h1, -⟩ := norm_eighth_bounds hu
  rw [abs_le] at h1
  rw [loopRadius, hq, hz]
  simp only [loopPoint, bendDepth, add_sub_cancel_left]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
  rcases bend_cases s hs with ⟨g0, g1, g2⟩ | ⟨-, -, g2⟩ | ⟨g0, g1, g2⟩
  · rw [g1, g2, sin_zero, cos_zero, max_eq_left (by linarith)]
    ring
  · rw [g2, add_sub_cancel_left,
      max_eq_right (mul_nonneg (by linarith) (sin_bendAngle_nonneg s))]
    linear_combination (1 / 2 + u.re) ^ 2 * sin_sq_add_cos_sq (bendAngle s)
  · rw [g1, g2, sin_pi, cos_pi, max_eq_left (by linarith)]
    ring

/-- Bent cylinders lie on the zero set of the function of their pair. -/
theorem loopFun_loopPoint (hu : ‖u‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ × ℝ}
    (hq : q.1 = (loopPoint m i u s).1) (hz : |q.2| = (loopPoint m i u s).2) :
    loopFun m i q = 0 := by
  have h := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at h
  rw [loopFun, loopRadius_loopPoint hu hs hq hz, hq]
  simp only [loopPoint]
  linear_combination -h

/-- Points near the centres of two pairs determine the same pair. -/
theorem eq_of_abs_pairCentre_le {x : ℝ} (hi : |x - pairCentre m i| ≤ 5 / 8)
    (hj : |x - pairCentre m j| ≤ 5 / 8) : i = j := by
  rw [abs_le, pairCentre] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with g | g
  · linarith [(by exact_mod_cast g : (i : ℝ) + 1 ≤ j)]
  · linarith [(by exact_mod_cast g : (j : ℝ) + 1 ≤ i)]

/-- A bent cylinder stays within `5/8` of the centre of its pair and `1/8` of the real line. -/
theorem abs_loopPoint_re_le (hu : ‖u‖ = 1 / 8) :
    |(loopPoint m i u s).1.re - pairCentre m i| ≤ 5 / 8 ∧
      |(loopPoint m i u s).1.im| ≤ 1 / 8 := by
  obtain ⟨h1, h2⟩ := norm_eighth_bounds hu
  refine ⟨?_, h2⟩
  simp only [loopPoint, add_sub_cancel_left, abs_mul]
  rw [abs_le] at h1
  calc |1 / 2 + u.re| * |cos (bendAngle s)| ≤ |1 / 2 + u.re| * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _ ≤ 5 / 8 := by rw [mul_one, abs_le]; constructor <;> linarith

/-- Bent cylinders are disjoint and embedded. -/
theorem loopPoint_inj (hu : ‖u‖ = 1 / 8) (hu' : ‖u'‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (he : loopPoint m i u s = loopPoint m j u' s') :
    i = j ∧ u = u' ∧ s = s' := by
  obtain rfl : i = j := eq_of_abs_pairCentre_le (abs_loopPoint_re_le hu).1
    (by rw [he]; exact (abs_loopPoint_re_le hu').1)
  refine ⟨rfl, ?_⟩
  have hz := (loopPoint_snd_bounds (m := m) (i := i) hu hs).1
  have h1 := loopRadius_loopPoint hu hs (q := loopPoint m i u s) rfl (abs_of_nonneg hz)
  have h2 := loopRadius_loopPoint hu' hs' (q := loopPoint m i u s) (by rw [he])
    (by rw [abs_of_nonneg hz, he])
  obtain rfl : u = u' := Complex.ext (by linarith) (by
    have := congrArg (fun p : ℂ × ℝ => p.1.im) he
    simpa [loopPoint] using this)
  refine ⟨rfl, ?_⟩
  have hρ : 1 / 2 + u.re ≠ 0 := by
    obtain ⟨g, -⟩ := norm_eighth_bounds hu
    rw [abs_le] at g
    linarith
  have hθ : bendAngle s = bendAngle s' := by
    refine injOn_cos (bendAngle_mem s) (bendAngle_mem s') (mul_left_cancel₀ hρ ?_)
    have := congrArg (fun p : ℂ × ℝ => p.1.re) he
    simpa [loopPoint] using this
  have hd := congrArg Prod.snd he
  simp only [loopPoint, bendDepth, ← hθ] at hd
  rcases bend_cases s hs with ⟨a0, a1, a2⟩ | ⟨⟨a0, a0'⟩, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
    rcases bend_cases s' hs' with ⟨b0, b1, b2⟩ | ⟨⟨b0, b0'⟩, b1, b2⟩ | ⟨b0, b1, b2⟩ <;>
    rw [a2, b2] at hd <;> rw [a1, b1] at hθ <;> nlinarith [pi_pos]

/-- Every point of the tube of a pair is on its bent cylinder. -/
theorem exists_loopPoint_eq {q : ℂ × ℝ} (h : loopFun m i q = 0) :
    ∃ u : ℂ, ‖u‖ = 1 / 8 ∧ ∃ s ∈ Icc (0 : ℝ) 1, loopPoint m i u s = (q.1, |q.2|) := by
  obtain ⟨-, -, hz, hρ⟩ := bounds_of_loopFun_nonpos h.le
  set ρ := loopRadius m i q with hρdef
  set d := q.1.re - pairCentre m i with hd
  have hsq : d ^ 2 + max 0 (|q.2| - 1) ^ 2 = ρ ^ 2 := by
    rw [hρdef, loopRadius, Real.sq_sqrt (by positivity)]
  have hρ0 : 0 < ρ := by linarith
  refine ⟨⟨ρ - 1 / 2, q.1.im⟩, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk]
    rw [loopFun, ← hρdef] at h
    linear_combination h
  -- the bend, then the two straight parts
  rcases lt_or_ge 1 |q.2| with h1 | h1
  · rw [max_eq_right (by linarith)] at hsq
    set θ := arccos (d / ρ) with hθ
    have hdρ : |d / ρ| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ0, div_le_one hρ0, ← sq_le_sq₀ (abs_nonneg _) hρ0.le, sq_abs]
      nlinarith
    rw [abs_le] at hdρ
    have hcos : cos θ = d / ρ := cos_arccos hdρ.1 hdρ.2
    have hsin : ρ * sin θ = |q.2| - 1 := by
      rw [← sq_eq_sq₀ (mul_nonneg hρ0.le (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _)
        (arccos_le_pi _))) (by linarith), mul_pow, sin_sq, hcos]
      field_simp
      linarith
    have hr0 : 0 ≤ θ / π := div_nonneg (arccos_nonneg _) pi_pos.le
    have hr1 : θ / π ≤ 1 := (div_le_one pi_pos).2 (arccos_le_pi _)
    refine ⟨(θ / π + 1 / 2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hang : bendAngle ((θ / π + 1 / 2) / 2) = θ := by
      rw [bendAngle, show 2 * ((θ / π + 1 / 2) / 2) - 1 / 2 = θ / π by ring, min_eq_right hr1,
        max_eq_right hr0, mul_div_cancel₀ _ pi_ne_zero]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp only [loopPoint]
      rw [hang, hcos, show 1 / 2 + (ρ - 1 / 2) = ρ by ring, mul_div_cancel₀ _ hρ0.ne', hd]
      ring
    · simp [loopPoint]
    · simp only [loopPoint, bendDepth, hang]
      rw [min_eq_left (le_min (by linarith) (by linarith)), show 1 / 2 + (ρ - 1 / 2) = ρ by ring,
        hsin]
      ring
  · rw [max_eq_left (by linarith), zero_pow two_ne_zero, add_zero] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hd' | hd'
    · have h0 : |q.2| / 4 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
      refine ⟨|q.2| / 4, h0, ?_⟩
      rcases bend_cases _ h0 with ⟨-, g1, g2⟩ | ⟨⟨g, -⟩, -⟩ | ⟨g, -⟩
      · refine Prod.ext (Complex.ext ?_ ?_) ?_
        · simp [loopPoint, g1]; linarith
        · simp [loopPoint]
        · simp only [loopPoint, bendDepth, g1, g2, sin_zero]; ring
      all_goals linarith
    · have h0 : 1 - |q.2| / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [abs_nonneg q.2]⟩
      refine ⟨1 - |q.2| / 4, h0, ?_⟩
      rcases bend_cases _ h0 with ⟨g, -⟩ | ⟨⟨-, g⟩, -⟩ | ⟨-, g1, g2⟩
      rotate_left 2
      · refine Prod.ext (Complex.ext ?_ ?_) ?_
        · simp [loopPoint, g1]; linarith
        · simp [loopPoint]
        · simp only [loopPoint, bendDepth, g1, g2, sin_pi]; ring
      all_goals linarith

/-! ### The cylinder starting at a place -/

/-- Reflection in the imaginary axis keeps the length. -/
theorem norm_neg_conj (u : ℂ) : ‖-conj u‖ = ‖u‖ := by rw [norm_neg, Complex.norm_conj]

/-- A place is a free end or an end of a pair. -/
theorem place_cases (m P : ℕ) :
    P < m ∨ ∃ i, (P = m + 2 * i ∨ P = m + 2 * i + 1) :=
  (lt_or_ge P m).imp id fun h => ⟨(P - m) / 2, by omega⟩

/-- Over a free place the half tube is straight. -/
theorem arc_of_lt (h : P < m) (u : ℂ) (s : ℝ) : arc m P u s = ((P : ℂ) + u, 2 * s) := if_pos h

/-- At the first place of a pair the half tube is the bend run backwards. -/
theorem arc_first (m i : ℕ) (u : ℂ) (s : ℝ) :
    arc m (m + 2 * i) u s = loopPoint m i (-conj u) (1 - s) := by
  rw [arc, if_neg (by omega), if_pos (by omega), show (m + 2 * i - m) / 2 = i by omega]

/-- At the second place of a pair the half tube is the bend. -/
theorem arc_second (m i : ℕ) (u : ℂ) (s : ℝ) :
    arc m (m + 2 * i + 1) u s = loopPoint m i u s := by
  rw [arc, if_neg (by omega), if_neg (by omega), show (m + 2 * i + 1 - m) / 2 = i by omega]

/-- A half tube starts at its point of the middle level. -/
theorem arc_zero (m P : ℕ) (u : ℂ) : arc m P u 0 = ((P : ℂ) + u, 0) := by
  rcases place_cases m P with h | ⟨i, rfl | rfl⟩
  · rw [arc_of_lt h, mul_zero]
  · rw [arc_first, sub_zero, loopPoint_one]
    simp
  · rw [arc_second, loopPoint_zero]

/-- A bent cylinder read from its other end. -/
theorem arc_pairPartner (h : m ≤ P) (u : ℂ) (s : ℝ) :
    arc m (pairPartner m P) (-conj u) (1 - s) = arc m P u s := by
  rcases place_cases m P with h' | ⟨i, rfl | rfl⟩
  · omega
  · rw [show pairPartner m (m + 2 * i) = m + 2 * i + 1 by simp [pairPartner],
      arc_second, arc_first]
  · rw [show pairPartner m (m + 2 * i + 1) = m + 2 * i by
      rw [pairPartner, if_neg (by omega), if_neg (by omega)]; omega, arc_first, arc_second]
    simp

/-- A bent half tube ends at the partner place with the vector reflected. -/
theorem arc_one (h : m ≤ P) (u : ℂ) :
    arc m P u 1 = ((pairPartner m P : ℂ) + -conj u, 0) := by
  rw [← arc_pairPartner h, sub_self, arc_zero]

/-- A half tube has distance at most `2` from the middle level and reaches `0` and `2` only at
its ends. -/
theorem arc_snd_bounds (hu : ‖u‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (arc m P u s).2 ∧ (arc m P u s).2 ≤ 2 ∧
      ((arc m P u s).2 = 0 → s = 0 ∨ m ≤ P ∧ s = 1) ∧
      ((arc m P u s).2 = 2 → P < m ∧ s = 1) := by
  rcases place_cases m P with h | ⟨i, rfl | rfl⟩
  · rw [arc_of_lt h]
    exact ⟨by linarith [hs.1], by linarith [hs.2], fun e => Or.inl (by simpa using e),
      fun e => ⟨h, by simpa using e⟩⟩
  · rw [arc_first]
    obtain ⟨h1, h2, h3⟩ := loopPoint_snd_bounds (m := m) (i := i)
      ((norm_neg_conj u).trans hu) (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨h1, by linarith, fun e => (h3 e).symm.imp (fun g => by linarith)
      (fun g => ⟨by omega, by linarith⟩), fun e => by linarith⟩
  · rw [arc_second]
    obtain ⟨h1, h2, h3⟩ := loopPoint_snd_bounds (m := m) (i := i) hu hs
    exact ⟨h1, by linarith, fun e => (h3 e).imp_right (fun g => ⟨by omega, g⟩),
      fun e => by linarith⟩

/-- A half tube stays within the stated bounds about its place. -/
theorem abs_arc_fst_le (hu : ‖u‖ = 1 / 8) :
    (P : ℝ) - 9 / 8 ≤ (arc m P u s).1.re ∧ (arc m P u s).1.re ≤ P + 9 / 8 ∧
      |(arc m P u s).1.im| ≤ 1 / 8 ∧ (P < m → (arc m P u s).1.re ≤ P + 1 / 8) := by
  obtain ⟨h1, h2⟩ := norm_eighth_bounds hu
  rw [abs_le] at h1
  rcases place_cases m P with h | ⟨i, rfl | rfl⟩
  · rw [arc_of_lt h]
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add]
    exact ⟨by linarith, by linarith, h2, fun _ => by linarith⟩
  · rw [arc_first]
    obtain ⟨g1, g2⟩ := abs_loopPoint_re_le (m := m) (i := i) (s := 1 - s)
      ((norm_neg_conj u).trans hu)
    rw [abs_le, pairCentre] at g1
    exact ⟨by push_cast; linarith, by push_cast; linarith, g2, fun h => absurd h (by omega)⟩
  · rw [arc_second]
    obtain ⟨g1, g2⟩ := abs_loopPoint_re_le (m := m) (i := i) (s := s) hu
    rw [abs_le, pairCentre] at g1
    exact ⟨by push_cast; linarith, by push_cast; linarith, g2, fun h => absurd h (by omega)⟩

/-- Cylinders meet only where they are one cylinder read from its two ends. -/
theorem arc_inj (hu : ‖u‖ = 1 / 8) (hu' : ‖u'‖ = 1 / 8) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (he : arc m P u s = arc m Q u' s') :
    P = Q ∧ u = u' ∧ s = s' ∨
      m ≤ P ∧ Q = pairPartner m P ∧ u' = -conj u ∧ s' = 1 - s := by
  have hmain : ∀ {P Q : ℕ} {u u' : ℂ} {s s' : ℝ}, ‖u‖ = 1 / 8 → ‖u'‖ = 1 / 8 → P < m →
      arc m P u s = arc m Q u' s' → P = Q ∧ u = u' ∧ s = s' := by
    intro P Q u u' s s' hu hu' hP he
    have hre := (abs_arc_fst_le (m := m) (P := P) (s := s) hu).2.2.2 hP
    have hre0 := (abs_arc_fst_le (m := m) (P := P) (s := s) hu).1
    rcases place_cases m Q with hQ | ⟨i, hQ⟩
    · rw [arc_of_lt hP, arc_of_lt hQ, Prod.mk.injEq] at he
      obtain rfl : P = Q := by
        by_contra hne
        have h1 := congrArg Complex.re he.1
        simp only [Complex.add_re, Complex.natCast_re] at h1
        have g := (norm_eighth_bounds hu).1
        have g' := (norm_eighth_bounds hu').1
        rw [abs_le] at g g'
        rcases lt_or_gt_of_ne hne with c | c
        · linarith [(by exact_mod_cast c : (P : ℝ) + 1 ≤ Q)]
        · linarith [(by exact_mod_cast c : (Q : ℝ) + 1 ≤ P)]
      exact ⟨rfl, add_left_cancel he.1, by linarith [he.2]⟩
    · exfalso
      obtain ⟨v, t, hv, hQ'⟩ : ∃ v t, ‖v‖ = 1 / 8 ∧ arc m Q u' s' = loopPoint m i v t := by
        rcases hQ with rfl | rfl
        exacts [⟨_, _, (norm_neg_conj u').trans hu', arc_first m i u' s'⟩,
          ⟨_, _, hu', arc_second m i u' s'⟩]
      obtain ⟨g, -⟩ := abs_loopPoint_re_le (m := m) (i := i) (s := t) hv
      rw [← hQ', ← he, abs_le, pairCentre] at g
      have : (P : ℝ) + 1 ≤ m := by exact_mod_cast hP
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
  rcases place_cases m P with hP | ⟨i, hP⟩
  · exact Or.inl (hmain hu hu' hP he)
  rcases place_cases m Q with hQ | ⟨j, hQ⟩
  · obtain ⟨rfl, -⟩ := hmain hu' hu hQ he.symm
    omega
  have hm : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn : ∀ {v : ℂ}, ‖v‖ = 1 / 8 → ‖-conj v‖ = 1 / 8 := fun h => (norm_neg_conj _).trans h
  have hc : ∀ v : ℂ, -conj (-conj v) = v := fun v => by simp
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
    simp only [arc_first, arc_second] at he
  · obtain ⟨rfl, h1, h2⟩ := loopPoint_inj (hn hu) (hn hu') (hm _ hs) (hm _ hs') he
    exact Or.inl ⟨rfl, (starRingEnd ℂ).injective (neg_injective h1), by linarith⟩
  · obtain ⟨rfl, h1, h2⟩ := loopPoint_inj (hn hu) hu' (hm _ hs) hs' he
    exact Or.inr ⟨by omega, by simp [pairPartner], h1.symm, h2.symm⟩
  · obtain ⟨rfl, h1, h2⟩ := loopPoint_inj hu (hn hu') hs (hm _ hs') he
    refine Or.inr ⟨by omega, ?_, by rw [h1, hc], by linarith⟩
    rw [pairPartner, if_neg (by omega), if_neg (by omega)]
    omega
  · obtain ⟨rfl, h1, h2⟩ := loopPoint_inj hu hu' hs hs' he
    exact Or.inl ⟨rfl, h1, h2⟩

/-- The cylinders lie on the boundary of the exterior of the empty word. -/
theorem exists_straightFun_arc_eq_zero (hP : P < m + 2 * r) (hu : ‖u‖ = 1 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℂ × ℝ} (hq : q.1 = (arc m P u s).1)
    (hz : |q.2| = (arc m P u s).2) :
    q ∈ straight m r ∧ ∃ j, straightFun m r j q = 0 := by
  obtain ⟨hre0, hre1, him, hlt⟩ := abs_arc_fst_le (m := m) (P := P) (s := s) hu
  obtain ⟨-, hz2, -, -⟩ := arc_snd_bounds (m := m) (P := P) hu hs
  rw [← hq] at hre0 hre1 him hlt
  rw [← hz, abs_le] at hz2
  rw [abs_le] at him
  have hbox : ∀ x : ℝ, x = q.1.re → -1 ≤ x → x ≤ ((m + 2 * r : ℕ) : ℝ) - 1 / 8 →
      q.1 ∈ box (m + 2 * r) := fun x hx h1 h2 =>
    ⟨⟨hx ▸ h1, hx ▸ h2⟩, by constructor <;> linarith⟩
  rcases place_cases m P with hPm | ⟨i, hPi⟩
  · have hq1 : q.1 = (P : ℂ) + u := by rw [hq, arc_of_lt hPm]
    have hk : ‖q.1 - ((P : ℕ) : ℂ)‖ = 1 / 8 := by rw [hq1, add_sub_cancel_left, hu]
    have hPm' : (P : ℝ) + 1 ≤ m := by exact_mod_cast hPm
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hu1 := abs_le.1 (norm_eighth_bounds hu).1
    have hre : q.1.re = P + u.re := by simp [hq1]
    refine ⟨⟨hbox _ rfl (by linarith) (by push_cast; linarith), hz2, fun k => ?_, fun i => ?_⟩,
      Sum.inr (Sum.inl ⟨P, hPm⟩), by simp only [straightFun]; linarith⟩
    · by_cases hkP : k.val = P
      · rw [hkP, hk]
      · have h1 := Complex.abs_re_le_norm (q.1 - (k.val : ℂ))
        refine le_trans ?_ h1
        rw [Complex.sub_re, Complex.natCast_re, hre]
        rcases lt_or_gt_of_ne hkP with c | c
        · exact le_trans (by linarith [(by exact_mod_cast c : (k.val : ℝ) + 1 ≤ P)]) (le_abs_self _)
        · exact le_trans (by linarith [(by exact_mod_cast c : (P : ℝ) + 1 ≤ k.val)]) (neg_le_abs _)
    · by_contra hneg
      obtain ⟨h1, -⟩ := bounds_of_loopFun_nonpos (not_le.1 hneg).le
      rw [abs_le, pairCentre] at h1
      linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
  · obtain ⟨v, t, hv, ht, hPv⟩ : ∃ v t, ‖v‖ = 1 / 8 ∧ t ∈ Icc (0 : ℝ) 1 ∧
        arc m P u s = loopPoint m i v t := by
      rcases hPi with rfl | rfl
      exacts [⟨_, _, (norm_neg_conj u).trans hu, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        arc_first m i u s⟩, ⟨_, _, hu, hs, arc_second m i u s⟩]
    rw [hPv] at hq hz
    have h0 := loopFun_loopPoint hv ht hq hz
    have hir : i < r := by omega
    obtain ⟨g1, -⟩ := bounds_of_loopFun_nonpos h0.le
    rw [abs_le, pairCentre] at g1
    have hi1 : (i : ℝ) + 1 ≤ r := by exact_mod_cast hir
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨⟨hbox _ rfl (by linarith) (by push_cast; linarith), hz2, fun k => ?_, fun j => ?_⟩,
      Sum.inr (Sum.inr ⟨i, hir⟩), h0⟩
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, Complex.natCast_re]
      exact le_trans (by linarith [(by exact_mod_cast k.isLt : (k.val : ℝ) + 1 ≤ m)])
        (le_abs_self _)
    · by_contra hneg
      obtain ⟨h1, -⟩ := bounds_of_loopFun_nonpos (not_le.1 hneg).le
      have := eq_of_abs_pairCentre_le (x := q.1.re) (j := i) h1
        (by rw [abs_le, pairCentre]; constructor <;> linarith)
      rw [this] at hneg
      exact hneg h0.ge

/-- Every point of the boundary on a tube is on a cylinder. -/
theorem exists_arc_eq {q : ℂ × ℝ} (hq : q ∈ straight m r) (k : Fin m ⊕ Fin r)
    (h : straightFun m r (Sum.inr k) q = 0) :
    ∃ P < m + 2 * r, ∃ u : ℂ, ‖u‖ = 1 / 8 ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      arc m P u s = (q.1, |q.2|) := by
  rcases k with k | i
  · simp only [straightFun] at h
    have hz := abs_le.2 (show -2 ≤ q.2 ∧ q.2 ≤ 2 from hq.2.1)
    refine ⟨k, by omega, q.1 - (k.val : ℂ), by linarith, |q.2| / 2,
      ⟨by positivity, by linarith⟩, ?_⟩
    rw [arc_of_lt k.isLt]
    exact Prod.ext (by ring) (by ring)
  · obtain ⟨u, hu, s, hs, he⟩ := exists_loopPoint_eq (show loopFun m i q = 0 from h)
    exact ⟨m + 2 * i + 1, by omega, u, hu, s, hs, (arc_second m i u s).trans he⟩

end PlatExterior

end Braid
