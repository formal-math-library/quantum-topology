import Canon.Lemmas.Combinatorics.NoncrossingPartition
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Setoid.Partition

/-!
# Noncrossing partitions and convex hulls

Brady and McCammond call a partition of the corners of a regular `n`-gon noncrossing when the
convex hulls of its blocks are pairwise disjoint. This file proves that these are the noncrossing
partitions of the library, which are defined by the order of the corners.

Three points of the circle form a triangle whose orientation is read off from their arguments. For
four corners `a < b < c < d` this gives a common point of the chords `ac` and `bd`. Two different
blocks of a noncrossing partition are separated by an interval of corners, and the line that cuts
off this interval separates their convex hulls.

## Main results

* `Setoid.isNoncrossing_iff_convexHull`: a partition is noncrossing exactly when the convex hulls
  of its blocks in the regular polygon are pairwise disjoint.
* `NoncrossingPartition.bijOn_classes`, `NoncrossingPartition.le_iff_classes`: the noncrossing
  partitions are the partitions into blocks with disjoint convex hulls, ordered by refinement.
-/

open Real

namespace NoncrossingPartition

/-- The point of the unit circle in the plane at the position `t` when the circle is divided into
`n` equal parts. -/
noncomputable def circlePoint (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((2 * π * t / n : ℝ) * Complex.I)

/-- The corners of the regular `n`-gon, the `n`-th roots of unity in their order on the circle. -/
noncomputable def corner (n : ℕ) (k : Fin n) : ℂ :=
  circlePoint n (k : ℕ)

/-- Twice the signed area of a triangle in the plane. -/
def area (x y z : ℂ) : ℝ :=
  (y.re - x.re) * (z.im - x.im) - (y.im - x.im) * (z.re - x.re)

/-- The signed area of a triangle with corners on the unit circle. -/
theorem area_circlePoint (n : ℕ) (r s t : ℝ) :
    area (circlePoint n r) (circlePoint n s) (circlePoint n t) =
      4 * sin (π * (s - r) / n) * sin (π * (t - s) / n) * sin (π * (t - r) / n) := by
  have key : ∀ u v : ℝ, π * (u - v) / n = π * u / n - π * v / n := fun u v => by ring
  have two : ∀ u : ℝ, 2 * π * u / n = 2 * (π * u / n) := fun u => by ring
  simp only [area, circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, two, key,
    sin_sub, cos_two_mul', sin_two_mul]
  have hr := sin_sq_add_cos_sq (π * r / n)
  have hs := sin_sq_add_cos_sq (π * s / n)
  have ht := sin_sq_add_cos_sq (π * t / n)
  generalize sin (π * r / n) = a at *
  generalize cos (π * r / n) = b at *
  generalize sin (π * s / n) = c at *
  generalize cos (π * s / n) = d at *
  generalize sin (π * t / n) = e at *
  generalize cos (π * t / n) = f at *
  linear_combination (2 * (f ^ 2 - e ^ 2) * c * d - 2 * (d ^ 2 - c ^ 2) * e * f) * hr +
    (2 * (b ^ 2 - a ^ 2) * e * f - 2 * (f ^ 2 - e ^ 2) * a * b) * hs +
    (2 * (d ^ 2 - c ^ 2) * a * b - 2 * (b ^ 2 - a ^ 2) * c * d) * ht

variable {n : ℕ}

/-- The sign of the sines in the formula for the area. -/
theorem sin_pos_of_sub {s t : ℝ} (h : s < t) (h' : t < s + n) : 0 < sin (π * (t - s) / n) := by
  have hn : (0 : ℝ) < n := by linarith
  refine sin_pos_of_pos_of_lt_pi (by have := pi_pos; have := sub_pos.2 h; positivity) ?_
  rw [div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

/-- Three corners in their order are the corners of a positively oriented triangle. -/
theorem area_corner_pos {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    0 < area (corner n a) (corner n b) (corner n c) := by
  have h1 : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
  have h2 : ((b : ℕ) : ℝ) < (c : ℕ) := by exact_mod_cast hbc
  have h3 : ((c : ℕ) : ℝ) < n := by exact_mod_cast c.2
  have h4 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  rw [corner, corner, corner, area_circlePoint]
  exact mul_pos (mul_pos (mul_pos four_pos (sin_pos_of_sub h1 (by linarith)))
    (sin_pos_of_sub h2 (by linarith))) (sin_pos_of_sub (h1.trans h2) (by linarith))

/-- The line through the middles of two edges of the circle cuts off the corners between them. -/
theorem area_cut {a b : Fin n} (hab : a < b) (k : Fin n) :
    (a < k ∧ k ≤ b →
      area (circlePoint n ((a : ℕ) + 1 / 2)) (circlePoint n ((b : ℕ) + 1 / 2)) (corner n k) < 0) ∧
    (¬ (a < k ∧ k ≤ b) →
      0 < area (circlePoint n ((a : ℕ) + 1 / 2)) (circlePoint n ((b : ℕ) + 1 / 2))
        (corner n k)) := by
  have h1 : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  have hb : ((b : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast b.2
  have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hk' : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have neg : ∀ s t : ℝ, sin (π * (s - t) / n) = - sin (π * (t - s) / n) := fun s t => by
    rw [← sin_neg]
    ring_nf
  have h0 : 0 < sin (π * (((b : ℕ) + 1 / 2 : ℝ) - ((a : ℕ) + 1 / 2)) / n) :=
    sin_pos_of_sub (by linarith) (by linarith)
  rw [corner, area_circlePoint]
  refine ⟨fun ⟨h2, h3⟩ => ?_, fun h => ?_⟩
  · have h2 : ((a : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h2
    have h3 : ((k : ℕ) : ℝ) ≤ (b : ℕ) := by exact_mod_cast h3
    rw [neg (k : ℕ) ((b : ℕ) + 1 / 2)]
    have h4 := mul_pos (mul_pos (mul_pos four_pos h0)
      (sin_pos_of_sub (n := n) (s := (k : ℕ)) (t := (b : ℕ) + 1 / 2) (by linarith) (by linarith)))
      (sin_pos_of_sub (n := n) (s := (a : ℕ) + 1 / 2) (t := (k : ℕ)) (by linarith) (by linarith))
    linarith
  · rcases not_and_or.1 h with h | h
    · have h : ((k : ℕ) : ℝ) ≤ (a : ℕ) := by exact_mod_cast not_lt.1 h
      rw [neg (k : ℕ) ((b : ℕ) + 1 / 2), neg (k : ℕ) ((a : ℕ) + 1 / 2)]
      have h4 := mul_pos (mul_pos (mul_pos four_pos h0)
        (sin_pos_of_sub (n := n) (s := (k : ℕ)) (t := (b : ℕ) + 1 / 2) (by linarith) (by linarith)))
        (sin_pos_of_sub (n := n) (s := (k : ℕ)) (t := (a : ℕ) + 1 / 2) (by linarith) (by linarith))
      linarith
    · have h : ((b : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast not_le.1 h
      exact mul_pos (mul_pos (mul_pos four_pos h0) (sin_pos_of_sub (by linarith) (by linarith)))
        (sin_pos_of_sub (by linarith) (by linarith))

/-- The two open sides of a line are convex. -/
theorem convex_area (x y : ℂ) :
    Convex ℝ {z | area x y z < 0} ∧ Convex ℝ {z | 0 < area x y z} := by
  have hf : IsLinearMap ℝ fun z : ℂ => (y.re - x.re) * z.im - (y.im - x.im) * z.re := by
    constructor
    · intro u v
      simp only [Complex.add_re, Complex.add_im]
      ring
    · intro c v
      simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul]
      ring
  have key : ∀ z, area x y z = (y.re - x.re) * z.im - (y.im - x.im) * z.re -
      ((y.re - x.re) * x.im - (y.im - x.im) * x.re) := fun z => by
    rw [area]
    ring
  simp only [key, sub_neg, sub_pos]
  exact ⟨convex_halfSpace_lt hf _, convex_halfSpace_gt hf _⟩

/-- Two chords of the polygon whose ends alternate have a common point. -/
theorem exists_mem_chords {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ z, z ∈ convexHull ℝ {corner n a, corner n c} ∧ z ∈ convexHull ℝ {corner n b, corner n d} := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have wa := area_corner_pos hbc hcd
  have wb := area_corner_pos hac hcd
  have wc := area_corner_pos hab hbd
  have wd := area_corner_pos hab hbc
  generalize corner n a = p at *
  generalize corner n b = q at *
  generalize corner n c = r at *
  generalize corner n d = s at *
  have hsum : area q r s + area p q s = area p r s + area p q r := by
    simp only [area]
    ring
  have hpos : 0 < area q r s + area p q s := add_pos wa wc
  refine ⟨(area q r s / (area q r s + area p q s)) • p +
    (area p q s / (area q r s + area p q s)) • r, ?_, ?_⟩
  · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by positivity) (by positivity) (by field_simp)
  · have : (area q r s / (area q r s + area p q s)) • p +
        (area p q s / (area q r s + area p q s)) • r =
        (area p r s / (area p r s + area p q r)) • q +
        (area p q r / (area p r s + area p q r)) • s := by
      rw [← hsum]
      simp only [div_eq_inv_mul, mul_smul, ← smul_add]
      congr 1
      apply Complex.ext <;>
        simp only [area, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul] <;>
        ring
    rw [this]
    have hpos' : 0 < area p r s + area p q r := add_pos wb wd
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by positivity) (by positivity) (by field_simp)

end NoncrossingPartition

open NoncrossingPartition

variable {n : ℕ}

/-- **Noncrossing partitions and convex hulls.** A partition of the corners of the regular `n`-gon
is noncrossing exactly when the convex hulls of its blocks are pairwise disjoint. -/
theorem Setoid.isNoncrossing_iff_convexHull (r : Setoid (Fin n)) :
    r.IsNoncrossing ↔
      r.classes.PairwiseDisjoint fun B => convexHull ℝ (corner n '' B) := by
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy : ¬ r x y := fun e => hne (Set.ext fun z =>
      ⟨fun hz => r.trans hz e, fun hz => r.trans hz (r.symm e)⟩)
    obtain ⟨a, b, hab, hu, hsep⟩ := exists_Ioc_separating ⟨r, h⟩ hxy
    obtain ⟨hneg, hpos⟩ := convex_area (circlePoint n ((a : ℕ) + 1 / 2))
      (circlePoint n ((b : ℕ) + 1 / 2))
    have inside : ∀ u, (a < u ∧ u ≤ b) → ∀ w ∈ convexHull ℝ (corner n '' {z | r z u}),
        area (circlePoint n ((a : ℕ) + 1 / 2)) (circlePoint n ((b : ℕ) + 1 / 2)) w < 0 := by
      refine fun u hu' w hw => convexHull_min ?_ hneg hw
      rintro _ ⟨z, hz, rfl⟩
      exact (area_cut hab z).1 ((hu z u hz).2 hu')
    have outside : ∀ u, ¬ (a < u ∧ u ≤ b) → ∀ w ∈ convexHull ℝ (corner n '' {z | r z u}),
        0 < area (circlePoint n ((a : ℕ) + 1 / 2)) (circlePoint n ((b : ℕ) + 1 / 2)) w := by
      refine fun u hu' w hw => convexHull_min ?_ hpos hw
      rintro _ ⟨z, hz, rfl⟩
      exact (area_cut hab z).2 fun e => hu' ((hu z u hz).1 e)
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    by_cases hx : a < x ∧ x ≤ b
    · exact (inside x hx z hz).asymm
        (outside y (fun hy => hsep ⟨fun _ => hy, fun _ => hx⟩) z hz')
    · have hy : a < y ∧ y ≤ b := by
        by_contra hy
        exact hsep ⟨fun e => absurd e hx, fun e => absurd e hy⟩
      exact (inside y hy z hz').asymm (outside x hx z hz)
  · intro h a b c d hab hbc hcd hac hbd
    by_contra hne
    obtain ⟨z, hz, hz'⟩ := exists_mem_chords hab hbc hcd
    refine Set.disjoint_left.1 (h (r.mem_classes a) (r.mem_classes b) fun e => hne ?_)
      (convexHull_mono ?_ hz) (convexHull_mono ?_ hz')
    · exact (Set.ext_iff.1 e a).1 (r.refl a)
    · rintro _ (rfl | rfl)
      exacts [⟨a, r.refl a, rfl⟩, ⟨c, r.symm hac, rfl⟩]
    · rintro _ (rfl | rfl)
      exacts [⟨b, r.refl b, rfl⟩, ⟨d, r.symm hbd, rfl⟩]

namespace NoncrossingPartition

/-- The noncrossing partitions are exactly the partitions of the corners of the regular `n`-gon into
blocks whose convex hulls are pairwise disjoint. -/
theorem bijOn_classes (n : ℕ) :
    Set.BijOn (fun p : NoncrossingPartition n => p.1.classes) Set.univ
      {c | Setoid.IsPartition c ∧ c.PairwiseDisjoint fun B => convexHull ℝ (corner n '' B)} := by
  refine ⟨fun p _ => ⟨p.1.isPartition_classes, p.1.isNoncrossing_iff_convexHull.1 p.2⟩,
    fun p _ q _ h => Subtype.ext (Setoid.classes_inj.2 h), ?_⟩
  rintro c ⟨hc, h⟩
  have e := Setoid.classes_mkClasses c hc
  exact ⟨⟨Setoid.mkClasses c hc.2, (Setoid.isNoncrossing_iff_convexHull _).2 (by rwa [e])⟩,
    trivial, e⟩

/-- The order of noncrossing partitions is refinement: each block of the smaller partition is
contained in a block of the larger one. -/
theorem le_iff_classes {p q : NoncrossingPartition n} :
    p ≤ q ↔ ∀ B ∈ p.1.classes, ∃ C ∈ q.1.classes, B ⊆ C := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact ⟨_, q.1.mem_classes x, fun y hy => h hy⟩
  · intro h x y hxy
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h _ (p.1.mem_classes y)
    exact q.1.trans (hz hxy) (q.1.symm (hz (p.1.refl y)))

end NoncrossingPartition
