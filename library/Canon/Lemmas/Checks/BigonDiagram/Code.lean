/-
The cell code of a horizontal circle and a wave around it on a torus.
-/
import Canon.Lemmas.Checks.BigonDiagram.Torus
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The cell code of a diagram with two bigons

A horizontal circle and a wave around it on a torus have two crossings, two bigons, and an annulus
with the base point. The two bigons cancel in the differential.

## Main results

* `Checks.BigonDiagram.finrank_hatHomology`: the homology of the code has dimension two.
* `Checks.BigonDiagram.IsBigonDiagram.isCellCode`: the code is read off the two circles.
-/

open Set Complex Topology HeegaardFloer

noncomputable section

namespace Checks.BigonDiagram

/-! ### The code -/

/-- The other end of the arc that leaves a crossing along an end. -/
def edge (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (d.1 + 1, 2 - d.2)

/-- The corners of the region of the base point, an annulus. -/
def base : Finset (Fin 2 × ZMod 4) := {(0, 1), (0, 3), (1, 0), (1, 2)}

/-- The two regions without the base point are bigons. -/
theorem hasBigonSquareFaces : HasBigonSquareFaces edge base := by decide +kernel

/-- The two bigons have opposite signs in a periodic domain. -/
theorem isAdmissibleCode : IsAdmissibleCode edge base := by
  rintro φ ⟨h₁, h₂, h₃⟩ h0 d
  have a₁ : φ (1, 1) = φ (0, 0) := h₁ (0, 0)
  have a₂ : φ (1, 3) = φ (0, 2) := h₁ (0, 2)
  have b₁ := h₂ (0, 1) (by decide)
  have b₂ := h₂ (0, 3) (by decide)
  have b₃ := h₂ (1, 0) (by decide)
  have b₄ := h₂ (1, 2) (by decide)
  have c := h₃ 0
  simp only [Finset.notMem_empty, if_false, sub_zero] at c
  have e₁ := h0 (0, 0)
  have e₂ := h0 (0, 2)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      d = (0, 0) ∨ d = (0, 1) ∨ d = (0, 2) ∨ d = (0, 3) ∨ d = (1, 0) ∨ d = (1, 1) ∨ d = (1, 2) ∨
        d = (1, 3) := by
    revert d
    decide
  all_goals omega

/-- The two bigons cancel in the differential. -/
theorem hatDifferential_eq_zero : hatDifferential edge (fun _ => (0 : Fin 1)) base = 0 := by
  have h : ∀ x y : {x : Finset (Fin 2) // IsGenerator (fun _ => (0 : Fin 1)) x},
      (polygonCount edge base x.1 y.1 : ZMod 2) = 0 := by decide +kernel
  rw [hatDifferential, ← Matrix.mulVecLin_zero]
  congr 1
  ext y x
  exact h x y

/-- The homology of the complex of the code has dimension two. -/
theorem finrank_hatHomology :
    Module.finrank (ZMod 2) (hatHomology edge (fun _ => (0 : Fin 1)) base) = 2 := by
  let D := hatDifferential edge (fun _ => (0 : Fin 1)) base
  have hbot : (LinearMap.range D).submoduleOf (LinearMap.ker D) = ⊥ := by
    simp [D, hatDifferential_eq_zero, Submodule.submoduleOf]
  change Module.finrank (ZMod 2)
    (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) = 2
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq,
    show LinearMap.ker D = ⊤ by simp [D, hatDifferential_eq_zero], finrank_top,
    Module.finrank_fintype_fun_eq_card]
  decide

/-! ### The corners -/

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} {P : ℂ → Y} {a b : Fin 1 × Circle → Y}

/-- The region of a corner, up to a translation. -/
def face (d : Fin 2 × ZMod 4) : Set ℂ :=
  if d ∈ base then annulus else if d ∈ ({(0, 0), (1, 1)} : Finset (Fin 2 × ZMod 4)) then bigon 1
    else bigon (-1)

namespace IsBigonDiagram

/-- The corners lie in their regions. -/
theorem frame_mem (h : IsBigonDiagram S P a b) (d : Fin 2 × ZMod 4) {z : ℂ} (hz : z ∈ sector d.2) :
    P (frame (d.1 / 2) (sign d.1) z) ∈ P '' face d := by
  obtain ⟨hn, hj⟩ := hz
  obtain ⟨x₁, x₂⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt hn)
  obtain ⟨y₁, y₂⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt hn)
  have hP (w : ℂ) (k l : ℤ) : P ⟨w.re + k, w.im + l⟩ = P w := (h.eq_iff _ _).2 ⟨k, l, rfl, rfl⟩
  have hx (p : Fin 2) : |(z.re + sign p * z.im) / 8| ≤ 1 / 4 := by
    rw [abs_le]
    rcases sign_eq p with hp | hp <;> rw [hp] <;> constructor <;> linarith
  have hw (p : Fin 2) : wave (frame (p / 2) (sign p) z).re = sign p * ((z.re + sign p * z.im) / 8) :=
    wave_crossing p (hx p)
  have hr (c σ : ℝ) : (frame c σ z).re = c + (z.re + σ * z.im) / 8 := rfl
  have hi (c σ : ℝ) : (frame c σ z).im = z.im / 8 := rfl
  obtain ⟨p, j⟩ := d
  have hp2 : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
  have hj4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have s0 : sign 0 = 1 := rfl
  have s1 : sign 1 = -1 := if_neg (by decide)
  have hann {w : ℂ} (h1 : 0 < w.im) (h2 : wave w.re < w.im) (h3 : w.im < 1)
      (h4 : w.im < 1 + wave w.re) : w ∈ annulus := ⟨max_lt h1 h2, by
    rcases le_total 0 (wave w.re) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith⟩
  obtain rfl | rfl := hp2 p
  · have hw0 := hw 0
    rw [s0] at hw0 ⊢
    obtain rfl | rfl | rfl | rfl := hj4 j
    · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 hj
      refine ⟨_, show _ ∈ bigon 1 from ⟨?_, ?_, ?_⟩, rfl⟩ <;> simp [hr, hi] <;> linarith
    · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 hj
      refine ⟨_, show _ ∈ annulus from hann ?_ ?_ ?_ ?_, rfl⟩ <;> rw [hi] <;> try rw [hw0]
      all_goals linarith
    · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 hj
      refine ⟨_, show _ ∈ bigon (-1) from ⟨?_, ?_, ?_⟩, rfl⟩ <;> simp [hr, hi] <;> linarith
    · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 hj
      refine ⟨_, show _ ∈ annulus from hann ?_ ?_ ?_ ?_, hP _ 0 1⟩ <;>
        simp only [Int.cast_zero, Int.cast_one, add_zero, hi, hw0] <;> linarith
  · have hw1 := hw 1
    rw [s1] at hw1 ⊢
    obtain rfl | rfl | rfl | rfl := hj4 j
    · obtain ⟨h1, h2⟩ := (quarter_zero_iff z).1 hj
      refine ⟨_, show _ ∈ annulus from hann ?_ ?_ ?_ ?_, rfl⟩ <;> rw [hi] <;> try rw [hw1]
      all_goals linarith
    · obtain ⟨h1, h2⟩ := (quarter_one_iff z).1 hj
      refine ⟨_, show _ ∈ bigon 1 from ⟨?_, ?_, ?_⟩, rfl⟩ <;> simp [hr, hi] <;> linarith
    · obtain ⟨h1, h2⟩ := (quarter_two_iff z).1 hj
      refine ⟨_, show _ ∈ annulus from hann ?_ ?_ ?_ ?_, hP _ 0 1⟩ <;>
        simp only [Int.cast_zero, Int.cast_one, add_zero, hi, hw1] <;> linarith
    · obtain ⟨h1, h2⟩ := (quarter_three_iff z).1 hj
      refine ⟨_, show _ ∈ bigon (-1) from ⟨?_, ?_, ?_⟩, hP _ (-1) 0⟩ <;> simp [hr, hi] <;> linarith

end IsBigonDiagram

/-! ### The arcs -/

/-- The direction along the lower circle in which an end leaves its crossing. -/
def dir (d : Fin 2 × ZMod 4) : ℝ :=
  if d ∈ ({(0, 0), (0, 1), (1, 0), (1, 3)} : Finset (Fin 2 × ZMod 4)) then 1 else -1

/-- One for the ends of the upper circle and zero for those of the lower one. -/
def lift (d : Fin 2 × ZMod 4) : ℝ := if d.2 = 0 ∨ d.2 = 2 then 0 else 1

/-- The arc that leaves a crossing along an end, for `s = 0`, and its push-offs to the side `η`. -/
def arc (d : Fin 2 × ZMod 4) (η t s : ℝ) : ℂ :=
  ⟨d.1 / 2 + dir d * (s / 32 + t * (1 / 2 - s / 16)),
    lift d * wave (d.1 / 2 + dir d * (s / 32 + t * (1 / 2 - s / 16))) + η * (s / 64)⟩

/-- The direction is a unit. -/
theorem dir_eq (d : Fin 2 × ZMod 4) : dir d = 1 ∨ dir d = -1 := by
  rw [dir]
  split_ifs <;> simp

/-- The two ends of an arc leave in opposite directions. -/
theorem dir_edge (d : Fin 2 × ZMod 4) : dir (edge d) = -dir d := by
  have h : edge d ∈ ({(0, 0), (0, 1), (1, 0), (1, 3)} : Finset (Fin 2 × ZMod 4)) ↔
      d ∉ ({(0, 0), (0, 1), (1, 0), (1, 3)} : Finset (Fin 2 × ZMod 4)) := by
    revert d
    decide
  rw [dir, dir, if_congr h rfl rfl]
  split_ifs <;> simp

/-- The two ends of an arc lie on one circle. -/
theorem lift_edge (d : Fin 2 × ZMod 4) : lift (edge d) = lift d := by
  have h : (edge d).2 = 0 ∨ (edge d).2 = 2 ↔ d.2 = 0 ∨ d.2 = 2 := by
    revert d
    decide
  rw [lift, lift, if_congr h rfl rfl]

/-- The arcs depend continuously on the two parameters. -/
theorem continuous_arc (d : Fin 2 × ZMod 4) (η : ℝ) : Continuous (Function.uncurry (arc d η)) := by
  have := continuous_wave
  exact continuous_complex_mk (f := fun x : ℝ × ℝ => _) (by fun_prop) (by fun_prop)

/-- The four ends at a crossing. -/
theorem eq_of_mem : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

/-- The directions and circles of the four ends at a crossing. -/
theorem dir_apply (p : Fin 2) : (dir (p, 0) = 1 ∧ lift (p, 0) = 0) ∧
    (dir (p, 1) = sign p ∧ lift (p, 1) = 1) ∧ (dir (p, 2) = -1 ∧ lift (p, 2) = 0) ∧
      dir (p, 3) = -sign p ∧ lift (p, 3) = 1 := by
  have hp : p = 0 ∨ p = 1 := by
    revert p
    decide
  have h0 : sign 0 = 1 := rfl
  have h1 : sign 1 = -1 := if_neg (by decide)
  obtain rfl | rfl := hp <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first
      | exact if_pos (by decide)
      | exact if_neg (by decide)
      | (rw [h1, neg_neg]; exact if_pos (by decide))

/-- The push-offs of an arc start in the two corners beside its end. -/
theorem exists_sector_arc (d : Fin 2 × ZMod 4) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∃ z ∈ sector d.2, frame (d.1 / 2) (sign d.1) z = arc d (dir d) 0 s) ∧
      ∃ z ∈ sector (d.2 - 1), frame (d.1 / 2) (sign d.1) z = arc d (-dir d) 0 s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hw : wave (d.1 / 2 + dir d * (s / 32 + 0 * (1 / 2 - s / 16))) = sign d.1 * (dir d * (s / 32)) := by
    rw [zero_mul, add_zero]
    refine wave_crossing _ (abs_le.2 ?_)
    rcases dir_eq d with h | h <;> rw [h] <;> constructor <;> linarith
  have hσ : sign d.1 * sign d.1 = 1 := by rcases sign_eq d.1 with h | h <;> rw [h] <;> norm_num
  have hl : lift d = 0 ∨ lift d = 1 := by
    rw [lift]
    split_ifs <;> simp
  have key (η : ℝ) {j : ZMod 4} (hη : η = 1 ∨ η = -1)
      (hj : 0 < ((⟨(1 - lift d) * dir d / 4 - sign d.1 * η / 8,
          lift d * sign d.1 * dir d / 4 + η / 8⟩ : ℂ) * (-I) ^ j.val).re ∧
        0 < ((⟨(1 - lift d) * dir d / 4 - sign d.1 * η / 8,
          lift d * sign d.1 * dir d / 4 + η / 8⟩ : ℂ) * (-I) ^ j.val).im) :
      ∃ z ∈ sector j, frame (d.1 / 2) (sign d.1) z = arc d η 0 s := by
    refine ⟨(s : ℂ) * ⟨(1 - lift d) * dir d / 4 - sign d.1 * η / 8,
      lift d * sign d.1 * dir d / 4 + η / 8⟩, ⟨?_, ?_, ?_⟩, Complex.ext ?_ ?_⟩
    · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hs0]
      have h1 : |(1 - lift d) * dir d / 4 - sign d.1 * η / 8| ≤ 3 / 8 := by
        rcases hl with h | h <;> rcases dir_eq d with h' | h' <;> rcases sign_eq d.1 with h'' | h'' <;>
          rcases hη with rfl | rfl <;> rw [h, h', h''] <;> norm_num [abs_le]
      have h2 : |lift d * sign d.1 * dir d / 4 + η / 8| ≤ 3 / 8 := by
        rcases hl with h | h <;> rcases dir_eq d with h' | h' <;> rcases sign_eq d.1 with h'' | h'' <;>
          rcases hη with rfl | rfl <;> rw [h, h', h''] <;> norm_num [abs_le]
      nlinarith
    · rw [mul_assoc, re_ofReal_mul]
      exact mul_pos hs0 hj.1
    · rw [mul_assoc, im_ofReal_mul]
      exact mul_pos hs0 hj.2
    · show (d.1 : ℝ) / 2 + (_ + sign d.1 * _) / 8 = d.1 / 2 + dir d * (s / 32 + 0 * (1 / 2 - s / 16))
      rw [re_ofReal_mul, im_ofReal_mul]
      linear_combination (lift d * dir d * s / 32) * hσ
    · show _ / 8 = lift d * wave (d.1 / 2 + dir d * (s / 32 + 0 * (1 / 2 - s / 16))) + η * (s / 64)
      rw [im_ofReal_mul, hw]
      ring
  have hη : -dir d = 1 ∨ -dir d = -1 := (dir_eq d).elim (fun h => Or.inr (by rw [h]))
    fun h => Or.inl (by rw [h, neg_neg])
  refine ⟨key _ (dir_eq d) ?_, key _ hη ?_⟩ <;> clear key hw hl hη <;> obtain ⟨p, j⟩ := d
  · obtain ⟨⟨h1, l1⟩, ⟨h2, l2⟩, ⟨h3, l3⟩, h4, l4⟩ := dir_apply p
    obtain rfl | rfl | rfl | rfl := eq_of_mem j
    · rw [quarter_zero_iff, h1, l1]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [quarter_one_iff, h2, l2]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [quarter_two_iff, h3, l3]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [quarter_three_iff, h4, l4]
      rcases sign_eq p with h | h <;> norm_num [h]
  · obtain ⟨⟨h1, l1⟩, ⟨h2, l2⟩, ⟨h3, l3⟩, h4, l4⟩ := dir_apply p
    obtain rfl | rfl | rfl | rfl := eq_of_mem j
    · rw [show ((p, (0 : ZMod 4)).2 - 1) = 3 from rfl, quarter_three_iff, h1, l1]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [show ((p, (1 : ZMod 4)).2 - 1) = 0 from rfl, quarter_zero_iff, h2, l2]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [show ((p, (2 : ZMod 4)).2 - 1) = 1 from rfl, quarter_one_iff, h3, l3]
      rcases sign_eq p with h | h <;> norm_num [h]
    · rw [show ((p, (3 : ZMod 4)).2 - 1) = 2 from rfl, quarter_two_iff, h4, l4]
      rcases sign_eq p with h | h <;> norm_num [h]

namespace IsBigonDiagram

/-- The arc in the opposite direction. -/
theorem arc_edge (h : IsBigonDiagram S P a b) (d : Fin 2 × ZMod 4) (η t s : ℝ) :
    P (arc (edge d) η (1 - t) s) = P (arc d η t s) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((edge d).1 : ℝ) / 2 - dir d / 2 = d.1 / 2 + k := by
    obtain ⟨p, j⟩ := d
    have hp2 : p = 0 ∨ p = 1 := by
      revert p
      decide
    obtain rfl | rfl := hp2 <;> rcases dir_eq (_, j) with hd | hd <;> rw [hd]
    · exact ⟨0, by simp [edge]⟩
    · exact ⟨1, by simp [edge]; norm_num⟩
    · exact ⟨-1, by simp [edge]; norm_num⟩
    · exact ⟨0, by simp [edge]; norm_num⟩
  have hx : ((edge d).1 : ℝ) / 2 + dir (edge d) * (s / 32 + (1 - t) * (1 / 2 - s / 16)) =
      d.1 / 2 + dir d * (s / 32 + t * (1 / 2 - s / 16)) + k := by
    rw [dir_edge]
    linear_combination hk
  refine (h.eq_iff _ _).2 ⟨k, 0, hx, ?_⟩
  rw [arc, arc]
  dsimp only
  rw [hx, wave_add_intCast, lift_edge]
  simp

/-- The push-offs of the arcs lie off the circles. -/
theorem arc_notMem (h : IsBigonDiagram S P a b) (d : Fin 2 × ZMod 4) {t s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    P (arc d (dir d) t s) ∉ range a ∪ range b := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hu : s / 32 ≤ s / 32 + t * (1 / 2 - s / 16) := by nlinarith
  have hu' : s / 32 + t * (1 / 2 - s / 16) ≤ 1 / 2 - s / 32 := by nlinarith
  have hw := wave_side (dir_eq d) d.1 (x := s / 32 + t * (1 / 2 - s / 16)) (by linarith) (by linarith)
  have hm : s / 32 ≤ min (s / 32 + t * (1 / 2 - s / 16)) (1 / 2 - (s / 32 + t * (1 / 2 - s / 16))) :=
    le_min hu (by linarith)
  have hm' : min (s / 32 + t * (1 / 2 - s / 16)) (1 / 2 - (s / 32 + t * (1 / 2 - s / 16))) ≤ 1 / 4 := by
    rcases le_total (s / 32 + t * (1 / 2 - s / 16)) (1 / 4) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hint {x : ℝ} (h0 : x ≠ 0) (h1 : -1 < x) (h2 : x < 1) (l : ℤ) : x ≠ l := by
    rintro rfl
    exact h0 (by rw [int_eq_zero h1 h2, Int.cast_zero])
  have hl : lift d = 0 ∨ lift d = 1 := by
    rw [lift]
    split_ifs <;> simp
  generalize min (s / 32 + t * (1 / 2 - s / 16)) (1 / 2 - (s / 32 + t * (1 / 2 - s / 16))) = m at *
  have hε := dir_eq d
  have hσ := sign_eq d.1
  rintro (hz | hz)
  · obtain ⟨l, hl'⟩ := (h.lower_iff _).1 hz
    rw [arc] at hl'
    dsimp only at hl'
    rw [hw] at hl'
    clear hz hw
    generalize lift d = L, dir d = ε, sign d.1 = σ at *
    refine hint (fun h0 => ?_) ?_ ?_ l hl' <;> rcases hl with rfl | rfl <;>
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith
  · obtain ⟨l, hl'⟩ := (h.upper_iff _).1 hz
    rw [arc] at hl'
    dsimp only at hl'
    rw [hw, ← sub_eq_iff_eq_add'] at hl'
    clear hz hw
    generalize lift d = L, dir d = ε, sign d.1 = σ at *
    refine hint (fun h0 => ?_) ?_ ?_ l hl' <;> rcases hl with rfl | rfl <;>
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith

end IsBigonDiagram

/-- Near its start an arc is a radius. -/
theorem frame_radius (d : Fin 2 × ZMod 4) (η : ℝ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1 / 4) :
    frame (d.1 / 2) (sign d.1) (((4 * t : ℝ) : ℂ) * I ^ d.2.val) = arc d η t 0 := by
  have hw : wave (d.1 / 2 + dir d * (0 / 32 + t * (1 / 2 - 0 / 16))) = sign d.1 * (dir d * (t / 2)) := by
    rw [show dir d * (0 / 32 + t * (1 / 2 - 0 / 16)) = dir d * (t / 2) by ring]
    refine wave_crossing _ (abs_le.2 ?_)
    rcases dir_eq d with h | h <;> rw [h] <;> constructor <;> linarith
  have hσ : sign d.1 * sign d.1 = 1 := by rcases sign_eq d.1 with h | h <;> rw [h] <;> norm_num
  refine Complex.ext ?_ ?_
  · show (d.1 : ℝ) / 2 + (_ + sign d.1 * _) / 8 = d.1 / 2 + dir d * (0 / 32 + t * (1 / 2 - 0 / 16))
    rw [re_ofReal_mul, im_ofReal_mul]
    clear hw
    obtain ⟨p, j⟩ := d
    obtain ⟨⟨h1, l1⟩, ⟨h2, l2⟩, ⟨h3, l3⟩, h4, l4⟩ := dir_apply p
    obtain rfl | rfl | rfl | rfl := eq_of_mem j
    · rw [h1, show (p, (0 : ZMod 4)).2.val = 0 from rfl]; simp; ring
    · rw [h2, show (p, (1 : ZMod 4)).2.val = 1 from rfl]; simp; ring
    · rw [h3, show (p, (2 : ZMod 4)).2.val = 2 from rfl]; simp; ring
    · rw [h4, show (p, (3 : ZMod 4)).2.val = 3 from rfl]; simp [pow_succ]; ring
  · show _ / 8 = lift d * wave (d.1 / 2 + dir d * (0 / 32 + t * (1 / 2 - 0 / 16))) + η * (0 / 64)
    rw [im_ofReal_mul, hw]
    clear hw
    obtain ⟨p, j⟩ := d
    obtain ⟨⟨h1, l1⟩, ⟨h2, l2⟩, ⟨h3, l3⟩, h4, l4⟩ := dir_apply p
    obtain rfl | rfl | rfl | rfl := eq_of_mem j
    · rw [l1, show (p, (0 : ZMod 4)).2.val = 0 from rfl]; simp
    · rw [h2, l2, show (p, (1 : ZMod 4)).2.val = 1 from rfl]; simp; linear_combination (-t / 2) * hσ
    · rw [l3, show (p, (2 : ZMod 4)).2.val = 2 from rfl]; simp
    · rw [h4, l4, show (p, (3 : ZMod 4)).2.val = 3 from rfl]; simp [pow_succ]
      linear_combination (t / 2) * hσ

/-- An arc starts at its crossing. -/
theorem arc_zero (d : Fin 2 × ZMod 4) (η : ℝ) : arc d η 0 0 = ⟨d.1 / 2, 0⟩ := by
  rw [← frame_radius d η le_rfl (by norm_num)]
  exact Complex.ext (by simp [frame]) (by simp [frame])

/-- The code is an involution that exchanges the two ends of every arc. -/
theorem edge_edge (d : Fin 2 × ZMod 4) : edge (edge d) = d ∧ edge d ≠ d := by
  revert d
  decide

namespace IsBigonDiagram

/-- The inner points of the arcs lie on the circles and are no crossings. -/
theorem arc_mem (h : IsBigonDiagram S P a b) (d : Fin 2 × ZMod 4) (η : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : P (arc d η t 0) ∈ range a ∪ range b ∧
      P (arc d η t 0) ∉ range fun p : Fin 2 => P ⟨p / 2, 0⟩ := by
  constructor
  · by_cases hd : d.2 = 0 ∨ d.2 = 2
    · exact Or.inl ((h.lower_iff _).2 ⟨0, by simp [arc, lift, hd]⟩)
    · exact Or.inr ((h.upper_iff _).2 ⟨0, by simp [arc, lift, hd]⟩)
  · rintro ⟨p, hp⟩
    obtain ⟨k, -, hk, -⟩ := (h.eq_iff _ _).1 hp
    have hk' : dir d * t = ((p : ℤ) - (d.1 : ℤ) - 2 * k : ℤ) := by
      simp only [arc] at hk
      push_cast
      linarith
    have hint (l : ℤ) (h1 : (0 : ℝ) < l) (h2 : (l : ℝ) < 1) : False := by
      rw [int_eq_zero (by linarith) h2, Int.cast_zero] at h1
      exact lt_irrefl 0 h1
    rcases dir_eq d with hd | hd <;> rw [hd] at hk'
    · exact hint _ (by rw [← hk']; linarith [ht.1]) (by rw [← hk']; linarith [ht.2])
    · exact hint (-((p : ℤ) - (d.1 : ℤ) - 2 * k)) (by rw [Int.cast_neg, ← hk']; linarith [ht.1])
        (by rw [Int.cast_neg, ← hk']; linarith [ht.2])

/-- The code is read off the diagram. -/
theorem isCellCode [T2Space Y] (h : IsBigonDiagram S P a b) :
    IsCellCode S a b (P ⟨0, 1 / 2⟩) edge (fun _ => (0 : Fin 1)) base := by
  have hσ (p : Fin 2) : |sign p| ≤ 1 := by rcases sign_eq p with h | h <;> simp [h]
  choose c hct hcs using fun p : Fin 2 => h.exists_chart (p / 2) (hσ p)
  have hsec : ∀ {j : ZMod 4} {z : ℂ}, z ∈ sector j → z ∈ Metric.ball (0 : ℂ) 1 :=
    fun h => mem_ball_zero_iff.2 h.1
  have hball : ∀ (r : ℝ) (n : ℕ), r ∈ Ioo (0 : ℝ) 1 → (r : ℂ) * I ^ n ∈ Metric.ball (0 : ℂ) 1 :=
    fun r n hr => by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
  have hcorner : ∀ d : Fin 2 × ZMod 4, cornerSet (c d.1) d.2 ⊆ P '' face d := by
    rintro d _ ⟨z, hz, rfl⟩
    beta_reduce
    rw [hcs d.1 z (hsec hz)]
    exact h.frame_mem d hz
  have hcne : ∀ d : Fin 2 × ZMod 4, (cornerSet (c d.1) d.2).Nonempty := fun d => by
    obtain ⟨⟨z, hz, -⟩, -⟩ := exists_sector_arc d (s := 1) ⟨one_pos, le_rfl⟩
    exact ⟨_, z, hz, rfl⟩
  have hw0 : (⟨0, 1 / 2⟩ : ℂ) ∈ annulus := by
    have h0 : wave 0 = 0 := wave_of_abs_le (by simp)
    constructor <;> simp [h0]
    norm_num
  have hann := h.image_annulus_subset (mem_image_of_mem P hw0)
  have hface : ∀ d, d ∉ base → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ face d = bigon ε := fun d hd => by
    rw [face, if_neg hd]
    split_ifs
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨-1, Or.inr rfl, rfl⟩
  have hbig {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : P ⟨0, 1 / 2⟩ ∉ P '' bigon ε := by
    rintro ⟨z, ⟨h1, h2, h3⟩, he⟩
    obtain ⟨-, l, -, hl⟩ := (h.eq_iff _ _).1 he
    dsimp only at hl
    have h5 : (l : ℝ) < 0 := by rcases hε with rfl | rfl <;> linarith
    rw [int_eq_zero (l := l) (by rcases hε with rfl | rfl <;> linarith) (by linarith), Int.cast_zero] at h5
    exact lt_irrefl 0 h5
  refine ⟨fun p => P ⟨p / 2, 0⟩, c, ⟨?_, h.mem_range_iff⟩, fun p => ?_,
    fun p => ⟨hct p, ?_, fun z hz => ?_⟩, fun p q => ?_,
    fun d => ⟨(edge_edge d).1, (edge_edge d).2, fun t s => P (arc d (dir d) t s),
      (h.continuous.comp (continuous_arc d _)).continuousOn, ?_, ?_,
      fun t ht => h.arc_mem d _ ht, ⟨1 / 4, by norm_num, fun t ht => ?_⟩,
      ⟨1 / 4, by norm_num, fun t ht => ?_⟩,
      fun s hs => ⟨?_, ?_, fun t ht => ⟨h.mem _, h.arc_notMem d hs ht⟩⟩⟩,
    ⟨⟨h.mem _, h.notMem_of_mem_annulus hw0⟩, fun d => ?_⟩, fun d hd => ?_, fun y hy hwy => ?_⟩
  · intro p q hpq
    obtain ⟨k, -, hk, -⟩ := (h.eq_iff _ _).1 hpq
    have hk' : (p : ℤ) = q + 2 * k := by
      have : ((p : ℤ) : ℝ) = (q + 2 * k : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this
    exact Fin.ext (by omega)
  · obtain ⟨⟨⟨i, u⟩, hu⟩, ⟨j, v⟩, hv⟩ := (h.mem_range_iff _).1 ⟨p, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact ⟨⟨u, hu⟩, v, hv⟩
  · rw [hcs p 0 (Metric.mem_ball_self one_pos)]
    congr 1
    exact Complex.ext (by simp [frame]) (by simp [frame])
  · rw [hcs p z hz]
    exact h.frame_mem_range p (mem_ball_zero_iff.1 hz)
  · refine ⟨fun t z => P (frame ((1 - t) * (p / 2) + t * (q / 2)) ((1 - t) * sign p + t * sign q) z),
      (h.continuous.comp (continuous_complex_mk (f := fun x : ℝ × ℂ => _) (by fun_prop)
        (by fun_prop))).continuousOn, fun t ht => ⟨h.injOn_frame _ ?_, fun _ _ => h.mem _⟩,
      fun z hz => ⟨?_, ?_⟩⟩
    · have h1 := abs_le.1 (hσ p)
      have h2 := abs_le.1 (hσ q)
      rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [hcs p z hz]
      simp
    · rw [hcs q z hz]
      simp
  · beta_reduce
    rw [arc_zero]
  · beta_reduce
    rw [← h.arc_edge, sub_self, arc_zero]
  · refine ⟨4 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    beta_reduce
    rw [hcs d.1 _ (hball _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      frame_radius d _ ht.1.le ht.2.le]
  · refine ⟨4 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    beta_reduce
    rw [hcs _ _ (hball _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩), ← h.arc_edge,
      frame_radius (edge d) _ (by linarith [ht.2]) (by linarith [ht.1])]
  · obtain ⟨⟨z, hz, he⟩, -⟩ := exists_sector_arc d hs
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [hcs d.1 z (hsec hz), he]
  · obtain ⟨-, z, hz, he⟩ := exists_sector_arc (edge d) hs
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [show (faceNext edge d).1 = (edge d).1 from rfl, hcs _ z (hsec hz), he, dir_edge, neg_neg,
      ← h.arc_edge d, sub_self]
  · constructor
    · intro hd
      refine (hcorner d).trans ?_
      rw [face, if_pos hd]
      exact hann
    · intro hd
      by_contra hb
      obtain ⟨ε, hε, hf⟩ := hface d hb
      obtain ⟨y, hy⟩ := hcne d
      have h1 := mem_connectedComponentIn (F := S \ (range a ∪ range b))
        ⟨h.mem ⟨0, 1 / 2⟩, h.notMem_of_mem_annulus hw0⟩
      rw [connectedComponentIn_eq (hd hy)] at h1
      exact hbig hε (h.region_bigon hε (hf ▸ hcorner d hy) ▸ h1)
  · obtain ⟨ε, hε, hf⟩ := hface d hd
    obtain ⟨y, hy⟩ := hcne d
    have h1 := h.region_bigon hε (hf ▸ hcorner d hy)
    refine ⟨y, ?_, ?_⟩
    · rw [h1, ← hf]
      exact hcorner d
    · rw [h1]
      exact h.nonempty_homeomorph_bigon hε
  · obtain ⟨z, rfl⟩ := h.range_eq.symm ▸ hy.1
    obtain ⟨w, hw, hw'⟩ := h.exists_mem hy.2
    rw [← hw] at hwy ⊢
    rcases hw' with hw' | hw' | hw'
    · exact absurd (h.image_annulus_subset (mem_image_of_mem P hw') (mem_image_of_mem P hw0)) hwy
    · rw [h.region_bigon (Or.inl rfl) (mem_image_of_mem P hw')]
      exact ⟨(0, 0), hcorner (0, 0)⟩
    · rw [h.region_bigon (Or.inr rfl) (mem_image_of_mem P hw')]
      exact ⟨(0, 2), hcorner (0, 2)⟩

end IsBigonDiagram

end Checks.BigonDiagram

end
