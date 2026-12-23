/-
Pictures whose arcs are radial near the circles.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Diameter
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Basic

/-!
# Collared pictures

Near the outer circle and near the holes the arcs of a collared picture are radial, and the marked
points of each circle are equally spaced.  So curves in the holes that are radial near the circles
fit to the arcs.

## Main definitions

* `BarNatan.markAngle`, `BarNatan.circlePoints`: equally spaced points of the unit circle.
* `BarNatan.ArcPicture.IsCollared`: collared pictures.

## Main results

* `BarNatan.ArcPicture.IsCollared.angle_eq`: the marked points are equally spaced.
-/

open Set Metric
open scoped Real

noncomputable section

namespace BarNatan

/-- The angle of the point number `q` of `k` equally spaced points of the unit circle. -/
def markAngle (k : ℕ) (q : Fin k) : ℝ := 2 * π * (q + 1 / 2) / k

/-- The `k` equally spaced points of the unit circle that are numbered counterclockwise from the
base point `1`, which lies half way between the last and the first of them. -/
def circlePoints (k : ℕ) : Set ℂ := range fun q : Fin k => (Circle.exp (markAngle k q) : ℂ)

theorem finite_circlePoints (k : ℕ) : (circlePoints k).Finite := finite_range _

theorem circlePoints_subset (k : ℕ) : circlePoints k ⊆ sphere 0 1 :=
  range_subset_iff.2 fun _ => mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)

theorem markAngle_mem {k : ℕ} (q : Fin k) : markAngle k q ∈ Ioo 0 (2 * π) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast q.pos
  have hq : (q : ℝ) + 1 ≤ k := by exact_mod_cast q.isLt
  have hπ := Real.pi_pos
  refine ⟨by unfold markAngle; positivity, ?_⟩
  rw [markAngle, div_lt_iff₀ hk]
  nlinarith

theorem strictMono_markAngle (k : ℕ) : StrictMono (markAngle k) := fun p q h => by
  have hk : (0 : ℝ) < k := by exact_mod_cast q.pos
  have h' : (p : ℝ) < q := by exact_mod_cast h
  have hπ := Real.pi_pos
  unfold markAngle
  gcongr

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

namespace ArcPicture

/-- The picture `P` is **collared**: the base point of the outer circle is `1`, and near every
circle the arcs are the radial segments through equally spaced points of the circle. -/
structure IsCollared (P : ArcPicture ι ks k) : Prop where
  start_none : P.start none = 1
  exists_collar : ∃ ε : ℝ, 0 < ε ∧
    (∀ z : ℂ, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → (z ∈ ⋃₀ P.arcs ↔ z / ‖z‖ ∈ circlePoints k)) ∧
    ∀ (i : ι) (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ 1 + ε →
      (P.coord i w ∈ ⋃₀ P.arcs ↔ w / ‖w‖ ∈ circlePoints (ks i))

variable {P : ArcPicture ι ks k}

/-- The marked points of a collared picture are equally spaced. -/
theorem IsCollared.angle_eq (hP : P.IsCollared) (c : Option ι) (p : Fin (c.elim k ks)) :
    P.angle (endOn c p) = markAngle _ p := by
  obtain ⟨ε, hε, h, h'⟩ := hP.exists_collar
  have key : ∀ θ ∈ Ioo 0 (2 * π), P.point c θ ∈ ⋃₀ P.arcs ↔ θ ∈ range (markAngle (c.elim k ks)) :=
    fun θ hθ => by
      have hu : ‖(Circle.exp θ : ℂ)‖ = 1 := Circle.norm_coe _
      have h1 : P.point c θ ∈ ⋃₀ P.arcs ↔ (Circle.exp θ : ℂ) ∈ circlePoints (c.elim k ks) := by
        rcases c with - | i
        · have := h (Circle.exp θ) (by linarith) hu.le
          rw [hu, Complex.ofReal_one, div_one] at this
          simpa [HoledDisc.point, hP.start_none] using this
        · have := h' i (Circle.exp θ) hu.ge (by linarith)
          rw [hu, Complex.ofReal_one, div_one] at this
          rwa [HoledDisc.point_eq_coord]
      rw [h1]
      refine exists_congr fun q => ?_
      rw [Circle.coe_inj, Circle.exp_eq_exp]
      constructor
      · rintro ⟨m, hm⟩
        have hq := markAngle_mem q
        have h2 : 2 * π * m < 2 * π * 1 := by linarith [hq.2, hθ.1]
        have h3 : 2 * π * (-1) < 2 * π * m := by linarith [hq.1, hθ.2]
        have h4 := lt_of_mul_lt_mul_left h2 Real.two_pi_pos.le
        have h5 := lt_of_mul_lt_mul_left h3 Real.two_pi_pos.le
        obtain rfl : m = 0 := by
          have h6 : m < 1 := by exact_mod_cast h4
          have h7 : -1 < m := by exact_mod_cast h5
          omega
        simpa using hm
      · rintro rfl
        exact ⟨0, by simp⟩
  refine congrFun (((P.strictMono_angle_endOn c).range_inj (strictMono_markAngle _)).1 ?_) p
  rw [P.range_angle]
  ext θ
  refine ⟨fun hθ => (key θ hθ.1).1 hθ.2, fun hθ => ?_⟩
  obtain ⟨q, rfl⟩ := hθ
  exact ⟨markAngle_mem q, (key _ (markAngle_mem q)).2 ⟨q, rfl⟩⟩

end ArcPicture

end BarNatan
