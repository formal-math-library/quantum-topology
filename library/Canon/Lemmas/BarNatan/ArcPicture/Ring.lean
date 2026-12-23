/-
Rings with arcs from one circle to the other.
-/
import Canon.Lemmas.BarNatan.ArcPicture.ClosedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Diameter
import Canon.Lemmas.BarNatan.ArcPicture.Invariance

/-!
# Rings

A ring is a disc with one round hole in the middle.  Marked points at increasing angles on the outer
circle and on the hole are joined by arcs that are radial near both circles.

## Main definitions and results

* `BarNatan.ArcPicture.ring`: the picture.
* `BarNatan.ArcPicture.toArcDiagram_eq_radial`: its wiring diagram is the radial one.
* `BarNatan.ArcPicture.mem_ring_iff_outer`, `BarNatan.ArcPicture.mem_ring_iff_inner`: its arcs near
  the two circles.
-/

open Set Metric Jordan
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {k : ℕ} {α β : Fin k → ℝ}

/-- The angle at the radius `s` of the arc between the angles `a` and `b`. -/
def ringAngle (a b s : ℝ) : ℝ :=
  AffineMap.lineMap a b (projIcc (0 : ℝ) 1 zero_le_one (4 * s - 5 / 2) : ℝ)

/-- The point at the radius `s` of the arc between the angles `a` and `b`. -/
def ringPoint (a b s : ℝ) : ℂ := s * Circle.exp (ringAngle a b s)

theorem continuous_ringPoint (a b : ℝ) : Continuous (ringPoint a b) := by
  unfold ringPoint ringAngle
  fun_prop

theorem ringAngle_of_le {a b s : ℝ} (hs : s ≤ 5 / 8) : ringAngle a b s = a := by
  rw [ringAngle, projIcc_of_le_left _ (by linarith), AffineMap.lineMap_apply_zero]

theorem ringAngle_of_ge {a b s : ℝ} (hs : 7 / 8 ≤ s) : ringAngle a b s = b := by
  rw [ringAngle, projIcc_of_right_le _ (by linarith), AffineMap.lineMap_apply_one]

theorem norm_ringPoint {a b s : ℝ} (hs : 0 ≤ s) : ‖ringPoint a b s‖ = s := by
  rw [ringPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]

theorem strictMono_ringAngle (hα : StrictMono α) (hβ : StrictMono β) (s : ℝ) :
    StrictMono fun q => ringAngle (α q) (β q) s := fun _ _ h =>
  lineMap_strict_mono_endpoints (hα h) (hβ h) (projIcc _ _ _ _).2.1 (projIcc _ _ _ _).2.2

theorem ringAngle_mem {a b : ℝ} (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π)) (s : ℝ) :
    ringAngle a b s ∈ Ioo 0 (2 * π) :=
  (convex_Ioo 0 (2 * π)).lineMap_mem ha hb (projIcc _ _ _ _).2

/-- The unit disc with a round hole in the middle. -/
def ringDisc : HoledDisc (Fin 1) where
  centre _ := 0
  radius _ := 1 / 2
  radius_pos _ := by norm_num
  closedBall_subset _ := closedBall_subset_ball (by norm_num)
  pairwise_disjoint i j h := (h (Subsingleton.elim i j)).elim
  start _ := 1

theorem ringDisc_point_none (θ : ℝ) : ringDisc.point none θ = Circle.exp θ := by
  simp [HoledDisc.point, ringDisc]

theorem ringDisc_point_some (i : Fin 1) (θ : ℝ) :
    ringDisc.point (some i) θ = (1 / 2 : ℝ) * Circle.exp θ := by
  simp [HoledDisc.point, ringDisc]

theorem ringPoint_half (a b : ℝ) (i : Fin 1) :
    ringPoint a b (1 / 2) = ringDisc.point (some i) a := by
  rw [ringDisc_point_some, ringPoint, ringAngle_of_le (by norm_num)]

theorem ringPoint_one (a b : ℝ) : ringPoint a b 1 = ringDisc.point none b := by
  rw [ringDisc_point_none, ringPoint, ringAngle_of_ge (by norm_num), Complex.ofReal_one, one_mul]

theorem isArc_ringPoint (a b : ℝ) (i : Fin 1) : IsArc (ringPoint a b '' Icc (1 / 2) 1)
    (ringDisc.point (some i) a) (ringDisc.point none b) := by
  rw [← ringPoint_half a b, ← ringPoint_one a b]
  exact IsArc.of_Icc (by norm_num) (continuous_ringPoint a b).continuousOn fun s hs t ht hst => by
    rw [← norm_ringPoint (a := a) (b := b) (s := s) (by linarith [hs.1]), hst,
      norm_ringPoint (by linarith [ht.1])]

theorem mem_inner_ringDisc {z : ℂ} : z ∈ ringDisc.inner ↔ ‖z‖ ∈ Ioo (1 / 2) 1 := by
  simp [HoledDisc.inner, ringDisc, and_comm]

/-- A ring with arcs from the angles `α` on the hole to the angles `β` on the outer circle. -/
def ring (hα : StrictMono α) (hβ : StrictMono β) (hα' : ∀ q, α q ∈ Ioo 0 (2 * π))
    (hβ' : ∀ q, β q ∈ Ioo 0 (2 * π)) : ArcPicture (Fin 1) (fun _ => k) k where
  toHoledDisc := ringDisc
  angle := Sum.elim β fun y => α y.2
  angle_mem := by
    rintro (q | y)
    exacts [hβ' q, hα' y.2]
  angle_outer := hβ
  angle_hole _ := hα
  arcs := range fun q => ringPoint (α q) (β q) '' Icc (1 / 2) 1
  finite_arcs := finite_range _
  disjoint_arcs := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have hs' : 0 < s := by linarith [hs.1]
    obtain rfl : t = s := by
      rw [← norm_ringPoint (a := α q) (b := β q) (s := t) (by linarith [ht.1]), h,
        norm_ringPoint hs'.le]
    have hmem q := Ioo_subset_Ico_self (ringAngle_mem (hα' q) (hβ' q) t)
    have h₁ := Circle.exp_injOn_Ico (by simp) (hmem q) (hmem p)
      (Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs'.ne') h))
    exact hne (by rw [(strictMono_ringAngle hα hβ t).injective h₁])
  closed_or_ends := by
    rintro _ ⟨q, rfl⟩
    refine Or.inr ⟨Sum.inr ⟨0, q⟩, Sum.inl q, isArc_ringPoint (α q) (β q) 0, ?_⟩
    rintro _ ⟨⟨s, hs, rfl⟩, hz⟩
    rw [mem_inner_ringDisc, norm_ringPoint (by linarith [hs.1])]
    refine ⟨hs.1.lt_of_ne fun e => hz (Or.inl ?_), hs.2.lt_of_ne fun e => hz (Or.inr ?_)⟩
    · rw [← e]
      exact ringPoint_half _ _ 0
    · rw [e]
      exact ringPoint_one _ _
  exists_arc := by
    rintro (q | ⟨i, q⟩)
    exacts [⟨_, ⟨q, rfl⟩, (isArc_ringPoint _ _ 0).right_mem⟩,
      ⟨_, ⟨q, rfl⟩, (isArc_ringPoint _ _ i).left_mem⟩]

variable (hα : StrictMono α) (hβ : StrictMono β) (hα' : ∀ q, α q ∈ Ioo 0 (2 * π))
  (hβ' : ∀ q, β q ∈ Ioo 0 (2 * π))

/-- The wiring diagram of a ring is the radial one. -/
theorem toArcDiagram_eq_radial {c : PlanarArcCode (Fin 1) (fun _ => k) k}
    (h : (ring hα hβ hα' hβ').IsRecord c) : c.toArcDiagram = ArcDiagram.radial k := by
  obtain ⟨L, R, h⟩ := h
  refine ArcDiagram.ext (fun x => ?_) (Nat.eq_zero_of_not_pos fun hl => ?_)
  · obtain ⟨A, hA, hx⟩ := h.pair x
    rcases x with q | ⟨i, q⟩
    · exact partner_unique hA ⟨q, rfl⟩ hx (isArc_ringPoint (α q) (β q) 0).symm
    · exact partner_unique hA ⟨q, rfl⟩ hx (isArc_ringPoint (α q) (β q) i)
  · obtain ⟨⟨q, hq⟩, hJ⟩ := h.closed_arcs.mapsTo (mem_univ ⟨0, hl⟩)
    rw [← hq] at hJ
    exact hJ.not_isArc _ _ (isArc_ringPoint _ _ 0)

/-- The arcs of a ring, described by the angle at every radius. -/
theorem mem_sUnion_ring {z : ℂ} (hz : ‖z‖ ∈ Icc (1 / 2) 1) : z ∈ ⋃₀ (ring hα hβ hα' hβ').arcs ↔
    ∃ q, (Circle.exp (ringAngle (α q) (β q) ‖z‖) : ℂ) = z / ‖z‖ := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hz.1])
  simp only [ring, sUnion_range, mem_iUnion, eq_div_iff hz']
  refine exists_congr fun q => ⟨?_, fun h => ⟨‖z‖, hz, (mul_comm _ _).trans h⟩⟩
  rintro ⟨s, hs, rfl⟩
  rw [norm_ringPoint (by linarith [hs.1]), mul_comm, ringPoint]

/-- The arcs are radial near the outer circle. -/
theorem mem_ring_iff_outer {z : ℂ} (hz : 7 / 8 ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) :
    z ∈ ⋃₀ (ring hα hβ hα' hβ').arcs ↔ ∃ q, (Circle.exp (β q) : ℂ) = z / ‖z‖ := by
  rw [mem_sUnion_ring _ _ _ _ ⟨by linarith, hz'⟩]
  simp only [ringAngle_of_ge hz]

/-- The arcs are radial near the hole. -/
theorem mem_ring_iff_inner (i : Fin 1) {w : ℂ} (hw : 1 ≤ ‖w‖) (hw' : ‖w‖ ≤ 5 / 4) :
    (ring hα hβ hα' hβ').coord i w ∈ ⋃₀ (ring hα hβ hα' hβ').arcs ↔
      ∃ q, (Circle.exp (α q) : ℂ) = w / ‖w‖ := by
  have h : (ring hα hβ hα' hβ').coord i w = (1 / 2 : ℝ) * w := by
    simp [ring, HoledDisc.coord, ringDisc]
  have h' : ‖((1 / 2 : ℝ) * w : ℂ)‖ = 1 / 2 * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [h, mem_sUnion_ring _ _ _ _ (h' ▸ ⟨by linarith, by linarith⟩), h', Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (by norm_num))]
  simp only [ringAngle_of_le (show 1 / 2 * ‖w‖ ≤ 5 / 8 by linarith)]

end BarNatan.ArcPicture
