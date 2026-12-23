/-
Eight truncated tetrahedra glue to the 3-sphere without polyhedral neighbourhoods of the
Borromean rings.
-/
import Canon.Bridge.Proofs.TuraevViro.BorromeanCells
import Canon.Lemmas.Knot.BorromeanOctant
import Canon.Lemmas.Knot.BorromeanSigns
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Eight truncated tetrahedra and the Borromean rings

Two octahedra are each cut into four tetrahedra around an axis; halved, the truncated tetrahedra
give sixteen corners, two in each of the eight octants of the sphere, and the changes of sign of
the coordinates match the walls of neighbouring corners.  So the eight truncated tetrahedra glue
to the sphere without the images of the neighbourhoods of the skew edges of the cube.

## Main results

* `Knot.BorromeanIdeal.exists_ideal_gluedTetrahedra`: `borromeanCore` has an ideal triangulation.
-/

noncomputable section

open Set Metric TuraevViro Hyperbolic.Borromean Knot.BorromeanCells
open Canon (SphereThree)

namespace Knot.BorromeanIdeal

/-- A tetrahedron: one of the two octahedra, and the signs of the two equatorial vertices. -/
abbrev Tet : Type := Bool × ℤˣ × ℤˣ

/-- A face: inside an octahedron, named by the octahedron, an equatorial direction and the sign
in the other one, or between the two octahedra, named by its octant. -/
abbrev Face : Type := (Bool × Bool × ℤˣ) ⊕ (ℤˣ × ℤˣ × ℤˣ)

set_option synthInstance.maxSize 256 in
local instance : DecidableEq (Face × Bool) := inferInstance

/-- The sign of a side inside an octahedron. -/
def sideSign : Bool → ℤˣ
  | false => 1
  | true => -1

/-- The sides of the faces: the vertices `0` and `1` are the ends of the axis, `2` and `3` the
equatorial vertices. -/
def side : Face × Bool ≃ Tet × Fin 4 where
  toFun := fun
    | (.inl (o, false, s), b) => ((o, sideSign b, s), 2)
    | (.inl (o, true, s), b) => ((o, s, sideSign b), 3)
    | (.inr (s, t, u), b) => ((b, s, t), if u = 1 then 1 else 0)
  invFun := fun
    | ((o, s, t), a) =>
      if a = 2 then (.inl (o, false, t), decide (s = -1))
      else if a = 3 then (.inl (o, true, s), decide (t = -1))
      else (.inr (s, t, if a = 1 then 1 else -1), o)
  left_inv := by intro x; revert x; decide +kernel
  right_inv := by intro x; revert x; decide +kernel

/-- The gluing of the faces: the identity inside an octahedron, a third of a turn between the two
octahedra. -/
def perm : Face → Equiv.Perm (Fin 4)
  | .inl _ => 1
  | .inr (_, _, u) =>
    if u = 1 then Equiv.swap 0 3 * Equiv.swap 0 2 else Equiv.swap 1 3 * Equiv.swap 1 2

theorem perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2 := by decide +kernel

/-- Colour coordinates of a point of a tetrahedron in the corner of its octant, stretched along
the axis so that all three truncations are at `2/3`. -/
def chart (b : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![b 2, b 3, |b 0 - b 1| * max 1 (2 / (1 + 3 * max 0 (b 2 + b 3)))]

/-- The point of a tetrahedron with given colour coordinates on the side `u` of the middle. -/
def unchart (u : ℤˣ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1 - (x 0 + x 1) + (u : ℤ) * (x 2 * min 1 ((1 + 3 * (x 0 + x 1)) / 2))) / 2,
    (1 - (x 0 + x 1) - (u : ℤ) * (x 2 * min 1 ((1 + 3 * (x 0 + x 1)) / 2))) / 2, x 0, x 1]

/-- The side of the middle on which a point of a tetrahedron lies. -/
def OnHalf (u : ℤˣ) (b : Fin 4 → ℝ) : Prop := u = 1 ∧ b 1 ≤ b 0 ∨ u = -1 ∧ b 0 ≤ b 1

/-- The truncated tetrahedron, all of whose corners are cut. -/
abbrev cutTetrahedron : Set (Fin 4 → ℝ) := truncatedTetrahedron fun _ => True

theorem mem_tetrahedron {b : Fin 4 → ℝ} :
    b ∈ cutTetrahedron ↔ (∀ a, 0 ≤ b a ∧ b a ≤ 2 / 3) ∧ b 0 + b 1 + b 2 + b 3 = 1 := by
  simp only [truncatedTetrahedron, stdSimplex, mem_ofPred_eq, Fin.sum_univ_four, forall_true_left]
  exact ⟨fun h => ⟨fun a => ⟨h.1.1 a, h.2 a⟩, h.1.2⟩,
    fun h => ⟨⟨fun a => (h.1 a).1, h.2⟩, fun a => (h.1 a).2⟩⟩

theorem chart_mem_corner {b : Fin 4 → ℝ} (hb : b ∈ cutTetrahedron) : chart b ∈ corner := by
  obtain ⟨h, hs⟩ := mem_tetrahedron.1 hb
  have hσ : max 0 (b 2 + b 3) = b 2 + b 3 := max_eq_right (by linarith [(h 2).1, (h 3).1])
  have hd : |b 0 - b 1| ≤ 1 / 3 + (b 2 + b 3) ∧ |b 0 - b 1| ≤ 2 / 3 ∧
      |b 0 - b 1| ≤ 1 - (b 2 + b 3) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      linarith [h 0, h 1, h 2, h 3]
  have hr : 0 ≤ max 1 (2 / (1 + 3 * (b 2 + b 3))) := le_max_of_le_left zero_le_one
  have hx2 : |b 0 - b 1| * max 1 (2 / (1 + 3 * (b 2 + b 3))) ≤ 2 / 3 ∧
      |b 0 - b 1| * max 1 (2 / (1 + 3 * (b 2 + b 3))) ≤ 1 - (b 2 + b 3) := by
    have hpos : 0 < 1 + 3 * (b 2 + b 3) := by linarith [(h 2).1, (h 3).1]
    rcases le_total 1 (2 / (1 + 3 * (b 2 + b 3))) with hle | hle
    · rw [max_eq_right hle]
      rw [one_le_div hpos] at hle
      have : |b 0 - b 1| * (2 / (1 + 3 * (b 2 + b 3))) ≤ 2 / 3 := by
        rw [← mul_div_assoc, div_le_iff₀ hpos]; linarith
      exact ⟨this, by linarith⟩
    · rw [max_eq_left hle, mul_one]; exact ⟨hd.2.1, hd.2.2⟩
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · fin_cases k <;> simp only [chart, hσ] <;> simp [(h 2).1, (h 3).1]
  · simp only [chart, hσ]; simp; linarith
  · fin_cases k <;> simp only [chart, hσ] <;> simp [(h 2).2, (h 3).2, hx2.1]

theorem unchart_mem (u : ℤˣ) {x : Fin 3 → ℝ} (hx : x ∈ corner) :
    unchart u x ∈ cutTetrahedron ∧ OnHalf u (unchart u x) ∧ chart (unchart u x) = x := by
  obtain ⟨h0, hs, h2⟩ := hx
  set σ := x 0 + x 1 with hσ
  set d := x 2 * min 1 ((1 + 3 * σ) / 2) with hd
  have hσ0 : 0 ≤ σ := by linarith [h0 0, h0 1]
  have hd0 : 0 ≤ d := mul_nonneg (h0 2) (le_min zero_le_one (by linarith))
  have hd1 : d ≤ 1 / 3 + σ := by
    calc d ≤ x 2 * ((1 + 3 * σ) / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (h0 2)
      _ ≤ 2 / 3 * ((1 + 3 * σ) / 2) := by gcongr; exact h2 2
      _ = 1 / 3 + σ := by ring
  have hd2 : d ≤ 1 - σ := (mul_le_of_le_one_right (h0 2) (min_le_left _ _)).trans (by linarith)
  have hinv : d * max 1 (2 / (1 + 3 * σ)) = x 2 := by
    have hpos : 0 < 1 + 3 * σ := by linarith
    rcases le_total ((1 + 3 * σ) / 2) 1 with hle | hle
    · rw [hd, min_eq_right hle,
        max_eq_right ((one_le_div hpos).2 (by linarith [(div_le_one two_pos).1 hle]))]
      field_simp
    · rw [hd, min_eq_left hle,
        max_eq_left ((div_le_one hpos).2 (by linarith [(one_le_div two_pos).1 hle]))]
      ring
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine ⟨mem_tetrahedron.2 ⟨fun a => ?_, ?_⟩, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · fin_cases a <;> simp only [unchart, ← hσ, ← hd] <;> simp <;> constructor <;>
        linarith [h0 0, h0 1, h2 0, h2 1]
    · simp only [unchart, ← hσ, ← hd]; simp; linarith
    · simp only [unchart, ← hσ, ← hd]; simp; linarith
    · funext k
      fin_cases k <;> simp only [chart, unchart, ← hσ, ← hd] <;> simp
      rw [← hσ, max_eq_right hσ0, show (1 - σ + d) / 2 - (1 - σ - d) / 2 = d by ring,
        abs_of_nonneg hd0, hinv]
  · refine ⟨mem_tetrahedron.2 ⟨fun a => ?_, ?_⟩, Or.inr ⟨rfl, ?_⟩, ?_⟩
    · fin_cases a <;> simp only [unchart, ← hσ, ← hd] <;> simp <;> constructor <;>
        linarith [h0 0, h0 1, h2 0, h2 1]
    · simp only [unchart, ← hσ, ← hd]; simp; linarith
    · simp only [unchart, ← hσ, ← hd]; simp; linarith
    · funext k
      fin_cases k <;> simp only [chart, unchart, ← hσ, ← hd] <;> simp
      rw [← hσ, max_eq_right hσ0, show (1 - σ + -d) / 2 - (1 - σ + d) / 2 = -d by ring, abs_neg,
        abs_of_nonneg hd0, hinv]

theorem unchart_chart {u : ℤˣ} {b : Fin 4 → ℝ} (hb : b ∈ cutTetrahedron) (hu : OnHalf u b) :
    unchart u (chart b) = b := by
  obtain ⟨h, hs⟩ := mem_tetrahedron.1 hb
  have hσ0 : 0 ≤ b 2 + b 3 := by linarith [(h 2).1, (h 3).1]
  have hinv : ∀ t : ℝ, t * max 1 (2 / (1 + 3 * (b 2 + b 3))) *
      min 1 ((1 + 3 * (b 2 + b 3)) / 2) = t := by
    intro t
    have hpos : 0 < 1 + 3 * (b 2 + b 3) := by linarith
    rcases le_total ((1 + 3 * (b 2 + b 3)) / 2) 1 with hle | hle
    · rw [min_eq_right hle,
        max_eq_right ((one_le_div hpos).2 (by linarith [(div_le_one two_pos).1 hle]))]
      field_simp
    · rw [min_eq_left hle,
        max_eq_left ((div_le_one hpos).2 (by linarith [(one_le_div two_pos).1 hle]))]
      ring
  funext a
  rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · fin_cases a <;> simp [unchart, chart, max_eq_right hσ0, hinv, abs_of_nonneg (sub_nonneg.2 hu)]
      <;> linarith
  · fin_cases a <;> simp [unchart, chart, max_eq_right hσ0, hinv, abs_of_nonpos (sub_nonpos.2 hu)]
      <;> linarith

/-- The map of one corner of the lower or of the upper octahedron into the cube. -/
def pieceMap (o : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  bif o then upperMap x else lowerMap fun k => x (k + 1)

theorem shift_mem_corner {x : Fin 3 → ℝ} (hx : x ∈ corner) (i : Fin 3) :
    (fun k => x (k + i)) ∈ corner := by
  refine ⟨fun k => hx.1 _, ?_, fun k => hx.2.2 _⟩
  have := sum_shift x i
  simp only [zero_add, add_comm (1 : Fin 3) i, add_comm (2 : Fin 3) i]
  linarith [hx.2.1]

theorem pieceMap_mem_core (o : Bool) {x : Fin 3 → ℝ} (hx : x ∈ corner) :
    pieceMap o x ∈ core := by
  cases o
  · exact lowerMap_mem_core (shift_mem_corner hx 1)
  · exact upperMap_mem_core hx

/-- The point `c` of the cube lies on the wall `i`. -/
def OnWall (i : Fin 3) (c : Fin 3 → ℝ) : Prop := c (i + 2) = 0 ∨ c i = 1

theorem onWall_pieceMap (o : Bool) {x : Fin 3 → ℝ} (hx : x ∈ corner) {i : Fin 3} (h : x i = 0) :
    OnWall i (pieceMap o x) := by
  cases o
  · exact Or.inl (lowerMap_eq_zero (shift_mem_corner hx 1) (by rw [add_two_add_one]; exact h))
  · exact Or.inr (upperMap_eq_one hx h)

/-- The point of the sphere over a point of the cube in the octant of the signs `σ`. -/
def octantPoint (σ : Fin 3 → ℤˣ) (c : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  signFlipVec σ (BorromeanOctant.point c)

theorem norm_octantPoint (σ : Fin 3 → ℤˣ) {c : Fin 3 → ℝ} (hc : c ∈ cube) :
    ‖octantPoint σ c‖ = 1 := by
  rw [octantPoint, norm_signFlipVec, BorromeanOctant.norm_point hc]

theorem octantPoint_eq_iff {σ σ' : Fin 3 → ℤˣ} {c c' : Fin 3 → ℝ} (hc : c ∈ cube)
    (hc' : c' ∈ cube) :
    octantPoint σ c = octantPoint σ' c' ↔ c = c' ∧ ∀ i, σ i ≠ σ' i → OnWall i c := by
  have hpos : ∀ (d : Fin 3 → ℝ) (i : Fin 3), 0 ≤ BorromeanOctant.point d i.castSucc := fun d i => by
    rw [BorromeanOctant.point_apply_castSucc]; exact Real.sqrt_nonneg _
  constructor
  · intro h
    have hi : ∀ i : Fin 3, ((σ i : ℤ) : ℝ) * BorromeanOctant.point c i.castSucc =
        ((σ' i : ℤ) : ℝ) * BorromeanOctant.point c' i.castSucc := fun i => by
      simpa only [octantPoint, signFlipVec_apply_castSucc] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.castSucc) h
    have key : ∀ i : Fin 3, BorromeanOctant.point c i.castSucc =
        BorromeanOctant.point c' i.castSucc ∧
        (σ i ≠ σ' i → BorromeanOctant.point c i.castSucc = 0) := fun i => by
      have := hpos c i
      have := hpos c' i
      have := hi i
      rcases Int.units_eq_one_or (σ i) with e | e <;>
        rcases Int.units_eq_one_or (σ' i) with e' | e' <;> rw [e, e'] at this ⊢ <;>
        push_cast at this <;>
        exact ⟨by linarith, fun hne => by first | exact absurd rfl hne | linarith⟩
    have h3 : BorromeanOctant.point c 3 = BorromeanOctant.point c' 3 := by
      simpa [octantPoint, signFlipVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    exact ⟨BorromeanOctant.point_injOn hc hc' (euclideanSpace_four_ext (fun i => (key i).1) h3),
      fun i hne => (BorromeanOctant.point_apply_castSucc_eq_zero_iff hc i).1 ((key i).2 hne)⟩
  · rintro ⟨rfl, h⟩
    refine euclideanSpace_four_ext (fun i => ?_) rfl
    simp only [octantPoint, signFlipVec_apply_castSucc]
    by_cases hne : σ i = σ' i
    · rw [hne]
    · rw [(BorromeanOctant.point_apply_castSucc_eq_zero_iff hc i).2 (h i hne), mul_zero, mul_zero]

/-- The 3-sphere without the neighbourhoods of the Borromean rings: the images of the core in
the eight octants. -/
def borromeanCore : Set SphereThree :=
  {y | ∃ σ : Fin 3 → ℤˣ, ∃ c ∈ core, octantPoint σ c = (y : EuclideanSpace ℝ (Fin 4))}

/-- The points of the eight tetrahedra. -/
abbrev Pieces : Type := Σ _ : Tet, ↥(truncatedTetrahedron fun _ : Fin 4 => True)

/-- The three signs of a point of a tetrahedron. -/
def signsAt (t : Tet) (u : ℤˣ) : Fin 3 → ℤˣ := ![t.2.1, t.2.2, u]

/-- The point of the sphere at a point of a tetrahedron. -/
def place (t : Tet) (b : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if b 1 ≤ b 0 then octantPoint (signsAt t 1) (pieceMap t.1 (chart b))
  else octantPoint (signsAt t (-1)) (pieceMap t.1 (chart b))

theorem place_eq (t : Tet) {b : Fin 4 → ℝ} (hb : b ∈ cutTetrahedron) {u : ℤˣ} (hu : OnHalf u b) :
    place t b = octantPoint (signsAt t u) (pieceMap t.1 (chart b)) := by
  have hc := (pieceMap_mem_core t.1 (chart_mem_corner hb)).1
  have key : b 1 = b 0 → ∀ u v, octantPoint (signsAt t u) (pieceMap t.1 (chart b)) =
      octantPoint (signsAt t v) (pieceMap t.1 (chart b)) := fun he u v => by
    refine (octantPoint_eq_iff hc hc).2 ⟨rfl, fun i hne => ?_⟩
    fin_cases i <;> simp [signsAt] at hne
    exact onWall_pieceMap _ (chart_mem_corner hb) (by simp [chart, he])
  rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · rw [place, if_pos hu]
  · rw [place]
    split_ifs with h
    · exact key (le_antisymm h hu) _ _
    · rfl

theorem place_mem (p : Pieces) : ∃ σ, ∃ c ∈ core, octantPoint σ c = place p.1 p.2 := by
  unfold place
  split_ifs <;> exact ⟨_, _, pieceMap_mem_core _ (chart_mem_corner p.2.2), rfl⟩

theorem continuousOn_place (t : Tet) : ContinuousOn (place t) cutTetrahedron := by
  have hchart : Continuous chart := by
    unfold chart
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop (disch := intro b; positivity)
  have hpiece : Continuous (pieceMap t.1) := by
    rcases t.1 with - | -
    · exact continuous_lowerMap.comp (by fun_prop)
    · exact continuous_upperMap
  have h : ∀ u, ContinuousOn (fun b => octantPoint (signsAt t u) (pieceMap t.1 (chart b)))
      cutTetrahedron :=
    fun u => (continuous_signFlipVec _).comp_continuousOn
      (BorromeanOctant.continuousOn_point.comp (hpiece.comp hchart).continuousOn
        fun b hb => (pieceMap_mem_core t.1 (chart_mem_corner hb)).1)
  refine ContinuousOn.if (fun b hb => ?_) ((h 1).mono inter_subset_left)
    ((h (-1)).mono inter_subset_left)
  have he : b 1 = b 0 := frontier_le_subset_eq (by fun_prop) (by fun_prop) hb.2
  rw [← place_eq t hb.1 (Or.inl ⟨rfl, he.le⟩), place_eq t hb.1 (Or.inr ⟨rfl, he.ge⟩)]

/-- The class of the point with colour coordinates `x` in the corner of the octant `σ`. -/
def cls (o : Bool) (σ : Fin 3 → ℤˣ) (x : corner) :
    GluedSpace side perm fun _ _ => True :=
  Quot.mk _ ⟨(o, σ 0, σ 1), unchart (σ 2) x, (unchart_mem (σ 2) x.2).1⟩

theorem cls_update (o : Bool) (σ : Fin 3 → ℤˣ) (x : corner) {i : Fin 3} (h : x.1 i = 0)
    (v : ℤˣ) : cls o σ x = cls o (Function.update σ i v) x := by
  have hflip : ∀ j, x.1 j = 0 → ∀ τ : Fin 3 → ℤˣ, τ j = 1 →
      cls o τ x = cls o (Function.update τ j (-1)) x := by
    intro j hj τ hτ
    match j with
    | 0 =>
      exact Quot.sound ⟨.inl (o, false, τ 1), by simp [side, sideSign, hτ],
        by simp [side, unchart, hj], by simp [side, sideSign],
        by simp [perm]; funext a; rfl⟩
    | 1 =>
      exact Quot.sound ⟨.inl (o, true, τ 0), by simp [side, sideSign, hτ],
        by simp [side, unchart, hj], by simp [side, sideSign],
        by simp [perm]; funext a; rfl⟩
    | 2 =>
      exact congrArg (Quot.mk _) (Sigma.ext (by simp) (heq_of_eq (Subtype.ext (by
        simp [unchart, hj]))))
  rcases Int.units_eq_one_or (σ i) with e | e <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rw [← e, Function.update_eq_self]
  · exact hflip i h σ e
  · have := hflip i h (Function.update σ i 1) (by simp)
    rw [Function.update_idem, ← e, Function.update_eq_self] at this
    exact this.symm
  · rw [← e, Function.update_eq_self]

theorem cls_face (σ : Fin 3 → ℤˣ) (x : corner) (h : x.1 0 + x.1 1 + x.1 2 = 1) :
    cls false σ x = cls true σ ⟨fun k => x.1 (k + 2), shift_mem_corner x.2 2⟩ := by
  have h1 : min 1 ((1 + 3 * (x.1 0 + x.1 1)) / 2) = 1 := min_eq_left (by linarith [x.2.2.2 2])
  have h2 : min 1 ((1 + 3 * (x.1 2 + x.1 0)) / 2) = 1 := min_eq_left (by linarith [x.2.2.2 1])
  refine Quot.sound ⟨.inr (σ 0, σ 1, σ 2), rfl, ?_, rfl, ?_⟩
  · rcases Int.units_eq_one_or (σ 2) with e | e <;> simp [side, unchart, e, h1] <;> linarith
  · funext a
    rcases Int.units_eq_one_or (σ 2) with e | e <;> fin_cases a <;>
      simp [perm, unchart, e, h1, h2, Equiv.Perm.mul_def, Equiv.swap_apply_def,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> linarith

theorem cls_eq_of_onWall (o : Bool) (σ : Fin 3 → ℤˣ) (x : corner) {i : Fin 3}
    (h : OnWall i (pieceMap o x.1)) (v : ℤˣ) : cls o σ x = cls o (Function.update σ i v) x := by
  cases o
  · rcases lowerMap_wall (shift_mem_corner x.2 1) h with h | ⟨hs, h⟩
    · exact cls_update _ σ x (by simpa [add_two_add_one] using h) v
    · have hs' : x.1 0 + x.1 1 + x.1 2 = 1 := by
        simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl] at hs
        linarith
      rw [cls_face σ x hs', cls_face _ x hs']
      exact cls_update _ σ _ (by simpa [add_one_add_one] using h) v
  · rcases upperMap_wall x.2 h with h | ⟨hs, h⟩
    · exact cls_update _ σ x h v
    · let x' : corner := ⟨fun k => x.1 (k + 1), shift_mem_corner x.2 1⟩
      have hx : (⟨fun k => x'.1 (k + 2), shift_mem_corner x'.2 2⟩ : corner) = x :=
        Subtype.ext (funext fun k => by simp [x', add_two_add_one])
      have hs' : x'.1 0 + x'.1 1 + x'.1 2 = 1 := by
        simp only [x', zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl]
        linarith
      rw [← hx, ← cls_face σ x' hs', ← cls_face _ x' hs']
      exact cls_update _ σ x' h v

theorem cls_eq (o o' : Bool) (σ σ' : Fin 3 → ℤˣ) (x x' : corner)
    (h : pieceMap o x.1 = pieceMap o' x'.1)
    (hσ : ∀ i, σ i ≠ σ' i → OnWall i (pieceMap o x.1)) : cls o σ x = cls o' σ' x' := by
  have hstep : ∀ τ : Fin 3 → ℤˣ, ∀ i, (τ i = σ i) →
      cls o τ x = cls o (Function.update τ i (σ' i)) x := fun τ i hτ => by
    by_cases hne : σ i = σ' i
    · rw [← hne, ← hτ, Function.update_eq_self]
    · exact cls_eq_of_onWall o τ x (hσ i hne) _
  rw [hstep σ 0 rfl, hstep _ 1 (by simp), hstep _ 2 (by simp),
    show Function.update (Function.update (Function.update σ 0 (σ' 0)) 1 (σ' 1)) 2 (σ' 2) = σ' by
      funext k; fin_cases k <;> simp]
  cases o <;> cases o'
  · rw [Subtype.ext (funext fun k => ?_ : x.1 = x'.1)]
    simpa [add_two_add_one] using congrFun (lowerMap_injective h) (k + 2)
  · obtain ⟨hs, hz⟩ := (lowerMap_eq_upperMap_iff (shift_mem_corner x.2 1) x'.2).1 h
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at hs
    rw [cls_face σ' x (by linarith), show x' = ⟨fun k => x.1 (k + 2), shift_mem_corner x.2 2⟩ from
      Subtype.ext (by simpa [add_one_add_one] using hz)]
  · obtain ⟨hs, hz⟩ := (lowerMap_eq_upperMap_iff (shift_mem_corner x'.2 1) x.2).1 h.symm
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at hs
    rw [cls_face σ' x' (by linarith), show x = ⟨fun k => x'.1 (k + 2), shift_mem_corner x'.2 2⟩ from
      Subtype.ext (by simpa [add_one_add_one] using hz)]
  · rw [Subtype.ext (upperMap_injective h)]

theorem mk_eq_cls (p : Pieces) {u : ℤˣ} (hu : OnHalf u p.2) :
    (Quot.mk _ p : GluedSpace side perm fun _ _ => True) =
      cls p.1.1 (signsAt p.1 u) ⟨chart p.2, chart_mem_corner p.2.2⟩ := by
  obtain ⟨⟨o, s, t⟩, b, hb⟩ := p
  exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext (unchart_chart hb hu).symm)))

theorem exists_onHalf (b : Fin 4 → ℝ) : ∃ u, OnHalf u b :=
  (le_total (b 1) (b 0)).elim (fun h => ⟨1, Or.inl ⟨rfl, h⟩⟩) fun h => ⟨-1, Or.inr ⟨rfl, h⟩⟩

theorem place_eq_of_glueStep {p q : Pieces}
    (h : GlueStep side perm (fun _ _ => True) p q) : place p.1 p.2 = place q.1 q.2 := by
  obtain ⟨f, hp, h0, hq, hb⟩ := h
  obtain ⟨t, b, hb'⟩ := p
  obtain ⟨t', b', hb''⟩ := q
  simp only at hp h0 hq hb ⊢
  subst hp hq hb
  obtain ⟨u, hu⟩ := exists_onHalf b
  rcases f with ⟨o, d, s⟩ | ⟨s, t, v⟩
  · have hsame : b ∘ (perm (.inl (o, d, s))).symm = b := funext fun a => rfl
    simp only [hsame]
    have hc := chart_mem_corner hb'
    cases d <;>
    · simp only [side, Equiv.coe_fn_mk] at h0 ⊢
      rw [place_eq _ hb' hu, place_eq _ hb' hu]
      refine (octantPoint_eq_iff (pieceMap_mem_core _ hc).1 (pieceMap_mem_core _ hc).1).2
        ⟨rfl, fun i hne => ?_⟩
      fin_cases i <;> simp [signsAt, sideSign] at hne
      exact onWall_pieceMap _ hc (by simpa [chart] using h0)
  · have hh := mem_tetrahedron.1 hb'
    have hv : OnHalf v b ∧ OnHalf v (b ∘ (perm (.inr (s, t, v))).symm) := by
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [side] at h0 <;>
        simp [OnHalf, perm, Equiv.Perm.mul_def, Equiv.swap_apply_def, h0, (hh.1 0).1, (hh.1 1).1,
          (hh.1 3).1]
    rw [place_eq _ hb' hv.1, place_eq _ hb'' hv.2]
    refine (octantPoint_eq_iff (pieceMap_mem_core _ (chart_mem_corner hb')).1
      (pieceMap_mem_core _ (chart_mem_corner hb'')).1).2 ⟨?_, fun i hne => ?_⟩
    · refine (lowerMap_eq_upperMap_iff (shift_mem_corner (chart_mem_corner hb') 1)
        (chart_mem_corner hb'')).2 ?_
      have hb2 := hh.1 2
      have hb3 := hh.1 3
      have hr : ∀ a : ℝ, a ≤ 2 / 3 → max 1 (2 / (1 + 3 * max 0 (1 - a))) = 1 := fun a ha =>
        max_eq_left ((div_le_one (by positivity)).2 (by linarith [le_max_right 0 (1 - a)]))
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [side] at h0
      · have e1 : b 2 + b 3 = 1 - b 0 := by linarith
        have e2 : b 0 + b 2 = 1 - b 3 := by linarith
        refine ⟨?_, funext fun k => ?_⟩
        · simp [chart, h0, e1, hr _ (hh.1 0).2, abs_of_nonneg (hh.1 0).1]; linarith
        · fin_cases k <;> simp [chart, perm, Equiv.Perm.mul_def, Equiv.swap_apply_def, h0, e1, e2,
            hr _ (hh.1 0).2, hr _ (hh.1 3).2, abs_of_nonneg (hh.1 0).1, abs_of_nonneg (hh.1 3).1]
      · have e1 : b 2 + b 3 = 1 - b 1 := by linarith
        have e2 : b 1 + b 2 = 1 - b 3 := by linarith
        refine ⟨?_, funext fun k => ?_⟩
        · simp [chart, h0, e1, hr _ (hh.1 1).2, abs_of_nonneg (hh.1 1).1]; linarith
        · fin_cases k <;> simp [chart, perm, Equiv.Perm.mul_def, Equiv.swap_apply_def, h0, e1, e2,
            hr _ (hh.1 1).2, hr _ (hh.1 3).2, abs_of_nonneg (hh.1 1).1, abs_of_nonneg (hh.1 3).1]
    · exact absurd (by fin_cases i <;> rfl) hne

/-- The sphere without the neighbourhoods of the Borromean rings has an ideal triangulation. -/
theorem exists_ideal_gluedTetrahedra :
    ∃ T : GluedTetrahedra borromeanCore, ∀ t a, T.ideal t a := by
  let f : GluedSpace side perm (fun _ _ => True) → borromeanCore := Quot.lift
    (fun p : Pieces => ⟨⟨place p.1 p.2, mem_sphere_zero_iff_norm.2 (by
      obtain ⟨σ, c, hc, e⟩ := place_mem p
      rw [← e]
      exact norm_octantPoint σ hc.1)⟩, place_mem p⟩)
    fun p q h => Subtype.ext (Subtype.ext (place_eq_of_glueStep h))
  have hf : Continuous f := continuous_quot_lift _ (((continuous_sigma fun t =>
    (continuousOn_place t).domRestrict).subtype_mk _).subtype_mk _)
  have hinj : Function.Injective f := by
    rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨u, hu⟩ := exists_onHalf p.2
    obtain ⟨v, hv⟩ := exists_onHalf q.2
    have h' : place p.1 p.2 = place q.1 q.2 :=
      congrArg (fun y : borromeanCore => ((y : SphereThree) : EuclideanSpace ℝ (Fin 4))) h
    rw [place_eq _ p.2.2 hu, place_eq _ q.2.2 hv,
      octantPoint_eq_iff (pieceMap_mem_core _ (chart_mem_corner p.2.2)).1
        (pieceMap_mem_core _ (chart_mem_corner q.2.2)).1] at h'
    exact ((mk_eq_cls p hu).trans (cls_eq _ _ _ _ _ _ h'.1 h'.2)).trans (mk_eq_cls q hv).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨y, σ, c, hc, hy⟩
    obtain ⟨o, x, hx, hxc⟩ : ∃ o, ∃ x ∈ corner, pieceMap o x = c := by
      rcases exists_of_mem_core hc with ⟨y', h, rfl⟩ | ⟨z, h, rfl⟩
      · exact ⟨false, fun k => y' (k + 2), shift_mem_corner h 2, congrArg lowerMap
          (funext fun k => by simp [add_one_add_two])⟩
      · exact ⟨true, z, h, rfl⟩
    obtain ⟨hb, hu, hch⟩ := unchart_mem (σ 2) hx
    refine ⟨Quot.mk _ ⟨(o, σ 0, σ 1), unchart (σ 2) x, hb⟩, Subtype.ext (Subtype.ext ?_)⟩
    show place _ _ = (y : EuclideanSpace ℝ (Fin 4))
    rw [place_eq _ hb hu, hch, hxc, ← hy]
    congr 1
    funext k; fin_cases k <;> rfl
  have : CompactSpace cutTetrahedron := isCompact_iff_compactSpace.1
    (by
      rw [show cutTetrahedron = stdSimplex ℝ (Fin 4) ∩ ⋂ a, {b | b a ≤ 2 / 3} by
        ext b; simp [truncatedTetrahedron]]
      exact (isCompact_stdSimplex ℝ (Fin 4)).inter_right
        (isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const))
  have : CompactSpace (GluedSpace side perm fun _ _ => True) := Quot.compactSpace
  exact ⟨{ Tet := Tet
           Face := Face
           side := side
           perm := perm
           perm_apex := perm_apex
           ideal := fun _ _ => True
           ideal_perm := fun _ _ _ => Iff.rfl
           homeo := Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf }, fun _ _ => trivial⟩

end Knot.BorromeanIdeal

end
