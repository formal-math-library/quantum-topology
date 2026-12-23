/-
The boundary loop of the standard surface as a product of commutators of the based loops.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.FrontPaths

/-!
# The boundary of `F_g` and its based loops

The square of `F_g` is cut along segments between the feet.  Each piece is a rectangle with one
hole, so its boundary is the loop around that hole, and the tube of a handle carries the circle at
one foot to the circle at the other.  So the rim, run clockwise seen from above from the base
point, is homotopic to the product of the commutators `αᵢ βᵢ αᵢ⁻¹ βᵢ⁻¹` in increasing order.

## Main results

* `FiniteTypeFoundations.SurfaceBoundary.rimLoop`: the rim run clockwise from the base point.
* `FiniteTypeFoundations.SurfaceBoundary.mk_rimLoop`: it is the product of the commutators.
-/

open Set
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations.SurfaceBoundary


/-- Two paths which lift to a convex piece of the plane with common ends are homotopic. -/
theorem mk_eq_of_convex {X : Type} [TopologicalSpace X] {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    (Φ : C(K, X)) {x y : X} (γ δ : Path x y) (u v : C(I, K)) (hγ : ∀ t, Φ (u t) = γ t)
    (hδ : ∀ t, Φ (v t) = δ t) (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := by
  let w : I × I → K := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (u p.2 : ℝ × ℝ) + (p.1 : ℝ) • (v p.2 : ℝ × ℝ),
      hK (u p.2).2 (v p.2).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
  have hw : Continuous w := Continuous.subtype_mk (by fun_prop) _
  refine Path.Homotopic.Quotient.eq.2
    ⟨{ toFun := fun p => Φ (w p)
       continuous_toFun := Φ.continuous.comp hw
       map_zero_left := fun t => ?_
       map_one_left := fun t => ?_
       prop' := fun s t ht => ?_ }⟩
  · show Φ (w (0, t)) = γ t
    rw [← hγ t]
    exact congrArg Φ (Subtype.ext (by simp [w]))
  · show Φ (w (1, t)) = δ t
    rw [← hδ t]
    exact congrArg Φ (Subtype.ext (by simp [w]))
  · show Φ (w (s, t)) = γ t
    rw [← hγ t]
    refine congrArg Φ (Subtype.ext ?_)
    rcases ht with rfl | (rfl : t = 1)
    · simp [w, h0, ← add_smul]
    · simp [w, h1, ← add_smul]

/-! ### A rectangle with one hole -/

/-- The rectangle `[-1/4, 1/4] × [-1, 1]` without the open disc of radius `1/12` at the centre. -/
def cell : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 / 4 ∧ |p.2| ≤ 1 ∧ 1 / 144 ≤ p.1 ^ 2 + p.2 ^ 2}

/-- A segment between two points of the cell, given that it stays in it. -/
def cellSeg (a b : cell)
    (h : ∀ t : I, (1 - (t : ℝ)) • (a : ℝ × ℝ) + (t : ℝ) • (b : ℝ × ℝ) ∈ cell) : Path a b where
  toFun t := ⟨_, h t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- In squared coordinates a quarter of the cell is convex, so paths in one quarter with common
ends are homotopic. -/
theorem mk_eq_of_quarter {sx sy : ℝ} (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) {x y : cell}
    (γ δ : Path x y) (hγ : ∀ t, 0 ≤ sx * (γ t : ℝ × ℝ).1 ∧ 0 ≤ sy * (γ t : ℝ × ℝ).2)
    (hδ : ∀ t, 0 ≤ sx * (δ t : ℝ × ℝ).1 ∧ 0 ≤ sy * (δ t : ℝ × ℝ).2) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := by
  let K : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Icc 0 (1 / 16) ∧ q.2 ∈ Icc 0 1 ∧ 1 / 144 ≤ q.1 + q.2}
  have hK : Convex ℝ K := by
    rintro p ⟨⟨p0, p1⟩, ⟨p2, p3⟩, p4⟩ q ⟨⟨q0, q1⟩, ⟨q2, q3⟩, q4⟩ a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith
  have sq : ∀ {s : ℝ}, s = 1 ∨ s = -1 → s ^ 2 = 1 := by rintro s (rfl | rfl) <;> norm_num
  let Φ : C(K, cell) :=
    ⟨fun q => ⟨(sx * √q.1.1, sy * √q.1.2), by
      obtain ⟨⟨q0, q1⟩, ⟨q2, q3⟩, q4⟩ := q.2
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          show |sx| = 1 by rcases hsx with rfl | rfl <;> norm_num, one_mul]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, q1.trans_eq (by norm_num)⟩
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          show |sy| = 1 by rcases hsy with rfl | rfl <;> norm_num, one_mul]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, q3.trans_eq (by norm_num)⟩
      · rw [mul_pow, mul_pow, sq hsx, sq hsy, one_mul, one_mul, Real.sq_sqrt q0, Real.sq_sqrt q2]
        exact q4⟩, by fun_prop⟩
  have hmem : ∀ p : cell, ((p : ℝ × ℝ).1 ^ 2, (p : ℝ × ℝ).2 ^ 2) ∈ K := fun p =>
    ⟨⟨sq_nonneg _, by nlinarith [sq_abs (p : ℝ × ℝ).1, p.2.1, abs_nonneg (p : ℝ × ℝ).1]⟩,
      ⟨sq_nonneg _, by nlinarith [sq_abs (p : ℝ × ℝ).2, p.2.2.1, abs_nonneg (p : ℝ × ℝ).2]⟩, p.2.2.2⟩
  let lift : C(cell, K) := ⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩
  have hΦ : ∀ p : cell, 0 ≤ sx * (p : ℝ × ℝ).1 → 0 ≤ sy * (p : ℝ × ℝ).2 → Φ (lift p) = p := by
    intro p h1 h2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show sx * √((p : ℝ × ℝ).1 ^ 2) = _
      rw [Real.sqrt_sq_eq_abs]
      rcases hsx with rfl | rfl
      · rw [abs_of_nonneg (by linarith), one_mul]
      · rw [abs_of_nonpos (by linarith), neg_one_mul, neg_neg]
    · show sy * √((p : ℝ × ℝ).2 ^ 2) = _
      rw [Real.sqrt_sq_eq_abs]
      rcases hsy with rfl | rfl
      · rw [abs_of_nonneg (by linarith), one_mul]
      · rw [abs_of_nonpos (by linarith), neg_one_mul, neg_neg]
  refine mk_eq_of_convex hK Φ γ δ (lift.comp γ.toContinuousMap) (lift.comp δ.toContinuousMap)
    (fun t => hΦ _ (hγ t).1 (hγ t).2) (fun t => hΦ _ (hδ t).1 (hδ t).2) ?_ ?_
  · simp
  · simp

/-- The middle of the front edge of the cell. -/
def cS : cell := ⟨(0, -1), by norm_num [cell]⟩

/-- The front of the circle of the cell. -/
def cS' : cell := ⟨(0, -(1 / 12)), by norm_num [cell]⟩

/-- The right front corner of the cell. -/
def cSE : cell := ⟨(1 / 4, -1), by norm_num [cell]⟩

/-- The middle of the right edge of the cell. -/
def cE : cell := ⟨(1 / 4, 0), by norm_num [cell]⟩

/-- The right point of the circle of the cell. -/
def cE' : cell := ⟨(1 / 12, 0), by norm_num [cell]⟩

/-- The right back corner of the cell. -/
def cNE : cell := ⟨(1 / 4, 1), by norm_num [cell]⟩

/-- The middle of the back edge of the cell. -/
def cN : cell := ⟨(0, 1), by norm_num [cell]⟩

/-- The back of the circle of the cell. -/
def cN' : cell := ⟨(0, 1 / 12), by norm_num [cell]⟩

/-- The left back corner of the cell. -/
def cNW : cell := ⟨(-(1 / 4), 1), by norm_num [cell]⟩

/-- The middle of the left edge of the cell. -/
def cW : cell := ⟨(-(1 / 4), 0), by norm_num [cell]⟩

/-- The left point of the circle of the cell. -/
def cW' : cell := ⟨(-(1 / 12), 0), by norm_num [cell]⟩

/-- The left front corner of the cell. -/
def cSW : cell := ⟨(-(1 / 4), -1), by norm_num [cell]⟩

/-- A segment in one quarter of the cell outside the disc. -/
theorem seg_mem {a b : cell} (h : (1 / 12 ≤ (a : ℝ × ℝ).1 ∧ 1 / 12 ≤ (b : ℝ × ℝ).1) ∨
      ((a : ℝ × ℝ).1 ≤ -(1 / 12) ∧ (b : ℝ × ℝ).1 ≤ -(1 / 12)) ∨
      (1 / 12 ≤ (a : ℝ × ℝ).2 ∧ 1 / 12 ≤ (b : ℝ × ℝ).2) ∨
      ((a : ℝ × ℝ).2 ≤ -(1 / 12) ∧ (b : ℝ × ℝ).2 ≤ -(1 / 12))) (t : I) :
    (1 - (t : ℝ)) • (a : ℝ × ℝ) + (t : ℝ) • (b : ℝ × ℝ) ∈ cell := by
  have ht := t.2.1
  have ht' := t.2.2
  have ha := abs_le.1 a.2.1
  have ha' := abs_le.1 a.2.2.1
  have hb := abs_le.1 b.2.1
  have hb' := abs_le.1 b.2.2.1
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rotate_right
  · rcases h with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · have : 1 / 12 ≤ (1 - (t : ℝ)) * (a : ℝ × ℝ).1 + (t : ℝ) * (b : ℝ × ℝ).1 := by nlinarith
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * (a : ℝ × ℝ).2 + (t : ℝ) * (b : ℝ × ℝ).2)]
    · have : (1 - (t : ℝ)) * (a : ℝ × ℝ).1 + (t : ℝ) * (b : ℝ × ℝ).1 ≤ -(1 / 12) := by nlinarith
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * (a : ℝ × ℝ).2 + (t : ℝ) * (b : ℝ × ℝ).2)]
    · have : 1 / 12 ≤ (1 - (t : ℝ)) * (a : ℝ × ℝ).2 + (t : ℝ) * (b : ℝ × ℝ).2 := by nlinarith
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * (a : ℝ × ℝ).1 + (t : ℝ) * (b : ℝ × ℝ).1)]
    · have : (1 - (t : ℝ)) * (a : ℝ × ℝ).2 + (t : ℝ) * (b : ℝ × ℝ).2 ≤ -(1 / 12) := by nlinarith
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * (a : ℝ × ℝ).1 + (t : ℝ) * (b : ℝ × ℝ).1)]
  all_goals nlinarith

/-- The boundary of the cell, run anticlockwise from the middle of the front edge. -/
def cellBoundary : Path cS cS :=
  ((cellSeg cS cSE (seg_mem (by norm_num [cS, cSE]))).trans
    (cellSeg cSE cNE (seg_mem (by norm_num [cNE, cSE])))).trans
  ((cellSeg cNE cNW (seg_mem (by norm_num [cNE, cNW]))).trans
    ((cellSeg cNW cSW (seg_mem (by norm_num [cSW, cNW]))).trans
      (cellSeg cSW cS (seg_mem (by norm_num [cS, cSW])))))

/-- The segment from the middle of the front edge to the circle. -/
def cellSpoke : Path cS cS' :=
  cellSeg cS cS' (seg_mem (by norm_num [cS, cS']))

/-- The point of the circle at the angle `2πt` from its front. -/
def cirPoint (t : ℝ) : cell :=
  ⟨(Real.sin (2 * π * t) / 12, -(Real.cos (2 * π * t) / 12)), by
    have h1 := abs_le.1 (Real.abs_sin_le_one (2 * π * t))
    have h2 := abs_le.1 (Real.abs_cos_le_one (2 * π * t))
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    show _ ≤ (Real.sin (2 * π * t) / 12) ^ 2 + (-(Real.cos (2 * π * t) / 12)) ^ 2
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]⟩

/-- The circle of the cell is continuous in its parameter. -/
theorem continuous_cirPoint : Continuous cirPoint := by
  unfold cirPoint; fun_prop

/-- The circle of the cell, run anticlockwise from its front. -/
def cellCircle : Path cS' cS' where
  toFun t := cirPoint t
  continuous_toFun := continuous_cirPoint.comp continuous_subtype_val
  source' := Subtype.ext (by simp [cirPoint, cS'])
  target' := Subtype.ext (by simp [cirPoint, cS'])

/-- A segment of the cell splits at any of its points. -/
theorem mk_seg_split (a m b : cell)
    (hab : ∀ t : I, (1 - (t : ℝ)) • (a : ℝ × ℝ) + (t : ℝ) • (b : ℝ × ℝ) ∈ cell)
    (ham : ∀ t : I, (1 - (t : ℝ)) • (a : ℝ × ℝ) + (t : ℝ) • (m : ℝ × ℝ) ∈ cell)
    (hmb : ∀ t : I, (1 - (t : ℝ)) • (m : ℝ × ℝ) + (t : ℝ) • (b : ℝ × ℝ) ∈ cell) (s : I)
    (hm : (m : ℝ × ℝ) = (1 - (s : ℝ)) • (a : ℝ × ℝ) + (s : ℝ) • (b : ℝ × ℝ)) :
    Path.Homotopic.Quotient.mk (cellSeg a b hab) =
      (Path.Homotopic.Quotient.mk (cellSeg a m ham)).trans (Path.Homotopic.Quotient.mk (cellSeg m b hmb)) := by
  have hsub : segment ℝ (a : ℝ × ℝ) (b : ℝ × ℝ) ⊆ cell := by
    rw [segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    exact hab ⟨t, ht⟩
  have hms : (m : ℝ × ℝ) ∈ segment ℝ (a : ℝ × ℝ) (b : ℝ × ℝ) :=
    ⟨1 - (s : ℝ), s, by linarith [s.2.2], s.2.1, by ring, hm.symm⟩
  let p := cellSeg a b hab
  let q := (cellSeg a m ham).trans (cellSeg m b hmb)
  have hp : ∀ t, (p t : ℝ × ℝ) ∈ segment ℝ (a : ℝ × ℝ) (b : ℝ × ℝ) := fun t =>
    ⟨1 - (t : ℝ), t, by linarith [t.2.2], t.2.1, by ring, rfl⟩
  have hq : ∀ t, (q t : ℝ × ℝ) ∈ segment ℝ (a : ℝ × ℝ) (b : ℝ × ℝ) := by
    intro t
    simp only [q, Path.trans_apply]
    split_ifs
    · exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hms
        ⟨1 - 2 * (t : ℝ), 2 * (t : ℝ), by linarith, by linarith [t.2.1], by ring, rfl⟩
    · exact (convex_segment _ _).segment_subset hms (right_mem_segment _ _ _)
        ⟨1 - (2 * (t : ℝ) - 1), 2 * (t : ℝ) - 1, by linarith [t.2.2], by linarith, by ring, rfl⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_of_convex (convex_segment (a : ℝ × ℝ) (b : ℝ × ℝ))
    ⟨fun x => ⟨x.1, hsub x.2⟩, by fun_prop⟩ p q
    ⟨fun t => ⟨p t, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    ⟨fun t => ⟨q t, hq t⟩, (continuous_subtype_val.comp q.continuous).subtype_mk _⟩
    (fun t => rfl) (fun t => rfl) (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- A quarter turn of the circle. -/
def arc (k : ℕ) (a b : cell) (ha : cirPoint ((k : ℝ) / 4) = a)
    (hb : cirPoint (((k : ℝ) + 1) / 4) = b) : Path a b where
  toFun t := cirPoint (((k : ℝ) + t) / 4)
  continuous_toFun := continuous_cirPoint.comp (by fun_prop)
  source' := by simpa using ha
  target' := by simpa using hb

/-- The circle starts at its front. -/
theorem cirPoint_zero : cirPoint 0 = cS' := Subtype.ext (by simp [cirPoint, cS'])

/-- After a quarter turn the circle is on the right. -/
theorem cirPoint_quarter : cirPoint (1 / 4) = cE' :=
  Subtype.ext (Prod.ext (by
      show Real.sin (2 * π * (1 / 4)) / 12 = 1 / 12
      rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two])
    (by
      show -(Real.cos (2 * π * (1 / 4)) / 12) = 0
      rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]; norm_num))

/-- After a half turn the circle is at the back. -/
theorem cirPoint_half : cirPoint (2 / 4) = cN' :=
  Subtype.ext (Prod.ext (by
      show Real.sin (2 * π * (2 / 4)) / 12 = 0
      rw [show 2 * π * (2 / 4) = π by ring, Real.sin_pi]; norm_num)
    (by
      show -(Real.cos (2 * π * (2 / 4)) / 12) = 1 / 12
      rw [show 2 * π * (2 / 4) = π by ring, Real.cos_pi]; norm_num))

/-- After three quarter turns the circle is on the left. -/
theorem cirPoint_three : cirPoint (3 / 4) = cW' :=
  Subtype.ext (Prod.ext (by
      show Real.sin (2 * π * (3 / 4)) / 12 = -(1 / 12)
      rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num)
    (by
      show -(Real.cos (2 * π * (3 / 4)) / 12) = 0
      rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two]
      norm_num))

/-- After a turn the circle is at its front. -/
theorem cirPoint_one : cirPoint (4 / 4) = cS' := Subtype.ext (by simp [cirPoint, cS'])

/-- The arc from the front to the right. -/
def arc0 : Path cS' cE' := arc 0 _ _ (by simpa using cirPoint_zero) (by simpa using cirPoint_quarter)

/-- The arc from the right to the back. -/
def arc1 : Path cE' cN' :=
  arc 1 _ _ (by simpa using cirPoint_quarter) (by rw [Nat.cast_one, show ((1 : ℝ) + 1) / 4 = 2 / 4 by norm_num]; exact cirPoint_half)

/-- The arc from the back to the left. -/
def arc2 : Path cN' cW' :=
  arc 2 _ _ (by exact_mod_cast cirPoint_half)
    (by rw [Nat.cast_ofNat, show ((2 : ℝ) + 1) / 4 = 3 / 4 by norm_num]; exact cirPoint_three)

/-- The arc from the left to the front. -/
def arc3 : Path cW' cS' :=
  arc 3 _ _ (by exact_mod_cast cirPoint_three)
    (by rw [Nat.cast_ofNat, show ((3 : ℝ) + 1) / 4 = 4 / 4 by norm_num]; exact cirPoint_one)

/-- The circle is made of its four arcs. -/
theorem cellCircle_eq : cellCircle = (arc0.trans arc1).trans (arc2.trans arc3) := by
  refine Path.ext (funext fun t => ?_)
  simp only [Path.trans_apply]
  split_ifs <;> (refine congrArg cirPoint ?_; push_cast; ring)

/-- An arc lies in its quarter. -/
theorem arc_quarter {k : ℕ} {a b : cell} {ha : cirPoint ((k : ℝ) / 4) = a}
    {hb : cirPoint (((k : ℝ) + 1) / 4) = b} {sx sy : ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ sx * Real.sin (2 * π * (((k : ℝ) + x) / 4)) ∧
      0 ≤ sy * -Real.cos (2 * π * (((k : ℝ) + x) / 4))) (t : I) :
    0 ≤ sx * (arc k a b ha hb t : ℝ × ℝ).1 ∧ 0 ≤ sy * (arc k a b ha hb t : ℝ × ℝ).2 := by
  obtain ⟨h1, h2⟩ := h t t.2
  show 0 ≤ sx * (Real.sin _ / 12) ∧ 0 ≤ sy * -(Real.cos _ / 12)
  constructor <;> linarith

/-- A path made of two segments in one quarter stays in it. -/
theorem two_segs {a m b : cell} {h1 h2} {sx sy : ℝ}
    (ha : 0 ≤ sx * (a : ℝ × ℝ).1 ∧ 0 ≤ sy * (a : ℝ × ℝ).2)
    (hm : 0 ≤ sx * (m : ℝ × ℝ).1 ∧ 0 ≤ sy * (m : ℝ × ℝ).2)
    (hb : 0 ≤ sx * (b : ℝ × ℝ).1 ∧ 0 ≤ sy * (b : ℝ × ℝ).2) (t : I) :
    0 ≤ sx * (((cellSeg a m h1).trans (cellSeg m b h2)) t : ℝ × ℝ).1 ∧
      0 ≤ sy * (((cellSeg a m h1).trans (cellSeg m b h2)) t : ℝ × ℝ).2 := by
  have key : ∀ (s : ℝ) (p q : ℝ × ℝ), s ∈ Icc (0 : ℝ) 1 → 0 ≤ sx * p.1 ∧ 0 ≤ sy * p.2 →
      0 ≤ sx * q.1 ∧ 0 ≤ sy * q.2 →
      0 ≤ sx * ((1 - s) • p + s • q).1 ∧ 0 ≤ sy * ((1 - s) • p + s • q).2 := by
    intro s p q hs hp hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> nlinarith [hs.1, hs.2]
  simp only [Path.trans_apply]
  split_ifs
  · exact key _ _ _ (Subtype.coe_prop _) ha hm
  · exact key _ _ _ (Subtype.coe_prop _) hm hb

/-- A spoke, a quarter turn and the next spoke stay in their quarter. -/
theorem spoke_arc_spoke {a a' b' b : cell} {h1 h2} {k : ℕ} {hk hk'} {sx sy : ℝ}
    (ha : 0 ≤ sx * (a : ℝ × ℝ).1 ∧ 0 ≤ sy * (a : ℝ × ℝ).2)
    (ha' : 0 ≤ sx * (a' : ℝ × ℝ).1 ∧ 0 ≤ sy * (a' : ℝ × ℝ).2)
    (hb' : 0 ≤ sx * (b' : ℝ × ℝ).1 ∧ 0 ≤ sy * (b' : ℝ × ℝ).2)
    (hb : 0 ≤ sx * (b : ℝ × ℝ).1 ∧ 0 ≤ sy * (b : ℝ × ℝ).2)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ sx * Real.sin (2 * π * (((k : ℝ) + x) / 4)) ∧
      0 ≤ sy * -Real.cos (2 * π * (((k : ℝ) + x) / 4))) (t : I) :
    0 ≤ sx * (((cellSeg a a' h1).trans (arc k a' b' hk hk')).trans (cellSeg b' b h2) t : ℝ × ℝ).1 ∧
      0 ≤ sy * (((cellSeg a a' h1).trans (arc k a' b' hk hk')).trans (cellSeg b' b h2) t :
        ℝ × ℝ).2 := by
  have key : ∀ (s : I) (p q : ℝ × ℝ), 0 ≤ sx * p.1 ∧ 0 ≤ sy * p.2 →
      0 ≤ sx * q.1 ∧ 0 ≤ sy * q.2 →
      0 ≤ sx * ((1 - (s : ℝ)) • p + (s : ℝ) • q).1 ∧
        0 ≤ sy * ((1 - (s : ℝ)) • p + (s : ℝ) • q).2 := by
    intro s p q hp hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> nlinarith [s.2.1, s.2.2]
  simp only [Path.trans_apply]
  split_ifs
  · exact key _ _ _ ha ha'
  · exact arc_quarter h _
  · exact key _ _ _ hb' hb

/-- **The boundary of the cell is the loop around its hole.** -/
theorem mk_cellBoundary : Path.Homotopic.Quotient.mk cellBoundary =
    ((Path.Homotopic.Quotient.mk cellSpoke).trans (Path.Homotopic.Quotient.mk cellCircle)).trans
      (Path.Homotopic.Quotient.mk cellSpoke).symm := by
  have sc : ∀ k : ℕ, k < 4 → ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ (if k < 2 then (1 : ℝ) else -1) * Real.sin (2 * π * (((k : ℝ) + x) / 4)) ∧
      0 ≤ (if k = 1 ∨ k = 2 then (1 : ℝ) else -1) *
        -Real.cos (2 * π * (((k : ℝ) + x) / 4)) := by
    intro k hk x hx
    have h0 := mul_nonneg Real.pi_pos.le hx.1
    have h1 : π * x ≤ π := mul_le_of_le_one_right Real.pi_pos.le hx.2
    have hs : 0 ≤ Real.sin (π * x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc : 0 ≤ Real.cos (π * x / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    interval_cases k
    · rw [show 2 * π * (((0 : ℕ) + x) / 4) = π * x / 2 by push_cast; ring]
      norm_num; exact ⟨hs, hc⟩
    · rw [show 2 * π * (((1 : ℕ) + x) / 4) = π * x / 2 + π / 2 by push_cast; ring,
        Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      norm_num; exact ⟨hc, hs⟩
    · rw [show 2 * π * (((2 : ℕ) + x) / 4) = π * x / 2 + π by push_cast; ring,
        Real.sin_add_pi, Real.cos_add_pi]
      norm_num; exact ⟨hs, hc⟩
    · rw [show 2 * π * (((3 : ℕ) + x) / 4) = π * x / 2 + π / 2 + π by push_cast; ring,
        Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      norm_num; exact ⟨hc, hs⟩
  let E := cellSeg cE' cE (seg_mem (by norm_num [cE, cE']))
  let N := cellSeg cN' cN (seg_mem (by norm_num [cN, cN']))
  let W := cellSeg cW' cW (seg_mem (by norm_num [cW, cW']))
  let S := cellSeg cS' cS (seg_mem (by norm_num [cS, cS']))
  let E' := cellSeg cE cE' (seg_mem (by norm_num [cE, cE']))
  let N' := cellSeg cN cN' (seg_mem (by norm_num [cN, cN']))
  let W' := cellSeg cW cW' (seg_mem (by norm_num [cW, cW']))
  have q0 : Path.Homotopic.Quotient.mk ((cellSeg cS cSE (seg_mem (by norm_num [cS, cSE]))).trans
      (cellSeg cSE cE (seg_mem (by norm_num [cE, cSE])))) =
      Path.Homotopic.Quotient.mk ((cellSpoke.trans arc0).trans E) :=
    mk_eq_of_quarter (sx := 1) (sy := -1) (.inl rfl) (.inr rfl) _ _
      (two_segs (by norm_num [cS]) (by norm_num [cSE]) (by norm_num [cE]))
      (spoke_arc_spoke (by norm_num [cS]) (by norm_num [cS']) (by norm_num [cE'])
        (by norm_num [cE]) (by simpa using sc 0 (by norm_num)))
  have q1 : Path.Homotopic.Quotient.mk ((cellSeg cE cNE (seg_mem (by norm_num [cE, cNE]))).trans
      (cellSeg cNE cN (seg_mem (by norm_num [cN, cNE])))) =
      Path.Homotopic.Quotient.mk ((E'.trans arc1).trans N) :=
    mk_eq_of_quarter (sx := 1) (sy := 1) (.inl rfl) (.inl rfl) _ _
      (two_segs (by norm_num [cE]) (by norm_num [cNE]) (by norm_num [cN]))
      (spoke_arc_spoke (by norm_num [cE]) (by norm_num [cE']) (by norm_num [cN'])
        (by norm_num [cN]) (by simpa using sc 1 (by norm_num)))
  have q2 : Path.Homotopic.Quotient.mk ((cellSeg cN cNW (seg_mem (by norm_num [cN, cNW]))).trans
      (cellSeg cNW cW (seg_mem (by norm_num [cW, cNW])))) =
      Path.Homotopic.Quotient.mk ((N'.trans arc2).trans W) :=
    mk_eq_of_quarter (sx := -1) (sy := 1) (.inr rfl) (.inl rfl) _ _
      (two_segs (by norm_num [cN]) (by norm_num [cNW]) (by norm_num [cW]))
      (spoke_arc_spoke (by norm_num [cN]) (by norm_num [cN']) (by norm_num [cW'])
        (by norm_num [cW]) (by simpa using sc 2 (by norm_num)))
  have q3 : Path.Homotopic.Quotient.mk ((cellSeg cW cSW (seg_mem (by norm_num [cW, cSW]))).trans
      (cellSeg cSW cS (seg_mem (by norm_num [cS, cSW])))) =
      Path.Homotopic.Quotient.mk ((W'.trans arc3).trans S) :=
    mk_eq_of_quarter (sx := -1) (sy := -1) (.inr rfl) (.inr rfl) _ _
      (two_segs (by norm_num [cW]) (by norm_num [cSW]) (by norm_num [cS]))
      (spoke_arc_spoke (by norm_num [cW]) (by norm_num [cW']) (by norm_num [cS'])
        (by norm_num [cS]) (by simpa using sc 3 (by norm_num)))
  have rev : ∀ (a b : cell) h h', (cellSeg a b h).symm = cellSeg b a h' := fun a b h h' =>
    Path.ext (funext fun t => Subtype.ext (by
      show (1 - (1 - (t : ℝ))) • (a : ℝ × ℝ) + (1 - (t : ℝ)) • (b : ℝ × ℝ) = _
      show _ = (1 - (t : ℝ)) • (b : ℝ × ℝ) + (t : ℝ) • (a : ℝ × ℝ)
      rw [sub_sub_cancel, add_comm]))
  have eE : E' = E.symm := (rev _ _ _ _).symm
  have eN : N' = N.symm := (rev _ _ _ _).symm
  have eW : W' = W.symm := (rev _ _ _ _).symm
  have eS : S = cellSpoke.symm := (rev _ _ _ _).symm
  simp only [cellBoundary, cellCircle_eq, Path.Homotopic.Quotient.mk_trans] at q0 q1 q2 q3 ⊢
  rw [mk_seg_split cSE cE cNE _ (seg_mem (by norm_num [cE, cSE]))
      (seg_mem (by norm_num [cE, cNE])) ⟨1 / 2, by norm_num, by norm_num⟩
      (by norm_num [cSE, cE, cNE, Prod.ext_iff]),
    mk_seg_split cNE cN cNW _ (seg_mem (by norm_num [cN, cNE]))
      (seg_mem (by norm_num [cN, cNW])) ⟨1 / 2, by norm_num, by norm_num⟩
      (by norm_num [cNE, cN, cNW, Prod.ext_iff]),
    mk_seg_split cNW cW cSW _ (seg_mem (by norm_num [cW, cNW]))
      (seg_mem (by norm_num [cW, cSW])) ⟨1 / 2, by norm_num, by norm_num⟩
      (by norm_num [cNW, cW, cSW, Prod.ext_iff])]
  rw [eE] at q1
  rw [eN] at q2
  rw [eW, eS] at q3
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] at q0 q1 q2 q3 ⊢
  calc _ = ((Path.Homotopic.Quotient.mk (cellSeg cS cSE _)).trans (Path.Homotopic.Quotient.mk (cellSeg cSE cE _))).trans
        (((Path.Homotopic.Quotient.mk (cellSeg cE cNE _)).trans (Path.Homotopic.Quotient.mk (cellSeg cNE cN _))).trans
          (((Path.Homotopic.Quotient.mk (cellSeg cN cNW _)).trans (Path.Homotopic.Quotient.mk (cellSeg cNW cW _))).trans
            ((Path.Homotopic.Quotient.mk (cellSeg cW cSW _)).trans (Path.Homotopic.Quotient.mk (cellSeg cSW cS _))))) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by
        rw [q0, q1, q2, q3]
        simp only [Path.Homotopic.Quotient.trans_assoc]
        simp [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _).symm]

/-! ### The cuts of the square -/

variable {g : ℕ}

/-- The straight segment between two points of `F_g`, given that it stays in `F_g`. -/
def segPath (x y : standardSurface g)
    (h : ∀ t : I, (1 - (t : ℝ)) • (x : Space) + (t : ℝ) • (y : Space) ∈ standardSurface g) :
    Path x y where
  toFun t := ⟨_, h t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- A point of the square in stretched coordinates. -/
def pl (g : ℕ) (X y : ℝ) : Space :=
  !₂[2 * X / ((g : ℝ) + 1) - 1, y, 0]

/-- The squared distance from a core circle at a point of the plane of the square. -/
theorem coreDistSq_pl (X y : ℝ) (j : Fin g) :
    coreDistSq g j (pl g X y) = (|X - ((j : ℕ) + 1)| - 1 / 4) ^ 2 + y ^ 2 := by
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  have hc : handleCoord g j (pl g X y) = X - ((j : ℕ) + 1) := by
    show ((g : ℝ) + 1) / 2 * (2 * X / ((g : ℝ) + 1) - 1 + 1) - _ = _
    field_simp
    ring
  rw [coreDistSq, hc]
  show (√(_ + (0 : ℝ) ^ 2) - 1 / 4) ^ 2 + y ^ 2 = _
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

/-- A point of the square off the feet lies in the surface. -/
theorem pl_mem {X y : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ (g : ℝ) + 1) (hy : |y| ≤ 1)
    (h : ∀ j : Fin g, 1 / 144 ≤ (|X - ((j : ℕ) + 1)| - 1 / 4) ^ 2 + y ^ 2) :
    pl g X y ∈ standardSurface g := by
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  refine ⟨?_, hy, le_rfl, Or.inl ⟨rfl, fun j => ?_⟩⟩
  · show |2 * X / ((g : ℝ) + 1) - 1| ≤ 1
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hg, div_le_iff₀ hg]
    constructor <;> linarith
  · rw [coreDistSq_pl]
    exact le_trans (by norm_num) (h j)

/-- Stretched coordinates are affine. -/
theorem smul_pl (s X X' y y' : ℝ) :
    (1 - s) • pl g X y + s • pl g X' y' = pl g ((1 - s) * X + s * X') ((1 - s) * y + s * y') := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [pl]
  ring

/-- The height `-1` of the front edge or `1` of the back edge. -/
def side (back : Bool) : ℝ :=
  if back then 1 else -1

/-- The two edges have heights of square one. -/
theorem side_sq (back : Bool) : side back ^ 2 = 1 := by
  cases back <;> simp [side]

/-- A value moved into `[0, g + 1]`. -/
def clamp (g : ℕ) (X : ℝ) : ℝ :=
  max 0 (min X ((g : ℝ) + 1))

/-- A clamped value lies in the range of the square. -/
theorem clamp_mem (g : ℕ) (X : ℝ) : 0 ≤ clamp g X ∧ clamp g X ≤ (g : ℝ) + 1 :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

/-- Clamping fixes the range of the square. -/
theorem clamp_of_mem {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ (g : ℝ) + 1) : clamp g X = X := by
  rw [clamp, min_eq_left h1, max_eq_right h0]

/-- The point of the front or back edge at the stretched coordinate `X`. -/
def edgePt (g : ℕ) (back : Bool) (X : ℝ) : standardSurface g :=
  ⟨pl g (clamp g X) (side back), pl_mem (clamp_mem g X).1 (clamp_mem g X).2
    (by cases back <;> norm_num [side]) fun j =>
      le_trans (by rw [side_sq]; norm_num) (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- Paths in one of the strips in front of and behind the feet with common ends are homotopic. -/
theorem mk_eq_of_strip {back : Bool} {x y : standardSurface g} (γ δ : Path x y)
    (hγ : ∀ t, (γ t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (γ t : Space) 1)
    (hδ : ∀ t, (δ t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (δ t : Space) 1) :
    Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ := by
  let K : Set (ℝ × ℝ) := {q | |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ 1 / 12 ≤ side back * q.2}
  have hK : Convex ℝ K := by
    rintro p ⟨p0, p1, p2⟩ q ⟨q0, q1, q2⟩ a b ha hb hab
    rw [abs_le] at p0 p1 q0 q1
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith
  let Φ : C(K, standardSurface g) :=
    ⟨fun q => ⟨!₂[q.1.1, q.1.2, 0], q.2.1, q.2.2.1, le_rfl, Or.inl ⟨rfl, fun j =>
      le_add_of_nonneg_of_le (sq_nonneg _) (show (1 / 12 : ℝ) ^ 2 ≤ q.1.2 ^ 2 by
        rw [show q.1.2 ^ 2 = (side back * q.1.2) ^ 2 by rw [mul_pow, side_sq, one_mul]]
        exact pow_le_pow_left₀ (by norm_num) q.2.2.2 2)⟩⟩, by fun_prop⟩
  let lift : ∀ p : standardSurface g, (p : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (p : Space) 1 → K :=
    fun p h => ⟨((p : Space) 0, (p : Space) 1), p.2.1, p.2.2.1, h.2⟩
  have hΦ : ∀ p h, Φ (lift p h) = p := fun p h => Subtype.ext (PiLp.ext fun k => by
    fin_cases k <;> simp [Φ, lift, h.1])
  refine mk_eq_of_convex hK Φ γ δ
    ⟨fun t => lift (γ t) (hγ t), Continuous.subtype_mk (by fun_prop) _⟩
    ⟨fun t => lift (δ t) (hδ t), Continuous.subtype_mk (by fun_prop) _⟩
    (fun t => hΦ (γ t) (hγ t)) (fun t => hΦ (δ t) (hδ t)) ?_ ?_
  · exact Subtype.ext (by simp [lift])
  · exact Subtype.ext (by simp [lift])

/-- The segment of an edge between two of its points. -/
def edge (g : ℕ) (back : Bool) (X X' : ℝ) : Path (edgePt g back X) (edgePt g back X') :=
  segPath _ _ fun t => by
    show (1 - (t : ℝ)) • pl g _ _ + (t : ℝ) • pl g _ _ ∈ _
    have a := clamp_mem g X
    have b := clamp_mem g X'
    have ht := t.2.1
    have ht' := t.2.2
    rw [smul_pl]
    refine pl_mem (by nlinarith) (by nlinarith) ?_ fun j => ?_
    · rw [show (1 - (t : ℝ)) * side back + t * side back = side back by ring]
      cases back <;> norm_num [side]
    · rw [show (1 - (t : ℝ)) * side back + t * side back = side back by ring, side_sq]
      exact le_trans (by norm_num) (le_add_of_nonneg_left (sq_nonneg _))

/-- A segment between points of a strip stays in it. -/
theorem segPath_strip {back : Bool} {x y : standardSurface g} {h}
    (hx : (x : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (x : Space) 1)
    (hy : (y : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (y : Space) 1) (t : I) :
    (segPath x y h t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (segPath x y h t : Space) 1 := by
  show ((1 - (t : ℝ)) • (x : Space) + (t : ℝ) • (y : Space)) 2 = 0 ∧
    1 / 12 ≤ side back * ((1 - (t : ℝ)) • (x : Space) + (t : ℝ) • (y : Space)) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx.1, hy.1]; simp, ?_⟩
  nlinarith [t.2.1, t.2.2]

/-- An edge lies in its strip. -/
theorem edge_strip (back : Bool) (X X' : ℝ) (t : I) :
    (edge g back X X' t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (edge g back X X' t : Space) 1 := by
  have h : ∀ Y, (edgePt g back Y : Space) 2 = 0 ∧
      1 / 12 ≤ side back * (edgePt g back Y : Space) 1 := fun Y => by
    refine ⟨rfl, ?_⟩
    show _ ≤ side back * side back
    rw [← pow_two, side_sq]
    norm_num
  exact segPath_strip (h X) (h X') t

/-- A composite of paths in a strip stays in it. -/
theorem trans_strip {back : Bool} {x y z : standardSurface g} {γ : Path x y} {δ : Path y z}
    (hγ : ∀ t, (γ t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (γ t : Space) 1)
    (hδ : ∀ t, (δ t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (δ t : Space) 1) (t : I) :
    (γ.trans δ t : Space) 2 = 0 ∧ 1 / 12 ≤ side back * (γ.trans δ t : Space) 1 := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

/-- Segments of one edge add up. -/
theorem mk_edge_trans (back : Bool) (X Y Z : ℝ) :
    (Path.Homotopic.Quotient.mk (edge g back X Y)).trans
      (Path.Homotopic.Quotient.mk (edge g back Y Z)) =
      Path.Homotopic.Quotient.mk (edge g back X Z) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact mk_eq_of_strip _ _ (trans_strip (edge_strip back X Y) (edge_strip back Y Z))
    (edge_strip back X Z)

/-- The reverse of a segment of an edge. -/
theorem mk_edge_symm (back : Bool) (X Y : ℝ) :
    (Path.Homotopic.Quotient.mk (edge g back X Y)).symm =
      Path.Homotopic.Quotient.mk (edge g back Y X) := by
  rw [← Path.Homotopic.Quotient.mk_symm]
  exact mk_eq_of_strip _ _ (fun t => edge_strip back X Y _) (edge_strip back Y X)

/-- The base point lies in the front strip. -/
theorem basepoint_strip :
    (surfaceBasepoint g : Space) 2 = 0 ∧
      1 / 12 ≤ side false * (surfaceBasepoint g : Space) 1 := by
  refine ⟨rfl, ?_⟩
  show _ ≤ side false * -1
  norm_num [side]

/-- The segment of the front edge from the base point. -/
def toBase (g : ℕ) (X : ℝ) : Path (surfaceBasepoint g) (edgePt g false X) :=
  segPath _ _ fun t => by
    have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have e : (surfaceBasepoint g : Space) = pl g (((g : ℝ) + 1) / 2) (-1) := by
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [surfaceBasepoint, pl]
      field_simp
      ring
    show (1 - (t : ℝ)) • (surfaceBasepoint g : Space) + (t : ℝ) • pl g _ _ ∈ _
    have a := clamp_mem g X
    have ht := t.2.1
    have ht' := t.2.2
    rw [e, smul_pl, show (1 - (t : ℝ)) * (-1) + t * side false = -1 by simp [side]; ring]
    exact pl_mem (by nlinarith) (by nlinarith) (by norm_num) fun j =>
      le_trans (by norm_num) (le_add_of_nonneg_left (sq_nonneg _))

/-- The segments from the base point lie in the front strip. -/
theorem toBase_strip (X : ℝ) (t : I) :
    (toBase g X t : Space) 2 = 0 ∧ 1 / 12 ≤ side false * (toBase g X t : Space) 1 :=
  segPath_strip basepoint_strip ⟨rfl, by norm_num [edgePt, pl, side]⟩ t

/-- Segments from the base point extend along the front edge. -/
theorem mk_toBase_trans (X Y : ℝ) :
    (Path.Homotopic.Quotient.mk (toBase g X)).trans
      (Path.Homotopic.Quotient.mk (edge g false X Y)) =
      Path.Homotopic.Quotient.mk (toBase g Y) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact mk_eq_of_strip _ _ (trans_strip (toBase_strip X) (edge_strip false X Y)) (toBase_strip Y)

/-- Twice a cut is an integer, so cuts are away from all feet. -/
theorem cut_far (k : ℕ) (hk : k ≤ 2 * g + 2) (j : Fin g) :
    1 / 16 ≤ (|clamp g ((k : ℝ) / 2) - ((j : ℕ) + 1)| - 1 / 4) ^ 2 := by
  have hk' : (k : ℝ) ≤ 2 * g + 2 := by exact_mod_cast hk
  rw [clamp_of_mem (by positivity) (by linarith)]
  rcases lt_trichotomy k (2 * ((j : ℕ) + 1)) with h | h | h
  · have : (k : ℝ) + 1 ≤ 2 * (((j : ℕ) : ℝ) + 1) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · have : (k : ℝ) = 2 * (((j : ℕ) : ℝ) + 1) := by exact_mod_cast h
    rw [this]; norm_num
  · have : 2 * (((j : ℕ) : ℝ) + 1) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- The cut of the square at the stretched coordinate `k / 2`, from the front to the back. -/
def wall (k : ℕ) (hk : k ≤ 2 * g + 2) :
    Path (edgePt g false ((k : ℝ) / 2)) (edgePt g true ((k : ℝ) / 2)) :=
  segPath _ _ fun t => by
    show (1 - (t : ℝ)) • pl g _ _ + (t : ℝ) • pl g _ _ ∈ _
    have a := clamp_mem g ((k : ℝ) / 2)
    have ht := t.2.1
    have ht' := t.2.2
    rw [smul_pl, ← add_mul, sub_add_cancel, one_mul]
    refine pl_mem a.1 a.2 (abs_le.2 ?_) fun j =>
      le_trans (by norm_num) (le_add_of_le_of_nonneg (cut_far k hk j) (sq_nonneg _))
    norm_num [side]
    constructor <;> linarith

/-- The class of the path from the base point along the front edge, across the cut and along the
back edge to its left end. -/
def cutClass (k : ℕ) (hk : k ≤ 2 * g + 2) :
    Path.Homotopic.Quotient (surfaceBasepoint g) (edgePt g true 0) :=
  ((Path.Homotopic.Quotient.mk (toBase g ((k : ℝ) / 2))).trans
    (Path.Homotopic.Quotient.mk (wall k hk))).trans
      (Path.Homotopic.Quotient.mk (edge g true ((k : ℝ) / 2) 0))

/-- A cut can be moved across a strip without a foot. -/
theorem cutClass_succ_eq (k : ℕ) (hk : k + 1 ≤ 2 * g + 2)
    (hfree : ∀ X ∈ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2), ∀ j : Fin g,
      1 / 2 ≤ |X - ((j : ℕ) + 1)|) :
    cutClass (k + 1) hk = cutClass (g := g) k (by omega) := by
  have hk' : (k : ℝ) + 1 ≤ 2 * g + 2 := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let K : Set (ℝ × ℝ) := Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) ×ˢ Icc (-1) 1
  let Φ : C(K, standardSurface g) :=
    ⟨fun q => ⟨pl g q.1.1 q.1.2, pl_mem (le_trans (by positivity) q.2.1.1)
      (q.2.1.2.trans (by linarith)) (abs_le.2 q.2.2) fun j =>
        le_add_of_le_of_nonneg (by nlinarith [hfree _ q.2.1 j]) (sq_nonneg _)⟩,
      by unfold pl; fun_prop⟩
  let A := ((k : ℝ) / 2)
  let B := (((k + 1 : ℕ) : ℝ) / 2)
  have hA : clamp g A = A := clamp_of_mem (by positivity) (by simp only [A]; linarith)
  have hB : clamp g B = B :=
    clamp_of_mem (by positivity) (by simp only [B]; push_cast; linarith)
  have hK : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have seg : ∀ (X y X' y' : ℝ), (X, y) ∈ K → (X', y') ∈ K →
      ∃ sg : C(I, K), (sg 0 : ℝ × ℝ) = (X, y) ∧ (sg 1 : ℝ × ℝ) = (X', y') ∧
        ∀ t, (Φ (sg t) : Space) = (1 - (t : ℝ)) • pl g X y + (t : ℝ) • pl g X' y' := by
    intro X y X' y' h h'
    refine ⟨⟨fun t => ⟨(1 - (t : ℝ)) • (X, y) + (t : ℝ) • (X', y'),
      hK h h' (by linarith [t.2.2]) t.2.1 (by ring)⟩, Continuous.subtype_mk (by fun_prop) _⟩,
      by simp, by simp, fun t => ?_⟩
    rw [smul_pl]
    rfl
  have mA : ∀ y ∈ Icc (-1 : ℝ) 1, (A, y) ∈ K := fun y hy =>
    ⟨⟨le_rfl, by simp only [A]; linarith⟩, hy⟩
  have mB : ∀ y ∈ Icc (-1 : ℝ) 1, (B, y) ∈ K := fun y hy =>
    ⟨⟨by simp only [B]; push_cast; linarith, by simp only [B]; push_cast; exact le_rfl⟩, hy⟩
  have key : Path.Homotopic.Quotient.mk ((edge g false A B).trans (wall (k + 1) hk)) =
      Path.Homotopic.Quotient.mk ((wall k (by omega)).trans (edge g true A B)) := by
    obtain ⟨a, a0, a1, ha⟩ := seg A (-1) B (-1) (mA _ (by norm_num)) (mB _ (by norm_num))
    obtain ⟨b, b0, b1, hb⟩ := seg B (-1) B 1 (mB _ (by norm_num)) (mB _ (by norm_num))
    obtain ⟨c, c0, c1, hc⟩ := seg A (-1) A 1 (mA _ (by norm_num)) (mA _ (by norm_num))
    obtain ⟨d, d0, d1, hd⟩ := seg A 1 B 1 (mA _ (by norm_num)) (mB _ (by norm_num))
    let pa : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
    let pb : Path (a 1) (b 1) := ⟨b, Subtype.ext (b0.trans a1.symm), rfl⟩
    let pc : Path (a 0) (c 1) := ⟨c, Subtype.ext (c0.trans a0.symm), rfl⟩
    let pd : Path (c 1) (d 1) := ⟨d, Subtype.ext (d0.trans c1.symm), rfl⟩
    refine mk_eq_of_convex hK Φ _ _ (pa.trans pb).toContinuousMap (pc.trans pd).toContinuousMap
      (fun t => ?_) (fun t => ?_) (by simp) ?_
    · simp only [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs
      · refine Subtype.ext ((ha _).trans ?_)
        show _ = (1 - _) • pl g (clamp g A) _ + _ • pl g (clamp g B) _
        rw [hA, hB]
        rfl
      · refine Subtype.ext ((hb _).trans ?_)
        show _ = (1 - _) • pl g (clamp g B) _ + _ • pl g (clamp g B) _
        rw [hB]
        rfl
    · simp only [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs
      · refine Subtype.ext ((hc _).trans ?_)
        show _ = (1 - _) • pl g (clamp g A) _ + _ • pl g (clamp g A) _
        rw [hA]
        rfl
      · refine Subtype.ext ((hd _).trans ?_)
        show _ = (1 - _) • pl g (clamp g A) _ + _ • pl g (clamp g B) _
        rw [hA, hB]
        rfl
    · simpa using Subtype.ext (b1.trans d1.symm)
  simp only [Path.Homotopic.Quotient.mk_trans] at key
  show ((Path.Homotopic.Quotient.mk (toBase g B)).trans _).trans
    (Path.Homotopic.Quotient.mk (edge g true B 0)) = _
  rw [← mk_toBase_trans A B, Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk
    (edge g false A B)), key]
  simp only [cutClass, Path.Homotopic.Quotient.trans_assoc, mk_edge_trans, A]

/-! ### The handles -/

/-- The centre of a foot in stretched coordinates. -/
def footX (i : Fin g) (right : Bool) : ℝ :=
  ((i : ℕ) : ℝ) + 1 + if right then 1 / 4 else -(1 / 4)

/-- The centres of the feet keep their distance from the ends of the square. -/
theorem footX_mem (i : Fin g) (right : Bool) :
    3 / 4 ≤ footX i right ∧ footX i right ≤ (g : ℝ) + 1 / 4 := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  cases right <;> simp [footX] <;> constructor <;> linarith

/-- The cell around a foot, in the surface. -/
def footCell (i : Fin g) (right : Bool) : C(cell, standardSurface g) :=
  ⟨fun q => ⟨pl g (footX i right + q.1.1) q.1.2, by
    have hq := abs_le.1 q.2.1
    have hX := footX_mem i right
    refine pl_mem (by linarith) (by linarith) q.2.2.1 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · refine q.2.2.2.trans (le_of_eq ?_)
      cases right
      · rw [show footX j false + q.1.1 - ((j : ℕ) + 1) = -(1 / 4) + q.1.1 by simp [footX]; ring,
          abs_of_nonpos (by linarith)]
        ring
      · rw [show footX j true + q.1.1 - ((j : ℕ) + 1) = 1 / 4 + q.1.1 by simp [footX]; ring,
          abs_of_nonneg (by linarith)]
        ring
    · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
      rcases lt_or_gt_of_ne (fun e : (j : ℕ) = i => hj (Fin.ext e)) with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        have : 1 / 2 ≤ footX i right + q.1.1 - ((j : ℕ) + 1) := by
          cases right <;> simp [footX] <;> linarith
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        have : footX i right + q.1.1 - ((j : ℕ) + 1) ≤ -(1 / 2) := by
          cases right <;> simp [footX] <;> linarith
        rw [abs_of_nonpos (by linarith)]
        nlinarith⟩, by unfold pl; fun_prop⟩

/-- The front of the circle of a cell is the front of the foot. -/
theorem footCell_cS' (i : Fin g) (right : Bool) :
    footFront i right = footCell i right cS' := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> cases right <;> simp [footFront, footCell, footX, pl, cS', pairPoint]

/-- The middle of the front edge of a cell lies on the front edge. -/
theorem footCell_cS (i : Fin g) (right : Bool) :
    edgePt g false (footX i right) = footCell i right cS := by
  have h := footX_mem i right
  refine Subtype.ext ?_
  show pl g (clamp g (footX i right)) (side false) = pl g (footX i right + 0) (-1)
  rw [clamp_of_mem (by linarith) (by linarith), add_zero]
  rfl

/-- The circle around a foot, run anticlockwise seen from above from its front. -/
def footRing (i : Fin g) (right : Bool) : Path (footFront i right) (footFront i right) :=
  (cellCircle.map (footCell i right).continuous).cast (footCell_cS' i right) (footCell_cS' i right)

/-- The segment from the front edge to the front of a foot. -/
def footSpoke (i : Fin g) (right : Bool) :
    Path (edgePt g false (footX i right)) (footFront i right) :=
  (cellSpoke.map (footCell i right).continuous).cast (footCell_cS i right) (footCell_cS' i right)

/-- The approach to a foot runs along the front edge and up the spoke. -/
theorem mk_toBase_footSpoke (i : Fin g) (right : Bool) :
    (Path.Homotopic.Quotient.mk (toBase g (footX i right))).trans
      (Path.Homotopic.Quotient.mk (footSpoke i right)) =
      Path.Homotopic.Quotient.mk (footApproach i right) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_of_strip (back := false) _ _ (trans_strip (toBase_strip _) fun t => ?_) fun t => ?_
  · refine ⟨rfl, ?_⟩
    show _ ≤ side false * ((1 - (t : ℝ)) • ((0 : ℝ), (-1 : ℝ)) + (t : ℝ) •
      ((0 : ℝ), (-(1 / 12) : ℝ))).2
    simp [side]
    linarith [t.2.2]
  · refine ⟨rfl, ?_⟩
    show _ ≤ side false * (-1 + (t : ℝ) * (11 / 12))
    simp [side]
    linarith [t.2.2]

/-- The reverse of a composite. -/
theorem symm_quot_trans {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]

/-- The reverse of a reverse. -/
theorem symm_quot_symm {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path.Homotopic.Quotient x y) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind
  simp [← Path.Homotopic.Quotient.mk_symm]

/-- A class followed by its reverse cancels on the left. -/
theorem trans_symm_cancel {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A reverse followed by its class cancels on the left. -/
theorem symm_trans_cancel {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A cut moves across a foot by the loop around that foot. -/
theorem cutClass_succ (i : Fin g) (right : Bool) (k : ℕ) (hk : k + 1 ≤ 2 * g + 2)
    (h : (k : ℝ) / 2 + 1 / 4 = footX i right) :
    cutClass (k + 1) hk =
      (((Path.Homotopic.Quotient.mk (footApproach i right)).trans
        (Path.Homotopic.Quotient.mk (footRing i right))).trans
          (Path.Homotopic.Quotient.mk (footApproach i right)).symm).trans
            (cutClass (g := g) k (by omega)) := by
  have hX := footX_mem i right
  let A := (k : ℝ) / 2
  let B := ((k + 1 : ℕ) : ℝ) / 2
  let C := footX i right
  have hA : A = C + -(1 / 4) := by simp only [A, C]; linarith
  have hB : B = C + 1 / 4 := by simp only [B, C]; push_cast; linarith
  have hA' : clamp g A = A := clamp_of_mem (by linarith [hA]) (by linarith [hA])
  have hB' : clamp g B = B := clamp_of_mem (by linarith [hB]) (by linarith [hB])
  have hC' : clamp g C = C := clamp_of_mem (by linarith) (by linarith)
  let Ψ := footCell i right
  let γ : Path (edgePt g false C) (edgePt g false C) :=
    ((edge g false C B).trans (wall (k + 1) hk)).trans
      ((edge g true B A).trans ((wall k (by omega)).symm.trans (edge g false A C)))
  have hseg : ∀ (u v : cell) huv (t : I), (Ψ (cellSeg u v huv t) : Space) =
      (1 - (t : ℝ)) • pl g (C + u.1.1) u.1.2 + (t : ℝ) • pl g (C + v.1.1) v.1.2 := by
    intro u v huv t
    rw [smul_pl]
    show pl g (C + ((1 - (t : ℝ)) * u.1.1 + t * v.1.1)) ((1 - (t : ℝ)) * u.1.2 + t * v.1.2) = _
    congr 1
    ring
  have hγ : Path.Homotopic.Quotient.mk γ = ((Path.Homotopic.Quotient.mk (footSpoke i right)).trans
      (Path.Homotopic.Quotient.mk (footRing i right))).trans
        (Path.Homotopic.Quotient.mk (footSpoke i right)).symm := by
    have e0 : edgePt g false C = Ψ cS := footCell_cS i right
    have e1 : γ = (cellBoundary.map Ψ.continuous).cast e0 e0 := by
      refine Path.ext (funext fun t => Subtype.ext ?_)
      simp only [γ, cellBoundary, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply, Path.symm_apply]
      split_ifs <;> refine Eq.trans ?_ (hseg _ _ _ _).symm
      · show (1 - _) • pl g (clamp g C) (side false) + _ • pl g (clamp g B) (side false) = _
        rw [hB', hC', hB]
        simp [cS, cSE, side]
      · show (1 - _) • pl g (clamp g B) (side false) + _ • pl g (clamp g B) (side true) = _
        rw [hB', hB]
        simp [cSE, cNE, side]
      · show (1 - _) • pl g (clamp g B) (side true) + _ • pl g (clamp g A) (side true) = _
        rw [hA', hB', hA, hB]
        simp [cNE, cNW, side]
      · show (1 - (1 - _)) • pl g (clamp g A) (side false) + (1 - _) • pl g (clamp g A) (side true)
          = _
        rw [hA', hA, sub_sub_cancel, add_comm]
        simp [cNW, cSW, side]
      · show (1 - _) • pl g (clamp g A) (side false) + _ • pl g (clamp g C) (side false) = _
        rw [hA', hC', hA]
        simp [cSW, cS, side]
    have e2 : ((footSpoke i right).trans (footRing i right)).trans (footSpoke i right).symm =
        (((cellSpoke.trans cellCircle).trans cellSpoke.symm).map Ψ.continuous).cast e0 e0 := by
      refine Path.ext (funext fun t => ?_)
      simp only [footSpoke, footRing, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    have e := congrArg (fun q : Path.Homotopic.Quotient cS cS => (q.map Ψ).cast e0 e0)
      mk_cellBoundary
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] at e ⊢
    rw [e1, e2]
    exact e
  simp only [γ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hγ
  have hcyc : ((Path.Homotopic.Quotient.mk (toBase g B)).trans
      (Path.Homotopic.Quotient.mk (wall (k + 1) hk))).trans
        (Path.Homotopic.Quotient.mk (edge g true B A)) =
      ((Path.Homotopic.Quotient.mk (toBase g C)).trans
        (((Path.Homotopic.Quotient.mk (footSpoke i right)).trans
          (Path.Homotopic.Quotient.mk (footRing i right))).trans
            (Path.Homotopic.Quotient.mk (footSpoke i right)).symm)).trans
        ((Path.Homotopic.Quotient.mk (edge g false C A)).trans
          (Path.Homotopic.Quotient.mk (wall k (by omega)))) := by
    rw [← hγ, ← mk_toBase_trans C B, ← mk_edge_symm false A C]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    simp [trans_symm_cancel]
  show ((Path.Homotopic.Quotient.mk (toBase g B)).trans _).trans
    (Path.Homotopic.Quotient.mk (edge g true B 0)) = _
  rw [← mk_edge_trans true B A 0, ← Path.Homotopic.Quotient.trans_assoc, hcyc,
    ← mk_toBase_footSpoke, cutClass, ← mk_toBase_trans C A]
  simp only [C, A, Path.Homotopic.Quotient.trans_assoc]
  simp [symm_quot_trans, symm_trans_cancel]

/-- The tube carries the circle at one foot to the circle at the other. -/
theorem mk_footRing_true (i : Fin g) :
    (Path.Homotopic.Quotient.mk (footRing i true)).trans
      (Path.Homotopic.Quotient.mk (handleParallel i)) =
      (Path.Homotopic.Quotient.mk (handleParallel i)).trans
        (Path.Homotopic.Quotient.mk (footCircle i)) := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let Φ : C(K, standardSurface g) :=
    ⟨fun q => ⟨handleTubePoint i q.1.1 (2 * π * q.1.2),
      handleTubePoint_mem i ⟨q.1.1, q.2.1⟩ _⟩,
      ((continuous_handleTubePoint i).comp (by fun_prop :
        Continuous fun q : K => (q.1.1, 2 * π * q.1.2))).subtype_mk _⟩
  let p00 : K := ⟨(0, 0), by simp [K]⟩
  let p01 : K := ⟨(0, 1), by simp [K]⟩
  let p10 : K := ⟨(1, 0), by simp [K]⟩
  let p11 : K := ⟨(1, 1), by simp [K]⟩
  let a : Path p00 p01 :=
    { toFun := fun t => ⟨(0, (t : ℝ)), by simp, t.2⟩
      source' := rfl
      target' := rfl }
  let b : Path p01 p11 :=
    { toFun := fun t => ⟨((t : ℝ), 1), t.2, by simp⟩
      source' := rfl
      target' := rfl }
  let c : Path p00 p10 :=
    { toFun := fun t => ⟨((t : ℝ), 0), t.2, by simp⟩
      source' := rfl
      target' := rfl }
  let d : Path p10 p11 :=
    { toFun := fun t => ⟨(1, (t : ℝ)), by simp, t.2⟩
      source' := rfl
      target' := rfl }
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_of_convex ((convex_Icc _ _).prod (convex_Icc _ _)) Φ _ _
    (a.trans b).toContinuousMap (c.trans d).toContinuousMap (fun t => ?_) (fun t => ?_)
    (by simp) (by simp)
  · simp only [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs
    · refine Subtype.ext (PiLp.ext fun k => ?_)
      show handleTubePoint i 0 (2 * π * (2 * (t : ℝ))) k =
        pl g (footX i true + Real.sin (2 * π * (2 * (t : ℝ))) / 12)
          (-(Real.cos (2 * π * (2 * (t : ℝ))) / 12)) k
      fin_cases k <;> simp [handleTubePoint, handlePoint, pl, footX]
      ring
    · refine Subtype.ext ?_
      show handleTubePoint i (2 * (t : ℝ) - 1) (2 * π * 1) = handleTubePoint i (2 * (t : ℝ) - 1) 0
      simp [handleTubePoint]
  · simp only [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs
    · refine Subtype.ext ?_
      show handleTubePoint i (2 * (t : ℝ)) (2 * π * 0) = handleTubePoint i (2 * (t : ℝ)) 0
      rw [mul_zero]
    · rfl

/-- The anticlockwise circle at a left foot reverses `footCircle`. -/
theorem footRing_false (i : Fin g) : footRing i false = (footCircle i).symm := by
  refine Path.ext (funext fun t => Subtype.ext (PiLp.ext fun k => ?_))
  show pl g (footX i false + Real.sin (2 * π * (t : ℝ)) / 12)
    (-(Real.cos (2 * π * (t : ℝ)) / 12)) k = handleTubePoint i 1 (2 * π * (1 - (t : ℝ))) k
  rw [show 2 * π * (1 - (t : ℝ)) = 2 * π - 2 * π * (t : ℝ) by ring]
  fin_cases k <;>
    simp [handleTubePoint, handlePoint, pl, footX, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  ring

/-- The commutator `αᵢ βᵢ αᵢ⁻¹ βᵢ⁻¹`, the first factor being run first. -/
def commLoop (i : Fin g) : Path (surfaceBasepoint g) (surfaceBasepoint g) :=
  (((alphaLoop i).trans (betaLoop i)).trans (alphaLoop i).symm).trans (betaLoop i).symm

/-- A cut moves across a handle by the inverse of its commutator. -/
theorem commLoop_trans_cutClass (i : Fin g) (hk : 2 * (i : ℕ) + 3 ≤ 2 * g + 2) :
    (Path.Homotopic.Quotient.mk (commLoop i)).trans (cutClass (2 * (i : ℕ) + 3) hk) =
      cutClass (g := g) (2 * (i : ℕ) + 1) (by omega) := by
  have hR := cutClass_succ i true (2 * (i : ℕ) + 2) hk (by simp [footX]; ring)
  have hL := cutClass_succ i false (2 * (i : ℕ) + 1) (by omega) (by simp [footX]; ring)
  rw [hR, hL, footRing_false]
  have hP := mk_footRing_true i
  set R := Path.Homotopic.Quotient.mk (footRing i true)
  set P := Path.Homotopic.Quotient.mk (handleParallel i) with hPdef
  set c := Path.Homotopic.Quotient.mk (footCircle i) with hc
  have hR' : R = (P.trans c).trans P.symm := by
    rw [← hP]; simp [Path.Homotopic.Quotient.trans_assoc]
  simp only [commLoop, alphaLoop, betaLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, symm_quot_trans, symm_quot_symm, hR', ← hPdef, ← hc,
    Path.Homotopic.Quotient.trans_assoc]
  simp [trans_symm_cancel, symm_trans_cancel]

/-- The cut after `m` handles, preceded by their commutators, is the first cut. -/
theorem fold_trans_cutClass (m : ℕ) (hm : m ≤ g) :
    (((List.finRange g).take m).foldl
      (fun p i => p.trans (Path.Homotopic.Quotient.mk (commLoop i)))
      (Path.Homotopic.Quotient.refl (surfaceBasepoint g))).trans
        (cutClass (2 * m + 1) (by omega)) = cutClass (g := g) 1 (by omega) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlen : m < (List.finRange g).length := by simp; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, List.foldl_append]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil,
      Path.Homotopic.Quotient.trans_assoc]
    refine Eq.trans ?_ (ih (by omega))
    refine congrArg (Path.Homotopic.Quotient.trans _) ?_
    have h := commLoop_trans_cutClass (⟨m, by omega⟩ : Fin g) (by simp; omega)
    simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using h

/-- A corner of the square. -/
def corner (g : ℕ) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| = 1) : standardSurface g :=
  ⟨!₂[x, y, 0], hx, hy.le, le_rfl, Or.inl ⟨rfl, fun _ =>
    le_add_of_nonneg_of_le (sq_nonneg _) (show (1 / 12 : ℝ) ^ 2 ≤ y ^ 2 by
      rw [← sq_abs y, hy]; norm_num)⟩⟩

/-- A segment on the rim lies in the surface. -/
theorem rim_mem {x y : Space} (h : ∀ t : I,
    |((1 - (t : ℝ)) • x + (t : ℝ) • y) 0| ≤ 1 ∧ |((1 - (t : ℝ)) • x + (t : ℝ) • y) 1| ≤ 1 ∧
    ((1 - (t : ℝ)) • x + (t : ℝ) • y) 2 = 0 ∧
    (|((1 - (t : ℝ)) • x + (t : ℝ) • y) 0| = 1 ∨ |((1 - (t : ℝ)) • x + (t : ℝ) • y) 1| = 1))
    (t : I) : (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ standardSurface g := by
  obtain ⟨h0, h1, h2, h3⟩ := h t
  set q := (1 - (t : ℝ)) • x + (t : ℝ) • y
  refine ⟨h0, h1, h2.ge, Or.inl ⟨h2, fun j => ?_⟩⟩
  rcases h3 with h3 | h3
  · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 1 ≤ |handleCoord g j q| := by
      rw [handleCoord]
      rcases eq_or_eq_neg_of_abs_eq h3 with e | e <;> rw [e]
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    rw [h2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    nlinarith
  · exact le_add_of_nonneg_of_le (sq_nonneg _) (show (1 / 12 : ℝ) ^ 2 ≤ q 1 ^ 2 by
      rw [← sq_abs (q 1), h3]; norm_num)

/-- The rim of the square run clockwise seen from above from the base point: to the left along
the front edge, up the left edge, along the back edge, down the right edge and back. -/
def rimLoop (g : ℕ) : Path (surfaceBasepoint g) (surfaceBasepoint g) :=
  let c := corner g
  have seg : ∀ (a b : Space), (a 2 = 0 ∧ b 2 = 0) → |a 0| ≤ 1 → |b 0| ≤ 1 → |a 1| ≤ 1 → |b 1| ≤ 1 →
      ((a 0 = b 0 ∧ |a 0| = 1) ∨ (a 1 = b 1 ∧ |a 1| = 1)) →
      ∀ t : I, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ standardSurface g :=
    fun a b hz a0 b0 a1 b1 h => rim_mem fun t => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [abs_le] at a0 b0 a1 b1
      refine ⟨abs_le.2 ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩,
        abs_le.2 ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩,
        by rw [hz.1, hz.2]; ring, ?_⟩
      rcases h with ⟨e, e1⟩ | ⟨e, e1⟩
      · left; rw [← e, ← add_mul, sub_add_cancel, one_mul, e1]
      · right; rw [← e, ← add_mul, sub_add_cancel, one_mul, e1]
  ((segPath (surfaceBasepoint g) (c (-1) (-1) (by simp) (by simp))
      (seg _ _ (by simp [c, corner, surfaceBasepoint]) (by simp [surfaceBasepoint])
        (by simp [c, corner]) (by simp [surfaceBasepoint]) (by simp [c, corner])
        (by simp [c, corner, surfaceBasepoint]))).trans
    (segPath _ (c (-1) 1 (by simp) (by simp)) (seg _ _ (by simp [c, corner]) (by simp [c, corner])
      (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner])))).trans
  ((segPath _ (c 1 1 (by simp) (by simp)) (seg _ _ (by simp [c, corner]) (by simp [c, corner])
      (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner]))).trans
    ((segPath _ (c 1 (-1) (by simp) (by simp)) (seg _ _ (by simp [c, corner]) (by simp [c, corner])
      (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner]) (by simp [c, corner]))).trans
    (segPath _ (surfaceBasepoint g) (seg _ _ (by simp [c, corner, surfaceBasepoint])
      (by simp [c, corner]) (by simp [surfaceBasepoint]) (by simp [c, corner])
      (by simp [surfaceBasepoint]) (by simp [c, corner, surfaceBasepoint])))))

/-- The left end of the square. -/
theorem pl_zero (y : ℝ) : pl g 0 y = !₂[-1, y, 0] := by simp [pl]

/-- The right end of the square. -/
theorem pl_top (y : ℝ) : pl g ((g : ℝ) + 1) y = !₂[1, y, 0] := by
  have : (g : ℝ) + 1 ≠ 0 := by positivity
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [pl]
  field_simp
  ring

/-- **The boundary of `F_g`.**  The rim run clockwise is the product of the commutators. -/
theorem mk_rimLoop (g : ℕ) :
    Path.Homotopic.Quotient.mk (rimLoop g) =
      (List.finRange g).foldl (fun p i => p.trans (Path.Homotopic.Quotient.mk (commLoop i)))
        (Path.Homotopic.Quotient.refl (surfaceBasepoint g)) := by
  have hn : ((2 * g + 2 : ℕ) : ℝ) / 2 = (g : ℝ) + 1 := by push_cast; ring
  have hz : ((0 : ℕ) : ℝ) / 2 = 0 := by simp
  have first : cutClass 1 (by omega) = cutClass (g := g) 0 (by omega) :=
    cutClass_succ_eq 0 (by omega) fun X hX j => by
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      have : X ≤ 1 / 2 := by simpa using hX.2
      rw [abs_of_nonpos (by linarith)]
      linarith
  have last : cutClass (2 * g + 2) le_rfl = cutClass (g := g) (2 * g + 1) (by omega) :=
    cutClass_succ_eq (2 * g + 1) le_rfl fun X hX j => by
      have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
      have : (2 * (g : ℝ) + 1) / 2 ≤ X := by exact_mod_cast hX.1
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hfold := fold_trans_cutClass g (le_refl g)
  rw [List.take_of_length_le (by simp), ← last, first] at hfold
  have hrim : Path.Homotopic.Quotient.mk (rimLoop g) =
      (cutClass (g := g) 0 (by omega)).trans (cutClass (2 * g + 2) le_rfl).symm := by
    let A : ℝ := ((0 : ℕ) : ℝ) / 2
    let B : ℝ := ((2 * g + 2 : ℕ) : ℝ) / 2
    have hA : clamp g A = 0 := by simp [A, clamp]
    have hB : clamp g B = (g : ℝ) + 1 := by simp [B, hn, clamp]; positivity
    let ρ : Path (surfaceBasepoint g) (surfaceBasepoint g) :=
      ((toBase g A).trans (wall 0 (by omega))).trans
        ((edge g true A B).trans ((wall (2 * g + 2) le_rfl).symm.trans (toBase g B).symm))
    have e : rimLoop g = ρ := by
      refine Path.ext (funext fun t => Subtype.ext ?_)
      simp only [ρ, rimLoop, Path.trans_apply, Path.symm_apply]
      split_ifs
      · show (1 - _) • _ + _ • (corner g _ _ _ _ : Space) =
          (1 - _) • _ + _ • pl g (clamp g A) (side false)
        rw [hA, pl_zero]; rfl
      · show (1 - _) • (corner g _ _ _ _ : Space) + _ • (corner g _ _ _ _ : Space) =
          (1 - _) • pl g (clamp g A) (side false) + _ • pl g (clamp g A) (side true)
        rw [hA, pl_zero, pl_zero]; rfl
      · show (1 - _) • (corner g _ _ _ _ : Space) + _ • (corner g _ _ _ _ : Space) =
          (1 - _) • pl g (clamp g A) (side true) + _ • pl g (clamp g B) (side true)
        rw [hA, hB, pl_zero, pl_top]; rfl
      · show (1 - _) • (corner g _ _ _ _ : Space) + _ • (corner g _ _ _ _ : Space) =
          (1 - (1 - _)) • pl g (clamp g B) (side false) + (1 - _) • pl g (clamp g B) (side true)
        rw [hB, pl_top, pl_top, sub_sub_cancel, add_comm]; rfl
      · show (1 - _) • (corner g _ _ _ _ : Space) + _ • _ =
          (1 - (1 - _)) • _ + (1 - _) • pl g (clamp g B) (side false)
        rw [hB, pl_top, sub_sub_cancel, add_comm]; rfl
    rw [e]
    simp only [ρ, cutClass, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      symm_quot_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [mk_edge_symm, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (edge g true _ 0)), mk_edge_trans]
  rw [hrim, ← hfold]
  simp [Path.Homotopic.Quotient.trans_assoc]

end FiniteTypeFoundations.SurfaceBoundary
