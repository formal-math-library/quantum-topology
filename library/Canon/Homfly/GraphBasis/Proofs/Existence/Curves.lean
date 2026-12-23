/-
The edges and squares of the spine in space.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Collapse
import Canon.RibbonGraph.Diagram

/-!
# The curves and squares of the spine

The spine is the union of a square at each vertex and of curves: one over each arch, one over
each hole and one vertical segment to each mark.  Each curve meets the squares only in its ends,
and near an end it is a straight segment in the plane of the square.

## Main definitions

* `SkeinStructure.GraphBasis.Edge`, `endNode`, `endPos`: the curves and where they end.
* `SkeinStructure.GraphBasis.edgeCurve`, `squarePoint`: the curves and squares.

## Main results

* `SkeinStructure.GraphBasis.edgeCurve_near_end`: the curves at their ends.
* `SkeinStructure.GraphBasis.edgeCurve_mem_rectangle`, `edgeCurve_inj`: disjointness.
* `SkeinStructure.GraphBasis.spineSet_eq`: the spine is the union of curves and squares.
-/

open Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The edges: the arches, the domes and the segments to the marks. -/
abbrev Edge : Type := Fin (lastNode G n) ⊕ Fin G ⊕ Fin n

variable {G n} in
/-- The vertex at the end of an edge; none at the mark. -/
def endNode : Edge G n → Bool → Option ℕ
  | .inl i, b => some (if b then (i : ℕ) + 1 else i)
  | .inr (.inl j), b => some (if b then n + 3 + 2 * (j : ℕ) else n + 2 + 2 * (j : ℕ))
  | .inr (.inr m), b => if b then none else some ((m : ℕ) + 1)

variable {G n} in
/-- The place of the end of an edge along the base of the square. -/
def endPos : Edge G n → Bool → ℝ
  | .inl _, b => if b then 3 / 8 else 5 / 8
  | .inr (.inl _), b => if b then 1 / 2 - slope G / 200 else 1 / 2 + slope G / 200
  | .inr (.inr _), _ => 1 / 2

/-- The point with the parameters `q` of the square at the vertex `i`. -/
def squarePoint (i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ofBoxCoord G n i (boxSize G n * (2 * q.1 - 1), boxHeight G n * (2 * q.2 - 1), 0)

/-- The distance from the vertex at which a dome leaves its square. -/
def domeTrim : ℝ := boxHeight G n / 25

/-- The length of the abscissas of the curve over the arch `i`. -/
def archSpan (i : ℕ) : ℝ := node n (i + 1) - node n i - boxSize G n / 2

/-- The length of the abscissas of the curve over a dome. -/
def domeSpan : ℝ := 14 / 5 - 2 * domeTrim G n

/-- The abscissa of the curve over the arch `i`. -/
def archAbscissa (i : ℕ) (s : ℝ) : ℝ := node n i + boxSize G n / 4 + s * archSpan G n i

/-- The abscissa of the curve over the hole `j`. -/
def domeAbscissa (j : ℕ) (s : ℝ) : ℝ := centre j - 7 / 5 + domeTrim G n + s * domeSpan G n

/-- The curve of an edge. -/
def edgeCurve : Edge G n → ℝ → ℝ × ℝ × ℝ
  | .inl i, s => railPoint G (archAbscissa G n i s) (arch n i (archAbscissa G n i s))
  | .inr (.inl j), s => vaultPoint G j (domeAbscissa G n j s)
  | .inr (.inr m), s => (node n ((m : ℕ) + 1), -(3 / 2),
      boxHeight G n + s * (sheetHeight G - boxHeight G n))

/-- A dome leaves its square away from the vertex. -/
theorem domeTrim_pos : 0 < domeTrim G n := div_pos (boxHeight_pos G n) (by norm_num)

/-- A dome leaves its square close to the vertex. -/
theorem domeTrim_le : domeTrim G n ≤ boxSize G n / 400 := by
  have := boxHeight_le G n
  simp only [domeTrim]; linarith

/-- The curve over an arch has abscissas of positive length. -/
theorem archSpan_pos (i : ℕ) : 0 < archSpan G n i := by
  have := (node_succ_sub_mem n i).1
  have := boxSize_le_gap G n
  have := gap_pos n
  simp only [archSpan]; linarith

/-- The curve over a dome has abscissas of positive length. -/
theorem domeSpan_pos : 0 < domeSpan G n := by
  have := domeTrim_le G n
  have := boxSize_le G n
  simp only [domeSpan]; linarith

/-- The coupons are lower than the handlebody. -/
theorem boxHeight_lt_sheetHeight : boxHeight G n < sheetHeight G := by
  linarith [boxHeight_le G n, boxSize_le_sheetHeight G n, sheetHeight_pos G, boxSize_pos G n]

/-- The curve over an arch stays away from the two vertices. -/
theorem archAbscissa_mem {i : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    archAbscissa G n i s ∈
      Icc (node n i + boxSize G n / 4) (node n (i + 1) - boxSize G n / 4) := by
  have := archSpan_pos G n i
  simp only [archAbscissa, Set.mem_Icc]
  refine ⟨by linarith [mul_nonneg hs.1 this.le], ?_⟩
  linarith [mul_le_mul_of_nonneg_right hs.2 this.le,
    show archSpan G n i = node n (i + 1) - node n i - boxSize G n / 2 from rfl]

/-- The curve over a dome stays over the hole. -/
theorem abs_domeAbscissa_le {j : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |domeAbscissa G n j s - centre j| ≤ 7 / 5 - domeTrim G n := by
  have := domeSpan_pos G n
  rw [abs_le]
  simp only [domeAbscissa]
  constructor
  · linarith [mul_nonneg hs.1 this.le]
  · linarith [mul_le_mul_of_nonneg_right hs.2 this.le,
      show domeSpan G n = 14 / 5 - 2 * domeTrim G n from rfl]

/-- The curve of an arch follows the rail at the height of the arch. -/
theorem edgeCurve_inl_eq (i : Fin (lastNode G n)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeCurve G n (.inl i) s =
      railPoint G (archAbscissa G n i s) (rise G n (archAbscissa G n i s)) := by
  have h := archAbscissa_mem G n (i := i) hs
  have := boxSize_pos G n
  rw [edgeCurve, rise_eq G n i.2 ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- The curves of the edges are smooth. -/
theorem contDiff_edgeCurve (e : Edge G n) : ContDiff ℝ ∞ (edgeCurve G n e) := by
  rcases e with i | j | m
  · have ha : ContDiff ℝ ∞ (archAbscissa G n i) := by unfold archAbscissa; fun_prop
    have hb := contDiff_blend.comp ha
    have hr := (contDiff_arch n i).comp ha
    exact ha.prodMk ((contDiff_const.add ((contDiff_const.mul hr).mul hb)).prodMk
      (((contDiff_const.mul hr).mul (contDiff_const.sub hb)).add
        ((contDiff_const.mul ((contDiff_const.mul hr).mul hb)).mul hb)))
  · have ha : ContDiff ℝ ∞ (domeAbscissa G n j) := by unfold domeAbscissa; fun_prop
    have hd := (contDiff_dome j).comp ha
    exact ha.prodMk ((contDiff_const.add hd).prodMk (contDiff_const.mul hd))
  · exact contDiff_const.prodMk (contDiff_const.prodMk (by fun_prop))

/-- The coordinates of a point of a square are linear in its parameters. -/
theorem boxCoord_squarePoint (i : ℕ) (q : ℝ × ℝ) :
    boxCoord G n i (squarePoint G n i q) =
      (boxSize G n * (2 * q.1 - 1), boxHeight G n * (2 * q.2 - 1), 0) :=
  boxCoord_ofBoxCoord G n i _

/-- A point with the coordinates of a point of a square is that point. -/
theorem eq_squarePoint {i : ℕ} {p : ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (h1 : (boxCoord G n i p).1 = boxSize G n * (2 * q.1 - 1))
    (h2 : (boxCoord G n i p).2.1 = boxHeight G n * (2 * q.2 - 1))
    (h3 : (boxCoord G n i p).2.2 = 0) : p = squarePoint G n i q := by
  rw [squarePoint, ← h1, ← h2, ← h3]
  exact (ofBoxCoord_boxCoord G n i p).symm

/-- The rectangle at a vertex is its square. -/
theorem nodeRectangle_eq (i : ℕ) : nodeRectangle G n i = squarePoint G n i '' unitSquare := by
  have hη := boxSize_pos G n
  have hh := boxHeight_pos G n
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨h1, h2, h3⟩
    rw [abs_le] at h1 h2
    refine ⟨(((boxCoord G n i p).1 / boxSize G n + 1) / 2,
      ((boxCoord G n i p).2.1 / boxHeight G n + 1) / 2), ⟨⟨?_, ?_⟩, ?_, ?_⟩,
      (eq_squarePoint G n ?_ ?_ h3).symm⟩
    · have : -1 ≤ (boxCoord G n i p).1 / boxSize G n := by rw [le_div_iff₀ hη]; linarith
      linarith
    · have : (boxCoord G n i p).1 / boxSize G n ≤ 1 := by rw [div_le_iff₀ hη]; linarith
      linarith
    · have : -1 ≤ (boxCoord G n i p).2.1 / boxHeight G n := by rw [le_div_iff₀ hh]; linarith
      linarith
    · have : (boxCoord G n i p).2.1 / boxHeight G n ≤ 1 := by rw [div_le_iff₀ hh]; linarith
      linarith
    · field_simp; ring
    · field_simp; ring
  · rintro _ ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    show boxCoord G n i _ ∈ rectangle _ _
    rw [boxCoord_squarePoint]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, rfl⟩ <;> nlinarith

/-- The ends of the edges are at vertices up to the last one. -/
theorem endNode_le {e : Edge G n} {b : Bool} {i : ℕ} (h : endNode e b = some i) :
    i ≤ lastNode G n := by
  rcases e with k | j | m <;> simp only [endNode] at h
  · have := k.2; cases b <;> simp at h <;> omega
  · have := j.2; simp only [lastNode]; cases b <;> simp at h <;> omega
  · have := m.2; simp only [lastNode]; cases b <;> simp at h; omega

/-- **Near an end a curve is straight in the plane of the square, and leaves it.** -/
theorem edgeCurve_near_end {e : Edge G n} {b : Bool} {i : ℕ} (h : endNode e b = some i) :
    ∃ w : ℝ × ℝ, 0 < -outward b * w.2 ∧
      ∀ᶠ s in 𝓝 (level b), edgeCurve G n e s =
        squarePoint G n i (endPos e b + (s - level b) * w.1, 1 + (s - level b) * w.2) := by
  have hη := boxSize_pos G n
  have hh := boxHeight_pos G n
  have hsize := boxSize_le_gap G n
  have hgap := gap_pos n
  have hk := slope_pos G
  have hhd : boxHeight G n = boxSize G n * slope G / 4 := rfl
  rcases e with k | j | m <;> simp only [endNode, Option.some.injEq] at h
  · set ℓ := archSpan G n k
    have hℓ := archSpan_pos G n k
    have hspan : ℓ = node n ((k : ℕ) + 1) - node n k - boxSize G n / 2 := rfl
    have hc : Continuous (archAbscissa G n k) := by unfold archAbscissa; fun_prop
    cases b
    · simp only [Bool.false_eq_true, if_false] at h
      subst h
      refine ⟨(ℓ / (2 * boxSize G n), slope G * ℓ / (2 * boxHeight G n)),
        by simp [outward]; positivity, ?_⟩
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), archAbscissa G n k s ∈
          Ioo (node n k) (node n k + boxSize G n) :=
        hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simp [archAbscissa]; linarith)
          (by simp [archAbscissa]; linarith))
      filter_upwards [show ∀ᶠ s in 𝓝 (level false), _ from hev] with s ⟨h1, h2⟩
      have hw : |archAbscissa G n k s - node n k| ≤ 2 * boxSize G n := by
        rw [abs_of_pos (by linarith)]; linarith
      have hr : arch n k (archAbscissa G n k s) = |archAbscissa G n k s - node n k| := by
        rw [arch_near_left n (by linarith), abs_of_pos (by linarith)]
      refine eq_squarePoint G n ?_ ?_ ?_ <;>
        rw [edgeCurve, boxCoord_railPoint G n hw hr]
      · simp [endPos, level, archAbscissa]; field_simp; ring
      · simp only [level, Bool.false_eq_true, if_false]
        rw [abs_of_pos (sub_pos.2 h1)]
        simp only [archAbscissa, hhd]
        field_simp; ring
    · simp only [if_true] at h
      subst h
      refine ⟨(ℓ / (2 * boxSize G n), -(slope G * ℓ / (2 * boxHeight G n))),
        by simp [outward]; positivity, ?_⟩
      have hev : ∀ᶠ s in 𝓝 (1 : ℝ), archAbscissa G n k s ∈
          Ioo (node n ((k : ℕ) + 1) - boxSize G n) (node n ((k : ℕ) + 1)) :=
        hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simp [archAbscissa]; linarith)
          (by simp [archAbscissa]; linarith))
      filter_upwards [show ∀ᶠ s in 𝓝 (level true), _ from hev] with s ⟨h1, h2⟩
      have hw : |archAbscissa G n k s - node n ((k : ℕ) + 1)| ≤ 2 * boxSize G n := by
        rw [abs_of_neg (by linarith)]; linarith
      have hr : arch n k (archAbscissa G n k s) =
          |archAbscissa G n k s - node n ((k : ℕ) + 1)| := by
        rw [arch_near_right n (by linarith), abs_of_neg (by linarith)]; ring
      refine eq_squarePoint G n ?_ ?_ ?_ <;>
        rw [edgeCurve, boxCoord_railPoint G n hw hr]
      · simp [endPos, level, archAbscissa, show node n ((k : ℕ) + 1) =
          node n k + ℓ + boxSize G n / 2 by linarith]
        field_simp; ring
      · simp only [level, if_true]
        rw [abs_of_neg (sub_neg.2 h2)]
        simp only [archAbscissa, show node n ((k : ℕ) + 1) =
          node n k + ℓ + boxSize G n / 2 by linarith, hhd]
        field_simp; ring
  · set L := domeSpan G n
    have hL := domeSpan_pos G n
    have hspan : L = 14 / 5 - 2 * domeTrim G n := rfl
    have ht := domeTrim_pos G n
    have ht' := domeTrim_le G n
    have htd : domeTrim G n = boxHeight G n / 25 := rfl
    have hc : Continuous (domeAbscissa G n j) := by unfold domeAbscissa; fun_prop
    have hb := boxSize_le G n
    cases b
    · simp only [Bool.false_eq_true, if_false] at h
      subst h
      refine ⟨(L / (2 * boxSize G n), 25 * L / (2 * boxHeight G n)),
        by simp [outward]; positivity, ?_⟩
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), domeAbscissa G n j s ∈
          Ioo (centre j - 7 / 5) (centre j - 7 / 5 + boxSize G n) :=
        hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simp [domeAbscissa]; linarith)
          (by simp [domeAbscissa]; linarith))
      filter_upwards [show ∀ᶠ s in 𝓝 (level false), _ from hev] with s ⟨h1, h2⟩
      have hw : |domeAbscissa G n j s - node n (n + 2 + 2 * (j : ℕ))| ≤ 2 * boxSize G n := by
        rw [node_holeLeft, abs_of_pos (by linarith)]; linarith
      have hj : |domeAbscissa G n j s - centre j| ≤ 7 / 5 := by
        rw [abs_of_neg (by linarith)]; linarith
      refine eq_squarePoint G n ?_ ?_ ?_ <;>
        rw [edgeCurve, boxCoord_vaultPoint G n hw hj]
      · simp [endPos, level, domeAbscissa, node_holeLeft, htd, hhd]; field_simp; ring
      · simp only [level, Bool.false_eq_true, if_false]
        rw [node_holeLeft, abs_of_pos (sub_pos.2 h1)]
        simp only [domeAbscissa, htd, hhd]
        field_simp; ring
    · simp only [if_true] at h
      subst h
      refine ⟨(L / (2 * boxSize G n), -(25 * L / (2 * boxHeight G n))),
        by simp [outward]; positivity, ?_⟩
      have hev : ∀ᶠ s in 𝓝 (1 : ℝ), domeAbscissa G n j s ∈
          Ioo (centre j + 7 / 5 - boxSize G n) (centre j + 7 / 5) :=
        hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simp [domeAbscissa]; linarith)
          (by simp [domeAbscissa]; linarith))
      filter_upwards [show ∀ᶠ s in 𝓝 (level true), _ from hev] with s ⟨h1, h2⟩
      have hw : |domeAbscissa G n j s - node n (n + 3 + 2 * (j : ℕ))| ≤ 2 * boxSize G n := by
        rw [node_holeRight, abs_of_neg (by linarith)]; linarith
      have hj : |domeAbscissa G n j s - centre j| ≤ 7 / 5 := by
        rw [abs_of_pos (by linarith)]; linarith
      have e : domeAbscissa G n j s = centre j + 7 / 5 - domeTrim G n + (s - 1) * L := by
        simp only [domeAbscissa]; linear_combination hspan
      refine eq_squarePoint G n ?_ ?_ ?_ <;>
        rw [edgeCurve, boxCoord_vaultPoint G n hw hj]
      · simp only [endPos, level, if_true, node_holeRight, e, htd, hhd]; field_simp; ring
      · simp only [level, if_true]
        rw [node_holeRight, abs_of_neg (sub_neg.2 h2)]
        simp only [e, htd, hhd]
        field_simp; ring
  · cases b
    · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
      subst h
      refine ⟨(0, (sheetHeight G - boxHeight G n) / (2 * boxHeight G n)),
        by simp [outward]; have := sub_pos.2 (boxHeight_lt_sheetHeight G n); positivity,
        Filter.Eventually.of_forall fun s => ?_⟩
      refine eq_squarePoint G n ?_ ?_ ?_ <;> rw [edgeCurve, boxCoord_post]
      · simp [endPos]
      · simp [level]; field_simp; ring
    · simp at h

/-- The ends of the curves on the squares. -/
theorem edgeCurve_end {e : Edge G n} {b : Bool} {i : ℕ} (h : endNode e b = some i) :
    edgeCurve G n e (level b) = squarePoint G n i (endPos e b, 1) := by
  obtain ⟨w, -, hw⟩ := edgeCurve_near_end G n h
  simpa using hw.self_of_nhds

/-- **A curve meets a square only in its end on the upper base.** -/
theorem edgeCurve_mem_rectangle {e : Edge G n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i : ℕ}
    (h : edgeCurve G n e s ∈ nodeRectangle G n i) :
    ∃ b, endNode e b = some i ∧ s = level b ∧
      (boxCoord G n i (edgeCurve G n e s)).2.1 = boxHeight G n := by
  obtain ⟨h1, h2, -⟩ := h
  have hη := boxSize_pos G n
  have hsize := boxSize_le_gap G n
  have hgap := gap_pos n
  have hhd : boxHeight G n = boxSize G n * slope G / 4 := rfl
  rw [fst_boxCoord, abs_le] at h1
  rcases e with k | j | m
  · have ha := archAbscissa_mem G n (i := k) hs
    have hℓ := archSpan_pos G n k
    simp only [edgeCurve, railPoint] at h1
    have hik : i = k ∨ i = (k : ℕ) + 1 := by
      by_contra hne
      simp only [not_or] at hne
      rcases lt_or_ge i k with hi | hi
      · linarith [(node_succ_sub_mem n i).1, ha.1, h1.2,
          (strictMono_node n).monotone (show i + 1 ≤ k from hi)]
      · linarith [(node_succ_sub_mem n ((k : ℕ) + 1)).1, ha.2, h1.1,
          (strictMono_node n).monotone (show (k : ℕ) + 1 + 1 ≤ i by omega)]
    rcases hik with rfl | rfl
    · have hw : |archAbscissa G n k s - node n k| ≤ 2 * boxSize G n :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have hr : arch n k (archAbscissa G n k s) = |archAbscissa G n k s - node n k| := by
        rw [arch_near_left n (by linarith), abs_of_pos (by linarith [ha.1])]
      rw [edgeCurve, boxCoord_railPoint G n hw hr] at h2
      have hd : |archAbscissa G n k s - node n k| ≤ boxSize G n / 4 := by
        simp only [hhd] at h2
        rw [abs_of_nonneg (mul_nonneg (slope_pos G).le (abs_nonneg _))] at h2
        refine le_of_mul_le_mul_left (h2.trans_eq ?_) (slope_pos G)
        ring
      rw [abs_of_pos (by linarith [ha.1])] at hd
      have he : archAbscissa G n k s - node n k = boxSize G n / 4 := by linarith [ha.1]
      refine ⟨false, rfl, ?_, ?_⟩
      · simp only [archAbscissa] at he
        have : s * archSpan G n k = 0 := by linarith
        simpa [level, hℓ.ne'] using this
      · rw [edgeCurve, boxCoord_railPoint G n hw hr]
        show slope G * _ = _
        rw [he, abs_of_pos (by linarith), hhd]; ring
    · have hw : |archAbscissa G n k s - node n ((k : ℕ) + 1)| ≤ 2 * boxSize G n :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have hr : arch n k (archAbscissa G n k s) =
          |archAbscissa G n k s - node n ((k : ℕ) + 1)| := by
        rw [arch_near_right n (by linarith), abs_of_neg (by linarith [ha.2])]; ring
      rw [edgeCurve, boxCoord_railPoint G n hw hr] at h2
      have hd : |archAbscissa G n k s - node n ((k : ℕ) + 1)| ≤ boxSize G n / 4 := by
        simp only [hhd] at h2
        rw [abs_of_nonneg (mul_nonneg (slope_pos G).le (abs_nonneg _))] at h2
        refine le_of_mul_le_mul_left (h2.trans_eq ?_) (slope_pos G)
        ring
      rw [abs_of_neg (by linarith [ha.2])] at hd
      have he : archAbscissa G n k s - node n ((k : ℕ) + 1) = -(boxSize G n / 4) := by
        linarith [ha.2]
      refine ⟨true, rfl, ?_, ?_⟩
      · simp only [archAbscissa] at he
        have : (s - 1) * archSpan G n k = 0 := by
          simp only [archSpan] at he ⊢; linarith
        simpa [level, hℓ.ne', sub_eq_zero] using this
      · rw [edgeCurve, boxCoord_railPoint G n hw hr]
        show slope G * _ = _
        rw [he, abs_neg, abs_of_pos (by linarith), hhd]; ring
  · have ha := abs_domeAbscissa_le G n (j := j) hs
    have ht := domeTrim_pos G n
    have htd : domeTrim G n = boxHeight G n / 25 := rfl
    have hL := domeSpan_pos G n
    simp only [edgeCurve, vaultPoint] at h1
    have hw : |domeAbscissa G n j s - node n i| ≤ 2 * boxSize G n :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hj : |domeAbscissa G n j s - centre j| ≤ 7 / 5 := by linarith
    have hi := eq_or_eq_of_mem_dome G n hw hj
    have he := abs_sub_node_of_dome G n hi hw hj
    rw [edgeCurve, boxCoord_vaultPoint G n hw hj] at h2
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 25 * |domeAbscissa G n j s - node n i|)] at h2
    have heq : |domeAbscissa G n j s - node n i| = domeTrim G n := by linarith
    have hout : (boxCoord G n i (edgeCurve G n (.inr (.inl j)) s)).2.1 = boxHeight G n := by
      rw [edgeCurve, boxCoord_vaultPoint G n hw hj]
      show 25 * _ = _
      linarith
    rw [heq, eq_sub_iff_add_eq] at he
    rcases hi with rfl | rfl
    · refine ⟨false, rfl, ?_, hout⟩
      rw [node_holeLeft] at heq hw
      have hneg : domeAbscissa G n j s - centre j ≤ 0 := by
        have := boxSize_le G n; linarith [(abs_le.1 hw).2]
      rw [abs_of_nonpos hneg] at he
      have : s * domeSpan G n = 0 := by simp only [domeAbscissa] at he; linarith
      simpa [level, hL.ne'] using this
    · refine ⟨true, rfl, ?_, hout⟩
      rw [node_holeRight] at heq hw
      have hpos : 0 ≤ domeAbscissa G n j s - centre j := by
        have := boxSize_le G n; linarith [(abs_le.1 hw).1]
      rw [abs_of_nonneg hpos] at he
      have : (s - 1) * domeSpan G n = 0 := by
        simp only [domeAbscissa, domeSpan] at he ⊢; linarith
      simpa [level, hL.ne', sub_eq_zero] using this
  · simp only [edgeCurve] at h1
    obtain rfl : i = (m : ℕ) + 1 := eq_of_mem_windows G n (a := node n ((m : ℕ) + 1))
      (abs_le.2 ⟨by linarith, by linarith⟩) (by simp [hη.le])
    rw [edgeCurve, boxCoord_post] at h2 ⊢
    have hH := sub_pos.2 (boxHeight_lt_sheetHeight G n)
    have hle := (le_abs_self _).trans h2
    have h0 : s = 0 := by
      by_contra hne
      nlinarith [mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hne)) hH]
    exact ⟨false, rfl, h0, by simp [h0]⟩

/-- **The curves are disjoint and injective.** -/
theorem edgeCurve_inj {e e' : Edge G n} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : edgeCurve G n e s = edgeCurve G n e' s') :
    e = e' ∧ s = s' := by
  have hη := boxSize_pos G n
  have ht := domeTrim_pos G n
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hmark : ∀ m : Fin n, node n ((m : ℕ) + 1) ≤ 1 / 8 := fun m => (node_mark_mem n m).2
  have hdm : ∀ (j : Fin G) (m : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      domeAbscissa G n j t ≠ node n ((m : ℕ) + 1) := fun j m t ht' e => by
    have h1 := (abs_le.1 (abs_domeAbscissa_le G n (j := j) ht')).1
    linarith [hmark m, three_le_centre j]
  have ham : ∀ (i : Fin (lastNode G n)) (m : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      archAbscissa G n i t ≠ node n ((m : ℕ) + 1) := fun i m t ht' e => by
    have h1 := archAbscissa_mem G n (i := i) ht'
    rcases le_or_gt ((m : ℕ) + 1) i with hi | hi
    · linarith [(strictMono_node n).monotone hi, h1.1]
    · linarith [(strictMono_node n).monotone (show (i : ℕ) + 1 ≤ (m : ℕ) + 1 from hi), h1.2]
  have had : ∀ (i : Fin (lastNode G n)) (j : Fin G) (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 → edgeCurve G n (.inl i) t ≠ edgeCurve G n (.inr (.inl j)) t' :=
    fun i j t t' ht1 ht2 e => by
      rw [edgeCurve_inl_eq G n i ht1, edgeCurve, railPoint_rise] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      simp only [vaultPoint] at e1 e2
      rw [e1] at e2
      have hj := abs_domeAbscissa_le G n (j := j) ht2
      exact (rail_lt_vault G n j.2 (by linarith)).ne e2
  rcases e with i | j | m <;> rcases e' with i' | j' | m'
  · simp only [edgeCurve, railPoint] at hx
    have h1 := archAbscissa_mem G n (i := i) hs
    have h2 := archAbscissa_mem G n (i := i') hs'
    obtain rfl : i = i' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
      · linarith [(strictMono_node n).monotone (show (i : ℕ) + 1 ≤ i' from hl), h1.2, h2.1]
      · linarith [(strictMono_node n).monotone (show (i' : ℕ) + 1 ≤ i from hl), h2.2, h1.1]
    refine ⟨rfl, mul_right_cancel₀ (archSpan_pos G n i).ne' ?_⟩
    simp only [archAbscissa] at hx
    linarith
  · exact absurd h (had i j' s s' hs hs')
  · exact absurd hx (ham i m' s hs)
  · exact absurd h.symm (had i' j s' s hs' hs)
  · simp only [edgeCurve, vaultPoint] at hx
    have h1 := abs_domeAbscissa_le G n (j := j) hs
    have h2 := abs_domeAbscissa_le G n (j := j') hs'
    obtain rfl : j = j' := by
      by_contra hne
      rw [hx] at h1
      linarith [centre_far (Fin.val_ne_of_ne hne) (domeAbscissa G n j' s')]
    refine ⟨rfl, mul_right_cancel₀ (domeSpan_pos G n).ne' ?_⟩
    simp only [domeAbscissa] at hx
    linarith
  · exact absurd hx (hdm j m' s hs)
  · exact absurd hx.symm (ham i' m s' hs')
  · exact absurd hx.symm (hdm j' m s' hs')
  · simp only [edgeCurve] at hx hz
    obtain rfl : m = m' := Fin.ext (by
      have := (strictMono_node n).injective hx
      omega)
    exact ⟨rfl, mul_right_cancel₀ (sub_pos.2 (boxHeight_lt_sheetHeight G n)).ne' (by linarith)⟩

/-- The curves of the edges lie on the lifted core. -/
theorem edgeCurve_mem_liftedCore (e : Edge G n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeCurve G n e s ∈ liftedCore G n := by
  have hη := boxSize_pos G n
  rcases e with i | j | m
  · have h := archAbscissa_mem G n (i := i) hs
    rw [edgeCurve_inl_eq G n i hs]
    exact railPoint_mem_liftedCore G n
      ⟨by linarith [h.1, (strictMono_node n).monotone (Nat.zero_le i)],
        by linarith [h.2, (strictMono_node n).monotone (show (i : ℕ) + 1 ≤ lastNode G n from i.2)]⟩
  · exact vaultPoint_mem_liftedCore G n j.2 (by
      linarith [abs_domeAbscissa_le G n (j := j) hs, domeTrim_pos G n])
  · refine post_mem_liftedCore G n m ?_
    have := boxHeight_pos G n
    have := boxHeight_lt_sheetHeight G n
    constructor <;> nlinarith [hs.1, hs.2]

/-- A point with small coordinates in the plane of a vertex is in its rectangle. -/
theorem mem_rectangle_of_small {i : ℕ} {p : ℝ × ℝ × ℝ} {d1 d2 : ℝ}
    (h : boxCoord G n i p = (d1, d2, 0)) (h1 : |d1| ≤ boxSize G n) (h2 : |d2| ≤ boxHeight G n) :
    p ∈ nodeRectangle G n i := by
  show boxCoord G n i p ∈ rectangle _ _
  rw [h]; exact ⟨h1, h2, rfl⟩

/-- **The spine is the union of the curves and the squares.** -/
theorem spineSet_eq :
    spineSet G n = (⋃ e, edgeCurve G n e '' Icc 0 1) ∪
      ⋃ i : Fin (lastNode G n + 1), squarePoint G n i '' unitSquare := by
  have hη := boxSize_pos G n
  have hh := boxHeight_pos G n
  have hk := slope_pos G
  have hhd : boxHeight G n = boxSize G n * slope G / 4 := rfl
  have hrect : ∀ {i : ℕ} {p}, i ≤ lastNode G n → p ∈ nodeRectangle G n i →
      p ∈ ⋃ i : Fin (lastNode G n + 1), squarePoint G n i '' unitSquare := fun {i p} hi hp =>
    mem_iUnion.2 ⟨⟨i, by omega⟩, nodeRectangle_eq G n i ▸ hp⟩
  refine Subset.antisymm (fun p hp => ?_) ?_
  · rcases (mem_spineSet_iff G n).1 hp with hp | ⟨i, hi, hp⟩
    swap
    · exact Or.inr (hrect hi hp)
    rcases liftedCore_cases G n hp with ⟨ha, he⟩ | ⟨j, hj, hja, he⟩ | ⟨m, z, hz, he⟩
    · obtain ⟨i, hi, hm⟩ := exists_mem_arch G n ha
      rcases lt_or_ge p.1 (node n i + boxSize G n / 4) with h1 | h1
      · refine Or.inr (hrect hi.le ?_)
        have hw : |p.1 - node n i| ≤ boxSize G n / 4 := by
          rw [abs_of_nonneg (sub_nonneg.2 hm.1)]; linarith
        have hw2 : |p.1 - node n i| ≤ 2 * boxSize G n := by linarith
        rw [he]
        refine mem_rectangle_of_small G n
          (boxCoord_railPoint G n hw2 (rise_of_mem_window G n hi.le hw2 ha)) (by linarith) ?_
        rw [abs_mul, abs_abs, abs_of_pos hk, hhd]
        linarith [mul_le_mul_of_nonneg_left hw hk.le]
      rcases lt_or_ge (node n (i + 1) - boxSize G n / 4) p.1 with h2 | h2
      · refine Or.inr (hrect (show i + 1 ≤ lastNode G n from hi) ?_)
        have hw : |p.1 - node n (i + 1)| ≤ boxSize G n / 4 := by
          rw [abs_of_nonpos (sub_nonpos.2 hm.2)]; linarith
        have hw2 : |p.1 - node n (i + 1)| ≤ 2 * boxSize G n := by linarith
        rw [he]
        refine mem_rectangle_of_small G n (boxCoord_railPoint G n hw2
          (rise_of_mem_window G n (show i + 1 ≤ lastNode G n from hi) hw2 ha)) (by linarith) ?_
        rw [abs_mul, abs_abs, abs_of_pos hk, hhd]
        linarith [mul_le_mul_of_nonneg_left hw hk.le]
      · have hℓ := archSpan_pos G n i
        refine Or.inl (mem_iUnion.2 ⟨.inl ⟨i, hi⟩,
          (p.1 - node n i - boxSize G n / 4) / archSpan G n i,
          ⟨div_nonneg (by linarith) hℓ.le, (div_le_one hℓ).2 (by simp only [archSpan]; linarith)⟩,
          ?_⟩)
        have e : archAbscissa G n i
            ((p.1 - node n i - boxSize G n / 4) / archSpan G n i) = p.1 := by
          rw [archAbscissa, div_mul_cancel₀ _ hℓ.ne']; ring
        simp only [edgeCurve, e, ← rise_eq G n hi hm]
        exact he.symm
    · have hb := boxSize_le G n
      have ht := domeTrim_pos G n
      have ht' := domeTrim_le G n
      have htd : domeTrim G n = boxHeight G n / 25 := rfl
      have hja' := abs_le.1 hja
      rcases lt_or_ge p.1 (centre j - 7 / 5 + domeTrim G n) with h1 | h1
      · refine Or.inr (hrect (show n + 2 + 2 * j ≤ lastNode G n by simp [lastNode]; omega) ?_)
        have hw : |p.1 - node n (n + 2 + 2 * j)| ≤ domeTrim G n := by
          rw [node_holeLeft, abs_of_nonneg (by linarith [hja'.1])]; linarith
        rw [he]
        refine mem_rectangle_of_small G n
          (boxCoord_vaultPoint G n (by linarith) hja) (by linarith) ?_
        rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
        linarith
      rcases lt_or_ge (centre j + 7 / 5 - domeTrim G n) p.1 with h2 | h2
      · refine Or.inr (hrect (show n + 3 + 2 * j ≤ lastNode G n by simp [lastNode]; omega) ?_)
        have hw : |p.1 - node n (n + 3 + 2 * j)| ≤ domeTrim G n := by
          rw [node_holeRight, abs_of_nonpos (by linarith [hja'.2])]; linarith
        rw [he]
        refine mem_rectangle_of_small G n
          (boxCoord_vaultPoint G n (by linarith) hja) (by linarith) ?_
        rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
        linarith
      · have hL := domeSpan_pos G n
        refine Or.inl (mem_iUnion.2 ⟨.inr (.inl ⟨j, hj⟩),
          (p.1 - centre j + 7 / 5 - domeTrim G n) / domeSpan G n,
          ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by simp only [domeSpan]; linarith)⟩,
          ?_⟩)
        have e : domeAbscissa G n j ((p.1 - centre j + 7 / 5 - domeTrim G n) / domeSpan G n)
            = p.1 := by
          rw [domeAbscissa, div_mul_cancel₀ _ hL.ne']; ring
        simp only [edgeCurve, e]
        exact he.symm
    · rcases lt_or_ge z (boxHeight G n) with h1 | h1
      · refine Or.inr (hrect (show (m : ℕ) + 1 ≤ lastNode G n by
          have := m.2; simp only [lastNode]; omega) ?_)
        rw [he]
        exact mem_rectangle_of_small G n (boxCoord_post G n m z) (by simpa using hη.le)
          (abs_le.2 ⟨by linarith [hz.1], h1.le⟩)
      · have hH := sub_pos.2 (boxHeight_lt_sheetHeight G n)
        refine Or.inl (mem_iUnion.2 ⟨.inr (.inr m),
          (z - boxHeight G n) / (sheetHeight G - boxHeight G n),
          ⟨div_nonneg (by linarith) hH.le, (div_le_one hH).2 (by linarith [hz.2])⟩, ?_⟩)
        rw [he]
        simp only [edgeCurve, div_mul_cancel₀ _ hH.ne', add_sub_cancel]
  · refine union_subset (iUnion_subset fun e => ?_) (iUnion_subset fun i => ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact (mem_spineSet_iff G n).2 (Or.inl (edgeCurve_mem_liftedCore G n e hs))
    · rw [← nodeRectangle_eq]
      exact fun p hp => (mem_spineSet_iff G n).2 (Or.inr ⟨i, by have := i.2; omega, hp⟩)

end SkeinStructure.GraphBasis

end
