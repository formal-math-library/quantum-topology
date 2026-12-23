import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.Homological.Rel.BadSet
import Canon.Lemmas.Braid.Homological.Rel.DeckModule
import Canon.Lemmas.Braid.Homological.Rel.Sections
import Canon.Lemmas.SingularHomology.AffineRelativeHomotopy

/-!
# The cells of pairs of points on the edges between the standard punctures

For the disc with its `n` standard punctures `p_0 < ⋯ < p_{n-1}` on the real axis, the pairs
`x < y` of real points with `x` between `p_a` and `p_{a+1}` and `y` between `p_b` and `p_{b+1}`
form a triangle (for `a = b`) or a rectangle (for `a < b`) of the configuration space, and the
lower section of `Canon.Lemmas.Braid.Homological.Rel.Sections` lifts it to the covering space
`LKCover`.  After the points within `η` of the punctures and the pairs at distance less than `η`
have been cut off, the boundary of the lifted triangle or rectangle lies above
`PairConfig.badSet _ 2 δ` for every `δ > η`, so it has a class in the relative homology of the
cover modulo the part above that set.  These classes are the vectors on which the half twists
act by the matrices of the Lawrence–Krammer representation.

## Main definitions

* `Braid.LKCover.lowerSecMap`: the lower section along a continuous family of lower pairs.
* `Braid.LKCover.cellDom n a b`: the convex set of the real pairs `(x, y)` of the cell.
* `Braid.LKCover.cellMap n a b`: the lift of the cell by the lower section.
* `Braid.LKCover.triCell`, `Braid.LKCover.sqCell`: the classes of the truncated triangle and of
  the truncated rectangle.
-/

open Metric AlgebraicTopology

namespace Braid

/-- Consecutive standard punctures are `2 / (n + 1)` apart. -/
theorem standardCoord_succ (n j : ℕ) :
    standardCoord n (j + 1) = standardCoord n j + 2 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [standardCoord, standardCoord]
  push_cast
  field_simp
  ring

/-- The standard punctures are numbered from left to right. -/
theorem standardCoord_le_standardCoord (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    standardCoord n j ≤ standardCoord n k := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast h
  rw [standardCoord, standardCoord, div_le_div_iff_of_pos_right hn]
  linarith

/-- The standard punctures lie on the real axis. -/
theorem im_standardPuncture_eq_zero {n : ℕ} {p : Metric.ball (0 : ℂ) 1}
    (hp : p ∈ standardPunctures n) : (p : ℂ).im = 0 := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj, Complex.ofReal_im]

/-- A real number strictly between two consecutive standard coordinates is not a puncture. -/
theorem notMem_punctures_of_lt_of_lt (n : ℕ) {a : ℕ} {x : ℝ} (h1 : standardCoord n a < x)
    (h2 : x < standardCoord n (a + 1)) : (x : ℂ) ∉ punctures (standardPunctures n) := by
  intro h
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 h
  have hx : standardCoord n j = x := by exact_mod_cast hj
  rcases Nat.lt_or_ge a (j : ℕ) with hja | hja
  · have := standardCoord_le_standardCoord n (show a + 1 ≤ (j : ℕ) from hja)
    linarith
  · have := standardCoord_le_standardCoord n hja
    linarith

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- The lower section along a continuous family of lower pairs, as a continuous map to the
cover. -/
noncomputable def lowerSecMap {Z : Type*} [TopologicalSpace Z] (f g : C(Z, ℂ))
    (h : ∀ z, IsLowerPair P (f z) (g z)) : C(Z, LKCover P) where
  toFun z := lowerSec (h z)
  continuous_toFun := continuous_lowerSec f.continuous g.continuous h

/-- The lower section at a pair with a point at distance less than `δ` from a marked point lies
above the bad set. -/
theorem lowerSec_mem_over_badSet_of_norm_sub_lt {x y : ℂ} (h : IsLowerPair P x y)
    {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) {δ : ℝ}
    (hxy : ‖x - (p : ℂ)‖ < δ ∨ ‖y - (p : ℂ)‖ < δ) :
    lowerSec h ∈ over P (PairConfig.badSet P 2 δ) :=
  PairConfig.mk_mem_badSet_of_norm_sub_lt hp hxy

/-- The lower section at a pair of points at distance less than `δ` lies above the bad set. -/
theorem lowerSec_mem_over_badSet_of_norm_sub_lt' {x y : ℂ} (h : IsLowerPair P x y) {δ : ℝ}
    (hxy : ‖x - y‖ < δ) : lowerSec h ∈ over P (PairConfig.badSet P 2 δ) := by
  refine PairConfig.mk_mem_badSet_of_norm_sub_lt_of_norm_lt hxy ?_
  show ‖(x + y) / 2‖ < 2
  have h1 : ‖x + y‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [h.norm_left, h.norm_right])
  rw [norm_div]
  norm_num
  linarith

/-! ### The cells -/

/-- The real pairs `(x, y)` with `p_a < x < p_{a+1}`, `p_b < y < p_{b+1}` and `x < y`, inside
the square `[-1, 1] × [-1, 1]`: an open triangle for `a = b` and an open rectangle for `a < b`.
Here `p_j` is the `j`-th standard coordinate. -/
def cellDom (n a b : ℕ) : Set (ℝ × ℝ) :=
  {z | standardCoord n a < z.1 ∧ z.1 < standardCoord n (a + 1) ∧ standardCoord n b < z.2 ∧
    z.2 < standardCoord n (b + 1) ∧ z.1 < z.2 ∧ -1 ≤ z.1 ∧ z.2 ≤ 1}

/-- A pair `(x, y)` lies in `cellDom n a b` exactly when `x` lies strictly between the standard
coordinates of `a` and `a + 1`, `y` strictly between those of `b` and `b + 1`, `x < y`, `-1 ≤ x` and
`y ≤ 1`. -/
theorem mem_cellDom {n a b : ℕ} {z : ℝ × ℝ} :
    z ∈ cellDom n a b ↔ standardCoord n a < z.1 ∧ z.1 < standardCoord n (a + 1) ∧
      standardCoord n b < z.2 ∧ z.2 < standardCoord n (b + 1) ∧ z.1 < z.2 ∧ -1 ≤ z.1 ∧
      z.2 ≤ 1 :=
  Iff.rfl

/-- The set of the pairs of a cell is convex. -/
theorem convex_cellDom (n a b : ℕ) : Convex ℝ (cellDom n a b) := by
  have h1 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h2 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h3 : IsLinearMap ℝ (fun z : ℝ × ℝ => z.2 - z.1) :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have e : cellDom n a b = {z : ℝ × ℝ | standardCoord n a < z.1} ∩
      {z : ℝ × ℝ | z.1 < standardCoord n (a + 1)} ∩ {z : ℝ × ℝ | standardCoord n b < z.2} ∩
      {z : ℝ × ℝ | z.2 < standardCoord n (b + 1)} ∩ {z : ℝ × ℝ | 0 < z.2 - z.1} ∩
      {z : ℝ × ℝ | -1 ≤ z.1} ∩ {z : ℝ × ℝ | z.2 ≤ 1} := by
    ext z
    simp only [mem_cellDom, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_pos]
    tauto
  rw [e]
  exact ((((((convex_halfSpace_gt h1 _).inter (convex_halfSpace_lt h1 _)).inter
    (convex_halfSpace_gt h2 _)).inter (convex_halfSpace_lt h2 _)).inter
    (convex_halfSpace_gt h3 0)).inter (convex_halfSpace_ge h1 (-1))).inter
    (convex_halfSpace_le h2 1)

/-- The pairs of a cell are lower pairs of the disc with the standard punctures. -/
theorem isLowerPair_of_mem_cellDom {n a b : ℕ} {z : ℝ × ℝ} (hz : z ∈ cellDom n a b) :
    IsLowerPair (standardPunctures n) (z.1 : ℂ) (z.2 : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hz
  exact isLowerPair_ofReal (fun p hp => im_standardPuncture_eq_zero hp)
    (abs_le.2 ⟨h6, by linarith⟩) (abs_le.2 ⟨by linarith, h7⟩)
    (notMem_punctures_of_lt_of_lt n h1 h2) (notMem_punctures_of_lt_of_lt n h3 h4) h5.ne

/-- The lift of a cell to the cover by the lower section: the pair `(x, y)` of real numbers goes
to the point of the cover above `{x, y}` on the lower sheet. -/
noncomputable def cellMap (n a b : ℕ) : C(cellDom n a b, LKCover (standardPunctures n)) :=
  lowerSecMap
    ⟨fun z => ((z : ℝ × ℝ).1 : ℂ), by fun_prop⟩ ⟨fun z => ((z : ℝ × ℝ).2 : ℂ), by fun_prop⟩
    fun z => isLowerPair_of_mem_cellDom z.2

/-- The value of `cellMap n a b` at a pair of the cell is the point of the lower section at that
pair. -/
theorem cellMap_apply (n a b : ℕ) (z : cellDom n a b) :
    cellMap n a b z = lowerSec (isLowerPair_of_mem_cellDom z.2) :=
  rfl

/-- The lifted cell lies above the bad set at the pairs whose first point is at distance less
than `δ` from a puncture. -/
theorem cellMap_mem_over_badSet_of_fst {n a b : ℕ} (z : cellDom n a b) {j : ℕ} (hj : j < n)
    {δ : ℝ} (h : |(z : ℝ × ℝ).1 - standardCoord n j| < δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  obtain ⟨p, hp, hpj⟩ : ∃ p ∈ standardPunctures n, (p : ℂ) = (standardCoord n j : ℂ) := by
    obtain ⟨p, hp, hpj⟩ := mem_punctures_standardPunctures.2 ⟨⟨j, hj⟩, rfl⟩
    exact ⟨p, hp, hpj⟩
  rw [cellMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt (isLowerPair_of_mem_cellDom z.2) hp (Or.inl ?_)
  rw [hpj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- The lifted cell lies above the bad set at the pairs whose second point is at distance less
than `δ` from a puncture. -/
theorem cellMap_mem_over_badSet_of_snd {n a b : ℕ} (z : cellDom n a b) {j : ℕ} (hj : j < n)
    {δ : ℝ} (h : |(z : ℝ × ℝ).2 - standardCoord n j| < δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  obtain ⟨p, hp, hpj⟩ : ∃ p ∈ standardPunctures n, (p : ℂ) = (standardCoord n j : ℂ) := by
    obtain ⟨p, hp, hpj⟩ := mem_punctures_standardPunctures.2 ⟨⟨j, hj⟩, rfl⟩
    exact ⟨p, hp, hpj⟩
  rw [cellMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt (isLowerPair_of_mem_cellDom z.2) hp (Or.inr ?_)
  rw [hpj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- The lifted cell lies above the bad set at the pairs of points at distance less than `δ`. -/
theorem cellMap_mem_over_badSet_of_sub {n a b : ℕ} (z : cellDom n a b) {δ : ℝ}
    (h : (z : ℝ × ℝ).2 - (z : ℝ × ℝ).1 < δ) :
    cellMap n a b z ∈ over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) := by
  rw [cellMap_apply]
  refine lowerSec_mem_over_badSet_of_norm_sub_lt' (isLowerPair_of_mem_cellDom z.2) ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_pos (sub_pos.2 z.2.2.2.2.2.1)]
  exact h

/-- The pair `(x, y)` as a point of a cell. -/
def cellPt {n a b : ℕ} (x y : ℝ) (h : (x, y) ∈ cellDom n a b) : cellDom n a b :=
  ⟨(x, y), h⟩

/-- The three corners of the truncated triangle of the pairs on one edge lie in the cell: the
truncation `η` is positive and less than a third of the distance `2 / (n + 1)` of two
punctures. -/
theorem triCorner_mem (n : ℕ) (a : Fin (n - 1)) {η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) :
    (standardCoord n a + η, standardCoord n a + 2 * η) ∈ cellDom n a a ∧
      (standardCoord n (a + 1) - 2 * η, standardCoord n (a + 1) - η) ∈ cellDom n a a ∧
      (standardCoord n a + η, standardCoord n (a + 1) - η) ∈ cellDom n a a := by
  have h1 := standardCoord_succ n a
  have h2 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a) (by omega))
  have h3 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a + 1) (by omega))
  simp only [mem_cellDom]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The four corners of the truncated rectangle of the pairs on two edges lie in the cell. -/
theorem sqCorner_mem (n : ℕ) {a b : Fin (n - 1)} (hab : a < b) {η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) :
    (standardCoord n a + η, standardCoord n b + η) ∈ cellDom n a b ∧
      (standardCoord n (a + 1) - η, standardCoord n b + η) ∈ cellDom n a b ∧
      (standardCoord n (a + 1) - η, standardCoord n (b + 1) - η) ∈ cellDom n a b ∧
      (standardCoord n a + η, standardCoord n (b + 1) - η) ∈ cellDom n a b := by
  have h1 := standardCoord_succ n a
  have h1' := standardCoord_succ n b
  have h2 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a) (by omega))
  have h3 := abs_lt.1 (abs_standardCoord_lt (n := n) (j := b + 1) (by omega))
  have h4 : standardCoord n (a + 1) ≤ standardCoord n b :=
    standardCoord_le_standardCoord n (show (a : ℕ) + 1 ≤ b from hab)
  simp only [mem_cellDom]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    linarith [h2.1, h2.2, h3.1, h3.2]

/-- **The triangle cell** `T_a`: the class, in the relative homology of the cover modulo the
part above `PairConfig.badSet _ 2 δ`, of the lift by the lower section of the triangle of the
pairs `x < y` of real points of the edge from `p_a` to `p_{a+1}`, truncated at `η`: the affine
triangle with the vertices `(p_a + η, p_a + 2 η)`, `(p_{a+1} - 2 η, p_{a+1} - η)` and
`(p_a + η, p_{a+1} - η)`, in this order, which is the counterclockwise order of the plane of the
pairs `(x, y)`.  It is a relative cycle when `η < δ`. -/
noncomputable def triCell (n : ℕ) (a : Fin (n - 1)) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) :
    relHomology (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) 2 :=
  relativeHomology.ofTriangle ℤ (convex_cellDom n a a) Set.univ
    (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
    (Set.subset_univ _) (cellMap n a a)
    (cellPt _ _ (triCorner_mem n a hη hη').1) (cellPt _ _ (triCorner_mem n a hη hη').2.1)
    (cellPt _ _ (triCorner_mem n a hη hη').2.2)

/-- **The square cell** `Q_ab`, for `a < b`: the class, in the relative homology of the cover
modulo the part above `PairConfig.badSet _ 2 δ`, of the lift by the lower section of the
rectangle of the pairs `(x, y)` of real points with `x` on the edge from `p_a` to `p_{a+1}` and
`y` on the edge from `p_b` to `p_{b+1}`, truncated at `η`: the chain of the two affine triangles
into which the diagonal from `(p_a + η, p_b + η)` cuts the rectangle with the vertices
`(p_a + η, p_b + η)`, `(p_{a+1} - η, p_b + η)`, `(p_{a+1} - η, p_{b+1} - η)` and
`(p_a + η, p_{b+1} - η)`, in this cyclic order, which is the counterclockwise order of the plane
of the pairs `(x, y)`.  It is a relative cycle when `η < δ`. -/
noncomputable def sqCell (n : ℕ) {a b : Fin (n - 1)} (hab : a < b) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) :
    relHomology (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ) 2 :=
  relativeHomology.ofSquare ℤ (convex_cellDom n a b) Set.univ
    (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
    (Set.subset_univ _) (cellMap n a b)
    (cellPt _ _ (sqCorner_mem n hab hη hη').1) (cellPt _ _ (sqCorner_mem n hab hη hη').2.1)
    (cellPt _ _ (sqCorner_mem n hab hη hη').2.2.1) (cellPt _ _ (sqCorner_mem n hab hη hη').2.2.2)

end LKCover

end Braid
