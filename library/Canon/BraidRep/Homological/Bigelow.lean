import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.Braid.Homological.Conf.Branch
import Canon.Lemmas.Braid.Homological.Config.SlotSections
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.SingularHomology.ZeroSetPairing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bigelow's ball, torus and intersection pairing

In the covering space of `Braid.PlatDisc` the standard fork diagram gives an open ball `S̃`, and
the figure eights around the pairs of punctures give the class of an `n`-torus `T̃`.  The pairing
of the ball with a homology class is the sum over the covering transformations of the
intersection numbers with the translates of the ball.

## Main definitions

* `Braid.PlatDisc.handleEnd D c`: the end of the lifted handles.
* `Braid.PlatDisc.standardBall D c`: the lift `S̃` of the product of the tine edges,
  parametrised by a box.
* `Braid.PlatDisc.figureEight D i`: the figure eight around the punctures `2i` and `2i + 1`.
* `Braid.PlatDisc.torusLift D c`, `Braid.PlatDisc.torusClass D c`: the torus `T̃` and its class.
* `Braid.PlatDisc.standardBallPairing D c`: the pairing with `S̃`.
* `Braid.PlatDisc.substitute`: the substitution `t = -q⁻¹`.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace
open _root_.Complex (I)

noncomputable section

namespace Braid

namespace PlatDisc

variable {n : ℕ} (D : PlatDisc n)

/-! ### The positions -/

/-- The number of the left puncture of the `i`-th pair. -/
def leftIdx (i : Fin n) : Fin (2 * n) := ⟨2 * i, by omega⟩

/-- The number of the right puncture of the `i`-th pair. -/
def rightIdx (i : Fin n) : Fin (2 * n) := ⟨2 * i + 1, by omega⟩

/-- The middle of the segment between the punctures of the `i`-th pair. -/
def mid (i : Fin n) : ℝ :=
  (D.point (leftIdx i) + D.point (rightIdx i)) / 2

/-- Half the distance between the punctures of the `i`-th pair. -/
def halfWidth (i : Fin n) : ℝ :=
  (D.point (rightIdx i) - D.point (leftIdx i)) / 2

/-- Half the least gap between neighbours among `-1, p_0, …, p_{2n-1}, 1`. -/
def margin : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (2 * n + 1) =>
    Knots.withEnds D.point k.succ - Knots.withEnds D.point k.castSucc) / 2

/-- Each gap is at least twice the margin. -/
theorem two_margin_le (k : Fin (2 * n + 1)) :
    2 * D.margin ≤ Knots.withEnds D.point k.succ - Knots.withEnds D.point k.castSucc := by
  rw [margin, mul_div_cancel₀ _ two_ne_zero]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- The margin is positive. -/
theorem margin_pos : 0 < D.margin :=
  div_pos ((Finset.lt_inf'_iff _).2 fun _ _ => sub_pos.2
    (Knots.strictMono_withEnds D.strictMono_point D.point_mem Fin.castSucc_lt_succ)) two_pos

/-- The knot after `-1` of the number `j` is the puncture `p_j`. -/
theorem withEnds_point (k : Fin (2 * n + 1 + 1)) (j : Fin (2 * n)) (h : (k : ℕ) = j + 1) :
    Knots.withEnds D.point k = D.point j := by
  obtain rfl : k = j.castSucc.succ := Fin.ext h
  simp [Knots.withEnds]

/-- Two punctures are at least twice the margin apart. -/
theorem two_margin_le_sub {j k : Fin (2 * n)} (h : j < k) :
    2 * D.margin ≤ D.point k - D.point j := by
  have hjk := Fin.lt_def.1 h
  have hk := k.isLt
  have h1 := D.two_margin_le ⟨j + 1, by omega⟩
  rw [D.withEnds_point _ ⟨j + 1, by omega⟩ rfl, D.withEnds_point _ j rfl] at h1
  have := D.strictMono_point.monotone
    (show (⟨j + 1, by omega⟩ : Fin (2 * n)) ≤ k from Fin.le_def.2 hjk)
  linarith

/-- A puncture is at least twice the margin to the right of `-1`. -/
theorem two_margin_le_add_one (j : Fin (2 * n)) : -1 + 2 * D.margin ≤ D.point j := by
  have hn : 0 < 2 * n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := D.two_margin_le 0
  rw [D.withEnds_point _ ⟨0, hn⟩ rfl, Fin.castSucc_zero,
    show Knots.withEnds D.point 0 = -1 from Fin.cons_zero _ _] at h1
  have := D.strictMono_point.monotone (show (⟨0, hn⟩ : Fin (2 * n)) ≤ j from Nat.zero_le _)
  linarith

/-- A puncture is at least twice the margin to the left of `1`. -/
theorem two_margin_le_one_sub (j : Fin (2 * n)) : D.point j ≤ 1 - 2 * D.margin := by
  have hn : 2 * n - 1 < 2 * n := by have := j.isLt; omega
  have h1 := D.two_margin_le (Fin.last (2 * n))
  have e' : Knots.withEnds D.point (Fin.last (2 * n)).succ = 1 := by
    simp [Knots.withEnds]
  rw [e', D.withEnds_point _ ⟨2 * n - 1, hn⟩ (by simp; omega)] at h1
  have := D.strictMono_point.monotone
    (show j ≤ (⟨2 * n - 1, hn⟩ : Fin (2 * n)) from Fin.le_def.2 (Nat.le_sub_one_of_lt j.isLt))
  linarith

/-- The margin is at most half the distance in a pair. -/
theorem margin_le_halfWidth (i : Fin n) : D.margin ≤ D.halfWidth i := by
  have h : leftIdx i < rightIdx i := Fin.lt_def.2 (Nat.lt_succ_self _)
  have := D.two_margin_le_sub h
  rw [halfWidth]
  linarith

/-- The pairs follow one another from left to right, with room between them. -/
theorem right_add_le_left {i j : Fin n} (h : i < j) :
    D.point (rightIdx i) + 2 * D.margin ≤ D.point (leftIdx j) := by
  have h' : rightIdx i < leftIdx j := by
    rw [Fin.lt_def]
    show 2 * (i : ℕ) + 1 < 2 * (j : ℕ)
    have := Fin.lt_def.1 h
    omega
  linarith [D.two_margin_le_sub h']

/-- Two punctures of different numbers are in the same order as their numbers. -/
theorem point_le_left_or_right_le (i : Fin n) (j : Fin (2 * n)) :
    (D.point j + 2 * D.margin ≤ D.point (leftIdx i) ∨ j = leftIdx i) ∨
      (D.point (rightIdx i) + 2 * D.margin ≤ D.point j ∨ j = rightIdx i) := by
  rcases lt_trichotomy j (leftIdx i) with h | h | h
  · exact Or.inl (Or.inl (by linarith [D.two_margin_le_sub h]))
  · exact Or.inl (Or.inr h)
  rcases lt_trichotomy j (rightIdx i) with h' | h' | h'
  · exfalso
    rw [Fin.lt_def] at h h'
    simp only [leftIdx, rightIdx] at h h'
    omega
  · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl (by linarith [D.two_margin_le_sub h']))

/-! ### The handles -/

/-- The `i`-th handle at the time `s`: the straight segment from `d_i` to the middle of the
`i`-th pair. -/
def handlePoint (s : unitInterval) (i : Fin n) : ℂ :=
  (1 - (s : ℝ) : ℝ) * D.bdry i + ((s : ℝ) * D.mid i : ℝ)

/-- A middle lies strictly between `-1` and `1`. -/
theorem abs_mid_lt (i : Fin n) : |D.mid i| < 1 := by
  have := D.point_mem (leftIdx i)
  have := D.point_mem (rightIdx i)
  simp only [mem_Ioo] at *
  rw [mid, abs_lt]
  constructor <;> linarith

/-- The handles stay in the disc. -/
theorem norm_handlePoint_le (s : unitInterval) (i : Fin n) : ‖D.handlePoint s i‖ ≤ 1 := by
  calc ‖D.handlePoint s i‖ ≤ ‖((1 - (s : ℝ) : ℝ) : ℂ) * D.bdry i‖ +
        ‖((((s : ℝ) * D.mid i : ℝ)) : ℂ)‖ := norm_add_le _ _
    _ = (1 - (s : ℝ)) + (s : ℝ) * |D.mid i| := by
      rw [norm_mul, D.norm_bdry, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_mul, abs_of_nonneg s.2.1]
    _ ≤ 1 := by nlinarith [D.abs_mid_lt i, s.2.1]

/-- The handles miss the punctures. -/
theorem handlePoint_notMem (s : unitInterval) (i : Fin n) :
    D.handlePoint s i ∉ punctures D.marked := by
  rw [mem_punctures_marked]
  rintro ⟨j, hj⟩
  have hi := congrArg Complex.im hj
  have hr := congrArg Complex.re hj
  simp [handlePoint, (D.bdry_im_neg i).ne] at hi hr
  have h1 : (s : ℝ) = 1 := by
    linarith
  rw [h1] at hr
  simp at hr
  have h0 : leftIdx i < rightIdx i := Fin.lt_def.2 (Nat.lt_succ_self _)
  have h2 := D.two_margin_le_sub h0
  have h3 := D.margin_pos
  rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl) <;>
    rw [mid] at hr <;> linarith

/-- The handles move from left to right, in their order. -/
theorem strictMono_re_handlePoint (s : unitInterval) :
    StrictMono fun i => (D.handlePoint s i).re := by
  intro i j h
  have hm : D.mid i < D.mid j := by
    have h1 := D.right_add_le_left h
    have h2 := D.margin_pos
    have h3 := D.margin_le_halfWidth i
    have h4 := D.margin_le_halfWidth j
    simp only [halfWidth] at h3 h4
    rw [mid, mid]
    linarith
  have hd : (D.bdry i).re < (D.bdry j).re := D.strictMono_bdry_re h
  simp [handlePoint]
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · rw [← h0]
    simpa using hd
  · nlinarith [s.2.2]

/-- The configuration of the handle points at a time. -/
def handleTuple (s : unitInterval) : Config.Tuples D.marked n :=
  ⟨fun i => ⟨⟨D.handlePoint s i, mem_closedBall_zero_iff.2 (D.norm_handlePoint_le s i)⟩,
      D.handlePoint_notMem s i⟩,
    fun _ _ h => (D.strictMono_re_handlePoint s).injective
      (congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ).re) h)⟩

/-- The path `γ` of configurations along the handles. -/
def handlePath : C(unitInterval, Config.Space D.marked n) :=
  ⟨fun s => UnorderedConfigurationSpace.mk (D.handleTuple s), continuous_mk.comp
    (continuous_tuple fun i => Continuous.subtype_mk (Continuous.subtype_mk
      (by unfold handlePoint; fun_prop) _) _)⟩

/-- The handles start at the boundary points. -/
theorem handlePath_zero : D.handlePath 0 = UnorderedConfigurationSpace.mk D.baseTuple :=
  congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext
    (show D.handlePoint 0 i = D.bdry i by simp [handlePoint]))))

variable (c : D.BaseLift)

/-- The point `γ̃(1)`: the end of the lift to the covering space, starting at `c̃`, of the path
`γ s = {E'_0 s, …, E'_{n-1} s}` along the handles of the standard fork diagram, `E'_i` running
straight from `d_i` to the middle of the segment between the punctures `2i` and `2i + 1`.

See more: bigelow-homological-definition-jones p.5
Convention: the handles are straight segments; they are disjoint and miss the punctures, as `d_i` and the middles are ordered alike. -/
def handleEnd : D.Cover :=
  (LogCover.isCoveringMap_proj Config.continuous_funs Config.funs_ne_zero).liftPath D.handlePath c.1
    (D.handlePath_zero.trans c.2.symm) 1

/-- The end of the lifted handles lies over the middles. -/
theorem proj_handleEnd : LogCover.proj (D.handleEnd c) = D.handlePath 1 :=
  congrFun ((LogCover.isCoveringMap_proj Config.continuous_funs Config.funs_ne_zero).liftPath_lifts
    D.handlePath c.1 (D.handlePath_zero.trans c.2.symm)) 1

/-! ### The ball `S̃` -/

/-- The open segment between the punctures of the `i`-th pair, the tine edge `E_i`. -/
def tineEdge (i : Fin n) : Set (UnmarkedPoint D.marked) :=
  {z | (z.1 : ℂ).im = 0 ∧ (z.1 : ℂ).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i))}

/-- The open box of the `n`-tuples of real numbers with the `i`-th between the punctures `2i` and
`2i + 1`, by which the product of the tine edges is parametrised from left to right. -/
def tineBox : Set (Fin n → ℝ) :=
  {t | ∀ i, t i ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i))}

/-- A coordinate of the box is no puncture. -/
theorem ne_point_of_mem_tineBox {t : Fin n → ℝ} (ht : t ∈ D.tineBox) (i : Fin n)
    (j : Fin (2 * n)) : t i ≠ D.point j := fun e => by
  have h1 := (ht i).1
  have h2 := (ht i).2
  rw [e] at h1 h2
  rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl) <;> linarith [D.margin_pos]

/-- The real point with the `i`-th coordinate, on the `i`-th tine edge. -/
def edgePoint (i : Fin n) (t : D.tineBox) : UnmarkedPoint D.marked :=
  ⟨⟨((t.1 i : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := D.point_mem (leftIdx i)
      have := D.point_mem (rightIdx i)
      simp only [mem_Ioo] at *
      constructor <;> linarith [(t.2 i).1, (t.2 i).2])⟩,
    fun h => by
      obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 h
      exact D.ne_point_of_mem_tineBox t.2 i j (Complex.ofReal_inj.1 hj).symm⟩

/-- Points of different edges are different. -/
theorem edgePoint_injective (t : D.tineBox) : Injective fun i => D.edgePoint i t := by
  intro i j h
  have e : t.1 i = t.1 j :=
    Complex.ofReal_inj.1 (congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ)) h)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h' <;>
    linarith [D.right_add_le_left h', D.margin_pos, (t.2 i).1, (t.2 i).2, (t.2 j).1, (t.2 j).2]

/-- The configuration with the given points on the tine edges. -/
def edgeTuple : C(D.tineBox, Config.Tuples D.marked n) :=
  ⟨fun t => ⟨fun i => D.edgePoint i t, D.edgePoint_injective t⟩,
    continuous_tuple fun i => Continuous.subtype_mk (Continuous.subtype_mk
      (Complex.continuous_ofReal.comp
        ((continuous_apply i).comp continuous_subtype_val)) _) _⟩

/-- The logarithm of `∏_j (z - p_j)` that is `lowerLog` on every factor. -/
def prodLower (z : ℂ) : ℂ :=
  ∑ p ∈ D.marked, LKCover.lowerLog (z - (p : ℂ))

/-- The logarithm of `∏_j (z - p_j)` that is `upperLog` on every factor. -/
def prodUpper (z : ℂ) : ℂ :=
  ∑ p ∈ D.marked, LKCover.upperLog (z - (p : ℂ))

/-- `prodLower` is a logarithm. -/
theorem exp_prodLower {z : ℂ} (hz : z ∉ punctures D.marked) :
    Complex.exp (D.prodLower z) = ∏ p ∈ D.marked, (z - (p : ℂ)) := by
  rw [prodLower, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p hp =>
    LKCover.exp_lowerLog (sub_ne_zero.2 fun h => hz ⟨p, hp, h.symm⟩)

/-- `prodUpper` is a logarithm. -/
theorem exp_prodUpper {z : ℂ} (hz : z ∉ punctures D.marked) :
    Complex.exp (D.prodUpper z) = ∏ p ∈ D.marked, (z - (p : ℂ)) := by
  rw [prodUpper, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p hp =>
    LKCover.exp_upperLog (sub_ne_zero.2 fun h => hz ⟨p, hp, h.symm⟩)

/-- `prodLower` is continuous at the points that are below the axis or over no puncture. -/
theorem continuousAt_prodLower {z : ℂ} (hz : z ∉ punctures D.marked)
    (h : z.im ≤ 0 ∨ ∀ j, z.re ≠ D.point j) : ContinuousAt D.prodLower z :=
  tendsto_finsetSum _ fun p hp => by
    refine ContinuousAt.comp (g := LKCover.lowerLog) (LKCover.continuousAt_lowerLog ?_)
      (continuousAt_id.sub continuousAt_const)
    obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 (mem_image_of_mem _ hp)
    rintro ⟨hre, him⟩
    rw [← hj] at hre him
    simp at hre him
    rcases h with h | h
    · refine hz ⟨p, hp, ?_⟩
      rw [← hj]
      apply Complex.ext <;> simp <;> linarith
    · exact h j (by linarith)

/-- `prodUpper` is continuous at the points that are above the axis. -/
theorem continuousAt_prodUpper {z : ℂ} (hz : z ∉ punctures D.marked) (h : 0 ≤ z.im) :
    ContinuousAt D.prodUpper z :=
  tendsto_finsetSum _ fun p hp => by
    refine ContinuousAt.comp (g := LKCover.upperLog) (LKCover.continuousAt_upperLog ?_)
      (continuousAt_id.sub continuousAt_const)
    obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 (mem_image_of_mem _ hp)
    rintro ⟨hre, him⟩
    rw [← hj] at hre him
    simp at hre him
    refine hz ⟨p, hp, ?_⟩
    rw [← hj]
    apply Complex.ext <;> simp <;> linarith

/-- The vertical strips around the tine edges, with the imaginary part as coordinate and the
branches `lowerLog` of the logarithms of the differences. -/
def stripSlots : Config.PlanarSlots D.marked n where
  region i := {z | z.re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i))}
  isOpen_region i := isOpen_Ioo.preimage Complex.continuous_re
  disjoint_region := (pairwise_disjoint_on _).2 fun i j h =>
    Set.disjoint_left.2 fun z hi hj => by
      have := D.right_add_le_left h
      have := D.margin_pos
      linarith [hi.2, hj.1]
  height _ z := z.im
  continuousOn_height _ := Complex.continuous_im.continuousOn
  isClosed_zero i := by
    have hre : Continuous fun z : UnmarkedPoint D.marked => (z.1 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)
    have him : Continuous fun z : UnmarkedPoint D.marked => (z.1 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
    convert (isClosed_Icc.preimage hre).inter (isClosed_singleton.preimage him) using 1
    ext z
    refine ⟨fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩, fun ⟨h, h0⟩ => ⟨?_, h0⟩⟩
    refine ⟨lt_of_le_of_ne h.1 fun e => z.2 (D.mem_punctures_marked.2 ⟨leftIdx i, ?_⟩),
      lt_of_le_of_ne h.2 fun e => z.2 (D.mem_punctures_marked.2 ⟨rightIdx i, ?_⟩)⟩
    · exact Complex.ext (by simpa using e) (by simpa using h0.symm)
    · exact Complex.ext (by simpa using e.symm) (by simpa using h0.symm)
  prodLog _ := D.prodLower
  continuousOn_prodLog i z hz := (D.continuousAt_prodLower hz.2 (Or.inr fun j e => by
    have h1 := hz.1.1
    have h2 := hz.1.2
    rw [e] at h1 h2
    rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl) <;>
      linarith [D.margin_pos])).continuousWithinAt
  exp_prodLog _ _ _ hz' := D.exp_prodLower hz'
  sepLog _ _ z w := 2 * LKCover.lowerLog (z - w)
  continuousOn_sepLog i j h q hq := by
    refine ((ContinuousAt.comp (g := LKCover.lowerLog) (LKCover.continuousAt_lowerLog ?_)
      (continuous_fst.sub continuous_snd).continuousAt).const_mul 2).continuousWithinAt
    rintro ⟨hre, -⟩
    simp at hre
    linarith [D.right_add_le_left h, D.margin_pos, hq.1.2, hq.2.1]
  exp_sepLog i j h z hz w hw := by
    rw [two_mul, Complex.exp_add, LKCover.exp_lowerLog (sub_ne_zero.2 ?_), sq]
    intro e
    rw [e] at hz
    linarith [D.right_add_le_left h, D.margin_pos, hz.2, hw.1]

/-- The end of the handles lies in the strips. -/
theorem handleTuple_one_mem (i : Fin n) : (D.handleTuple 1).1 i ∈ D.stripSlots.slot i := by
  show (D.handlePoint 1 i).re ∈ Ioo _ _
  have := D.margin_le_halfWidth i
  rw [halfWidth] at this
  simp [handlePoint, mid]
  constructor <;> linarith [D.margin_pos]

/-- The strips around the tine edges, as sets of points of the punctured disc. -/
def strip (i : Fin n) : Set (UnmarkedPoint D.marked) :=
  {z | (z.1 : ℂ).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i))}

/-- The strips are open. -/
theorem isOpen_strip (i : Fin n) : IsOpen (D.strip i) :=
  D.stripSlots.isOpen_slot i

/-- The strips are pairwise disjoint. -/
theorem disjoint_strip : Pairwise (Function.onFun Disjoint D.strip) :=
  D.stripSlots.disjoint_slot

/-- The point in the `i`-th strip of a configuration with one point in each. -/
def stripEntry (i : Fin n) (x : slots D.strip) : ℂ :=
  ((slotEntry D.disjoint_strip D.isOpen_strip i x).1.1 : ℂ)

/-- The sums of the branches `lowerLog` of the logarithms of the differences. -/
def stripLog (a : Fin 2) (x : slots D.strip) : ℂ :=
  ![∑ i, D.prodLower (D.stripEntry i x),
    ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (D.stripEntry i x - D.stripEntry j x)] a

/-- They are the branches of `stripSlots`. -/
theorem stripLog_eq_branch (a : Fin 2) (x : slots D.strip) :
    D.stripLog a x = D.stripSlots.toSlotData.branch a x := by
  fin_cases a <;> rfl

/-- The branches are continuous. -/
theorem continuous_stripLog (a : Fin 2) : Continuous (D.stripLog a) := by
  rw [funext (D.stripLog_eq_branch a)]
  exact (D.stripSlots.toSlotData.branch a).continuous

/-- They are logarithms. -/
theorem exp_stripLog (a : Fin 2) (x : slots D.strip) :
    Complex.exp (D.stripLog a x) = Config.funs a x.1 := by
  rw [stripLog_eq_branch]
  exact D.stripSlots.toSlotData.exp_branch a x

/-- The configuration of the middles, as one with a point in each strip. -/
def middles : slots D.strip :=
  ⟨UnorderedConfigurationSpace.mk (D.handleTuple 1), mem_image_of_mem _ D.handleTuple_one_mem⟩

/-- The constant that shifts the branch of the strips to the logarithm at `γ̃(1)`. -/
def sheetShift (a : Fin 2) : ℂ :=
  LogCover.log (D.handleEnd c) a - D.stripLog a D.middles

/-- The shifted branches are logarithms. -/
theorem exp_stripLog_add (a : Fin 2) (x : slots D.strip) :
    Complex.exp (D.stripLog a x + D.sheetShift c a) = Config.funs a x.1 := by
  rw [sheetShift, Complex.exp_add, Complex.exp_sub, LogCover.exp_log, exp_stripLog, exp_stripLog,
    proj_handleEnd]
  show _ * (Config.funs a (D.handlePath 1) / Config.funs a (D.handlePath 1)) = _
  rw [div_self (Config.funs_ne_zero _ _), mul_one]

/-- The sheet of the covering space over the strips that contains `γ̃(1)`. -/
def sheet : C(slots D.strip, D.Cover) :=
  LogCover.logSection
    (fun a => ⟨fun x => D.stripLog a x + D.sheetShift c a,
      (D.continuous_stripLog a).add continuous_const⟩)
    (D.exp_stripLog_add c)

/-- The oriented open `n`-ball `S̃` in the covering space given by the standard fork diagram,
whose tine edges are the open segments between the punctures `2i` and `2i + 1`: the lift through
`γ̃(1)` of the product of the tine edges, as a map of the open box of their coordinates.  Each
edge runs from left to right, so the map carries the orientation of the box to that of `S̃`.

See more: bigelow-homological-definition-jones p.5
Convention: an oriented ball is given by its parametrisation by an open box of `ℝ^n` with the standard orientation, the `i`-th coordinate that of the `i`-th edge, numbered from 0. -/
def standardBall : C(D.tineBox, D.Cover) :=
  (D.sheet c).comp ⟨fun t => ⟨UnorderedConfigurationSpace.mk (D.edgeTuple t),
      mem_image_of_mem _ fun i => show ((t.1 i : ℝ) : ℂ).re ∈ Ioo _ _ by simpa using t.2 i⟩,
    (continuous_mk.comp D.edgeTuple.continuous).subtype_mk _⟩

/-- A point of the sheet lies over the strips. -/
theorem proj_mem_of_mem_sheet {y : D.Cover} (hy : y ∈ range (D.sheet c)) :
    LogCover.proj y ∈ slots D.strip := by
  obtain ⟨x, rfl⟩ := hy
  exact x.2

/-- The normal coordinates of `S̃` on the sheet: the imaginary parts of the points. -/
def normalCoord : C(range (D.sheet c), Fin n → ℝ) :=
  (slotCoord D.disjoint_strip D.isOpen_strip fun i =>
      (⟨fun z : D.strip i => (z.1.1 : ℂ).im, Complex.continuous_im.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))⟩ :
        C(D.strip i, ℝ))).comp
    ⟨fun y => ⟨LogCover.proj y.1, D.proj_mem_of_mem_sheet c y.2⟩,
      Continuous.subtype_mk (LogCover.continuous_proj.comp continuous_subtype_val) _⟩

/-- The data of `stripSlots`, shifted to the sheet through `γ̃(1)`. -/
def sheetData : SlotData (Config.funs (P := D.marked) (n := n)) where
  slot := D.strip
  isOpen_slot := D.isOpen_strip
  disjoint_slot := D.disjoint_strip
  coord := D.stripSlots.toSlotData.coord
  isClosed_zero := D.stripSlots.toSlotData.isClosed_zero
  branch a := ⟨fun x => D.stripLog a x + D.sheetShift c a,
    (D.continuous_stripLog a).add continuous_const⟩
  exp_branch := D.exp_stripLog_add c

/-- The sheet is open. -/
theorem isOpen_range_sheet : IsOpen (range (D.sheet c)) :=
  (D.sheetData c).chart.isOpen_nhd

/-- The common zero set of the coordinates is closed. -/
theorem isClosed_zero_normalCoord :
    IsClosed (Subtype.val '' (D.normalCoord c ⁻¹' {0})) :=
  (D.sheetData c).chart.isClosed_zeroSet

/-- Translates of the sheet are disjoint and the translates of its zero set form a closed set, so
every compact set meets finitely many. -/
theorem translatesLocallyFinite_sheetData :
    (D.sheetData c).chart.TranslatesLocallyFinite (Multiplicative (ℤ × ℤ)) := by
  refine ZeroSetChart.translatesLocallyFinite_of_disjoint _ (fun g g' hne => ?_) ?_
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hy⟩
    have hxy : x = y := Subtype.ext (congrArg LogCover.proj hy).symm
    subst hxy
    have h : LogCover.deck (exponents g' - exponents g) ((D.sheetData c).sheet x) =
        (D.sheetData c).sheet x := by
      have h' := congrArg (LogCover.deck (-exponents g)) hy
      change LogCover.deck (-exponents g) (LogCover.deck (exponents g') _) =
        LogCover.deck (-exponents g) (LogCover.deck (exponents g) _) at h'
      rw [← LogCover.deck_add, ← LogCover.deck_add, neg_add_cancel, LogCover.deck_zero] at h'
      rwa [sub_eq_neg_add]
    have h0 := sub_eq_zero.1 (LogCover.eq_zero_of_deck_eq h)
    exact hne (Multiplicative.toAdd.injective (Prod.ext (congrFun h0 0).symm (congrFun h0 1).symm))
  · convert (UnorderedConfigurationSpace.isClosed_slots
      (D.sheetData c).isClosed_zero).preimage LogCover.continuous_proj using 1
    ext y
    simp only [mem_iUnion, mem_smul_set_iff_inv_smul_mem, SlotData.mem_zeroSet_chart]
    constructor
    · rintro ⟨g, w, hw, h0, he⟩
      have hp : LogCover.proj y = UnorderedConfigurationSpace.mk w :=
        (congrArg LogCover.proj he).symm
      exact ⟨w, fun i => ⟨⟨w.1 i, hw i⟩, h0 i, rfl⟩, hp.symm⟩
    · rintro ⟨w, hw, hp⟩
      choose z hz hzw using hw
      have hmem : ∀ i, w.1 i ∈ (D.sheetData c).slot i := fun i => hzw i ▸ (z i).2
      obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (x := (D.sheetData c).sheet
        ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hmem⟩) (y := y) hp
      refine ⟨Multiplicative.ofAdd (a 0, a 1), w, hmem, fun i => ?_, ?_⟩
      · rw [show (⟨w.1 i, hmem i⟩ : (D.sheetData c).slot i) = z i from Subtype.ext (hzw i).symm]
        exact hz i
      · rw [← ha, deck_eq_smul, inv_smul_smul]

section IntersectionClass

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E] {U : Set X}
  (f : C(U, E))

/-- The inclusion of a subset of a space. -/
def inclusion (U : Set X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The map `f` does not vanish outside its zero set. -/
theorem mapsTo_compl_zero :
    MapsTo f (inclusion U ⁻¹' (Subtype.val '' (f ⁻¹' {0})))ᶜ ({0}ᶜ : Set E) :=
  fun y hy h => hy ⟨y, h, rfl⟩

/-- Excision: the pair of the neighbourhood has the homology of the pair of the space. -/
theorem isIso_map_inclusion (hU : IsOpen U) (hZ : IsClosed (Subtype.val '' (f ⁻¹' {0}))) (k : ℕ) :
    IsIso (relativeHomology.map ℤ (inclusion U)
      (subset_univ (inclusion U ⁻¹' (Subtype.val '' (f ⁻¹' {0})))ᶜ)
      (subset_univ (Subtype.val '' (f ⁻¹' {0}))ᶜ) (mapsTo_univ _ univ) (fun _ h => h) k) :=
  ZeroSetChart.isIso_map_incl ℤ ⟨U, hU, f, hZ⟩ k

/-- The composite `H_k(X) → H_k(X, X ∖ Z) ≅ H_k(U, U ∖ Z) → H_k(E, E ∖ 0)` for an open set `U`
and the zero set `Z`, closed in `X`, of `f : U → E`: the intersection number with `Z`, whose
normal coordinates are `f`. -/
def intersectionClass (hU : IsOpen U) (hZ : IsClosed (Subtype.val '' (f ⁻¹' {0}))) (k : ℕ) :
    (singularChainComplexB ℤ X).homology k ⟶
      relativeHomology ℤ (univ : Set E) ({0}ᶜ : Set E) (subset_univ _) k :=
  haveI := isIso_map_inclusion f hU hZ k
  ZeroSetChart.toRelative ℤ (Subtype.val '' (f ⁻¹' {0}))ᶜ k ≫
    inv (relativeHomology.map ℤ (inclusion U)
      (subset_univ (inclusion U ⁻¹' (Subtype.val '' (f ⁻¹' {0})))ᶜ)
      (subset_univ (Subtype.val '' (f ⁻¹' {0}))ᶜ) (mapsTo_univ _ univ) (fun _ h => h) k) ≫
    relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ f univ)
      (mapsTo_compl_zero f) k

end IntersectionClass

/-- The coordinates about the origin of the torus `ℝ^m / ℤ^m`, inverse to a parametrisation of an
open cube by increasing functions. -/
def torusCoord (m : ℕ) :
    C(range (Manifold.FlatTorus.param (0 : Manifold.FlatTorus m)), Fin m → ℝ) :=
  ⟨(Manifold.FlatTorus.isOpenEmbedding_param (d := m) 0).isEmbedding.toHomeomorph.symm,
    (Manifold.FlatTorus.isOpenEmbedding_param (d := m) 0).isEmbedding.toHomeomorph.symm.continuous⟩

/-- The origin is closed in the torus. -/
theorem isClosed_zero_torusCoord (m : ℕ) :
    IsClosed (Subtype.val '' (torusCoord m ⁻¹' {0})) :=
  (ZeroSetChart.coordChart (Manifold.FlatTorus.param (0 : Manifold.FlatTorus m))
    (Manifold.FlatTorus.isOpenEmbedding_param 0)).isClosed_zeroSet

/-- The orientation class of `ℝ^n`, the standard torus class seen at the origin, is sent to `1`
by an isomorphism of `H_n(ℝ^n, ℝ^n ∖ 0)` with `ℤ`. -/
theorem exists_orientationFunctional (n : ℕ) :
    ∃ ε : relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ))
        (subset_univ _) n ≃ₗ[ℤ] ℤ,
      ε ((intersectionClass (torusCoord n)
        (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range
        (isClosed_zero_torusCoord n) n).hom (Manifold.FlatTorus.torusClass n)) = 1 := by
  have hx : ∀ x : Manifold.FlatTorus n, Submodule.span ℤ {(ZeroSetChart.toRelative ℤ
      ({x}ᶜ : Set (Manifold.FlatTorus n)) n).hom (Manifold.FlatTorus.torusClass n)} = ⊤ := by
    cases n with
    | zero => exact Manifold.FlatTorus.span_toRelative_torusClass_zero
    | succ m => exact Manifold.FlatTorus.span_toRelative_torusClass m
  have hμ := ZeroSetChart.span_localClass_coordChart
    (Manifold.FlatTorus.param (0 : Manifold.FlatTorus n))
    (Manifold.FlatTorus.isOpenEmbedding_param 0) n _ (hx _)
  obtain ⟨L'⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero ℤ n
  have h := congrArg (Submodule.map L'.symm.toLinearMap) hμ
  rw [Submodule.map_span, image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 L'.symm.surjective] at h
  have hu := Ideal.span_singleton_eq_top.1 h
  exact ⟨L'.symm.trans (LinearEquiv.smulOfUnit (hu.unit⁻¹ : ℤˣ)), hu.val_inv_mul⟩

/-- The linear functional on `H_n(ℝ^n, ℝ^n ∖ 0)` that takes the value `1` on the orientation class
of the standard orientation, seen as the class of the torus `ℝ^n / ℤ^n` at the origin.  For every
`n` there is exactly one such, as the group is infinite cyclic; for `n = 0` the class is that of
the point.

See more: standard textbooks
Convention: the orientation of `ℝ^n` is the one in which the standard basis is positive; the orientation of the point is positive. -/
def orientationFunctional (n : ℕ) :
    relativeHomology ℤ (univ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) (subset_univ _) n →ₗ[ℤ]
      ℤ :=
  (Classical.choose (exists_orientationFunctional n)).toLinearMap

/-- The intersection number of `g S̃` with a class: that of `S̃` with its translate by `g⁻¹`. -/
def intersectionNumber (g : Multiplicative (ℤ × ℤ)) : D.Homology →ₗ[ℤ] ℤ :=
  orientationFunctional n ∘ₗ
    (HomologicalComplex.homologyMap
        (singularChainMap ℤ (ZeroSetChart.smulMap g⁻¹ : C(D.Cover, D.Cover))) n ≫
      intersectionClass (D.normalCoord c) (D.isOpen_range_sheet c)
        (D.isClosed_zero_normalCoord c) n).hom

/-- Only finitely many translates of `S̃` meet a class. -/
theorem finite_support_intersectionNumber (y : D.Homology) :
    (Function.support fun g => D.intersectionNumber c g y).Finite :=
  (D.sheetData c).chart.finite_support_coeff ℤ (orientationFunctional n)
    (D.translatesLocallyFinite_sheetData c) y

/-- Bigelow's functional `⟨S̃, ·⟩`, the pairing with the standard ball that defines his invariant
`⟨S̃, β T̃⟩`: a class `y` of `H_n` of the covering space goes to
`∑_g (g S̃, y) g` in `ℤ[q^±1, t^±1]`, the sum over the covering transformations `g = q^a t^b`.
The intersection number of `g S̃` with `y` is that of `S̃` with the translate of `y` by `g⁻¹`, and
the latter is the image of the class in the homology relative to the complement of `S̃`, read by
excision in a neighbourhood of `S̃` whose normal coordinates are the imaginary parts of the
points.

See more: bigelow-homological-definition-jones p.5; bigelow-homological-definition-jones p.4
Convention: `⟨S̃, ·⟩` of the standard fork diagram, the closed second manifold by homology class; `q`, `t` are `(1, 0)`, `(0, 1)` in `ℤ × ℤ`; tine edges run left to right, the cover is oriented by `(x_1, …, x_n, y_1, …, y_n)`, real parts before imaginary, so signs multiply over the points. -/
def standardBallPairing :
    D.Homology →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) where
  toFun y := .ofCoeff (Finsupp.ofSupportFinite _ (D.finite_support_intersectionNumber c y))
  map_add' x y := MonoidAlgebra.ext (Finsupp.ext fun g => map_add (D.intersectionNumber c g) x y)
  map_smul' a y :=
    MonoidAlgebra.ext (Finsupp.ext fun g => (D.intersectionNumber c g).map_smul a y)

/-! ### The torus `T̃` -/

/-- The point of the `i`-th figure eight with the parameter `w = exp (2 π i θ)` on the circle. -/
def eightPoint (i : Fin n) (w : ℂ) : ℂ :=
  ⟨D.mid i + (D.halfWidth i + D.margin / 2) * w.im - D.margin / 4 * (1 - w.re),
    -(D.margin / 4) * (w.re * w.im)⟩

/-- The real parts of the figure eight stay close to the pair. -/
theorem re_eightPoint_mem (i : Fin n) (w : Circle) :
    (D.eightPoint i w).re ∈ Icc (D.point (leftIdx i) - D.margin)
      (D.point (rightIdx i) + D.margin / 2) := by
  have h := Circle.norm_coe w
  have h1 : |(w : ℂ).im| ≤ 1 := h ▸ Complex.abs_im_le_norm _
  have h2 : |(w : ℂ).re| ≤ 1 := h ▸ Complex.abs_re_le_norm _
  rw [abs_le] at h1 h2
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  simp only [eightPoint, mid, halfWidth] at *
  constructor <;> nlinarith

/-- The figure eight lies in the open disc. -/
theorem norm_eightPoint_le (i : Fin n) (w : Circle) : ‖D.eightPoint i w‖ ≤ 1 := by
  have hx := D.re_eightPoint_mem i w
  have h := Circle.norm_coe w
  have h1 : |(w : ℂ).im| ≤ 1 := h ▸ Complex.abs_im_le_norm _
  have h2 : |(w : ℂ).re| ≤ 1 := h ▸ Complex.abs_re_le_norm _
  have h3 : |(w : ℂ).re * (w : ℂ).im| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h2 (abs_nonneg _) h1
  have hl := D.two_margin_le_add_one (leftIdx i)
  have hr := D.two_margin_le_one_sub (rightIdx i)
  have hg := D.margin_pos
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : |(D.eightPoint i w).re| ≤ 1 - D.margin :=
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have e2 : |(D.eightPoint i w).im| ≤ D.margin / 4 := by
    show |-(D.margin / 4) * _| ≤ _
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < D.margin / 4)]
    exact mul_le_of_le_one_right (by linarith) h3
  linarith

/-- A point of the circle on an axis. -/
theorem circle_coe_cases (w : Circle) (h : (w : ℂ).re * (w : ℂ).im = 0) :
    ((w : ℂ) = 1 ∨ (w : ℂ) = -1) ∨ ((w : ℂ) = I ∨ (w : ℂ) = -I) := by
  have hn : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe w
  rcases mul_eq_zero.1 h with h0 | h0
  · rw [h0] at hn
    rcases mul_self_eq_one_iff.1 (by linarith : (w : ℂ).im * (w : ℂ).im = 1) with h1 | h1
    · exact Or.inr (Or.inl (Complex.ext (by simp [h0]) (by simp [h1])))
    · exact Or.inr (Or.inr (Complex.ext (by simp [h0]) (by simp [h1])))
  · rw [h0] at hn
    rcases mul_self_eq_one_iff.1 (by linarith : (w : ℂ).re * (w : ℂ).re = 1) with h1 | h1
    · exact Or.inl (Or.inl (Complex.ext (by simp [h1]) (by simp [h0])))
    · exact Or.inl (Or.inr (Complex.ext (by simp [h1]) (by simp [h0])))

/-- The figure eight misses the punctures. -/
theorem eightPoint_notMem (i : Fin n) (w : Circle) :
    D.eightPoint i w ∉ punctures D.marked := by
  rw [mem_punctures_marked]
  rintro ⟨j, hj⟩
  have him := congrArg Complex.im hj
  have hre := congrArg Complex.re hj
  simp [eightPoint] at him hre
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  have h0 : (w : ℂ).re * (w : ℂ).im = 0 := by
    rcases him with h | h | h
    · linarith
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  simp only [mid, halfWidth] at hre hh
  rcases circle_coe_cases w h0 with (e | e) | (e | e) <;> rw [e] at hre <;>
    simp at hre <;>
    rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl) <;> linarith

/-- The loop `F_i`, a figure eight around the punctures `2i` and `2i + 1`, as a map from
`ℝ / ℤ` to the punctured disc.  With `m` and `h` the middle and half width of the pair, `g` a
margin that is small against the gaps between the punctures and `φ = 2 π θ`, it is
`(m + (h + g/2) sin φ - (g/4) (1 - cos φ)) - i (g/8) sin 2φ`.  It leaves the middle `m` downwards
and to the right, goes counterclockwise round the right puncture, comes down across the edge at
`m - g/2`, goes clockwise round the left puncture and comes back down to `m`; its double point is
above the edge.

See more: bigelow-homological-definition-jones p.5
Convention: a concrete curve of the shape of the source's figure, with the parameter `0` at the end of the handle; the two crossings of the tine edge both go downwards. -/
def figureEight (i : Fin n) : C(UnitAddCircle, UnmarkedPoint D.marked) :=
  ⟨fun θ => ⟨⟨D.eightPoint i (AddCircle.toCircle θ : Circle),
      mem_closedBall_zero_iff.2 (D.norm_eightPoint_le i _)⟩, D.eightPoint_notMem i _⟩,
    Continuous.subtype_mk (Continuous.subtype_mk (by
      have hw : Continuous fun θ : UnitAddCircle => ((AddCircle.toCircle θ : Circle) : ℂ) :=
        continuous_subtype_val.comp AddCircle.continuous_toCircle
      unfold eightPoint
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop) _) _⟩

/-- The product `F_0 × ⋯ × F_{n-1}` as a map from the torus to the tuples. -/
def torusTuple : C(Manifold.FlatTorus n, Config.Tuples D.marked n) :=
  ⟨fun θ => ⟨fun i => D.figureEight i ((θ : UnitAddTorus (Fin n)) i), fun i j h => by
      have e : (D.eightPoint i (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) i) : Circle)).re =
          (D.eightPoint j (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) j) : Circle)).re :=
        congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ).re) h
      have hi := D.re_eightPoint_mem i (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) i))
      have hj := D.re_eightPoint_mem j (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) j))
      have hg := D.margin_pos
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd e (by linarith [D.right_add_le_left h', hi.2, hj.1])
      · exact h'
      · exact absurd e (by linarith [D.right_add_le_left h', hj.2, hi.1])⟩,
    continuous_tuple fun i => (D.figureEight i).continuous.comp
      ((continuous_apply i).comp (continuous_id (X := UnitAddTorus (Fin n))))⟩

/-- The excess of `prodUpper` over `prodLower`. -/
def jump (z : ℂ) : ℂ :=
  D.prodUpper z - D.prodLower z

/-- The excess at a real point that is no puncture counts the punctures to its right. -/
theorem jump_ofReal {x : ℝ} (hx : ∀ j, x ≠ D.point j) :
    D.jump x = ∑ j, if x < D.point j then 2 * Real.pi * I else 0 := by
  rw [jump, prodUpper, prodLower, ← Finset.sum_sub_distrib, marked, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  show LKCover.upperLog ((x : ℂ) - D.point j) - LKCover.lowerLog ((x : ℂ) - D.point j) = _
  rw [← Complex.ofReal_sub]
  rcases lt_or_gt_of_ne (hx j) with h | h
  · rw [if_pos h, LKCover.upperLog_eq_lowerLog_add (Or.inl (by simpa using h))]
    ring
  · rw [if_neg (by linarith), LKCover.upperLog_eq_lowerLog (Or.inl (by simpa using h))]
    ring

/-- The excesses at the four crossings of the axis add up in pairs. -/
theorem jump_eightPoint_add (i : Fin n) :
    D.jump (D.eightPoint i I) + D.jump (D.eightPoint i (-I)) =
      D.jump (D.eightPoint i 1) + D.jump (D.eightPoint i (-1)) := by
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  have key : ∀ w : ℂ, w.re * w.im = 0 →
      D.eightPoint i w = ((D.eightPoint i w).re : ℂ) := fun w hw =>
    Complex.ext rfl (by simp [eightPoint, hw])
  have hne : ∀ w : Circle, (w : ℂ).re * (w : ℂ).im = 0 →
      ∀ j, (D.eightPoint i w).re ≠ D.point j := fun w hw j e =>
    D.eightPoint_notMem i w (D.mem_punctures_marked.2 ⟨j, by rw [key _ hw, e]⟩)
  have hI : ∀ w ∈ [(1 : ℂ), -1, I, -I], ∀ j, (D.eightPoint i w).re ≠ D.point j := by
    intro w hw
    let u : Circle := ⟨w, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [Submonoid.unitSphere]⟩
    refine hne u ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp [u]
  rw [key I (by simp), key (-I) (by simp), key 1 (by simp), key (-1) (by simp),
    D.jump_ofReal (hI I (by simp)), D.jump_ofReal (hI (-I) (by simp)),
    D.jump_ofReal (hI 1 (by simp)), D.jump_ofReal (hI (-1) (by simp)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ => show _ = (if j = leftIdx i then 2 * Real.pi * I else 0) -
    (if j = rightIdx i then 2 * Real.pi * I else 0) from ?_, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  · simp
  · have h0 : leftIdx i < rightIdx i := Fin.lt_def.2 (Nat.lt_succ_self _)
    have := D.strictMono_point h0
    have eI : (D.eightPoint i I).re = D.point (rightIdx i) + D.margin / 4 := by
      simp [eightPoint, mid, halfWidth]; ring
    have eI' : (D.eightPoint i (-I)).re = D.point (leftIdx i) - 3 * D.margin / 4 := by
      simp [eightPoint, mid, halfWidth]; ring
    have e1 : (D.eightPoint i 1).re =
        (D.point (leftIdx i) + D.point (rightIdx i)) / 2 := by simp [eightPoint, mid]
    have e1' : (D.eightPoint i (-1)).re =
        (D.point (leftIdx i) + D.point (rightIdx i)) / 2 - D.margin / 2 := by
      simp [eightPoint, mid]; ring
    rw [eI, eI', e1, e1']
    simp only [halfWidth] at hh
    have out : ∀ x y : ℝ, y ≤ x → (if x < y then 2 * (Real.pi : ℂ) * I else 0) = 0 :=
      fun x y h => if_neg (not_lt.2 h)
    have into : ∀ x y : ℝ, x < y → (if x < y then 2 * (Real.pi : ℂ) * I else 0) =
        2 * (Real.pi : ℂ) * I :=
      fun x y h => if_pos h
    rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl)
    · have hl : j ≠ leftIdx i := fun e => by rw [e] at h; linarith
      have hr : j ≠ rightIdx i := fun e => by rw [e] at h; linarith
      rw [out _ _ (by linarith), out _ _ (by linarith), out _ _ (by linarith),
        out _ _ (by linarith), if_neg hl, if_neg hr]
      ring
    · rw [out _ _ (by linarith), into _ _ (by linarith), out _ _ (by linarith),
        out _ _ (by linarith), if_pos rfl, if_neg h0.ne]
      ring
    · have hl : j ≠ leftIdx i := fun e => by rw [e] at h; linarith
      have hr : j ≠ rightIdx i := fun e => by rw [e] at h; linarith
      rw [into _ _ (by linarith), into _ _ (by linarith), into _ _ (by linarith),
        into _ _ (by linarith), if_neg hl, if_neg hr]
      ring
    · rw [out _ _ (by linarith), into _ _ (by linarith), into _ _ (by linarith),
        into _ _ (by linarith), if_neg h0.ne', if_pos rfl]
      ring

/-- The product of the differences from the punctures has a continuous logarithm around a
figure eight: its winding number about all the punctures is zero. -/
theorem exists_log_eightPoint (i : Fin n) :
    ∃ L : Circle → ℂ, Continuous L ∧
      ∀ w : Circle, Complex.exp (L w) = ∏ p ∈ D.marked, (D.eightPoint i w - (p : ℂ)) := by
  classical
  let lo : Circle → ℂ := fun w => D.prodLower (D.eightPoint i w)
  let up : Circle → ℂ := fun w => D.prodUpper (D.eightPoint i w)
  let J : ℂ → ℂ := fun z => D.jump (D.eightPoint i z)
  let K₂ := J (-1) - J I
  let L : Circle → ℂ := fun w =>
    if 0 ≤ (w : ℂ).im then (if 0 ≤ (w : ℂ).re then lo w else up w - J I)
    else if 0 ≤ (w : ℂ).re then up w - J 1 else lo w + K₂
  have hJ : ∀ z, J z = D.jump (D.eightPoint i z) := fun _ => rfl
  have hsum : J I + J (-I) = J 1 + J (-1) := D.jump_eightPoint_add i
  have hup : ∀ (w : Circle) (z : ℂ), (w : ℂ) = z → up w = lo w + J z := by
    rintro w z rfl
    simp [up, lo, J, jump]
  have hI1 : ∀ w : Circle, (w : ℂ).re = 0 → 0 ≤ (w : ℂ).im → (w : ℂ) = I := by
    intro w h h'
    rcases circle_coe_cases w (by rw [h, zero_mul]) with (e | e) | (e | e)
    · rw [e] at h; simp at h
    · rw [e] at h; simp at h
    · exact e
    · rw [e] at h'; norm_num at h'
  have hI2 : ∀ w : Circle, (w : ℂ).re = 0 → (w : ℂ).im ≤ 0 → (w : ℂ) = -I := by
    intro w h h'
    rcases circle_coe_cases w (by rw [h, zero_mul]) with (e | e) | (e | e)
    · rw [e] at h; simp at h
    · rw [e] at h; simp at h
    · rw [e] at h'; norm_num at h'
    · exact e
  have h11 : ∀ w : Circle, (w : ℂ).im = 0 → 0 ≤ (w : ℂ).re → (w : ℂ) = 1 := by
    intro w h h'
    rcases circle_coe_cases w (by rw [h, mul_zero]) with (e | e) | (e | e)
    · exact e
    · rw [e] at h'; norm_num at h'
    · rw [e] at h; simp at h
    · rw [e] at h; simp at h
  have h12 : ∀ w : Circle, (w : ℂ).im = 0 → (w : ℂ).re ≤ 0 → (w : ℂ) = -1 := by
    intro w h h'
    rcases circle_coe_cases w (by rw [h, mul_zero]) with (e | e) | (e | e)
    · rw [e] at h'; norm_num at h'
    · exact e
    · rw [e] at h; simp at h
    · rw [e] at h; simp at h
  have hre : Continuous fun w : Circle => (w : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have height : Continuous fun w : Circle => D.eightPoint i w := by
    unfold eightPoint
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hlo : ∀ w : Circle, 0 ≤ (w : ℂ).re * (w : ℂ).im → ContinuousAt lo w := fun w hw =>
    (D.continuousAt_prodLower (D.eightPoint_notMem i w) (Or.inl (by
      show -(D.margin / 4) * _ ≤ 0
      nlinarith [D.margin_pos]))).comp (f := fun w : Circle => D.eightPoint i w) height.continuousAt
  have hupc : ∀ w : Circle, (w : ℂ).re * (w : ℂ).im ≤ 0 → ContinuousAt up w := fun w hw =>
    (D.continuousAt_prodUpper (D.eightPoint_notMem i w) (by
      show 0 ≤ -(D.margin / 4) * _
      nlinarith [D.margin_pos])).comp (f := fun w : Circle => D.eightPoint i w) height.continuousAt
  have hup0 : Continuous L := by
    refine continuous_if_le continuous_const him ?_ ?_ ?_
    · refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
      · have h0 : (0 : ℝ) = (w : ℂ).re := frontier_le_subset_eq continuous_const hre hw.2
        rw [hup w I (hI1 w h0.symm hw.1)]
        ring
      · rintro w ⟨h1, h2⟩
        rw [(isClosed_le continuous_const hre).closure_eq] at h2
        exact (hlo w (mul_nonneg h2 h1)).continuousWithinAt
      · rintro w ⟨h1, h2⟩
        have h2' : (w : ℂ).re ≤ 0 := by
          have := closure_lt_subset_le hre continuous_const (by simpa only [not_le] using h2)
          exact this
        exact ((hupc w (mul_nonpos_of_nonpos_of_nonneg h2' h1)).sub
          continuousAt_const).continuousWithinAt
    · refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
      · have h0 : (0 : ℝ) = (w : ℂ).re := frontier_le_subset_eq continuous_const hre hw.2
        rw [hup w (-I) (hI2 w h0.symm hw.1)]
        linear_combination hsum
      · rintro w ⟨h1, h2⟩
        rw [(isClosed_le continuous_const hre).closure_eq] at h2
        exact ((hupc w (mul_nonpos_of_nonneg_of_nonpos h2 h1)).sub
          continuousAt_const).continuousWithinAt
      · rintro w ⟨h1, h2⟩
        have h2' : (w : ℂ).re ≤ 0 := by
          have := closure_lt_subset_le hre continuous_const (by simpa only [not_le] using h2)
          exact this
        exact ((hlo w (mul_nonneg_of_nonpos_of_nonpos h2' h1)).add
          continuousAt_const).continuousWithinAt
    · intro w h
      by_cases h' : 0 ≤ (w : ℂ).re
      · simp only [if_pos h']
        rw [hup w 1 (h11 w h.symm h')]
        ring
      · simp only [if_neg h']
        rw [hup w (-1) (h12 w h.symm (le_of_lt (not_le.1 h')))]
        ring
  have hexp : ∀ z : ℂ, ∀ hz : z ∈ Submonoid.unitSphere ℂ, z.re * z.im = 0 →
      Complex.exp (J z) = 1 := fun z hz _ => by
    rw [hJ, jump, Complex.exp_sub, D.exp_prodUpper (D.eightPoint_notMem i ⟨z, hz⟩),
      D.exp_prodLower (D.eightPoint_notMem i ⟨z, hz⟩)]
    exact div_self (Finset.prod_ne_zero_iff.2 fun p hp =>
      sub_ne_zero.2 fun h => D.eightPoint_notMem i ⟨z, hz⟩ ⟨p, hp, h.symm⟩)
  have eI := hexp I (by simp [Submonoid.unitSphere]) (by simp)
  have e1 := hexp 1 (by simp [Submonoid.unitSphere]) (by simp)
  have e2 := hexp (-1) (by simp [Submonoid.unitSphere]) (by simp)
  refine ⟨L, hup0, fun w => ?_⟩
  have elo : Complex.exp (lo w) = _ := D.exp_prodLower (D.eightPoint_notMem i w)
  have eup : Complex.exp (up w) = _ := D.exp_prodUpper (D.eightPoint_notMem i w)
  simp only [L]
  split_ifs
  · exact elo
  · rw [Complex.exp_sub, eup, eI, div_one]
  · rw [Complex.exp_sub, eup, e1, div_one]
  · rw [Complex.exp_add, Complex.exp_sub, elo, e2, eI, div_one, mul_one]

/-- The product of the figure eights starts at the end of the handles. -/
theorem torusTuple_zero :
    UnorderedConfigurationSpace.mk (D.torusTuple 0) = D.handlePath 1 := by
  refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i => ?_))
  refine Subtype.ext (Subtype.ext ?_)
  show D.eightPoint i ((AddCircle.toCircle (0 : UnitAddCircle) : Circle) : ℂ) = D.handlePoint 1 i
  rw [AddCircle.toCircle_zero]
  simp [eightPoint, handlePoint, Complex.ext_iff]

/-- The torus of figure eights lifts to the covering space, through any point over its origin. -/
theorem exists_torusLift :
    ∃ T : C(Manifold.FlatTorus n, D.Cover),
      (∀ θ, LogCover.proj (T θ) = UnorderedConfigurationSpace.mk (D.torusTuple θ)) ∧
        T 0 = D.handleEnd c := by
  choose L hLc hLe using D.exists_log_eightPoint
  let pt : Manifold.FlatTorus n → Fin n → ℂ := fun θ i => Config.point (D.torusTuple θ) i
  have hpt : ∀ i, Continuous fun θ => pt θ i := fun i =>
    (Config.continuous_point i).comp D.torusTuple.continuous
  let A : Manifold.FlatTorus n → ℂ := fun θ =>
    ∑ i, L i (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) i))
  let B : Manifold.FlatTorus n → ℂ := fun θ =>
    ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (pt θ i - pt θ j)
  have hneg : ∀ θ, ∀ i j : Fin n, i < j → (pt θ i - pt θ j).re < 0 := fun θ i j h => by
    have hi := (D.re_eightPoint_mem i (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) i))).2
    have hj := (D.re_eightPoint_mem j (AddCircle.toCircle ((θ : UnitAddTorus (Fin n)) j))).1
    show (D.eightPoint i _ - D.eightPoint j _).re < 0
    rw [Complex.sub_re]
    linarith [D.right_add_le_left h, D.margin_pos]
  have hA : Continuous A := continuous_finsetSum _ fun i _ => (hLc i).comp
    (AddCircle.continuous_toCircle.comp
      ((continuous_apply i).comp (continuous_id (X := UnitAddTorus (Fin n)))))
  have hB : Continuous B := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
    continuous_const.mul (continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := LKCover.lowerLog)
        (LKCover.continuousAt_lowerLog fun h => (hneg θ i j (Finset.mem_Ioi.1 hj)).ne h.1)
        ((hpt i).sub (hpt j)).continuousAt)
  have hexpA : ∀ θ, Complex.exp (A θ) =
      Config.funs 0 (UnorderedConfigurationSpace.mk (D.torusTuple θ)) := fun θ => by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => hLe i _
  have hexpB : ∀ θ, Complex.exp (B θ) =
      Config.funs 1 (UnorderedConfigurationSpace.mk (D.torusTuple θ)) := fun θ => by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have h := hneg θ i j (Finset.mem_Ioi.1 hj)
    rw [two_mul, Complex.exp_add, LKCover.exp_lowerLog (fun e => by rw [e] at h; simp at h), sq]
    rfl
  let k : Fin 2 → ℂ := fun a => LogCover.log (D.handleEnd c) a - ![A 0, B 0] a
  have hexp : ∀ θ a, Complex.exp (![A θ, B θ] a + k a) =
      Config.funs a (UnorderedConfigurationSpace.mk (D.torusTuple θ)) := fun θ a => by
    have h : ∀ θ a, Complex.exp (![A θ, B θ] a) =
        Config.funs a (UnorderedConfigurationSpace.mk (D.torusTuple θ)) := fun θ a => by
      fin_cases a
      · exact hexpA θ
      · exact hexpB θ
    rw [Complex.exp_add, Complex.exp_sub, h, h, LogCover.exp_log, proj_handleEnd, torusTuple_zero,
      div_self (Config.funs_ne_zero _ _), mul_one]
  refine ⟨⟨fun θ => ⟨(UnorderedConfigurationSpace.mk (D.torusTuple θ),
      fun a => ![A θ, B θ] a + k a), hexp θ⟩, ?_⟩, fun θ => rfl, ?_⟩
  · refine LogCover.continuous_of_components (continuous_mk.comp D.torusTuple.continuous)
      fun a => ?_
    fin_cases a
    · exact hA.add continuous_const
    · exact hB.add continuous_const
  · refine LogCover.ext (D.torusTuple_zero.trans (D.proj_handleEnd c).symm) fun a => ?_
    show ![A 0, B 0] a + k a = _
    simp [k]

/-- The torus `T̃`: the lift to the covering space of the product `F_0 × ⋯ × F_{n-1}` of the
figure eights that sends the origin to `γ̃(1)`.

See more: bigelow-homological-definition-jones p.5 -/
def torusLift : C(Manifold.FlatTorus n, D.Cover) :=
  Classical.choose (D.exists_torusLift c)

/-- The class of `T̃` in `H_n` of the covering space: the image under `torusLift` of the
fundamental class of the torus `ℝ^n / ℤ^n` with its standard orientation.

See more: bigelow-homological-definition-jones p.5
Convention: the fundamental class is that of the unit cube cut into simplices. -/
def torusClass : D.Homology :=
  (HomologicalComplex.homologyMap (singularChainMap ℤ (D.torusLift c)) n).hom
    (Manifold.FlatTorus.torusClass n)

/-- The monomial `x^(4 a) (-x^(-4))^b` as a homomorphism in `q^a t^b`. -/
def substituteMonomial : Multiplicative (ℤ × ℤ) →* LaurentPolynomial ℤ where
  toFun g := LaurentPolynomial.C (((-1 : ℤˣ) ^ (Multiplicative.toAdd g).2 : ℤˣ) : ℤ) *
    LaurentPolynomial.T (4 * ((Multiplicative.toAdd g).1 - (Multiplicative.toAdd g).2))
  map_one' := by simp
  map_mul' g h := by
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul, map_mul,
      mul_mul_mul_comm, ← LaurentPolynomial.T_add]
    ring_nf

/-- The substitution `t = -q⁻¹`, with the values in the Laurent polynomials in the variable
`x = q^(1/4)`: the ring homomorphism with `q ↦ x^4` and `t ↦ -x^(-4)`.

See more: bigelow-homological-definition-jones p.5
Convention: the variable `T` of the target stands for `q^(1/4)`, the powers of which occur in the scalar in front of the pairing. -/
def substitute : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →ₐ[ℤ] LaurentPolynomial ℤ :=
  MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) (Multiplicative (ℤ × ℤ)) substituteMonomial

end PlatDisc

end Braid

end
