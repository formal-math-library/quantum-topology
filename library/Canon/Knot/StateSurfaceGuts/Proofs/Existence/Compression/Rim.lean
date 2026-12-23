/-
The rim of a disc read by the two halves that a bigon leaves.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The rim seen from a bigon

For edges `j` and `j'` of a disc the angle of a point of the plane gives a point of the rim: the
upper half plane runs from the middle of `j` anticlockwise to that of `j'`, the lower half on to
`j`, both at constant speed.  Then the edges are the sectors `0 ≤ cos (2 d φ)`.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.bigonRim`: the point of the rim at the angle of a point.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m) {i : Fin m}
  (j j' : Fin (D.sides i))

/-- The angle on the rim of a point of the plane. -/
def bigonSplitAngle (w : ℂ) : ℝ :=
  π * (2 * (j : ℕ) + 1 / 2) / D.sides i +
    2 * (if 0 ≤ w.im then (edgeSteps j j' : ℝ) else edgeSteps j' j) * w.arg / D.sides i

/-- The point of the rim at the angle of a point of the plane. -/
def bigonRim (w : ℂ) : closedBall (0 : ℂ) 1 :=
  rimPoint (bigonSplitAngle D j j' w)

variable {D j j'}

/-- The steps from one edge to another and back add up to the number of edges. -/
theorem edgeSteps_add {k : ℕ} {j j' : Fin k} (h : j ≠ j') :
    edgeSteps j j' + edgeSteps j' j = k ∧ 0 < edgeSteps j j' ∧
      ((j : ℕ) + edgeSteps j j') % k = j' := by
  have hj := j.isLt
  have hj' := j'.isLt
  have hne : (j : ℕ) ≠ j' := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have e1 : edgeSteps j j' = (j' : ℕ) - j := by
      rw [edgeSteps, show k + (j' : ℕ) - j = ((j' : ℕ) - j) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have e2 : edgeSteps j' j = k + (j : ℕ) - j' := Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by omega, ?_⟩
    rw [e1, show (j : ℕ) + ((j' : ℕ) - j) = j' by omega, Nat.mod_eq_of_lt hj']
  · have e1 : edgeSteps j j' = k + (j' : ℕ) - j := Nat.mod_eq_of_lt (by omega)
    have e2 : edgeSteps j' j = (j : ℕ) - j' := by
      rw [edgeSteps, show k + (j : ℕ) - j' = ((j : ℕ) - j') + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    rw [e1, show (j : ℕ) + (k + (j' : ℕ) - j) = (j' : ℕ) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj']

/-- A point of the rim is unchanged by whole turns. -/
theorem rimPoint_eq_rimPoint_iff {a b : ℝ} :
    rimPoint a = rimPoint b ↔ ∃ n : ℤ, a = b + n * (2 * π) := by
  rw [← Circle.exp_eq_exp]
  exact ⟨fun h => Subtype.ext (congrArg Subtype.val h :), fun h => by simp [rimPoint, h]⟩

/-- The norm of a point of the rim. -/
theorem norm_rimPoint (a : ℝ) : ‖(rimPoint a : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The rim point of a point and of its positive multiples agree. -/
theorem bigonRim_ofReal_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    bigonRim D j j' (c * w) = bigonRim D j j' w := by
  simp [bigonRim, bigonSplitAngle, Complex.arg_real_mul _ hc, mul_nonneg_iff_of_pos_left hc]

/-- At `1` the rim point is the middle of the first edge. -/
theorem bigonRim_one : bigonRim D j j' 1 = D.edgePoint i j := by
  simp [bigonRim, bigonSplitAngle, rimPoint, edgePoint]

/-- The rim point of the angle `φ` above the axis. -/
theorem bigonRim_exp {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) :
    bigonRim D j j' (Complex.exp (φ * Complex.I)) =
      rimPoint (π * (2 * (j : ℕ) + 1 / 2) / D.sides i + 2 * edgeSteps j j' * φ / D.sides i) := by
  have him : 0 ≤ (Complex.exp (φ * Complex.I)).im := by
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  simp only [bigonRim, bigonSplitAngle, if_pos him]
  rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], h1⟩]

/-- The height of the power of a rim point in terms of the angle. -/
theorem im_bigonRim_pow (w : ℂ) :
    ((bigonRim D j j' w : ℂ) ^ D.sides i).im =
      Real.cos (2 * (if 0 ≤ w.im then (edgeSteps j j' : ℝ) else edgeSteps j' j) * w.arg) := by
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  simp only [bigonRim, rimPoint]
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, bigonSplitAngle, mul_add, mul_div_cancel₀ _ hk,
    mul_div_cancel₀ _ hk]
  rw [show π * (2 * (j : ℕ) + 1 / 2) + 2 * (if 0 ≤ w.im then (edgeSteps j j' : ℝ)
      else edgeSteps j' j) * w.arg = (2 * (if 0 ≤ w.im then (edgeSteps j j' : ℝ)
      else edgeSteps j' j) * w.arg + π / 2) + ((j : ℕ) : ℝ) * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]

variable (hne : j ≠ j')
include hne

/-- The angle stays within one turn. -/
theorem bigonSplitAngle_mem (w : ℂ) :
    bigonSplitAngle D j j' w ∈ Ioc (π * (2 * (j : ℕ) + 1 / 2) / D.sides i -
        2 * π * edgeSteps j' j / D.sides i)
      (π * (2 * (j : ℕ) + 1 / 2) / D.sides i + 2 * π * edgeSteps j j' / D.sides i) := by
  obtain ⟨-, hd, -⟩ := edgeSteps_add hne
  obtain ⟨-, hd', -⟩ := edgeSteps_add hne.symm
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  have hdr : (0 : ℝ) < edgeSteps j j' := Nat.cast_pos.2 hd
  have hdr' : (0 : ℝ) < edgeSteps j' j := Nat.cast_pos.2 hd'
  simp only [bigonSplitAngle, mem_Ioc, sub_eq_add_neg, add_lt_add_iff_left, add_le_add_iff_left,
    ← neg_div]
  constructor
  · rw [div_lt_div_iff_of_pos_right hk]
    split_ifs with h
    · nlinarith [Complex.arg_nonneg_iff.2 h, Real.pi_pos]
    · nlinarith
  · rw [div_le_div_iff_of_pos_right hk]
    split_ifs with h
    · nlinarith
    · nlinarith [Complex.arg_neg_iff.2 (not_le.1 h), Real.pi_pos]

/-- Different directions have different rim points. -/
theorem eq_arg_of_bigonRim_eq {v w : ℂ} (h : bigonRim D j j' v = bigonRim D j j' w) :
    v.arg = w.arg := by
  obtain ⟨hsum, hd, -⟩ := edgeSteps_add hne
  obtain ⟨-, hd', -⟩ := edgeSteps_add hne.symm
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  obtain ⟨n, hn⟩ := rimPoint_eq_rimPoint_iff.1 h
  obtain ⟨a1, a2⟩ := bigonSplitAngle_mem hne v
  obtain ⟨b1, b2⟩ := bigonSplitAngle_mem hne w
  have hlen : 2 * π * edgeSteps j j' / D.sides i + 2 * π * edgeSteps j' j / D.sides i = 2 * π := by
    rw [← add_div, ← mul_add, ← Nat.cast_add, hsum]
    field_simp
  have hn0 : n = 0 := by
    have h1 : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    exact h1
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  simp only [bigonSplitAngle, add_right_inj, div_left_inj' hk.ne'] at hn
  have hdr : (0 : ℝ) < edgeSteps j j' := Nat.cast_pos.2 hd
  have hdr' : (0 : ℝ) < edgeSteps j' j := Nat.cast_pos.2 hd'
  split_ifs at hn with hv hw hw
  · exact mul_left_cancel₀ (by positivity) hn
  · nlinarith [Complex.arg_nonneg_iff.2 hv, Complex.arg_neg_iff.2 (not_le.1 hw)]
  · nlinarith [Complex.arg_neg_iff.2 (not_le.1 hv), Complex.arg_nonneg_iff.2 hw]
  · exact mul_left_cancel₀ (by positivity) hn

/-- At `-1` the rim point is the middle of the second edge. -/
theorem bigonRim_neg_one : bigonRim D j j' (-1) = D.edgePoint i j' := by
  obtain ⟨-, -, hj'⟩ := edgeSteps_add hne
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  have h := Nat.div_add_mod ((j : ℕ) + edgeSteps j j') (D.sides i)
  rw [hj'] at h
  simp only [bigonRim, bigonSplitAngle, Complex.neg_im, Complex.one_im, neg_zero, le_refl, if_true,
    Complex.arg_neg_one]
  have e : rimPoint (π * (2 * (j : ℕ) + 1 / 2) / D.sides i +
      2 * edgeSteps j j' * π / D.sides i) = rimPoint (π * (2 * (j' : ℕ) + 1 / 2) / D.sides i) := by
    rw [rimPoint_eq_rimPoint_iff]
    refine ⟨(((j : ℕ) + edgeSteps j j') / D.sides i : ℕ), ?_⟩
    have h' : (D.sides i : ℝ) * ((((j : ℕ) + edgeSteps j j') / D.sides i : ℕ) : ℝ) + (j' : ℕ) =
        (j : ℕ) + edgeSteps j j' := by exact_mod_cast h
    rw [Int.cast_natCast]
    field_simp
    linarith
  exact e

/-- Turning the plane by half a turn exchanges the two edges. -/
theorem bigonRim_neg {w : ℂ} (hw : w ≠ 0) :
    bigonRim D j j' (-w) = bigonRim D j' j w := by
  obtain ⟨hsum, -, hj'⟩ := edgeSteps_add hne
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  set q := ((j : ℕ) + edgeSteps j j') / D.sides i
  have h := Nat.div_add_mod ((j : ℕ) + edgeSteps j j') (D.sides i)
  rw [hj'] at h
  have h' : (D.sides i : ℝ) * (q : ℝ) + (j' : ℕ) = (j : ℕ) + edgeSteps j j' := by exact_mod_cast h
  have hs : (edgeSteps j j' : ℝ) + edgeSteps j' j = D.sides i := by exact_mod_cast hsum
  rw [bigonRim, bigonRim, rimPoint_eq_rimPoint_iff]
  rcases lt_trichotomy w.im 0 with him | him | him
  · refine ⟨q, ?_⟩
    rw [bigonSplitAngle, bigonSplitAngle, if_pos (by simp [him.le]), if_neg him.not_ge,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him, Int.cast_natCast]
    field_simp
    linear_combination (-4) * π * h'
  · have hre : w.re ≠ 0 := fun e => hw (Complex.ext (by simp [e]) (by simp [him]))
    rcases hre.lt_or_gt with hre | hre
    · refine ⟨(q : ℤ) - 1, ?_⟩
      have hw' : w.arg = π := Complex.arg_eq_pi_iff.2 ⟨hre, him⟩
      have hnw : (-w).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hre.le], by simp [him]⟩
      rw [bigonSplitAngle, bigonSplitAngle, if_pos (by simp [him]), if_pos (by simp [him]), hw', hnw,
        Int.cast_sub, Int.cast_natCast, Int.cast_one]
      field_simp
      linear_combination (-4) * π * h' - 4 * π * hs
    · refine ⟨q, ?_⟩
      have hw' : w.arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩
      have hnw : (-w).arg = π :=
        Complex.arg_eq_pi_iff.2 ⟨by simp [hre], by simp [him]⟩
      rw [bigonSplitAngle, bigonSplitAngle, if_pos (by simp [him]), if_pos (by simp [him]), hw', hnw,
        Int.cast_natCast]
      field_simp
      linear_combination (-4) * π * h'
  · refine ⟨(q : ℤ) - 1, ?_⟩
    rw [bigonSplitAngle, bigonSplitAngle, if_neg (by simp [him]), if_pos him.le,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    field_simp
    linear_combination (-4) * π * h' - 4 * π * hs

/-- Every point of the rim is the rim point of a direction. -/
theorem exists_bigonRim_eq {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ bigonRim D j j' w = z := by
  obtain ⟨hsum, hd, -⟩ := edgeSteps_add hne
  obtain ⟨-, hd', -⟩ := edgeSteps_add hne.symm
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hdr : (0 : ℝ) < edgeSteps j j' := Nat.cast_pos.2 hd
  have hdr' : (0 : ℝ) < edgeSteps j' j := Nat.cast_pos.2 hd'
  set θ := π * (2 * (j : ℕ) + 1 / 2) / D.sides i with hθ
  set a := θ - 2 * π * edgeSteps j' j / D.sides i with ha
  set t := toIocMod Real.two_pi_pos a (z : ℂ).arg
  have hzt : rimPoint t = z := by
    refine Subtype.ext ?_
    have e : rimPoint t = rimPoint (z : ℂ).arg :=
      rimPoint_eq_rimPoint_iff.2 ⟨-toIocDiv Real.two_pi_pos a (z : ℂ).arg, by
        show toIocMod _ _ _ = _
        rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
        push_cast
        ring⟩
    rw [e]
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hz, Complex.ofReal_one, one_mul] at this
    simpa [rimPoint, Circle.coe_exp] using this
  obtain ⟨t1, t2⟩ : t ∈ Ioc a (a + 2 * π) := toIocMod_mem_Ioc _ _ _
  have hhi : a + 2 * π = θ + 2 * π * edgeSteps j j' / D.sides i := by
    have hs : (edgeSteps j j' : ℝ) + edgeSteps j' j = D.sides i := by exact_mod_cast hsum
    rw [ha]
    field_simp
    linear_combination (-2) * π * hs
  rcases le_or_gt θ t with h | h
  · have h0 : 0 ≤ (t - θ) * D.sides i / (2 * edgeSteps j j') := by
      exact div_nonneg (mul_nonneg (by linarith) hk.le) (by linarith)
    have h1 : (t - θ) * D.sides i / (2 * edgeSteps j j') ≤ π := by
      rw [div_le_iff₀ (by linarith)]
      have : (t - θ) ≤ 2 * π * edgeSteps j j' / D.sides i := by linarith
      rw [le_div_iff₀ hk] at this
      linarith
    refine ⟨_, Complex.norm_exp_ofReal_mul_I _, (bigonRim_exp h0 h1).trans ?_⟩
    rw [← hθ, ← hzt]
    congr 1
    field_simp
    ring
  · set φ := (t - θ) * D.sides i / (2 * edgeSteps j' j) with hφ
    have h0 : φ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hk) (by linarith)
    have h1 : -π < φ := by
      rw [hφ, lt_div_iff₀ (by linarith)]
      have : -(2 * π * edgeSteps j' j / D.sides i) < t - θ := by linarith
      rw [← neg_div, div_lt_iff₀ hk] at this
      linarith
    refine ⟨_, Complex.norm_exp_ofReal_mul_I φ, ?_⟩
    have him : ¬0 ≤ (Complex.exp (φ * Complex.I)).im := by
      rw [Complex.exp_ofReal_mul_I_im, not_le]
      exact Real.sin_neg_of_neg_of_neg_pi_lt h0 h1
    simp only [bigonRim, bigonSplitAngle, if_neg him]
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨h1, by linarith [Real.pi_pos]⟩, ← hθ,
      ← hzt]
    congr 1
    rw [hφ]
    field_simp
    ring

/-- The rim point depends continuously on a point other than the origin. -/
theorem continuousOn_bigonRim : ContinuousOn (bigonRim D j j') {0}ᶜ := by
  have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  obtain ⟨hsum, -, -⟩ := edgeSteps_add hne
  set θ := π * (2 * (j : ℕ) + 1 / 2) / D.sides i with hθ
  let A : ℂ → ℝ := fun w => Real.arccos (w.re / ‖w‖)
  have habs : ∀ w : ℂ, w ≠ 0 → A w = |w.arg| := fun w hw => by
    simp only [A]
    rw [← Complex.cos_arg hw, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _)
      (Complex.abs_arg_le_pi w)]
  have hA : ContinuousOn A {0}ᶜ := Real.continuous_arccos.comp_continuousOn
    (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn fun w hw =>
      norm_ne_zero_iff.2 hw)
  have hsplit : ({0}ᶜ : Set ℂ) = ({0}ᶜ ∩ {w | 0 ≤ w.im}) ∪ ({0}ᶜ ∩ {w | w.im ≤ 0}) := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun h => (le_total 0 w.im).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
  have key : ∀ (e : ℝ) (s : Set ℂ), s ⊆ {0}ᶜ →
      ContinuousOn (fun w => rimPoint (θ + e * A w)) s := fun e s hs =>
    continuous_rimPoint.comp_continuousOn (continuousOn_const.add
      (continuousOn_const.mul (hA.mono hs)))
  intro w hw
  have h1 : EqOn (bigonRim D j j') (fun w => rimPoint (θ + 2 * edgeSteps j j' / D.sides i * A w))
      ({0}ᶜ ∩ {w | 0 ≤ w.im}) := fun v hv => by
    simp only [bigonRim, bigonSplitAngle, if_pos (mem_ofPred.1 hv.2), habs v hv.1,
      abs_of_nonneg (Complex.arg_nonneg_iff.2 hv.2)]
    congr 1
    rw [← hθ]
    ring
  have h2 : EqOn (bigonRim D j j')
      (fun w => rimPoint (θ + (-2) * edgeSteps j' j / D.sides i * A w))
      ({0}ᶜ ∩ {w | w.im ≤ 0}) := fun v hv => by
    rcases (mem_ofPred.1 hv.2).lt_or_eq with him | him
    · simp only [bigonRim, bigonSplitAngle, if_neg him.not_ge, habs v hv.1,
        abs_of_neg (Complex.arg_neg_iff.2 him)]
      congr 1
      rw [← hθ]
      ring
    · have hs : (edgeSteps j j' : ℝ) + edgeSteps j' j = D.sides i := by exact_mod_cast hsum
      simp only [bigonRim, bigonSplitAngle, if_pos him.ge, habs v hv.1,
        abs_of_nonneg (Complex.arg_nonneg_iff.2 him.ge), ← hθ]
      rcases lt_or_gt_of_ne (show v.re ≠ 0 from fun e => hv.1 (Complex.ext e him)) with hre | hre
      · rw [Complex.arg_eq_pi_iff.2 ⟨hre, him⟩, rimPoint_eq_rimPoint_iff]
        refine ⟨1, ?_⟩
        rw [Int.cast_one]
        field_simp
        linear_combination 2 * π * hs
      · simp [Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩]
  have hu := ContinuousOn.congr (key _ _ inter_subset_left) h1
  have hl := ContinuousOn.congr (key _ _ inter_subset_left) h2
  have c1 : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
  have c2 : IsClosed {w : ℂ | w.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  rw [hsplit]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases h : w ∈ {w : ℂ | 0 ≤ w.im}
    · exact hu w ⟨hw, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc => h (c1.closure_subset
        (closure_mono inter_subset_right hc))
  · by_cases h : w ∈ {w : ℂ | w.im ≤ 0}
    · exact hl w ⟨hw, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc => h (c2.closure_subset
        (closure_mono inter_subset_right hc))

end SkeinStructure.Guts.DiscSystem

end
