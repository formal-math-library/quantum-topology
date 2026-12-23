/-
The swept surface without the middles of its turned strips is simply connected.
-/
import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Spanning
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Real.Sign

/-!
# The disc part of the swept surface

The standard surface shrinks towards its spine, the points whose squared coordinates are the
least that the profile allows: this moves the squares affinely, so it keeps the equation and the
rim inequality.  The spine consists of a right and a left branch that meet at the saddles.  Without
the middles of the left branch it slides onto the right branch, an interval.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.isSimplyConnected_discPart`.
-/

open scoped ContDiff Topology unitInterval
open Set Filter Real

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ}

/-! ### The spine -/

/-- The least square of the first coordinate at a height. -/
def spineX (n : ℕ) (u : ℝ) : ℝ := 2 * max (pattern n u) 0 / (1 + |pattern n u|)

/-- The least square of the second coordinate at a height. -/
def spineY (n : ℕ) (u : ℝ) : ℝ := 2 * max (-pattern n u) 0 / (1 + |pattern n u|)

theorem continuous_spineX (n : ℕ) : Continuous (spineX n) := by
  have h := (contDiff_pattern n).continuous
  exact (continuous_const.mul (h.max continuous_const)).div (continuous_const.add h.abs)
    fun u => by positivity

theorem continuous_spineY (n : ℕ) : Continuous (spineY n) := by
  have h := (contDiff_pattern n).continuous
  exact (continuous_const.mul (h.neg.max continuous_const)).div (continuous_const.add h.abs)
    fun u => by positivity

theorem spineX_nonneg (u : ℝ) : 0 ≤ spineX n u :=
  div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity)

theorem spineY_nonneg (u : ℝ) : 0 ≤ spineY n u :=
  div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity)

theorem spineX_add_spineY (u : ℝ) :
    spineX n u + spineY n u = 2 * |pattern n u| / (1 + |pattern n u|) := by
  rw [spineX, spineY, ← add_div, ← mul_add]
  congr 2
  rcases le_total 0 (pattern n u) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h, zero_add]

theorem spineX_add_spineY_le_one (u : ℝ) : spineX n u + spineY n u ≤ 1 := by
  rw [spineX_add_spineY, div_le_one (by positivity)]
  linarith [abs_pattern_le_one n u]

theorem spine_eq_zero_of_pattern {u : ℝ} (h : pattern n u = 0) :
    spineX n u = 0 ∧ spineY n u = 0 := by
  simp [spineX, spineY, h]

theorem pattern_eq_zero_of_spine {u : ℝ} (hX : spineX n u = 0) (hY : spineY n u = 0) :
    pattern n u = 0 := by
  have h := spineX_add_spineY (n := n) u
  rw [hX, hY, add_zero, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · simpa using h
  · exact absurd h (by positivity)

/-- The equation at a point with the least squares. -/
theorem level_of_sq_eq_spine {p : EuclideanSpace ℝ (Fin 3)} (hx : p 0 ^ 2 = spineX n (p 2))
    (hy : p 1 ^ 2 = spineY n (p 2)) : level n p = 0 := by
  rw [level, hx, hy, spineX, spineY]
  have hD := pattern_mem_Icc n (p 2)
  set D := pattern n (p 2)
  rcases le_total 0 D with h | h
  · have : (1 : ℝ) + D ≠ 0 := by positivity
    rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]
    field_simp
    ring
  · have : (1 : ℝ) + -D ≠ 0 := by
      have : (0 : ℝ) ≤ -D := neg_nonneg.2 h
      positivity
    rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]
    field_simp
    ring

/-- On the surface the squares are at least those of the spine. -/
theorem spine_le_sq {p : EuclideanSpace ℝ (Fin 3)} (h : level n p = 0) :
    spineX n (p 2) ≤ p 0 ^ 2 ∧ spineY n (p 2) ≤ p 1 ^ 2 := by
  rw [level] at h
  have hD := pattern_mem_Icc n (p 2)
  have hx := sq_nonneg (p 0)
  have hy := sq_nonneg (p 1)
  rw [spineX, spineY]
  set D := pattern n (p 2)
  rcases le_total 0 D with hd | hd
  · rw [max_eq_left hd, max_eq_right (neg_nonpos.2 hd), abs_of_nonneg hd,
      div_le_iff₀ (by positivity)]
    exact ⟨by nlinarith [hD.2], by simpa using hy⟩
  · rw [max_eq_right hd, max_eq_left (neg_nonneg.2 hd), abs_of_nonpos hd]
    refine ⟨by simpa using hx, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hD.1]

/-- The right branch of the spine. -/
def rightBranch (n : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-√(spineX n u), √(spineY n u), u]

/-- The left branch of the spine. -/
def leftBranch (n : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[√(spineX n u), -√(spineY n u), u]

theorem continuous_rightBranch (n : ℕ) : Continuous (rightBranch n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp
  exacts [(continuous_spineX n).sqrt.neg, (continuous_spineY n).sqrt, continuous_id]

theorem continuous_leftBranch (n : ℕ) : Continuous (leftBranch n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp
  exacts [(continuous_spineX n).sqrt, (continuous_spineY n).sqrt.neg, continuous_id]

@[simp] theorem rightBranch_apply_two (u : ℝ) : rightBranch n u 2 = u := rfl

@[simp] theorem leftBranch_apply_two (u : ℝ) : leftBranch n u 2 = u := rfl

/-- The two branches agree at the saddles. -/
theorem leftBranch_eq_rightBranch {u : ℝ} (h : pattern n u = 0) :
    leftBranch n u = rightBranch n u := by
  obtain ⟨hX, hY⟩ := spine_eq_zero_of_pattern h
  simp [leftBranch, rightBranch, hX, hY]

/-- The heights of the surface. -/
def heights (n : ℕ) : Set ℝ := platHeight n ⁻¹' Icc (-1) 1

theorem convex_heights (n : ℕ) : Convex ℝ (heights n) := by
  intro a ha b hb s t hs ht hst
  have e : platHeight n (s • a + t • b) = s * platHeight n a + t * platHeight n b := by
    simp only [platHeight, smul_eq_mul]
    field_simp
    linear_combination (n + 1 : ℝ) * hst
  simp only [heights, mem_preimage, mem_Icc] at ha hb ⊢
  rw [e]
  constructor <;> nlinarith

theorem mem_heights_of_saddle {k : ℕ} (hk : k ≤ n) : (k : ℝ) ∈ heights n := by
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h := platHeight_le_quarter (n := n) (u := k)
    ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith⟩
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem branch_mem_standardSurface {u : ℝ} (hu : u ∈ heights n) :
    rightBranch n u ∈ standardSurface n ∧ leftBranch n u ∈ standardSurface n := by
  have h1 := spineX_nonneg (n := n) u
  have h2 := spineY_nonneg (n := n) u
  have hz : cupFall (platHeight n u) ≤ 1 := by
    have hsq : platHeight n u ^ 2 ≤ 1 := by
      rw [← one_pow 2, sq_le_sq, abs_one, abs_le]
      exact hu
    exact (cupFall_le_sq hsq).trans hsq
  have h3 := spineX_add_spineY_le_one (n := n) u
  refine ⟨⟨level_of_sq_eq_spine ?_ ?_, ?_⟩, ⟨level_of_sq_eq_spine ?_ ?_, ?_⟩⟩ <;>
    simp [rim, rightBranch, leftBranch, sq_sqrt h1, sq_sqrt h2] <;> linarith

theorem mem_heights_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardSurface n) : p 2 ∈
    heights n := by
  obtain ⟨hx, hy⟩ := spine_le_sq hp.1
  have hr := hp.2
  rw [rim] at hr
  by_contra hc
  have hz : 1 < |platHeight n (p 2)| := lt_of_not_ge fun h => hc (abs_le.1 h)
  obtain ⟨-, hD⟩ := deriv_pattern_of_notMem (n := n) (u := p 2) fun h => by
    linarith [platHeight_le_quarter h]
  have hsum : spineX n (p 2) + spineY n (p 2) = 1 := by
    rw [spineX_add_spineY]
    rcases hD with e | e <;> simp [e] <;> norm_num
  rw [cupFall_of_half_le (by linarith)] at hr
  nlinarith [sq_abs (platHeight n (p 2))]

/-! ### The disc part -/

/-- A function that is positive on the left branch off the saddles. -/
def leftness (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 * √(spineX n (p 2)) - p 1 *
    √(spineY n (p 2))

theorem continuous_leftness (n : ℕ) : Continuous (leftness n) :=
  ((PiLp.continuous_apply 2 _ 0).mul ((continuous_spineX n).sqrt.comp
    (PiLp.continuous_apply 2 _ 2))).sub ((PiLp.continuous_apply 2 _ 1).mul
      ((continuous_spineY n).sqrt.comp (PiLp.continuous_apply 2 _ 2)))

theorem leftness_leftBranch (u : ℝ) :
    leftness n (leftBranch n u) = spineX n u + spineY n u := by
  simp [leftness, leftBranch, mul_self_sqrt (spineX_nonneg u), mul_self_sqrt (spineY_nonneg u)]

theorem leftness_rightBranch (u : ℝ) :
    leftness n (rightBranch n u) = -(spineX n u + spineY n u) := by
  simp [leftness, rightBranch, mul_self_sqrt (spineX_nonneg u), mul_self_sqrt (spineY_nonneg u)]
  ring

/-- The heights outside the middles between the saddles. -/
def offMiddle (n : ℕ) : Set ℝ := {u | ∀ i < n, u ∉ Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3)}

/-- The standard surface without the middles of the left strips. -/
def discPart (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  standardSurface n ∩ {p | p 2 ∈ offMiddle n ∨ leftness n p ≤ 0}

theorem isCompact_discPart (n : ℕ) : IsCompact (discPart n) := by
  refine (isCompact_standardSurface n).inter_right (IsClosed.union ?_
    (isClosed_le (continuous_leftness n) continuous_const))
  show IsClosed ((fun p : EuclideanSpace ℝ (Fin 3) => p 2) ⁻¹' offMiddle n)
  refine IsClosed.preimage (by fun_prop) ?_
  rw [show offMiddle n = ⋂ i ∈ Finset.range n, (Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3))ᶜ by
    ext; simp [offMiddle]]
  exact isClosed_biInter fun i _ => isOpen_Ioo.isClosed_compl

/-! ### Shrinking to the spine -/

/-- Shrinking the square of a number towards `e`. -/
def shrinkTo (s v e : ℝ) : ℝ := Real.sign v * √((1 - s) * v ^ 2 + s * e)

theorem sq_shrinkTo {s v e : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (he0 : 0 ≤ e) (he : e ≤ v ^ 2) :
    shrinkTo s v e ^ 2 = (1 - s) * v ^ 2 + s * e := by
  have h0 : 0 ≤ (1 - s) * v ^ 2 + s * e := by nlinarith [hs.1, hs.2, sq_nonneg v]
  rw [shrinkTo, mul_pow, sq_sqrt h0]
  rcases lt_trichotomy v 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp [le_antisymm (by simpa using he) he0]
  · simp [Real.sign_of_pos h]

theorem abs_shrinkTo_le {s v e : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (he : e ≤ v ^ 2) :
    |shrinkTo s v e| ≤ |v| := by
  have h : √((1 - s) * v ^ 2 + s * e) ≤ |v| := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [hs.1, hs.2])
  rw [shrinkTo, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  rcases lt_trichotomy v 0 with h' | rfl | h'
  · simpa [Real.sign_of_neg h'] using h
  · simp
  · simpa [Real.sign_of_pos h'] using h

/-- The sign is kept. -/
theorem shrinkTo_mul_nonneg (s v e : ℝ) : 0 ≤ v * shrinkTo s v e := by
  rw [shrinkTo, ← mul_assoc]
  refine mul_nonneg ?_ (sqrt_nonneg _)
  rcases lt_trichotomy v 0 with h | rfl | h
  · simp [Real.sign_of_neg h, h.le]
  · simp
  · simp [Real.sign_of_pos h, h.le]

theorem shrinkTo_zero (v e : ℝ) : shrinkTo 0 v e = v := by
  rw [shrinkTo, sub_zero, one_mul, zero_mul, add_zero, sqrt_sq_eq_abs]
  rcases lt_trichotomy v 0 with h | rfl | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- Shrinking a continuous function towards a continuous bound below its square is continuous. -/
theorem continuous_shrinkTo {X : Type*} [TopologicalSpace X] {s v e : X → ℝ} (hs : Continuous s)
    (hv : Continuous v) (he : Continuous e) (hs' : ∀ x, s x ∈ Icc (0 : ℝ) 1)
    (hle : ∀ x, e x ≤ v x ^ 2) : Continuous fun x => shrinkTo (s x) (v x) (e x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases ne_or_eq (v x) 0 with h | h
  · have hc : ContinuousAt (fun x => Real.sign (v x)) x := by
      refine (continuousAt_const (y := Real.sign (v x))).congr ?_
      rcases lt_or_gt_of_ne h with h' | h'
      · filter_upwards [(isOpen_lt hv continuous_const).mem_nhds h'] with y hy
        rw [Real.sign_of_neg hy, Real.sign_of_neg h']
      · filter_upwards [(isOpen_lt continuous_const hv).mem_nhds h'] with y hy
        rw [Real.sign_of_pos hy, Real.sign_of_pos h']
    exact hc.mul ((((continuous_const.sub hs).mul (hv.pow 2)).add (hs.mul he)).sqrt.continuousAt)
  · have h0 : shrinkTo (s x) (v x) (e x) = 0 := by simp [shrinkTo, h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => abs_shrinkTo_le (hs' y) (hle y)) ?_
    simpa [h] using hv.abs.tendsto x

/-- The deformation towards the spine. -/
def shrink (n : ℕ) (s : I) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[shrinkTo s (p 0) (spineX n (p 2)), shrinkTo s (p 1) (spineY n (p 2)), p 2]

theorem shrink_mem_discPart (s : I) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ discPart n) :
    shrink n s p ∈ discPart n := by
  obtain ⟨⟨hl, hr⟩, hC⟩ := hp
  obtain ⟨hx, hy⟩ := spine_le_sq hl
  have ex := sq_shrinkTo s.2 (spineX_nonneg _) hx
  have ey := sq_shrinkTo s.2 (spineY_nonneg _) hy
  have hspine := level_of_sq_eq_spine (n := n)
    (p := !₂[√(spineX n (p 2)), √(spineY n (p 2)), p 2])
    (by simp [sq_sqrt (spineX_nonneg _)]) (by simp [sq_sqrt (spineY_nonneg _)])
  rw [level] at hl hspine
  simp [sq_sqrt (spineX_nonneg (n := n) (p 2)), sq_sqrt (spineY_nonneg (n := n) (p 2))] at hspine
  rw [rim] at hr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [level, shrink, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex, ey]
    linear_combination (1 - (s : ℝ)) * hl + (s : ℝ) * hspine
  · show rim n (shrink n s p) ≤ 0
    simp only [rim, shrink, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex, ey]
    nlinarith [s.2.1]
  · rcases hC with h | h
    · exact Or.inl h
    refine Or.inr ?_
    have h2 : shrink n s p 2 = p 2 := rfl
    rw [leftness, h2]
    simp only [shrink, Matrix.cons_val_zero, Matrix.cons_val_one]
    -- at most one of the spine coordinates is not zero
    have hone : √(spineX n (p 2)) = 0 ∨ √(spineY n (p 2)) = 0 := by
      rcases le_total 0 (pattern n (p 2)) with h' | h'
      · exact Or.inr (by simp [spineY, h'])
      · exact Or.inl (by simp [spineX, h'])
    rw [leftness] at h
    have sx := shrinkTo_mul_nonneg s (p 0) (spineX n (p 2))
    have sy := shrinkTo_mul_nonneg s (p 1) (spineY n (p 2))
    rcases hone with e | e <;> rw [e] at h ⊢ <;> simp only [mul_zero, zero_sub, sub_zero] at h ⊢
    · rcases (sqrt_nonneg (spineY n (p 2))).eq_or_lt with e' | e'
      · simp [← e']
      have : 0 ≤ p 1 := by nlinarith
      rcases this.eq_or_lt with e'' | e''
      · simp [shrinkTo, ← e'']
      · nlinarith [(nonneg_of_mul_nonneg_right sy e'')]
    · rcases (sqrt_nonneg (spineX n (p 2))).eq_or_lt with e' | e'
      · simp [← e']
      have : p 0 ≤ 0 := by nlinarith
      rcases this.eq_or_lt with e'' | e''
      · simp [shrinkTo, e'']
      · have : shrinkTo s (p 0) (spineX n (p 2)) ≤ 0 := by nlinarith
        nlinarith

/-- The branches of the spine in the disc part. -/
def discSpine (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  discPart n ∩ (rightBranch n '' heights n ∪ leftBranch n '' heights n)

theorem mem_discSpine_of_sq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ discPart n)
    (hx : p 0 ^ 2 = spineX n (p 2))
    (hy : p 1 ^ 2 = spineY n (p 2)) : p ∈ discSpine n := by
  have hu := mem_heights_of_mem hp.1
  refine ⟨hp, ?_⟩
  have hX : ∀ {v e : ℝ}, v ^ 2 = e → v = √e ∨ v = -√e := fun {v e} h => by
    rw [← h, sqrt_sq_eq_abs]
    rcases abs_choice v with h' | h' <;> simp [h']
  rcases le_total 0 (pattern n (p 2)) with hD | hD
  · have h0 : spineY n (p 2) = 0 := by simp [spineY, hD]
    have hp1 : p 1 = 0 := by simpa [h0] using hy
    rcases hX hx with e | e
    · refine Or.inr ⟨_, hu, ?_⟩
      ext j
      fin_cases j <;> simp [leftBranch, h0, hp1, e]
    · refine Or.inl ⟨_, hu, ?_⟩
      ext j
      fin_cases j <;> simp [rightBranch, h0, hp1, e]
  · have h0 : spineX n (p 2) = 0 := by simp [spineX, hD]
    have hp0 : p 0 = 0 := by simpa [h0] using hx
    rcases hX hy with e | e
    · refine Or.inl ⟨_, hu, ?_⟩
      ext j
      fin_cases j <;> simp [rightBranch, h0, hp0, e]
    · refine Or.inr ⟨_, hu, ?_⟩
      ext j
      fin_cases j <;> simp [leftBranch, h0, hp0, e]

/-! ### Sliding the left branch -/

/-- The nearest saddle, off the middles between the saddles. -/
def nearSaddle (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, min 1 (max 0 (3 * (u - i) - 1))

theorem continuous_nearSaddle (n : ℕ) : Continuous (nearSaddle n) := by
  unfold nearSaddle
  fun_prop

theorem exists_nearSaddle (n : ℕ) {u : ℝ} (hu : u ∈ offMiddle n) :
    ∃ k ≤ n, nearSaddle n u = k ∧ (∀ j < k, (j : ℝ) + 2 / 3 ≤ u) ∧
      ∀ j, k ≤ j → j < n → u ≤ (j : ℝ) + 1 / 3 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [nearSaddle], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, hsum, hlo, hhi⟩ := ih fun i hi => hu i (Nat.lt_succ_of_lt hi)
    have hs : nearSaddle (n + 1) u = nearSaddle n u + min 1 (max 0 (3 * (u - n) - 1)) :=
      Finset.sum_range_succ _ n
    rcases le_or_gt u ((n : ℝ) + 1 / 3) with h | h
    · refine ⟨k, hk.trans n.le_succ, ?_, hlo, fun j hj hjn => ?_⟩
      · rw [hs, hsum, max_eq_left (by linarith), min_eq_right zero_le_one, add_zero]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjn with h' | rfl
        exacts [hhi j hj h', h]
    · have h' : (n : ℝ) + 2 / 3 ≤ u := le_of_not_gt fun hlt => hu n n.lt_succ_self ⟨h, hlt⟩
      obtain rfl : k = n := by
        by_contra hne
        have hkn : k < n := lt_of_le_of_ne hk hne
        have : u ≤ ((n - 1 : ℕ) : ℝ) + 1 / 3 := hhi _ (by omega) (by omega)
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
      refine ⟨k + 1, le_rfl, ?_, fun j hj => ?_, fun j hj hjn => absurd hjn (by omega)⟩
      · rw [hs, hsum, max_eq_right (by linarith), min_eq_left (by linarith)]
        push_cast
        ring
      · have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hj
        linarith

/-- The heights on the way to the nearest saddle. -/
theorem slide_height {u : ℝ} (hu : u ∈ offMiddle n) (hH : u ∈ heights n) (s : I) :
    u + s * (nearSaddle n u - u) ∈ heights n ∩ offMiddle n := by
  obtain ⟨k, hk, hsum, hlo, hhi⟩ := exists_nearSaddle n hu
  rw [hsum]
  refine ⟨?_, fun j hj hm => ?_⟩
  · have := convex_heights n hH (mem_heights_of_saddle hk) (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel 1 (s : ℝ))
    simp only [smul_eq_mul] at this
    convert this using 1
    ring
  rcases Nat.lt_or_ge j k with h | h
  · have h1 := hlo j h
    have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith [hm.2, s.2.1, s.2.2]
  · have h1 := hhi j h hj
    have h2 : (k : ℝ) ≤ j := by exact_mod_cast h
    nlinarith [hm.1, s.2.1, s.2.2]

/-- The deformation of the spine onto its right branch. -/
def slide (n : ℕ) (s : I) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if 0 < leftness n p then leftBranch n (p 2 + s * (nearSaddle n (p 2) - p 2)) else p

theorem slide_rightBranch (s : I) (u : ℝ) : slide n s (rightBranch n u) = rightBranch n u := by
  rw [slide, if_neg]
  rw [leftness_rightBranch]
  linarith [spineX_nonneg (n := n) u, spineY_nonneg (n := n) u]

theorem nearSaddle_natCast {k : ℕ} (hk : k ≤ n) : nearSaddle n k = k := by
  have hoff : (k : ℝ) ∈ offMiddle n := fun i _ hm => by
    rcases Nat.lt_or_ge i k with h | h
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith [hm.2]
    · have : (k : ℝ) ≤ i := by exact_mod_cast h
      linarith [hm.1]
  obtain ⟨j, hj, hsum, hlo, hhi⟩ := exists_nearSaddle n hoff
  rw [hsum]
  rcases Nat.lt_trichotomy j k with h | rfl | h
  · have h1 := hhi j le_rfl (by omega)
    have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · rfl
  · have h1 := hlo k h
    linarith

/-- On the left branch the slide moves along it. -/
theorem slide_leftBranch (s : I) (u : ℝ) :
    slide n s (leftBranch n u) = leftBranch n (u + s * (nearSaddle n u - u)) := by
  rw [slide, leftBranch_apply_two]
  split_ifs with h
  · rfl
  rw [leftness_leftBranch, not_lt] at h
  have hX := spineX_nonneg (n := n) u
  have hY := spineY_nonneg (n := n) u
  obtain ⟨k, hk, rfl⟩ :=
    pattern_eq_zero_iff.1 (pattern_eq_zero_of_spine (n := n) (by linarith) (by linarith))
  rw [nearSaddle_natCast hk, sub_self, mul_zero, add_zero]

theorem offMiddle_of_leftBranch {u : ℝ} (h : leftBranch n u ∈ discPart n) : u ∈ offMiddle n := by
  rcases h.2 with h | h
  · exact h
  rw [leftness_leftBranch] at h
  have hX := spineX_nonneg (n := n) u
  have hY := spineY_nonneg (n := n) u
  obtain ⟨k, -, rfl⟩ :=
    pattern_eq_zero_iff.1 (pattern_eq_zero_of_spine (n := n) (by linarith) (by linarith))
  intro i _ hm
  rcases Nat.lt_or_ge i k with h | h
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [hm.2]
  · have : (k : ℝ) ≤ i := by exact_mod_cast h
    linarith [hm.1]

theorem rightBranch_mem_discSpine {u : ℝ} (hu : u ∈ heights n) :
    rightBranch n u ∈ discSpine n :=
  ⟨⟨(branch_mem_standardSurface hu).1, Or.inr (by
    rw [leftness_rightBranch]
    linarith [spineX_nonneg (n := n) u, spineY_nonneg (n := n) u])⟩, Or.inl ⟨u, hu, rfl⟩⟩

theorem isSimplyConnected_discSpine (n : ℕ) : IsSimplyConnected (discSpine n) := by
  have hemb : Topology.IsEmbedding (rightBranch n) :=
    Topology.IsEmbedding.of_comp (continuous_rightBranch n) (PiLp.continuous_apply 2 _ (2 : Fin 3))
      (by exact Topology.IsEmbedding.id)
  have hA : IsSimplyConnected (rightBranch n '' heights n) := by
    rw [hemb.isSimplyConnected_image]
    have := (convex_heights n).contractibleSpace ⟨_, mem_heights_of_saddle (Nat.zero_le n)⟩
    exact inferInstanceAs (SimplyConnectedSpace (heights n))
  refine FundamentalGroup.DiscBands.isSimplyConnected_of_deformation_into hA ?_ (slide n) ?_ ?_
    ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact rightBranch_mem_discSpine hu
  · let A : Set (I × discSpine n) := {z | (z.2 : EuclideanSpace ℝ (Fin 3)) = rightBranch n
      ((z.2 : EuclideanSpace ℝ (Fin 3)) 2)}
    let B : Set (I × discSpine n) := {z | (z.2 : EuclideanSpace ℝ (Fin 3)) = leftBranch n
        ((z.2 : EuclideanSpace ℝ (Fin 3)) 2)}
    have hcont : Continuous fun z : I × discSpine n => ((z.2 : EuclideanSpace ℝ (Fin 3)) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_snd)
    have hval : Continuous fun z : I × discSpine n => (z.2 : EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtype_val.comp continuous_snd
    have hAB : A ∪ B = univ := eq_univ_of_forall fun z => by
      rcases z.2.2.2 with ⟨u, -, e⟩ | ⟨u, -, e⟩
      · exact Or.inl (show (z.2 : EuclideanSpace ℝ (Fin 3)) = _ by rw [← e, rightBranch_apply_two])
      · exact Or.inr (show (z.2 : EuclideanSpace ℝ (Fin 3)) = _ by rw [← e, leftBranch_apply_two])
    have hA' : IsClosed A := isClosed_eq hval ((continuous_rightBranch n).comp hcont)
    have hB' : IsClosed B := isClosed_eq hval ((continuous_leftBranch n).comp hcont)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA' hB'
    · exact hval.continuousOn.congr fun z (hz : (z.2 : EuclideanSpace ℝ (Fin 3)) = _) => by
        rw [hz, slide_rightBranch, ← hz]
    · refine ((continuous_leftBranch n).comp (hcont.add
        ((continuous_subtype_val.comp continuous_fst).mul
          (((continuous_nearSaddle n).comp hcont).sub hcont)))).continuousOn.congr
        fun z (hz : (z.2 : EuclideanSpace ℝ (Fin 3)) = _) => ?_
      show slide n z.1 (z.2 : EuclideanSpace ℝ (Fin 3)) = _
      conv_lhs => rw [hz, slide_leftBranch]
      rfl
  · rintro s _ ⟨hp, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩⟩
    · rw [slide_rightBranch]
      exact ⟨hp, Or.inl ⟨u, hu, rfl⟩⟩
    · rw [slide_leftBranch]
      obtain ⟨h1, h2⟩ := slide_height (offMiddle_of_leftBranch hp) hu s
      exact ⟨⟨(branch_mem_standardSurface h1).2, Or.inl h2⟩, Or.inr ⟨_, h1, rfl⟩⟩
  · rintro _ ⟨-, ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩⟩
    · exact slide_rightBranch _ _
    · simp [slide_leftBranch]
  · rintro _ ⟨hp, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩⟩
    · rw [slide_rightBranch]
      exact ⟨u, hu, rfl⟩
    · obtain ⟨k, hk, hsum, -, -⟩ := exists_nearSaddle n (offMiddle_of_leftBranch hp)
      refine ⟨(k : ℝ), mem_heights_of_saddle hk, ?_⟩
      rw [slide_leftBranch, Set.Icc.coe_one, one_mul, add_sub_cancel, hsum,
        leftBranch_eq_rightBranch (pattern_eq_zero_iff.2 ⟨k, hk, rfl⟩)]
  · rintro _ ⟨u, -, rfl⟩
    exact slide_rightBranch _ _

/-- **The disc part is simply connected.** -/
theorem isSimplyConnected_discPart (n : ℕ) : IsSimplyConnected (discPart n) := by
  refine FundamentalGroup.DiscBands.isSimplyConnected_of_deformation_into
    (isSimplyConnected_discSpine n) inter_subset_left (shrink n) ?_
    (fun s p hp => shrink_mem_discPart s hp) ?_ ?_ ?_
  · have hc : ∀ j, Continuous fun z : I × discPart n => (z.2 : EuclideanSpace ℝ (Fin 3)) j := fun
      j =>
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
    have hs : Continuous fun z : I × discPart n => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp
    · exact continuous_shrinkTo hs (hc 0) ((continuous_spineX n).comp (hc 2)) (fun z => z.1.2)
        fun z => (spine_le_sq z.2.2.1.1).1
    · exact continuous_shrinkTo hs (hc 1) ((continuous_spineY n).comp (hc 2)) (fun z => z.1.2)
        fun z => (spine_le_sq z.2.2.1.1).2
    · exact hc 2
  · intro p _
    ext j
    fin_cases j <;> simp [shrink, shrinkTo_zero]
  · intro p hp
    obtain ⟨hx, hy⟩ := spine_le_sq hp.1.1
    refine mem_discSpine_of_sq (shrink_mem_discPart 1 hp) ?_ ?_
    · simp [shrink, sq_shrinkTo (right_mem_Icc.2 zero_le_one) (spineX_nonneg _) hx]
    · simp [shrink, sq_shrinkTo (right_mem_Icc.2 zero_le_one) (spineY_nonneg _) hy]
  · rintro p ⟨hp, h⟩
    have hsq : p 0 ^ 2 = spineX n (p 2) ∧ p 1 ^ 2 = spineY n (p 2) := by
      rcases h with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩ <;>
        simp [rightBranch, leftBranch, sq_sqrt (spineX_nonneg _), sq_sqrt (spineY_nonneg _)]
    ext j
    fin_cases j
    · simp [shrink, ← hsq.1, shrinkTo, sqrt_sq_eq_abs]
      rcases lt_trichotomy (p 0) 0 with h | h | h <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]
    · simp [shrink, ← hsq.2, shrinkTo, sqrt_sq_eq_abs]
      rcases lt_trichotomy (p 1) 0 with h | h | h <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h]
    · simp [shrink]

end Knot.SliceRibbon.Lisca.Chessboard
