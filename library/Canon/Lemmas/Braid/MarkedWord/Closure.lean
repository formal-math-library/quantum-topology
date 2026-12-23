/-
The closure of a braid word with marked letters: a singular closed curve and its resolutions.
-/
import Canon.Lemmas.Braid.MarkedWord
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.Vassiliev.SingularValue
import Canon.Lemmas.Vassiliev.CurveVal

/-!
# The closure of a braid word with marked letters

A braid word in which `k` letters carry a mark instead of a sign closes up to a singular closed
curve: the closed braid in which the two strands of every marked letter meet half way through
the letter.  This file builds that curve for a marked word whose strands form one cycle, inside
a family of closed curves in which the mark `j` has a real value `u j`: the two strands of its
letter are at the heights `-u j / 2` and `u j / 2` half way through the letter, so that the
value `1` gives the generator, the value `-1` its inverse, and the value `0` a double point.

## Main results

* `Braid.MarkedWord.curve w κ u`: the closed curve of the marked word `w` whose marks have the
  real values `u`, started in the slot `κ`; `Braid.MarkedWord.curve_cubeCorner`: at the corner of
  the cube that belongs to the signs `ε` it is the closed braid of the word `w.resolve ε`.
* `Braid.MarkedWord.IsMarked.curve_eq_iff`: the double points of these curves are the passages
  through the letters whose mark has the value zero.
* `Braid.MarkedWord.IsMarked.tripleProduct_curve_pos`: the walls are crossed positively, the
  first branch of a double point being the strand that enters the letter on the left.
* `Braid.MarkedWord.IsMarked.isPosUnfOn_curve`: the family is a positive unfolding.
* `Braid.MarkedWord.IsMarked.ofEndpoints_branchParam`: the chord diagram of the double points is
  `Braid.MarkedWord.chordDiagramFrom`.
* `Braid.MarkedWord.exists_isSingCurve`: every marked word whose strands form one cycle presents
  a singular closed curve on which the value of every isotopy invariant of knots is the
  alternating sum of the invariant over the closures of the braid words of the marked word.
-/

open scoped Manifold ContDiff

namespace Braid

variable {n k : ℕ}

/-! ### Strands of words with the same generators -/

/-- The first coordinate of a strand does not depend on the signs of the letters. -/
theorem strand_re_eq_of_map_fst_eq : ∀ {u v : List (Fin (n - 1) × Bool)},
    u.map Prod.fst = v.map Prod.fst → ∀ (κ : Fin n) (t : ℝ), (strand u κ t).re = (strand v κ t).re
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: u, b :: v, h, κ, t => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [strand_cons, strand_cons]
    split_ifs
    · obtain ⟨i, x⟩ := a
      obtain ⟨i', y⟩ := b
      obtain rfl : i = i' := h.1
      by_cases hxy : x = y
      · rw [hxy]
      · have hx : x = !y := by cases x <;> cases y <;> simp_all
        rw [hx, halfTurn_not (i, y) κ t, Complex.conj_re]
    · rw [h.1]
      exact strand_re_eq_of_map_fst_eq h.2 _ _

/-- The second coordinate of a point during a letter is, up to the sign of the letter (`1` for
a generator, `-1` for its inverse), that of the point during the generator. -/
theorem halfTurn_im_eq (i : Fin (n - 1)) (b : Bool) (κ : Fin n) (s : ℝ) :
    (halfTurn (i, b) κ s).im = (if b then 1 else -1) * (halfTurn (i, true) κ s).im := by
  cases b
  · have h := halfTurn_not (i, true) κ s
    simp only [Bool.not_true] at h
    rw [h, Complex.conj_im]
    simp
  · simp

/-- Inside the letter number `l` the second coordinate of a strand is, up to the sign of the
letter, that of the half turn of the generator. -/
theorem strand_im_eq_sign_mul (u : List (Fin (n - 1) × Bool)) (κ : Fin n) (l : Fin u.length)
    {t : ℝ} (h0 : (l : ℝ) ≤ t) (h1 : t ≤ l + 1) :
    (strand u κ t).im = (if (u.get l).2 then 1 else -1) *
      (halfTurn ((u.get l).1, true) (strandPerm (u.take l) κ) (t - l)).im := by
  rw [strand_eq_halfTurn u κ l h0 h1]
  exact halfTurn_im_eq _ _ _ _

namespace MarkedWord

open ClosedBraid Vassiliev

/-! ### Signs of marked letters -/

/-- The signs `fun _ => true` with the sign of the mark `j` changed. -/
def flip (j : Fin k) : Fin k → Bool := fun i => decide (i ≠ j)

/-- The real value of the sign of a letter of a marked word when the marks have the values
`v`: `1` for a generator, `-1` for its inverse, `v j` for the mark `j`. -/
def markSign (v : Fin k → ℝ) (x : Bool ⊕ Fin k) : ℝ :=
  Sum.elim (fun b : Bool => if b then 1 else -1) v x

/-- The sign of a letter of the braid word with the signs `ε` is the value of the sign of the
letter of the marked word at the corner of the cube that belongs to `ε`. -/
theorem sign_elim_eq_markSign (ε : Fin k → Bool) (x : Bool ⊕ Fin k) :
    (if Sum.elim id ε x then (1 : ℝ) else -1) = markSign (cubeCorner 1 ε) x := by
  cases x <;> rfl

/-- The sign of a letter depends affinely on the values of the marks. -/
theorem markSign_eq_sum (u : Fin k → ℝ) (x : Bool ⊕ Fin k) :
    markSign u x = markSign (cubeCorner 1 fun _ => true) x +
      ∑ j, (1 - u j) / 2 * (markSign (cubeCorner 1 (flip j)) x -
        markSign (cubeCorner 1 fun _ => true) x) := by
  cases x with
  | inl b => simp [markSign]
  | inr i =>
    simp only [markSign, Sum.elim_inr, cubeCorner, flip, if_true]
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- The strand of the word on which a closed strand lies does not depend on the signs. -/
theorem lapStrand_resolve (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (θ : ℝ) :
    lapStrand (w.resolve ε) κ θ = lapStrand w.top κ θ := by
  rw [lapStrand, lapStrand, strandPerm_resolve, strandPerm_top]

/-- The depth at an angle does not depend on the signs. -/
theorem lapDepth_resolve (w : MarkedWord n k) (ε : Fin k → Bool) (θ : ℝ) :
    lapDepth (w.resolve ε) θ = lapDepth w.top θ := by
  rw [lapDepth, lapDepth, length_resolve, length_top]

/-- The distance of a closed strand from the axis does not depend on the signs. -/
theorem strandPos_resolve_fst (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (θ : ℝ) :
    (strandPos (w.resolve ε) κ θ).1 = (strandPos w.top κ θ).1 := by
  rw [strandPos_eq_pagePos, strandPos_eq_pagePos, lapStrand_resolve, lapDepth_resolve]
  simp only [pagePos]
  rw [strand_re_eq_of_map_fst_eq (u := w.resolve ε) (v := w.top) (by simp [resolve, top])]

/-- The height, at the angle `θ`, that the closed strand of the slot `κ` would have if the
letter number `l` of the word were a generator.  Inside that letter the height of the closed
strand is this number times the sign of the letter. -/
noncomputable def midHeight (w : MarkedWord n k) (κ : Fin n) (θ : ℝ) (l : Fin w.length) : ℝ :=
  -(halfTurn ((w.get l).1, true) (strandPerm (w.top.take l) (lapStrand w.top κ θ))
    (lapDepth w.top θ - l)).im

/-- Inside the letter number `l` the height of a closed strand of the word with the signs `ε`
is the sign of the letter times a function that does not depend on the signs. -/
theorem strandPos_resolve_snd (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (θ : ℝ)
    (l : Fin w.length) (h0 : (l : ℝ) ≤ lapDepth w.top θ) (h1 : lapDepth w.top θ ≤ l + 1) :
    (strandPos (w.resolve ε) κ θ).2 =
      markSign (cubeCorner 1 ε) (w.get l).2 * midHeight w κ θ l := by
  rw [strandPos_eq_pagePos, lapStrand_resolve, lapDepth_resolve]
  simp only [pagePos]
  have h := strand_im_eq_sign_mul (w.resolve ε) (lapStrand w.top κ θ)
    (l.cast (length_resolve w ε).symm) (t := lapDepth w.top θ) (by simpa using h0)
    (by simpa using h1)
  rw [h, get_resolve, strandPerm_take_resolve, sign_elim_eq_markSign, midHeight]
  simp


/-! ### The heights of the strands when the marks have real values -/

/-- The height, at the angle `θ`, of the closed strand of the slot `κ` when the marks of the
word have the real values `u`: the height in the closed braid of the generator word, corrected
for every mark `j` by the multiple `(1 - u j) / 2` of the change of height that the change of
the sign of the mark `j` causes. -/
noncomputable def height (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) (θ : ℝ) : ℝ :=
  (strandPos w.top κ θ).2 + ∑ j, (1 - u j) / 2 *
    ((strandPos (w.resolve (flip j)) κ θ).2 - (strandPos w.top κ θ).2)

/-- Inside the letter number `l` the height of a closed strand is the value of the sign of the
letter times a function that does not depend on the values of the marks. -/
theorem height_eq_markSign_mul (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) (θ : ℝ)
    (l : Fin w.length) (h0 : (l : ℝ) ≤ lapDepth w.top θ) (h1 : lapDepth w.top θ ≤ l + 1) :
    height w κ u θ = markSign u (w.get l).2 * midHeight w κ θ l := by
  have ht : (strandPos w.top κ θ).2 =
      markSign (cubeCorner 1 fun _ => true) (w.get l).2 * midHeight w κ θ l :=
    strandPos_resolve_snd w (fun _ => true) κ θ l h0 h1
  rw [height, ht, markSign_eq_sum u, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [strandPos_resolve_snd w (flip j) κ θ l h0 h1]
  ring

/-- Every depth of a nonempty word lies inside a letter. -/
theorem exists_window (w : MarkedWord n k) (hw : w.length ≠ 0) (θ : ℝ) :
    ∃ l : Fin w.length, (l : ℝ) ≤ lapDepth w.top θ ∧ lapDepth w.top θ ≤ l + 1 := by
  have hd0 : 0 ≤ lapDepth w.top θ := lapDepth_nonneg _ _
  have hlen : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero hw
  have hd1 : lapDepth w.top θ < w.length := by
    rw [lapDepth, length_top]
    have := Int.fract_lt_one (θ / (2 * Real.pi))
    nlinarith
  have hfl : ⌊lapDepth w.top θ⌋₊ < w.length := by
    rw [Nat.floor_lt hd0]
    exact hd1
  exact ⟨⟨_, hfl⟩, Nat.floor_le hd0, (Nat.lt_floor_add_one _).le⟩

/-- At a corner of the cube the heights are those of the closed braid of the word with the
signs of the corner. -/
theorem height_cubeCorner (w : MarkedWord n k) (κ : Fin n) (ε : Fin k → Bool) (θ : ℝ) :
    height w κ (cubeCorner 1 ε) θ = (strandPos (w.resolve ε) κ θ).2 := by
  by_cases hw : w.length = 0
  · have hnil : w = [] := List.length_eq_zero_iff.1 hw
    subst hnil
    simp [height, resolve, top]
  · obtain ⟨l, h0, h1⟩ := exists_window w hw θ
    rw [height_eq_markSign_mul w κ _ θ l h0 h1, strandPos_resolve_snd w ε κ θ l h0 h1]

/-- The heights depend smoothly on the values of the marks and on the angle. -/
theorem contDiff_height (w : MarkedWord n k) (κ : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => height w κ x.1 x.2 := by
  have hs : ∀ v : List (Fin (n - 1) × Bool),
      ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => (strandPos v κ x.2).2 := fun v =>
    contDiff_snd.comp ((contDiff_strandPos v κ).comp contDiff_snd)
  unfold height
  refine (hs _).add (ContDiff.sum fun j _ => ?_)
  refine ContDiff.mul ?_ ((hs _).sub (hs _))
  exact (contDiff_const.sub ((contDiff_apply ℝ ℝ j).comp contDiff_fst)).div_const 2

/-- After a full turn the heights are those of the strand of the slot of arrival. -/
theorem height_add_two_pi (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) (θ : ℝ) :
    height w κ u (θ + 2 * Real.pi) = height w (w.perm κ) u θ := by
  have hs : ∀ ε : Fin k → Bool,
      strandPos (w.resolve ε) κ (θ + 2 * Real.pi) = strandPos (w.resolve ε) (w.perm κ) θ :=
    fun ε => by rw [strandPos_add_two_pi, strandPerm_resolve]
  unfold height
  rw [show w.top = w.resolve fun _ => true from rfl, hs]
  simp only [hs]

/-! ### The closed strands when the marks have real values -/

/-- The radius and height, at the angle `θ`, of the closed strand of the slot `κ` when the marks
have the real values `u`. -/
noncomputable def famPos (w : MarkedWord n k) (u : Fin k → ℝ) (κ : Fin n) (θ : ℝ) : ℝ × ℝ :=
  ((strandPos w.top κ θ).1, height w κ u θ)

/-- At a corner of the cube the closed strands are those of the closed braid of the word with
the signs of the corner. -/
theorem famPos_cubeCorner (w : MarkedWord n k) (ε : Fin k → Bool) (κ : Fin n) (θ : ℝ) :
    famPos w (cubeCorner 1 ε) κ θ = strandPos (w.resolve ε) κ θ :=
  Prod.ext (strandPos_resolve_fst w ε κ θ).symm (height_cubeCorner w κ ε θ)

/-- After a full turn a closed strand goes on as the strand of the slot of arrival. -/
theorem famPos_add_two_pi (w : MarkedWord n k) (u : Fin k → ℝ) (κ : Fin n) (θ : ℝ) :
    famPos w u κ (θ + 2 * Real.pi) = famPos w u (w.perm κ) θ := by
  rw [famPos, famPos, height_add_two_pi, strandPos_add_two_pi]
  rfl

/-- The closed strands stay away from the axis. -/
theorem famPos_fst_pos (w : MarkedWord n k) (u : Fin k → ℝ) (κ : Fin n) (θ : ℝ) :
    0 < (famPos w u κ θ).1 :=
  lt_of_lt_of_le one_pos (one_le_strandPos_fst w.top κ θ)

/-- The closed strands depend smoothly on the values of the marks and on the angle. -/
theorem contDiff_famPos (w : MarkedWord n k) (κ : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => famPos w x.1 κ x.2 :=
  (contDiff_fst.comp ((contDiff_strandPos w.top κ).comp contDiff_snd)).prodMk
    (contDiff_height w κ)

/-- The closed curve swept by the strand of the slot `κ` when the marks have the real values
`u`; the slots are assumed to form one cycle, through which the curve runs once. -/
noncomputable def curve (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl (famPos w u κ (Function.minimalPeriod w.perm κ * t)) (Function.minimalPeriod w.perm κ * t)

/-- The closed curves depend smoothly on the values of the marks and on the parameter. -/
theorem contDiff_curve (w : MarkedWord n k) (κ : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => curve w κ x.1 x.2 := by
  have h3 : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ =>
      (Function.minimalPeriod w.perm κ : ℝ) * x.2 := contDiff_const.mul contDiff_snd
  have h1 : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ =>
      (x.1, (Function.minimalPeriod w.perm κ : ℝ) * x.2) := contDiff_fst.prodMk h3
  have h2 := (contDiff_famPos w κ).comp h1
  unfold curve
  exact contDiff_cyl h2 h3

/-- At the corner of the cube that belongs to the signs `ε` the closed curve is the closed
braid of the word with the signs `ε`. -/
theorem curve_cubeCorner (w : MarkedWord n k) (κ : Fin n) (ε : Fin k → Bool) (t : ℝ) :
    curve w κ (cubeCorner 1 ε) t =
      cyl (strandPos (w.resolve ε) κ (Function.minimalPeriod w.perm κ * t))
        (Function.minimalPeriod w.perm κ * t) := by
  rw [curve, famPos_cubeCorner]

/-- The closed curves have the period `2π`. -/
theorem periodic_curve (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) :
    Function.Periodic (curve w κ u) (2 * Real.pi) :=
  periodic_strandCurve w.perm (famPos w u) (famPos_add_two_pi w u) κ

/-- The closed curves are immersed. -/
theorem deriv_curve_ne_zero (w : MarkedWord n k) (κ : Fin n) (u : Fin k → ℝ) (t : ℝ) :
    deriv (curve w κ u) t ≠ 0 := by
  have hP : ContDiff ℝ ∞ (famPos w u κ) :=
    (contDiff_famPos w κ).comp (contDiff_const.prodMk contDiff_id)
  exact deriv_cyl_ne_zero hP (famPos_fst_pos w u κ) (by
    exact_mod_cast minimalPeriod_pos w.perm κ) t


/-! ### The passages through a letter -/

/-- The depth at an angle of `τ` full turns and the fraction `x` of a turn. -/
theorem lapDepth_of_turns (v : List (Fin (n - 1) × Bool)) (τ : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : lapDepth v (2 * Real.pi * (τ + x)) = v.length * x := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : 2 * Real.pi * (τ + x) / (2 * Real.pi) = x + τ := by field_simp; ring
  rw [lapDepth, h, Int.fract_add_natCast, Int.fract_eq_self.2 ⟨hx0, hx1⟩]

/-- The strand of the word on which a closed strand lies after `τ` full turns and a fraction of
a turn. -/
theorem lapStrand_of_turns (v : List (Fin (n - 1) × Bool)) (κ : Fin n) (τ : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    lapStrand v κ (2 * Real.pi * (τ + x)) = (strandPerm v ^ τ) κ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : 2 * Real.pi * (τ + x) / (2 * Real.pi) = x + τ := by field_simp; ring
  have hfl : ⌊x + (τ : ℝ)⌋ = τ := by
    rw [Int.floor_add_natCast, Int.floor_eq_zero_iff.2 ⟨hx0, hx1⟩, zero_add]
  rw [lapStrand, h, hfl, zpow_natCast]

/-- The parameter, on the closed curve of the slot `κ₀`, of the passage through the letter with
the mark `j` at its left position (`b` true) or at its right position (`b` false). -/
noncomputable def branchParam (w : MarkedWord n k) (κ₀ : Fin n) (j : Fin k) (b : Bool) : ℝ :=
  2 * Real.pi * ((w.foot κ₀ j b : ℝ) + 1 / 2) / (Function.minimalPeriod w.perm κ₀ * w.length)

section Marked

variable {w : MarkedWord n k} (hw : w.IsMarked) (κ₀ : Fin n)

include hw

/-- A word with a mark is not empty. -/
theorem IsMarked.length_pos (j : Fin k) : (0 : ℝ) < w.length := by
  have := hw.markIdx_lt j
  exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) this

/-- The fraction of a turn at which the letter with the mark `j` is passed. -/
theorem IsMarked.frac_mem (j : Fin k) :
    0 ≤ ((w.markIdx j : ℝ) + 1 / 2) / w.length ∧ ((w.markIdx j : ℝ) + 1 / 2) / w.length < 1 := by
  have hlen := hw.length_pos j
  have h1 : (w.markIdx j : ℝ) + 1 ≤ w.length := by exact_mod_cast hw.markIdx_lt j
  constructor
  · positivity
  · rw [div_lt_one hlen]
    linarith

/-- The angle of the passage through the letter with the mark `j`. -/
theorem IsMarked.angle_branchParam (j : Fin k) (b : Bool) :
    (Function.minimalPeriod w.perm κ₀ : ℝ) * w.branchParam κ₀ j b =
      2 * Real.pi * ((turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) : ℕ) +
        ((w.markIdx j : ℝ) + 1 / 2) / w.length) := by
  have hlen := (hw.length_pos j).ne'
  have hN : ((Function.minimalPeriod w.perm κ₀ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (minimalPeriod_pos w.perm κ₀).ne'
  rw [branchParam, hw.foot_eq κ₀ j b]
  push_cast
  field_simp
  ring

/-- The passage through the letter with the mark `j` takes place half way through the letter. -/
theorem IsMarked.lapDepth_branchParam (j : Fin k) (b : Bool) :
    lapDepth w.top (Function.minimalPeriod w.perm κ₀ * w.branchParam κ₀ j b) =
      (hw.idx j : ℕ) + 1 / 2 := by
  have hlen := (hw.length_pos j).ne'
  rw [hw.angle_branchParam κ₀ j b, lapDepth_of_turns _ _ (hw.frac_mem j).1 (hw.frac_mem j).2,
    length_top]
  show (w.length : ℝ) * (((w.markIdx j : ℝ) + 1 / 2) / w.length) = (w.markIdx j : ℝ) + 1 / 2
  field_simp

/-- At the passage through the letter with the mark `j` the closed strand lies on the strand of
the word that is at the left or right position of the letter. -/
theorem IsMarked.lapStrand_branchParam (hcyc : ∀ s, w.perm.SameCycle κ₀ s) (j : Fin k)
    (b : Bool) :
    lapStrand w.top κ₀ (Function.minimalPeriod w.perm κ₀ * w.branchParam κ₀ j b) =
      w.slotAt (hw.idx j) b := by
  rw [hw.angle_branchParam κ₀ j b, lapStrand_of_turns _ _ _ (hw.frac_mem j).1 (hw.frac_mem j).2,
    strandPerm_top]
  exact (turnFrom_spec (hcyc _)).1

/-- The position of the closed strand just before the letter with the mark `j`, at its passage
through that letter. -/
theorem IsMarked.strandPerm_take_branchParam (hcyc : ∀ s, w.perm.SameCycle κ₀ s) (j : Fin k)
    (b : Bool) :
    (strandPerm (w.top.take (hw.idx j)) (lapStrand w.top κ₀
      (Function.minimalPeriod w.perm κ₀ * w.branchParam κ₀ j b))).val =
      (w.get (hw.idx j)).1.val + if b then 0 else 1 := by
  rw [hw.lapStrand_branchParam κ₀ hcyc j b, strandPerm_take_slotAt]

/-- The parameters of the passages lie in one period. -/
theorem IsMarked.branchParam_mem (hcyc : ∀ s, w.perm.SameCycle κ₀ s) (j : Fin k) (b : Bool) :
    0 ≤ w.branchParam κ₀ j b ∧ w.branchParam κ₀ j b < 2 * Real.pi := by
  have hlen := hw.length_pos j
  have hN : (0 : ℝ) < (Function.minimalPeriod w.perm κ₀ : ℕ) := by
    exact_mod_cast minimalPeriod_pos w.perm κ₀
  have hτ := (turnFrom_spec (hcyc (w.slotAt (hw.idx j) b))).2
  have hτ' : ((turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) : ℕ) : ℝ) + 1 ≤
      (Function.minimalPeriod w.perm κ₀ : ℕ) := by exact_mod_cast hτ
  have hm : (w.markIdx j : ℝ) + 1 ≤ w.length := by exact_mod_cast hw.markIdx_lt j
  have hpi := Real.pi_pos
  rw [branchParam, hw.foot_eq κ₀ j b]
  push_cast
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have h3 : ((turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) : ℕ) : ℝ) * w.length +
        (w.markIdx j : ℝ) + 1 / 2 < (Function.minimalPeriod w.perm κ₀ : ℕ) * w.length := by
      nlinarith [mul_le_mul_of_nonneg_right hτ' hlen.le]
    exact mul_lt_mul_of_pos_left h3 (by positivity)

end Marked


/-! ### Passages through the middle of a letter -/

/-- The generator of a letter of the generator word of a marked word. -/
theorem get_top_fst (w : MarkedWord n k) (l : Fin w.length) :
    (w.top.get (l.cast (length_top w).symm)).1 = (w.get l).1 :=
  congrArg Prod.fst (get_resolve w (fun _ => true) l)

/-- At the angle `θ` the closed strand of the slot `κ` is half way through the letter number
`l`, which it has entered at the left position (`b` true) or at the right position (`b`
false). -/
def IsPass (w : MarkedWord n k) (κ : Fin n) (θ : ℝ) (l : Fin w.length) (b : Bool) : Prop :=
  lapDepth w.top θ = l + 1 / 2 ∧
    (strandPerm (w.top.take l) (lapStrand w.top κ θ)).val = (w.get l).1.val + if b then 0 else 1

section Pass

variable {w : MarkedWord n k} {κ : Fin n} {θ : ℝ} {l : Fin w.length} {b : Bool}

/-- Half way through a generator the strand from the left is at the height `-1 / 2` and the
strand from the right at the height `1 / 2`. -/
theorem IsPass.midHeight_eq (h : w.IsPass κ θ l b) :
    midHeight w κ θ l = if b then -(1 / 2) else 1 / 2 := by
  obtain ⟨hd, hp⟩ := h
  have e : lapDepth w.top θ - l = 1 / 2 := by rw [hd]; ring
  rw [midHeight, e]
  cases b
  · rw [halfTurn_right_im _ (by simpa using hp), crossBump_half]
    simp
  · rw [halfTurn_left_im _ (by simpa using hp), crossBump_half]
    simp

/-- The height of a closed strand half way through a letter: half the value of the sign of the
letter, below the middle for the strand from the left and above it for the strand from the
right. -/
theorem IsPass.height_eq (h : w.IsPass κ θ l b) (u : Fin k → ℝ) :
    height w κ u θ = markSign u (w.get l).2 * if b then -(1 / 2) else 1 / 2 := by
  rw [height_eq_markSign_mul w κ u θ l (by rw [h.1]; linarith) (by rw [h.1]; linarith),
    h.midHeight_eq]

/-- The distance from the axis of a closed strand half way through a letter. -/
theorem IsPass.radius_eq (h : w.IsPass κ θ l b) :
    (strandPos w.top κ θ).1 = (n : ℝ) - ((w.get l).1.val + 1 / 2) := by
  obtain ⟨hd, hp⟩ := h
  have hp' : (strandPerm (w.top.take (l.cast (length_top w).symm)) (lapStrand w.top κ θ)).val =
        (w.top.get (l.cast (length_top w).symm)).1.val ∨
      (strandPerm (w.top.take (l.cast (length_top w).symm)) (lapStrand w.top κ θ)).val =
        (w.top.get (l.cast (length_top w).symm)).1.val + 1 := by
    rw [get_top_fst]
    cases b
    · exact Or.inr (by simpa using hp)
    · exact Or.inl (by simpa using hp)
  have h := strand_mid_re w.top (lapStrand w.top κ θ) (l.cast (length_top w).symm) hp'
  rw [get_top_fst] at h
  rw [strandPos_eq_pagePos, hd]
  simp only [pagePos]
  rw [show ((l : ℕ) : ℝ) = ((l.cast (length_top w).symm : Fin w.top.length) : ℕ) from rfl, h]

/-- The position of a closed strand half way through a letter, when the marks have the values
`u`. -/
theorem IsPass.famPos_eq (h : w.IsPass κ θ l b) (u : Fin k → ℝ) :
    famPos w u κ θ = ((n : ℝ) - ((w.get l).1.val + 1 / 2),
      markSign u (w.get l).2 * if b then -(1 / 2) else 1 / 2) :=
  Prod.ext h.radius_eq (h.height_eq u)

end Pass

/-- The value of the sign of a letter vanishes only for a mark with the value zero. -/
theorem markSign_eq_zero {u : Fin k → ℝ} {x : Bool ⊕ Fin k} (h : markSign u x = 0) :
    ∃ j, x = Sum.inr j ∧ u j = 0 := by
  cases x with
  | inl b => cases b <;> simp [markSign] at h
  | inr j => exact ⟨j, rfl, h⟩

/-- The generator word of a marked word with one cycle has a closed braid with one component,
which starts in any given slot. -/
theorem exists_isClosedBraidFrom_top (w : MarkedWord n k) (κ₀ : Fin n)
    (hcyc : ∀ s, w.perm.SameCycle κ₀ s) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraidFrom w.top (fun _ : Fin 1 => κ₀) L :=
  ⟨_, isClosedBraidFrom_closedBraid w.top (fun _ : Fin 1 => κ₀)
    fun x => ⟨0, hcyc x, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Two passages of the closed strand through the same letter at the same position are the same
point of the closed strand. -/
theorem IsPass.samePt {w : MarkedWord n k} {κ₀ : Fin n} (hcyc : ∀ s, w.perm.SameCycle κ₀ s)
    {s t : ℝ} {l : Fin w.length} {b : Bool}
    (hs : w.IsPass κ₀ (Function.minimalPeriod w.perm κ₀ * s) l b)
    (ht : w.IsPass κ₀ (Function.minimalPeriod w.perm κ₀ * t) l b) : SamePt s t := by
  obtain ⟨L, h₀⟩ := exists_isClosedBraidFrom_top w κ₀ hcyc
  have hlen : (0 : ℝ) < w.top.length := by
    rw [length_top]
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have hfr : Int.fract (Function.minimalPeriod w.perm κ₀ * s / (2 * Real.pi)) =
      Int.fract (Function.minimalPeriod w.perm κ₀ * t / (2 * Real.pi)) := by
    have h := hs.1.trans ht.1.symm
    rw [lapDepth, lapDepth] at h
    exact mul_left_cancel₀ hlen.ne' h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hfr
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hang : ∃ a : ℤ, (Function.minimalPeriod w.perm κ₀ : ℝ) * s -
      Function.minimalPeriod w.perm κ₀ * t = a * (2 * Real.pi) := by
    refine ⟨z, ?_⟩
    field_simp at hz
    linarith
  have hstr : lapStrand w.top κ₀ (Function.minimalPeriod w.perm κ₀ * s) =
      lapStrand w.top κ₀ (Function.minimalPeriod w.perm κ₀ * t) :=
    (strandPerm (w.top.take l)).injective (Fin.ext (hs.2.trans ht.2.symm))
  exact ((h₀.sameParam_iff 0 0 s t).2 ⟨hang, hstr⟩).2

section Marked

variable {w : MarkedWord n k} (hw : w.IsMarked) (κ₀ : Fin n)
  (hcyc : ∀ s, w.perm.SameCycle κ₀ s)

include hw hcyc

/-- At its parameter the closed strand passes through the letter with the mark. -/
theorem IsMarked.isPass_branchParam (j : Fin k) (b : Bool) :
    w.IsPass κ₀ (Function.minimalPeriod w.perm κ₀ * w.branchParam κ₀ j b) (hw.idx j) b :=
  ⟨hw.lapDepth_branchParam κ₀ j b, hw.strandPerm_take_branchParam κ₀ hcyc j b⟩

/-- The point of a passage through the letter with the mark `j`, when the marks have the values
`u`. -/
theorem IsMarked.curve_branchParam (u : Fin k → ℝ) (j : Fin k) (b : Bool) :
    curve w κ₀ u (w.branchParam κ₀ j b) =
      cyl ((n : ℝ) - ((w.get (hw.idx j)).1.val + 1 / 2), u j * if b then -(1 / 2) else 1 / 2)
        (2 * Real.pi * (((w.markIdx j : ℝ) + 1 / 2) / w.length)) := by
  have hp := hw.isPass_branchParam κ₀ hcyc j b
  have hfam := hp.famPos_eq u
  rw [hw.get_idx j] at hfam
  have hang : 2 * Real.pi * ((turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) : ℕ) +
      ((w.markIdx j : ℝ) + 1 / 2) / w.length) =
      2 * Real.pi * (((w.markIdx j : ℝ) + 1 / 2) / w.length) +
        ((turnFrom w.perm κ₀ (w.slotAt (hw.idx j) b) : ℕ) : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [curve, hfam, hw.angle_branchParam κ₀ j b, hang, cyl_add_int_mul_two_pi]
  rfl

/-- **The double points of the closed strands.** When the marks have the values `u`, two
parameters have the same image exactly when they are the same point of the circle or the two
passages through the letter of a mark with the value zero. -/
theorem IsMarked.curve_eq_iff (u : Fin k → ℝ) (s t : ℝ) :
    curve w κ₀ u s = curve w κ₀ u t ↔
      SamePt s t ∨ ∃ j, u j = 0 ∧
        IsChordPair (fun j => w.branchParam κ₀ j true) (fun j => w.branchParam κ₀ j false)
          j s t := by
  constructor
  · intro h
    obtain ⟨hp, ha⟩ := cyl_eq_cyl (famPos_fst_pos w u κ₀ _) (famPos_fst_pos w u κ₀ _) h
    obtain ⟨L, h₀⟩ := exists_isClosedBraidFrom_top w κ₀ hcyc
    by_cases hsp : Diagram.SameParam (0 : Fin 1) 0 s t
    · exact Or.inl hsp.2
    · right
      have hv : Diagram.vertProj (L 0 s) = Diagram.vertProj (L 0 t) := by
        rw [h₀.2 0 s, h₀.2 0 t, vertProj_cyl_eq_iff
          (lt_of_lt_of_le one_pos (one_le_strandPos_fst w.top κ₀ _))
          (lt_of_lt_of_le one_pos (one_le_strandPos_fst w.top κ₀ _))]
        have h1 : (famPos w u κ₀ (Function.minimalPeriod w.perm κ₀ * s)).1 =
            (famPos w u κ₀ (Function.minimalPeriod w.perm κ₀ * t)).1 := congrArg Prod.fst hp
        exact ⟨h1, ha⟩
      obtain ⟨-, l, hl, hside⟩ := (h₀.vertProj_eq_and_not_sameParam_iff 0 0 s t).1 ⟨hv, hsp⟩
      simp only [strandPerm_top] at hl hside
      have hl' : lapDepth w.top (Function.minimalPeriod w.perm κ₀ * t) = l + 1 / 2 :=
        (h₀.lapDepth_eq_of_angle (i := 0) (j := 0) ha).trans hl
      have hg : (w.top.get l).1 = (w.get (l.cast (length_top w))).1 :=
        get_top_fst w (l.cast (length_top w))
      rw [hg] at hside
      have key : ∀ (b : Bool) (s t : ℝ),
          w.IsPass κ₀ (Function.minimalPeriod w.perm κ₀ * s) (l.cast (length_top w)) b →
          w.IsPass κ₀ (Function.minimalPeriod w.perm κ₀ * t) (l.cast (length_top w)) (!b) →
          height w κ₀ u (Function.minimalPeriod w.perm κ₀ * s) =
            height w κ₀ u (Function.minimalPeriod w.perm κ₀ * t) →
          ∃ j, u j = 0 ∧ SamePt s (w.branchParam κ₀ j b) ∧
            SamePt t (w.branchParam κ₀ j !b) := by
        intro b s t hs ht hh
        rw [hs.height_eq u, ht.height_eq u] at hh
        have h0 : markSign u (w.get (l.cast (length_top w))).2 = 0 := by
          generalize markSign u (w.get (l.cast (length_top w))).2 = m at hh
          cases b <;> simp at hh <;> linarith
        obtain ⟨j, hj, huj⟩ := markSign_eq_zero h0
        have hlj := hw.idx_eq hj
        rw [hlj] at hs ht
        exact ⟨j, huj, hs.samePt hcyc (hw.isPass_branchParam κ₀ hcyc j b),
          ht.samePt hcyc (hw.isPass_branchParam κ₀ hcyc j (!b))⟩
      have hh := congrArg Prod.snd hp
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨j, huj, hs, ht⟩ := key true s t ⟨hl, by simpa using h1⟩
          ⟨hl', by simpa using h2⟩ hh
        exact ⟨j, huj, Or.inl ⟨hs, ht⟩⟩
      · obtain ⟨j, huj, hs, ht⟩ := key false s t ⟨hl, by simpa using h1⟩
          ⟨hl', by simpa using h2⟩ hh
        exact ⟨j, huj, Or.inr ⟨hs, ht⟩⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact h.apply_eq (periodic_curve w κ₀ u)
    · have key : curve w κ₀ u (w.branchParam κ₀ j true) =
          curve w κ₀ u (w.branchParam κ₀ j false) := by
        rw [hw.curve_branchParam κ₀ hcyc u j true, hw.curve_branchParam κ₀ hcyc u j false, hj]
        simp
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1.apply_eq (periodic_curve w κ₀ u), h2.apply_eq (periodic_curve w κ₀ u)]
        exact key
      · rw [h1.apply_eq (periodic_curve w κ₀ u), h2.apply_eq (periodic_curve w κ₀ u)]
        exact key.symm

end Marked


/-! ### The walls: a mark with the value zero -/

/-- A point whose height changes at the speed `c` moves vertically at that speed. -/
theorem hasDerivAt_cyl_height (r c θ s : ℝ) :
    HasDerivAt (fun s : ℝ => cyl (r, s * c) θ) (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3)) s := by
  have h : (fun s : ℝ => cyl (r, s * c) θ) =
      fun s => cyl (r, 0) θ + s • (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3)) := by
    funext s
    ext i
    fin_cases i <;> simp [cyl]
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const
    (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3))).const_add (cyl (r, 0) θ)

section Marked

variable {w : MarkedWord n k} (hw : w.IsMarked) (κ₀ : Fin n)
  (hcyc : ∀ s, w.perm.SameCycle κ₀ s)

include hw hcyc

/-- As the value of the mark `j` grows, the passage through its letter at the left position
moves down, away from the passage at the right position, at unit speed. -/
theorem IsMarked.sepVel_curve (u : Fin k → ℝ) (j : Fin k) :
    sepVel (curve w κ₀) (fun j => w.branchParam κ₀ j true) (fun j => w.branchParam κ₀ j false)
      u j = !₂[0, 0, -1] := by
  have h : ∀ b : Bool,
      deriv (fun s => curve w κ₀ (Function.update u j s) (w.branchParam κ₀ j b)) 0 =
        !₂[0, 0, if b then -(1 / 2) else 1 / 2] := by
    intro b
    have e : (fun s => curve w κ₀ (Function.update u j s) (w.branchParam κ₀ j b)) =
        fun s : ℝ => cyl ((n : ℝ) - ((w.get (hw.idx j)).1.val + 1 / 2),
          s * if b then -(1 / 2) else 1 / 2)
          (2 * Real.pi * (((w.markIdx j : ℝ) + 1 / 2) / w.length)) := by
      funext s
      rw [hw.curve_branchParam κ₀ hcyc _ j b, Function.update_self]
    rw [e]
    exact (hasDerivAt_cyl_height _ _ _ 0).deriv
  unfold sepVel
  rw [h true, h false]
  ext i
  fin_cases i <;> simp
  norm_num

/-- **The walls are crossed positively.** The velocities of the passages through the letter of
a mark at the left and at the right position, followed by the velocity at which the first
leaves the second as the value of the mark grows, form a positive basis. -/
theorem IsMarked.tripleProduct_curve_pos (u : Fin k → ℝ) (j : Fin k) :
    0 < Knot.tripleProduct (deriv (curve w κ₀ u) (w.branchParam κ₀ j true))
      (deriv (curve w κ₀ u) (w.branchParam κ₀ j false))
      (sepVel (curve w κ₀) (fun j => w.branchParam κ₀ j true)
        (fun j => w.branchParam κ₀ j false) u j) := by
  obtain ⟨L, h₀⟩ := exists_isClosedBraidFrom_top w κ₀ hcyc
  have hP : ContDiff ℝ ∞ (famPos w u κ₀) :=
    (contDiff_famPos w κ₀).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ t, deriv (curve w κ₀ u) t 0 = deriv (L 0) t 0 ∧
      deriv (curve w κ₀ u) t 1 = deriv (L 0) t 1 := by
    intro t
    have hL : (L 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t : ℝ =>
        cyl (strandPos w.top κ₀ (Function.minimalPeriod w.perm κ₀ * t))
          (Function.minimalPeriod w.perm κ₀ * t) := funext (h₀.2 0)
    obtain ⟨x0, x1⟩ := deriv_cyl_apply hP (Function.minimalPeriod w.perm κ₀ : ℝ) t
    obtain ⟨y0, y1⟩ := deriv_cyl_apply (contDiff_strandPos w.top κ₀)
      (Function.minimalPeriod w.perm κ₀ : ℝ) t
    rw [hL]
    exact ⟨x0.trans y0.symm, x1.trans y1.symm⟩
  have hang : ∃ a : ℤ, (Function.minimalPeriod w.perm κ₀ : ℝ) * w.branchParam κ₀ j true -
      Function.minimalPeriod w.perm κ₀ * w.branchParam κ₀ j false = a * (2 * Real.pi) := by
    refine ⟨(turnFrom w.perm κ₀ (w.slotAt (hw.idx j) true) : ℤ) -
      (turnFrom w.perm κ₀ (w.slotAt (hw.idx j) false) : ℤ), ?_⟩
    rw [hw.angle_branchParam κ₀ j true, hw.angle_branchParam κ₀ j false]
    push_cast
    ring
  have hi := hw.strandPerm_take_branchParam κ₀ hcyc j true
  have hj := hw.strandPerm_take_branchParam κ₀ hcyc j false
  rw [← get_top_fst] at hi hj
  simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hi hj
  have hneg := h₀.planeDet_deriv_neg (i := 0) (j := 0) hang
    ((hw.idx j).cast (length_top w).symm) (hw.lapDepth_branchParam κ₀ j true) hi hj
  rw [hw.sepVel_curve κ₀ hcyc u j, tripleProduct_eq, (hd _).1, (hd _).2, (hd _).1, (hd _).2]
  simp only [Diagram.planeDet, Diagram.vertProj] at hneg
  simp at hneg ⊢
  linarith

end Marked


/-! ### The feet of the chords -/

section Marked

variable {w : MarkedWord n k} (hw : w.IsMarked) (κ₀ : Fin n)
  (hcyc : ∀ s, w.perm.SameCycle κ₀ s)

include hw

/-- The parameters of the passages come in the order of the feet. -/
theorem IsMarked.branchParam_le_iff (j : Fin k) (b : Bool) (j' : Fin k) (b' : Bool) :
    w.branchParam κ₀ j b ≤ w.branchParam κ₀ j' b' ↔ w.foot κ₀ j b ≤ w.foot κ₀ j' b' := by
  have hlen := hw.length_pos j
  have hN : (0 : ℝ) < (Function.minimalPeriod w.perm κ₀ : ℕ) := by
    exact_mod_cast minimalPeriod_pos w.perm κ₀
  have hpi := Real.pi_pos
  rw [branchParam, branchParam, div_le_div_iff_of_pos_right (mul_pos hN hlen),
    mul_le_mul_iff_right₀ (by positivity), add_le_add_iff_right, Nat.cast_le]

include hcyc

/-- The parameters of the passages through the letters with a mark are pairwise distinct points
of the circle. -/
theorem IsMarked.isChordParams :
    IsChordParams (fun j => w.branchParam κ₀ j true) (fun j => w.branchParam κ₀ j false) := by
  have key : ∀ (j j' : Fin k) (b b' : Bool),
      SamePt (w.branchParam κ₀ j b) (w.branchParam κ₀ j' b') → j = j' ∧ b = b' := by
    intro j j' b b' h
    have h1 := hw.branchParam_mem κ₀ hcyc j b
    have h2 := hw.branchParam_mem κ₀ hcyc j' b'
    have he : w.branchParam κ₀ j b = w.branchParam κ₀ j' b' :=
      h.eq_of_abs_sub_lt (by rw [abs_lt]; constructor <;> linarith)
    exact hw.foot_injective κ₀ hcyc (le_antisymm
      ((hw.branchParam_le_iff κ₀ j b j' b').1 he.le)
      ((hw.branchParam_le_iff κ₀ j' b' j b).1 he.ge))
  exact ⟨fun j j' h => (key j j' true true h).1, fun j j' h => (key j j' false false h).1,
    fun j j' h => by simpa using (key j j' true false h).2⟩

/-- The chord diagram of the parameters of the passages is the chord diagram of the closure of
the marked word. -/
theorem IsMarked.ofEndpoints_branchParam :
    ChordDiagram.ofEndpoints (fun (j : Fin k) (c : Bool) => ((0 : Fin 1),
      toIcoMod Real.two_pi_pos 0
        (if c then w.branchParam κ₀ j true else w.branchParam κ₀ j false))) =
      w.chordDiagramFrom κ₀ := by
  have e : ∀ (j : Fin k) (c : Bool), toIcoMod Real.two_pi_pos 0
      (if c then w.branchParam κ₀ j true else w.branchParam κ₀ j false) =
        w.branchParam κ₀ j c := by
    intro j c
    have hm := hw.branchParam_mem κ₀ hcyc j c
    have hc : (if c then w.branchParam κ₀ j true else w.branchParam κ₀ j false) =
        w.branchParam κ₀ j c := by cases c <;> rfl
    rw [hc, toIcoMod_eq_self]
    exact ⟨hm.1, by simpa using hm.2⟩
  refine ChordDiagram.ofEndpoints_congr (fun _ _ => rfl) fun j c j' c' _ => ?_
  show toIcoMod Real.two_pi_pos 0 _ ≤ toIcoMod Real.two_pi_pos 0 _ ↔
    (w.foot κ₀ j c : ℝ) ≤ (w.foot κ₀ j' c' : ℝ)
  rw [e, e, hw.branchParam_le_iff κ₀ j c j' c', Nat.cast_le]

/-- **The closed strands form a positive unfolding.** The closed curves of a marked word with
one cycle whose marks have real values form a positive unfolding, on the whole space of
values, of the curve in which all the values are zero. -/
theorem IsMarked.isPosUnfOn_curve (δ : ℝ) :
    IsPosUnfOn δ (curve w κ₀) (fun j => w.branchParam κ₀ j true)
      (fun j => w.branchParam κ₀ j false) :=
  ⟨contDiff_curve w κ₀, fun u t => periodic_curve w κ₀ u t, fun u _ =>
    ⟨deriv_curve_ne_zero w κ₀ u, hw.curve_eq_iff κ₀ hcyc u,
      fun j _ => hw.tripleProduct_curve_pos κ₀ hcyc u j⟩⟩

end Marked

universe u

/-- **Realisation of marked words.** Every marked word whose strands form one cycle presents a
singular closed curve in `ℝ³`, with one double point for each mark: the chord diagram of the
parameters of the double points is the chord diagram of the closure of the word, and the value
on the curve of every isotopy invariant `v` of knots is the alternating sum of `v` over the
closures of the braid words of the marked word. -/
theorem exists_isSingCurve (w : MarkedWord n k) (hw : w.IsMarked) (x₀ : Fin n)
    (hx : ∀ x, w.perm.SameCycle x₀ x) :
    ∃ (κ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin k → ℝ),
      IsChordParams a b ∧ IsSingCurve κ a b ∧
      ChordDiagram.ofEndpoints (fun (j : Fin k) (c : Bool) =>
        ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (if c then a j else b j))) =
          w.chordDiagramFrom x₀ ∧
      ∀ (A : Type u) [AddCommGroup A]
        (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
        (∀ L L', L.IsotopicB L' → v L = v L') →
        ∀ g : List (Fin (n - 1) × Bool) → A,
          (∀ u L, IsClosure (BraidGroup.mk n (FreeGroup.mk u)) L → g u = v L) →
          singVal (curveVal v) κ a b = w.altSum g := by
  have hX := hw.isPosUnfOn_curve x₀ hx 2
  refine ⟨curve w x₀ 0, fun j => w.branchParam x₀ j true, fun j => w.branchParam x₀ j false,
    hw.isChordParams x₀ hx, hX.isSingCurve two_pos, hw.ofEndpoints_branchParam x₀ hx, ?_⟩
  intro A _ v hv g hg
  rw [← cornerSum_eq_singVal (isIsotopyInvariant_curveVal hv) hX one_pos one_lt_two]
  unfold cornerSum altSum
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  have hf : ∀ x : Fin n, ∃! c : Fin 1,
      (strandPerm (w.resolve ε)).SameCycle ((fun _ : Fin 1 => x₀) c) x := fun x =>
    ⟨0, by rw [strandPerm_resolve]; exact hx x, fun _ _ => Subsingleton.elim _ _⟩
  have hL : curve w x₀ (cubeCorner 1 ε) =
      closedBraid (w.resolve ε) (fun _ : Fin 1 => x₀) hf 0 := by
    funext t
    rw [closedBraid_apply, strandPerm_resolve]
    exact curve_cubeCorner w x₀ ε t
  rw [hL, curveVal_link, hg (w.resolve ε) _
    (isClosure_of_isClosedBraid (isClosedBraid_closedBraid _ _ hf))]

end MarkedWord

end Braid
