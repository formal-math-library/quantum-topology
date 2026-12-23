/-
A rotation of space about the vertical lines through finitely many points on the end lines of a
box.
-/
import Canon.Models.EndFraming.Basic

/-!
# Turning space about the end points of a tangle

Let `p i` be finitely many different points on the two end lines of a box. The map
`spaceTurn w p θ` turns a small ball about each of them by the angle `θ` about the vertical line
through its centre; the angle dies out towards the boundary of a larger ball, and outside these
balls nothing moves. All balls are disjoint and do not reach the sides of the box, as their radius
is a smooth function of the points. So the maps with the same points form a one-parameter group
of diffeomorphisms of space, they carry the open box to itself and fix the points `p i`, and their
derivative at `p i` is the rotation by `θ`.

## Main results

* `spaceTurn_spaceTurn`, `spaceTurn_zero`: the maps form a one-parameter group.
* `spaceTurn_mem_openBox`, `spaceTurn_end`: they preserve the open box and fix the points.
* `fderiv_spaceTurn_end`: their derivative at the points is the rotation by the given angle.
* `contDiff_spaceTurn`: they depend smoothly on the points, on the angle and on the argument.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.EndVector

/-- The square of the Euclidean length of a vector of space. -/
def lengthSq (v : ℝ × ℝ × ℝ) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

/-- Squares of lengths are not negative. -/
theorem lengthSq_nonneg (v : ℝ × ℝ × ℝ) : 0 ≤ lengthSq v := by
  unfold lengthSq
  positivity

/-- A vector that is not zero has a positive length. -/
theorem lengthSq_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < lengthSq v := by
  refine (lengthSq_nonneg v).lt_of_ne fun h => hv ?_
  unfold lengthSq at h
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h3 : v.2.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Rotations about the vertical axis keep the length. -/
theorem lengthSq_turn (φ : ℝ) (v : ℝ × ℝ × ℝ) : lengthSq (Curve.turn φ v) = lengthSq v := by
  unfold lengthSq
  rw [Curve.turn_fst_sq_add, Curve.turn_snd_snd]

/-- The square of the length of a difference is at most twice the sum of the squares. -/
theorem lengthSq_sub_le (u v : ℝ × ℝ × ℝ) :
    lengthSq (u - v) ≤ 2 * lengthSq u + 2 * lengthSq v := by
  simp only [lengthSq, Prod.fst_sub, Prod.snd_sub]
  nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2.1 + v.2.1), sq_nonneg (u.2.2 + v.2.2)]

/-- The square of the length of a smooth vector is smooth. -/
theorem contDiff_lengthSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ × ℝ × ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun e => lengthSq (u e) :=
  (((contDiff_fst.comp hu).pow 2).add ((contDiff_fst.comp (contDiff_snd.comp hu)).pow 2)).add
    ((contDiff_snd.comp (contDiff_snd.comp hu)).pow 2)

variable {ι : Type*} [Fintype ι] {w h : ℝ} {p : ι → ℝ × ℝ × ℝ}

/-- The inverse square of the radius of the balls about the points `p i` that are turned. It is
so large that the balls are disjoint and stay away from the sides of the box of width `w`. -/
noncomputable def sharpness (w : ℝ) (p : ι → ℝ × ℝ × ℝ) : ℝ :=
  4 * (1 + ∑ i, ∑ j, (lengthSq (p i - p j))⁻¹ +
    ∑ i, (((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹))

/-- The inverse square of the radius is at least `4`. -/
theorem four_le_sharpness (w : ℝ) (p : ι → ℝ × ℝ × ℝ) : 4 ≤ sharpness w p := by
  have h1 : 0 ≤ ∑ i, ∑ j, (lengthSq (p i - p j))⁻¹ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => inv_nonneg.2 (lengthSq_nonneg _)
  have h2 : 0 ≤ ∑ i, (((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹) :=
    Finset.sum_nonneg fun i _ => by positivity
  unfold sharpness
  linarith

/-- Two different points have at least twice the distance of the radius. -/
theorem four_le_sharpness_mul_lengthSq (w : ℝ) {i j : ι} (hij : p i ≠ p j) :
    4 ≤ sharpness w p * lengthSq (p i - p j) := by
  have h0 : 0 < lengthSq (p i - p j) := lengthSq_pos (sub_ne_zero.2 hij)
  have h1 : (lengthSq (p i - p j))⁻¹ ≤ ∑ i, ∑ j, (lengthSq (p i - p j))⁻¹ :=
    (Finset.single_le_sum (f := fun j => (lengthSq (p i - p j))⁻¹)
      (fun j _ => inv_nonneg.2 (lengthSq_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (lengthSq (p i - p j))⁻¹)
        (fun i _ => Finset.sum_nonneg fun j _ => inv_nonneg.2 (lengthSq_nonneg _))
        (Finset.mem_univ i))
  have h2 : 0 ≤ ∑ i, (((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h3 : 4 * (lengthSq (p i - p j))⁻¹ ≤ sharpness w p := by
    unfold sharpness
    linarith
  calc (4 : ℝ) = 4 * (lengthSq (p i - p j))⁻¹ * lengthSq (p i - p j) := by
        rw [mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 h0.le

/-- The balls do not reach the sides of the box. -/
theorem four_le_sharpness_mul_sq {i : ι} (hp : p i ∈ endLines w h) :
    4 ≤ sharpness w p * (p i).1 ^ 2 ∧ 4 ≤ sharpness w p * (w - (p i).1) ^ 2 := by
  have h1 : 0 ≤ ∑ i, ∑ j, (lengthSq (p i - p j))⁻¹ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => inv_nonneg.2 (lengthSq_nonneg _)
  have h2 : ((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹ ≤
      ∑ i, (((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹) :=
    Finset.single_le_sum (f := fun i => ((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹)
      (fun i _ => by positivity) (Finset.mem_univ i)
  have h3 : 0 < (p i).1 ^ 2 := pow_pos hp.1 2
  have h4 : 0 < (w - (p i).1) ^ 2 := pow_pos (sub_pos.2 hp.2.1) 2
  have h5 : 0 < ((p i).1 ^ 2)⁻¹ := inv_pos.2 h3
  have h6 : 0 < ((w - (p i).1) ^ 2)⁻¹ := inv_pos.2 h4
  constructor
  · have h7 : 4 * ((p i).1 ^ 2)⁻¹ ≤ sharpness w p := by
      unfold sharpness
      linarith
    calc (4 : ℝ) = 4 * ((p i).1 ^ 2)⁻¹ * (p i).1 ^ 2 := by
          rw [mul_assoc, inv_mul_cancel₀ h3.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 h3.le
  · have h7 : 4 * ((w - (p i).1) ^ 2)⁻¹ ≤ sharpness w p := by
      unfold sharpness
      linarith
    calc (4 : ℝ) = 4 * ((w - (p i).1) ^ 2)⁻¹ * (w - (p i).1) ^ 2 := by
          rw [mul_assoc, inv_mul_cancel₀ h4.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 h4.le

/-- The share of the rotation about the point `p i` that is made at the point `x`: it is `1` near
`p i` and `0` outside the ball about `p i`. -/
noncomputable def share (w : ℝ) (p : ι → ℝ × ℝ × ℝ) (i : ι) (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (sharpness w p * lengthSq (x - p i)))

/-- Where a share of a rotation is made, the point lies in the ball. -/
theorem mul_lengthSq_lt_one {i : ι} {x : ℝ × ℝ × ℝ} (hx : share w p i x ≠ 0) :
    sharpness w p * lengthSq (x - p i) < 1 := by
  by_contra hcon
  exact hx (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hcon]))

/-- At no point shares of two rotations are made. -/
theorem share_eq_zero_of_ne (hp : Function.Injective p) {i j : ι} {x : ℝ × ℝ × ℝ}
    (hx : share w p i x ≠ 0) (hij : i ≠ j) : share w p j x = 0 := by
  by_contra hj
  have h1 := mul_lengthSq_lt_one hx
  have h2 := mul_lengthSq_lt_one hj
  have h3 := four_le_sharpness_mul_lengthSq w (p := p) (hp.ne hij.symm)
  have h4 : lengthSq (p j - p i) ≤ 2 * lengthSq (x - p i) + 2 * lengthSq (x - p j) := by
    have := lengthSq_sub_le (x - p i) (x - p j)
    rwa [sub_sub_sub_cancel_left] at this
  have h5 : 0 ≤ sharpness w p := by linarith [four_le_sharpness w p]
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

/-- The map of space that turns the small balls about the points `p i` by the angle `θ` about the
vertical lines through the centres. -/
noncomputable def spaceTurn (w : ℝ) (p : ι → ℝ × ℝ × ℝ) (θ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  x + ∑ i, (Curve.turn (θ * share w p i x) (x - p i) - (x - p i))

/-- Outside the balls nothing moves. -/
theorem spaceTurn_of_forall {x : ℝ × ℝ × ℝ} (hx : ∀ i, share w p i x = 0) (θ : ℝ) :
    spaceTurn w p θ x = x := by
  simp [spaceTurn, hx, Curve.turn_zero]

/-- In the ball about `p i` the map is a rotation about the vertical line through `p i`. -/
theorem spaceTurn_of_ne_zero (hp : Function.Injective p) {i : ι} {x : ℝ × ℝ × ℝ}
    (hx : share w p i x ≠ 0) (θ : ℝ) :
    spaceTurn w p θ x = p i + Curve.turn (θ * share w p i x) (x - p i) := by
  unfold spaceTurn
  rw [Finset.sum_eq_single i]
  · abel
  · intro j _ hj
    rw [share_eq_zero_of_ne hp hx hj.symm, mul_zero, Curve.turn_zero, sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The share of the rotation about a point is the same at the image of a point. -/
theorem share_spaceTurn (hp : Function.Injective p) {i : ι} {x : ℝ × ℝ × ℝ}
    (hx : share w p i x ≠ 0) (θ : ℝ) : share w p i (spaceTurn w p θ x) = share w p i x := by
  conv_lhs => rw [spaceTurn_of_ne_zero hp hx, share]
  rw [add_sub_cancel_left, lengthSq_turn, share]

/-- Turning by two angles is turning by their sum. -/
theorem spaceTurn_spaceTurn (hp : Function.Injective p) (φ θ : ℝ) (x : ℝ × ℝ × ℝ) :
    spaceTurn w p φ (spaceTurn w p θ x) = spaceTurn w p (φ + θ) x := by
  by_cases hx : ∀ i, share w p i x = 0
  · rw [spaceTurn_of_forall hx, spaceTurn_of_forall hx, spaceTurn_of_forall hx]
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    have h1 := share_spaceTurn hp hi θ
    have h2 : share w p i (spaceTurn w p θ x) ≠ 0 := by
      rw [h1]
      exact hi
    rw [spaceTurn_of_ne_zero hp h2, h1, spaceTurn_of_ne_zero hp hi, spaceTurn_of_ne_zero hp hi,
      add_sub_cancel_left, Curve.turn_turn, add_mul]

/-- Turning by the angle zero moves nothing. -/
theorem spaceTurn_zero (w : ℝ) (p : ι → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) : spaceTurn w p 0 x = x := by
  simp [spaceTurn, Curve.turn_zero]

/-- The points stay where they are. -/
theorem spaceTurn_end (hp : Function.Injective p) (θ : ℝ) (i : ι) :
    spaceTurn w p θ (p i) = p i := by
  have h1 : share w p i (p i) ≠ 0 := by
    have : share w p i (p i) = 1 := Real.smoothTransition.one_of_one_le (by simp [lengthSq])
    rw [this]
    exact one_ne_zero
  rw [spaceTurn_of_ne_zero hp h1, sub_self]
  simp [Curve.turn]

/-- The map keeps the open box. -/
theorem spaceTurn_mem_openBox (hp : Function.Injective p) (hm : ∀ i, p i ∈ endLines w h) (θ : ℝ)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ openBox w h) : spaceTurn w p θ x ∈ openBox w h := by
  by_cases hs : ∀ i, share w p i x = 0
  · rwa [spaceTurn_of_forall hs]
  · obtain ⟨i, hi⟩ := not_forall.1 hs
    have h1 : share w p i (spaceTurn w p θ x) ≠ 0 := by
      rw [share_spaceTurn hp hi]
      exact hi
    have h2 := mul_lengthSq_lt_one h1
    have hz : (spaceTurn w p θ x).2.2 = x.2.2 := by
      rw [spaceTurn_of_ne_zero hp hi]
      simp [Curve.turn]
    obtain ⟨h3, h4⟩ := four_le_sharpness_mul_sq (p := p) (hm i)
    have h5 := four_le_sharpness w p
    obtain ⟨m1, m2, m3, -⟩ := hm i
    obtain ⟨-, -, -, -, x5, x6⟩ := hx
    obtain ⟨y, hy⟩ : ∃ y, y = spaceTurn w p θ x := ⟨_, rfl⟩
    rw [← hy] at h2 hz ⊢
    have hS : 0 < sharpness w p := by linarith
    have e : lengthSq (y - p i) = (y.1 - (p i).1) ^ 2 + y.2.1 ^ 2 + (y.2.2 - (p i).2.2) ^ 2 := by
      simp [lengthSq, m3]
    have k1 : sharpness w p * (y.1 - (p i).1) ^ 2 < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hS.le) h2
      rw [e]
      nlinarith [sq_nonneg y.2.1, sq_nonneg (y.2.2 - (p i).2.2)]
    have k2 : sharpness w p * y.2.1 ^ 2 < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hS.le) h2
      rw [e]
      nlinarith [sq_nonneg (y.1 - (p i).1), sq_nonneg (y.2.2 - (p i).2.2)]
    refine ⟨?_, ?_, ?_, ?_, hz ▸ x5, hz ▸ x6⟩
    · by_contra hcon
      have : (p i).1 ^ 2 ≤ (y.1 - (p i).1) ^ 2 := by nlinarith [not_lt.1 hcon]
      nlinarith [mul_le_mul_of_nonneg_left this hS.le]
    · by_contra hcon
      have : (w - (p i).1) ^ 2 ≤ (y.1 - (p i).1) ^ 2 := by nlinarith [not_lt.1 hcon]
      nlinarith [mul_le_mul_of_nonneg_left this hS.le]
    · nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg y.2.1)]
    · nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg y.2.1)]

/-- The map depends only on the set of the points, not on their numbering. -/
theorem spaceTurn_comp_equiv {κ : Type*} [Fintype κ] (w : ℝ) (p : ι → ℝ × ℝ × ℝ) (σ : κ ≃ ι)
    (θ : ℝ) (x : ℝ × ℝ × ℝ) : spaceTurn w (fun k => p (σ k)) θ x = spaceTurn w p θ x := by
  have h1 : sharpness w (fun k => p (σ k)) = sharpness w p := by
    unfold sharpness
    rw [← σ.sum_comp fun i => ∑ j, (lengthSq (p i - p j))⁻¹,
      ← σ.sum_comp fun i => (((p i).1 ^ 2)⁻¹ + ((w - (p i).1) ^ 2)⁻¹)]
    simp only [← σ.sum_comp fun j => (lengthSq (p _ - p j))⁻¹]
  unfold spaceTurn
  rw [← σ.sum_comp fun i => (Curve.turn (θ * share w p i x) (x - p i) - (x - p i))]
  simp only [share, h1]

/-! ### Smoothness -/

/-- The inverse square of the radius depends smoothly on the points. -/
theorem contDiff_sharpness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ι → ℝ × ℝ × ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun e => P e i)
    (hi : ∀ e, Function.Injective (P e)) (hm : ∀ e i, P e i ∈ endLines w h) :
    ContDiff ℝ ∞ fun e => sharpness w (P e) := by
  classical
  refine contDiff_const.mul ((contDiff_const.add (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ?_)).add (ContDiff.sum fun i _ => ContDiff.add ?_ ?_))
  · by_cases hij : i = j
    · subst hij
      simp only [sub_self]
      exact contDiff_const
    · exact (contDiff_lengthSq ((hP i).sub (hP j))).inv fun e =>
        (lengthSq_pos (sub_ne_zero.2 ((hi e).ne hij))).ne'
  · exact ((contDiff_fst.comp (hP i)).pow 2).inv fun e => (pow_pos (hm e i).1 2).ne'
  · exact ((contDiff_const.sub (contDiff_fst.comp (hP i))).pow 2).inv fun e =>
      (pow_pos (sub_pos.2 (hm e i).2.1) 2).ne'

/-- The map depends smoothly on the points, on the angle and on the argument. -/
theorem contDiff_spaceTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ι → ℝ × ℝ × ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun e => P e i)
    (hi : ∀ e, Function.Injective (P e)) (hm : ∀ e i, P e i ∈ endLines w h) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {X : E → ℝ × ℝ × ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ fun e => spaceTurn w (P e) (θ e) (X e) := by
  refine hX.add (ContDiff.sum fun i _ => ContDiff.sub ?_ (hX.sub (hP i)))
  refine Curve.contDiff_turn (hθ.mul (Real.smoothTransition.contDiff.comp ?_)) (hX.sub (hP i))
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_sharpness hP hi hm).mul
    (contDiff_lengthSq (hX.sub (hP i)))))

/-- The map is smooth. -/
theorem contDiff_spaceTurn_apply (hp : Function.Injective p) (hm : ∀ i, p i ∈ endLines w h)
    (θ : ℝ) : ContDiff ℝ ∞ (spaceTurn w p θ) :=
  contDiff_spaceTurn (E := ℝ × ℝ × ℝ) (P := fun _ => p) (θ := fun _ => θ) (X := fun x => x)
    (fun _ => contDiff_const) (fun _ => hp) (fun _ => hm) contDiff_const contDiff_id

/-- The derivatives of the map depend smoothly on the points, on the angle, on the argument and
on the vector. -/
theorem contDiff_fderiv_spaceTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ι → ℝ × ℝ × ℝ} (hP : ∀ i, ContDiff ℝ ∞ fun e => P e i)
    (hi : ∀ e, Function.Injective (P e)) (hm : ∀ e i, P e i ∈ endLines w h) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {X V : E → ℝ × ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ fun e => fderiv ℝ (spaceTurn w (P e) (θ e)) (X e) (V e) := by
  refine ContDiff.fderiv_apply (f := fun e => spaceTurn w (P e) (θ e)) (m := ∞) ?_ hX hV
    (by simp)
  exact contDiff_spaceTurn (E := E × (ℝ × ℝ × ℝ)) (P := fun e => P e.1)
    (fun i => (hP i).comp contDiff_fst) (fun e => hi e.1) (fun e => hm e.1)
    (hθ.comp contDiff_fst) contDiff_snd

/-- The derivative of the map for the opposite angle undoes the derivative. -/
theorem fderiv_spaceTurn_neg (hp : Function.Injective p) (hm : ∀ i, p i ∈ endLines w h)
    (φ θ : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (spaceTurn w p φ) (spaceTurn w p θ x) (fderiv ℝ (spaceTurn w p θ) x v) =
      fderiv ℝ (spaceTurn w p (φ + θ)) x v := by
  have hd : ∀ (s : ℝ) (q : ℝ × ℝ × ℝ), DifferentiableAt ℝ (spaceTurn w p s) q := fun s q =>
    ((contDiff_spaceTurn_apply hp hm s).differentiable (by simp)).differentiableAt
  have hcomp : spaceTurn w p φ ∘ spaceTurn w p θ = spaceTurn w p (φ + θ) :=
    funext (spaceTurn_spaceTurn hp φ θ)
  have h1 := fderiv_comp x (hd φ (spaceTurn w p θ x)) (hd θ x)
  rw [hcomp] at h1
  rw [h1, ContinuousLinearMap.comp_apply]

/-- The derivative of the map for the angle zero is the identity. -/
theorem fderiv_spaceTurn_zero (w : ℝ) (p : ι → ℝ × ℝ × ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (spaceTurn w p 0) x v = v := by
  have e : spaceTurn w p 0 = id := funext (spaceTurn_zero w p)
  rw [e, fderiv_id, ContinuousLinearMap.id_apply]

/-- The derivative of the map at one of the points is the rotation by the given angle. -/
theorem fderiv_spaceTurn_end (hp : Function.Injective p) (θ : ℝ) (i : ι) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (spaceTurn w p θ) (p i) v = Curve.turn θ v := by
  have hS : 0 < sharpness w p := by linarith [four_le_sharpness w p]
  have hcont : Continuous fun x : ℝ × ℝ × ℝ => sharpness w p * lengthSq (x - p i) :=
    continuous_const.mul (contDiff_lengthSq (contDiff_id.sub contDiff_const)).continuous
  have hev : ∀ᶠ x in nhds (p i), sharpness w p * lengthSq (x - p i) < 1 / 2 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simp [lengthSq])
  have he : spaceTurn w p θ =ᶠ[nhds (p i)] fun x => p i + Curve.turn θ (x - p i) := by
    filter_upwards [hev] with x hx
    have h1 : share w p i x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [spaceTurn_of_ne_zero hp (by rw [h1]; exact one_ne_zero), h1, mul_one]
  have hL : ∀ u v : ℝ × ℝ × ℝ, Curve.turn θ (u + v) = Curve.turn θ u + Curve.turn θ v := by
    intro u v
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [Curve.turn] <;> ring
  have hc : ∀ (r : ℝ) (u : ℝ × ℝ × ℝ), Curve.turn θ (r • u) = r • Curve.turn θ u := by
    intro r u
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [Curve.turn] <;> ring
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Curve.turn θ
        map_add' := hL
        map_smul' := hc }
  have hLe : (fun x => p i + Curve.turn θ (x - p i)) = fun x => p i + L (x - p i) := rfl
  have hd : HasFDerivAt (fun x => p i + L (x - p i)) L (p i) := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x - p i)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (p i) := (hasFDerivAt_id _).sub_const _
    have h2 : HasFDerivAt (fun x => L (x - p i)) (L.comp (ContinuousLinearMap.id ℝ _)) (p i) :=
      HasFDerivAt.comp (g := L) (f := fun x => x - p i) (p i) L.hasFDerivAt h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_add _
  rw [he.fderiv_eq, hLe, hd.fderiv]
  rfl

end Checks.EndVector
