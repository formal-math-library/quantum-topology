/-
Tests of the unit conormal lift, its Reeb chords and their degrees.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Checks.KnotContact.ConormalCone
import Canon.Lemmas.Checks.KnotContact.MorseIndex
import Canon.Lemmas.KnotContact.CommonNormal
import Canon.Lemmas.KnotContact.Oval
import Canon.Knot.ConormalTorus.Sanity
import Canon.Knot.Standard
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Tests of conormal tori in `ST*ℝ³`

* The lift is Legendrian and the cone over it is Lagrangian; the laws of the Reeb flow.
* The lift is the conormal torus of the image of the knot in the three-sphere.
* The chords are the segments normal to the knot at both ends, the Hessian holds the second
  derivatives of the squared distance.
* General position is that of the Lagrangian projection: no triple points, transverse double points.
  An ellipse has it, the round circle and a knot with a common normal at three points do not.
* Chords of the degrees zero, one and two: the waist of an oval and the two axes of an ellipse. In
  general the degree of a nondegenerate chord is the Morse index of half the squared distance.
-/

noncomputable section

namespace KnotContact.ConormalSanity

open scoped RealInnerProductSpace ContDiff Manifold
open Real FurtherNotions

/-! ### Parameters -/

/-- The parameter chosen for a point differs from any other by periods. -/
theorem parameter_congr (K : SpaceKnot) (s : ℝ) :
    ∃ k : ℤ, parameter K (K 0 s) = s + k * (2 * π) := by
  have h : K 0 (parameter K (K 0 s)) = K 0 s := Function.invFun_eq ⟨s, rfl⟩
  obtain ⟨-, k, hk⟩ := K.injective h
  exact ⟨k, by linarith⟩

/-- A derivative of a periodic curve is periodic. -/
theorem periodic_deriv {f : ℝ → Space} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const, show (fun y => f (y + c)) = f from funext hf]

/-- The Hessian can be computed at any parameters of the two ends. -/
theorem hessian_eq {K : SpaceKnot} (c : ReebChord K) {s t : ℝ} (hs : K 0 s = c.start.1)
    (ht : K 0 t = c.finish.1) :
    c.hessian = !![⟪deriv (K 0) s, deriv (K 0) s⟫ + ⟪K 0 s - K 0 t, deriv (deriv (K 0)) s⟫,
        -⟪deriv (K 0) s, deriv (K 0) t⟫;
      -⟪deriv (K 0) s, deriv (K 0) t⟫,
        ⟪deriv (K 0) t, deriv (K 0) t⟫ - ⟪K 0 s - K 0 t, deriv (deriv (K 0)) t⟫] := by
  obtain ⟨k, hk⟩ := parameter_congr K s
  obtain ⟨l, hl⟩ := parameter_congr K t
  have p1 := periodic_deriv (K.periodic 0)
  have p2 := periodic_deriv p1
  simp only [ReebChord.hessian, ← hs, ← ht, hk, hl, p1.int_mul k s, p2.int_mul k s,
    p1.int_mul l t, p2.int_mul l t]

/-- The diagonal entries of the Hessian are second derivatives of half the squared distance. -/
theorem hessian_fst_eq_deriv (K : SpaceKnot) (s t : ℝ) :
    deriv (deriv fun u => ‖K 0 u - K 0 t‖ ^ 2 / 2) s =
      ⟪deriv (K 0) s, deriv (K 0) s⟫ + ⟪K 0 s - K 0 t, deriv (deriv (K 0)) s⟫ := by
  have hK : ∀ u, HasDerivAt (K 0) (deriv (K 0) u) u := fun u =>
    ((K.contDiff 0).differentiable (by simp) u).hasDerivAt
  have hK' : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) s) s :=
    (((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2).differentiable (by simp) s).hasDerivAt
  have h1 : deriv (fun u => ‖K 0 u - K 0 t‖ ^ 2 / 2) =
      fun u => ⟪K 0 u - K 0 t, deriv (K 0) u⟫ := by
    funext u
    exact (((hK u).sub_const (K 0 t)).norm_sq.div_const 2).deriv.trans (by ring)
  rw [h1, (((hK s).sub_const (K 0 t)).inner ℝ hK').deriv, add_comm]

/-- The mixed entry is the mixed second derivative of half the squared distance. -/
theorem hessian_mixed_eq_deriv (K : SpaceKnot) (s t : ℝ) :
    deriv (fun u => ⟪K 0 s - K 0 u, deriv (K 0) s⟫) t = -⟪deriv (K 0) s, deriv (K 0) t⟫ := by
  have hK := ((K.contDiff 0).differentiable (by simp) t).hasDerivAt
  rw [((hK.const_sub (K 0 s)).inner ℝ (hasDerivAt_const t (deriv (K 0) s))).deriv]
  simp [real_inner_comm (deriv (K 0) t)]

/-! ### The conormal and the cone over it -/

/-- The cone consists of the positive multiples of the unit conormal lift. -/
theorem mem_conormalCone_iff (K : SpaceKnot) (x : Phase) :
    x ∈ conormalCone K ↔ x.2 ≠ 0 ∧ (x.1, ‖x.2‖⁻¹ • x.2) ∈ unitConormal K := by
  constructor
  · rintro ⟨h0, s, hs, hp⟩
    refine ⟨h0, s, hs, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · rw [real_inner_smul_left, hp, mul_zero]
  · rintro ⟨h0, s, hs, -, hp⟩
    exact ⟨h0, s, hs, (mul_eq_zero.1 ((real_inner_smul_left ..).symm.trans hp)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 h0))⟩

/-- The cone is the symplectisation `ℝ × Λ_K`: each of its covectors is `e^t p` for exactly one `t`
and one covector `p` of the lift. -/
theorem mem_conormalCone_iff_existsUnique (K : SpaceKnot) (x : Phase) : x ∈ conormalCone K ↔
    ∃! y : ℝ × Phase, y.2 ∈ unitConormal K ∧ (y.2.1, exp y.1 • y.2.2) = x := by
  constructor
  · intro hx
    have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx.1
    refine ⟨(log ‖x.2‖, x.1, ‖x.2‖⁻¹ • x.2), ⟨((mem_conormalCone_iff K x).1 hx).2, ?_⟩, ?_⟩
    · simp [exp_log hr, smul_smul, hr.ne']
    · rintro ⟨t, q, p⟩ ⟨⟨-, -, hp, -⟩, rfl⟩
      have h : ‖exp t • p‖ = exp t := by
        rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (exp_pos t).le]
      simp [h, smul_smul, (exp_pos t).ne']
  · rintro ⟨⟨t, q, p⟩, ⟨⟨s, hs, hp, hps⟩, rfl⟩, -⟩
    exact ⟨smul_ne_zero (exp_pos t).ne' (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)), s, hs, by
      rw [real_inner_smul_left, hps, mul_zero]⟩

/-- **The lift is Legendrian**: `p dq` vanishes on its tangent vectors. -/
theorem legendrian_unitConormal (K : SpaceKnot) {x v : Phase} (hx : x ∈ unitConormal K)
    (hv : v ∈ tangentConeAt ℝ (unitConormal K) x) : ⟪x.2, v.1⟫ = 0 := by
  obtain ⟨q, p⟩ := x
  obtain ⟨s, rfl, hp, hps⟩ := hx
  obtain ⟨a, h, -⟩ := (Checks.LagrangianProjection.mem_tangentConeAt_unitConormal hp hps).1 hv
  rw [h, real_inner_smul_right, hps, mul_zero]

/-- **The cone is Lagrangian**: its tangent space at a point consists of the vectors that `d(p dq)`
pairs to zero with all of it. -/
theorem lagrangian_conormalCone (K : SpaceKnot) {x : Phase} (hx : x ∈ conormalCone K) (v : Phase) :
    v ∈ tangentConeAt ℝ (conormalCone K) x ↔
      ∀ w ∈ tangentConeAt ℝ (conormalCone K) x, ⟪v.2, w.1⟫ - ⟪w.2, v.1⟫ = 0 :=
  Checks.LagrangianProjection.mem_tangentConeAt_conormalCone_iff_liouvillePairing hx

/-- **The conormal torus in the unit cotangent bundle of the three-sphere**, for the image of the
knot in the sphere, is the unit conormal lift carried over by the inverse stereographic
projection. -/
theorem unitConormalTorus_toSphere (K : SpaceKnot) :
    Knot.unitConormalTorus K.toSphere = Knot.ConormalTorusSanity.stereoLift '' unitConormal K := by
  rw [Knot.ConormalTorusSanity.unitConormalTorus_toSphere]
  simp only [unitConormal, eq_comm]

/-- A covector of the lift can be reversed. -/
theorem neg_mem_unitConormal (K : SpaceKnot) {x : Phase} (hx : x ∈ unitConormal K) :
    (x.1, -x.2) ∈ unitConormal K := by
  obtain ⟨s, hs, h1, h2⟩ := hx
  exact ⟨s, hs, by simpa using h1, by simpa using h2⟩

/-- The velocity of the round circle. -/
theorem deriv_unknot (t : ℝ) : deriv (Knot.unknot 0) t = !₂[-sin t, cos t, 0] :=
  (Knot.hasDerivAt_unknotCurve t).deriv

/-- The value of the round circle. -/
theorem unknot_apply (t : ℝ) : Knot.unknot 0 t = !₂[cos t, sin t, 0] := rfl

/-- The radial and the vertical covectors lie on the lift of the round circle. -/
theorem radial_vertical_mem : ((!₂[1, 0, 0], !₂[1, 0, 0]) : Phase) ∈ unitConormal Knot.unknot ∧
    ((!₂[1, 0, 0], !₂[0, 0, 1]) : Phase) ∈ unitConormal Knot.unknot := by
  constructor <;>
    exact ⟨0, by simp [unknot_apply], norm_vec_eq_one (by ring),
      by rw [deriv_unknot, inner_vec]; simp⟩

/-- The tangent covector does not. -/
theorem tangent_not_mem : ((!₂[1, 0, 0], !₂[0, 1, 0]) : Phase) ∉ unitConormal Knot.unknot := by
  rintro ⟨s, hs, -, hp⟩
  rw [deriv_unknot, inner_vec] at hp
  have h : cos s = 1 := by simpa [unknot_apply] using congrArg (fun v : Space => v 0) hs
  simp [h] at hp

/-- A covector of length two does not, but lies on the cone. -/
theorem double_not_mem : ((!₂[1, 0, 0], !₂[0, 0, 2]) : Phase) ∉ unitConormal Knot.unknot ∧
    ((!₂[1, 0, 0], !₂[0, 0, 2]) : Phase) ∈ conormalCone Knot.unknot := by
  refine ⟨?_, ?_, 0, by simp [unknot_apply], by rw [deriv_unknot, inner_vec]; simp⟩
  · rintro ⟨s, -, h1, -⟩
    rw [norm_eq_sqrt_real_inner, inner_vec, Real.sqrt_eq_one] at h1
    norm_num at h1
  · intro h
    simpa using congrArg (fun v : Space => v 2) h

/-- The zero covector is not on the cone. -/
theorem zero_not_mem_cone (K : SpaceKnot) (q : Space) : ((q, 0) : Phase) ∉ conormalCone K :=
  fun h => h.1 rfl

/-- A covector at a point off the circle is not on the lift. -/
theorem off_not_mem : ((!₂[2, 0, 0], !₂[0, 0, 1]) : Phase) ∉ unitConormal Knot.unknot := by
  rintro ⟨s, hs, -, -⟩
  have h : cos s = 2 := by simpa [unknot_apply] using congrArg (fun v : Space => v 0) hs
  linarith [cos_le_one s]

/-! ### The Reeb flow -/

/-- It is a flow. -/
theorem reebFlow_add (a b : ℝ) (x : Phase) : reebFlow (a + b) x = reebFlow a (reebFlow b x) := by
  simp only [reebFlow, Prod.mk.injEq, and_true]
  module

/-- Its velocity pairs to one with `p dq` on unit covectors. -/
theorem inner_deriv_reebFlow (x : Phase) (hx : ‖x.2‖ = 1) (τ : ℝ) :
    ⟪x.2, deriv (fun a => (reebFlow a x).1) τ⟫ = 1 ∧ deriv (fun a => (reebFlow a x).2) τ = 0 := by
  refine ⟨?_, deriv_const τ x.2⟩
  have h : HasDerivAt (fun a => (reebFlow a x).1) x.2 τ := by
    simpa [reebFlow] using ((hasDerivAt_id τ).smul_const x.2).const_add x.1
  rw [h.deriv, real_inner_self_eq_norm_sq, hx, one_pow]

/-- It preserves `p dq` on tangent vectors of the unit cotangent bundle, so it is the flow of
the Reeb field. -/
theorem reebFlow_preserves_form (τ : ℝ) (x v : Phase) (hv : ⟪x.2, v.2⟫ = 0) :
    ⟪(reebFlow τ x).2, fderiv ℝ (fun y => (reebFlow τ y).1) x v⟫ = ⟪x.2, v.1⟫ := by
  have h : fderiv ℝ (fun y : Phase => (reebFlow τ y).1) x v = v.1 + τ • v.2 := by
    have := (hasFDerivAt_fst (p := x) (𝕜 := ℝ) (E := Space) (F := Space)).add
      ((hasFDerivAt_snd (p := x) (𝕜 := ℝ) (E := Space) (F := Space)).const_smul τ)
    rw [show (fun y : Phase => (reebFlow τ y).1) = fun y => y.1 + τ • y.2 from rfl]
    exact congrArg (fun L => L v) this.fderiv
  rw [h]
  simp [reebFlow, inner_add_right, real_inner_smul_right, hv]

/-- The lift does not depend on where the parametrisation starts. -/
theorem unitConormal_eq_of_shift (K K' : SpaceKnot) (a : ℝ)
    (h : ∀ t, K' 0 t = K 0 (t + a)) : unitConormal K' = unitConormal K := by
  have hd : ∀ t, deriv (K' 0) t = deriv (K 0) (t + a) := fun t => by
    rw [show (K' 0) = fun t => K 0 (t + a) from funext h, deriv_comp_add_const]
  ext x
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s + a, by rw [← h, h1], h2, by rw [← hd, h3]⟩
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s - a, by rw [h, sub_add_cancel, h1], h2, by rw [hd, sub_add_cancel, h3]⟩

/-! ### Reeb chords -/

/-- A segment that meets the knot at right angles at both ends is a chord. -/
theorem exists_chord_of_binormal (K : SpaceKnot) {s t : ℝ} (hne : K 0 s ≠ K 0 t)
    (hs : ⟪K 0 t - K 0 s, deriv (K 0) s⟫ = 0) (ht : ⟪K 0 t - K 0 s, deriv (K 0) t⟫ = 0) :
    ∃ c : ReebChord K, c.start.1 = K 0 s ∧ c.finish.1 = K 0 t ∧
      c.length = ‖K 0 t - K 0 s‖ := by
  have h0 : ‖K 0 t - K 0 s‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hf : reebFlow ‖K 0 t - K 0 s‖ (K 0 s, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)) =
      (K 0 t, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)) := by
    simp [reebFlow, smul_smul, mul_inv_cancel₀ h0]
  refine ⟨⟨(K 0 s, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)), ‖K 0 t - K 0 s‖,
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0), ⟨s, rfl, ?_, ?_⟩, ?_⟩, rfl, ?_, rfl⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [real_inner_smul_left, hs, mul_zero]
  · rw [hf]
    exact ⟨t, rfl, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0],
      by rw [real_inner_smul_left, ht, mul_zero]⟩
  · simp only [ReebChord.finish, hf]

/-- Every chord is such a segment, and it joins two different points. -/
theorem binormal_of_chord (K : SpaceKnot) (c : ReebChord K) :
    ∃ s t, K 0 s = c.start.1 ∧ K 0 t = c.finish.1 ∧ K 0 s ≠ K 0 t ∧
      ‖K 0 t - K 0 s‖ = c.length ∧
      ⟪K 0 t - K 0 s, deriv (K 0) s⟫ = 0 ∧ ⟪K 0 t - K 0 s, deriv (K 0) t⟫ = 0 := by
  obtain ⟨s, hs, hn, hps⟩ := c.start_mem
  obtain ⟨t, ht, -, hpt⟩ := c.finish_mem
  have hd : K 0 t - K 0 s = c.length • c.start.2 := by
    rw [hs, ht]
    simp [reebFlow]
  have hl : ‖K 0 t - K 0 s‖ = c.length := by
    rw [hd, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
  refine ⟨s, t, hs, ht, fun h => ?_, hl, ?_, ?_⟩
  · rw [h, sub_self, norm_zero] at hl
    exact c.length_pos.ne hl
  · rw [hd, real_inner_smul_left, hps, mul_zero]
  · rw [hd, real_inner_smul_left]
    exact mul_eq_zero_of_right _ hpt

/-- Two chords with the same ends are equal. -/
theorem chord_ext (K : SpaceKnot) {c c' : ReebChord K} (hs : c.start.1 = c'.start.1)
    (ht : c.finish.1 = c'.finish.1) : c = c' := by
  have key : c.length • c.start.2 = c'.length • c'.start.2 := by
    have h := ht
    simp only [ReebChord.finish, reebFlow, hs] at h
    exact add_left_cancel h
  obtain ⟨-, -, hn, -⟩ := c.start_mem
  obtain ⟨-, -, hn', -⟩ := c'.start_mem
  have hl : c.length = c'.length := by
    simpa [norm_smul, hn, hn', abs_of_pos c.length_pos, abs_of_pos c'.length_pos] using
      congrArg norm key
  refine ReebChord.ext (Prod.ext hs ?_) hl
  rw [hl] at key
  exact smul_right_injective Space c'.length_pos.ne' key

/-- The diameter of the round circle is a chord of length two. -/
theorem exists_diameter : ∃ c : ReebChord Knot.unknot, c.start.1 = Knot.unknot 0 0 ∧
    c.finish.1 = Knot.unknot 0 π ∧ c.length = 2 := by
  obtain ⟨c, h1, h2, h3⟩ := exists_chord_of_binormal Knot.unknot (s := 0) (t := π) (fun h => by
      have := congrArg (fun v : Space => v 0) h
      simp [unknot_apply] at this
      linarith)
    (by rw [deriv_unknot, inner_sub_left, unknot_apply, unknot_apply, inner_vec, inner_vec]; simp)
    (by rw [deriv_unknot, inner_sub_left, unknot_apply, unknot_apply, inner_vec, inner_vec]; simp)
  refine ⟨c, h1, h2, h3.trans ?_⟩
  rw [norm_eq_sqrt_real_inner, inner_sub_left, inner_sub_right, inner_sub_right, unknot_apply,
    unknot_apply, inner_vec, inner_vec, inner_vec, inner_vec, Real.sqrt_eq_iff_eq_sq]
  all_goals norm_num

/-- The chords of the round circle are its diameters. -/
theorem unknot_finish_eq_neg (c : ReebChord Knot.unknot) : c.finish.1 = -c.start.1 := by
  obtain ⟨s, t, hs, ht, hne, -, h1, h2⟩ := binormal_of_chord Knot.unknot c
  rw [deriv_unknot, inner_sub_left, unknot_apply, unknot_apply, inner_vec, inner_vec] at h1 h2
  rw [← hs, ← ht]
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  have h3 : (cos s * cos t + sin s * sin t - 1) * (cos s * cos t + sin s * sin t + 1) = 0 := by
    linear_combination (cos t ^ 2 + sin t ^ 2) * es + et - (sin t * cos s - cos t * sin s) * h1
  rcases mul_eq_zero.1 h3 with h | h
  · refine absurd ?_ hne
    have h4 : cos s = cos t ∧ sin s = sin t := by
      constructor <;> nlinarith [sq_nonneg (cos s - cos t), sq_nonneg (sin s - sin t)]
    rw [unknot_apply, unknot_apply, h4.1, h4.2]
  · have h4 : cos t = -cos s ∧ sin t = -sin s := by
      constructor <;> nlinarith [sq_nonneg (cos s + cos t), sq_nonneg (sin s + sin t)]
    ext i
    fin_cases i <;> simp [unknot_apply, h4]

/-- The round circle has no triple points, but its chords are degenerate: its diameters form a
circle. -/
theorem degenerate_unknot :
    Function.Injective (ReebChord.start : ReebChord Knot.unknot → Phase) ∧
      ¬ HasNondegenerateChords Knot.unknot := by
  refine ⟨fun c c' h => chord_ext _ (congrArg Prod.fst h) (by
    rw [unknot_finish_eq_neg, unknot_finish_eq_neg, h]), fun h => ?_⟩
  obtain ⟨c, h1, h2, -⟩ := exists_diameter
  refine h.det_ne_zero c ?_
  have hd : deriv (Knot.unknot 0) = fun u => !₂[-sin u, cos u, 0] := funext deriv_unknot
  have e : ∀ u, deriv (deriv (Knot.unknot 0)) u = !₂[-cos u, -sin u, 0] := fun u => by
    rw [hd]
    exact (hasDerivAt_vec (hasDerivAt_sin u).neg (hasDerivAt_cos u) (hasDerivAt_const u 0)).deriv
  rw [hessian_eq c h1.symm h2.symm, Matrix.det_fin_two]
  simp only [e, deriv_unknot, inner_sub_left, unknot_apply, inner_vec, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sin_zero, cos_zero, sin_pi, cos_pi]
  norm_num

/-- The round circle is not in general position. -/
theorem not_nondegenerate_unknot : ¬ HasNondegenerateChords Knot.unknot :=
  degenerate_unknot.2

open Checks.LagrangianProjection in
/-- **General position for the Lagrangian projection**: the projection takes no value at three
points of the lift, and its double points are transverse. -/
theorem nondegenerate_iff_projection (K : SpaceKnot) : HasNondegenerateChords K ↔
    (∀ x ∈ unitConormal K, ∀ y ∈ unitConormal K, ∀ z ∈ unitConormal K,
      projection x = projection y → projection x = projection z → x = y ∨ x = z ∨ y = z) ∧
      HasTransverseDoublePoints (unitConormal K) := by
  have hdet : (∀ c : ReebChord K, c.hessian.det ≠ 0) ↔ HasTransverseDoublePoints (unitConormal K) :=
    hasMorseChords_iff K
  have hn {x : Phase} (hx : x ∈ unitConormal K) : ‖x.2‖ = 1 := let ⟨_, _, h, _⟩ := hx; h
  refine ⟨fun h => ⟨fun x hx y hy z hz hxy hxz => ?_, hdet.1 h.det_ne_zero⟩, fun ⟨h, hT⟩ =>
    ⟨encard_le_two_iff_injective_start.2 fun c c' hcc => ?_, hdet.2 hT⟩⟩
  · obtain ⟨a, rfl⟩ := (projection_eq_iff (hn hx)).1 hxy
    obtain ⟨b, rfl⟩ := (projection_eq_iff (hn hx)).1 hxz
    have key {u : ℝ} {v w : ℝ} (hu : reebFlow u x ∈ unitConormal K) (hv : u < v) (hw : u < w)
        (hxv : reebFlow v x ∈ unitConormal K) (hxw : reebFlow w x ∈ unitConormal K) : v = w := by
      have h1 := congrArg ReebChord.length (h.start_injective
        (a₁ := ⟨_, v - u, sub_pos.2 hv, hu, by rwa [← reebFlow_add, sub_add_cancel]⟩)
        (a₂ := ⟨_, w - u, sub_pos.2 hw, hu, by rwa [← reebFlow_add, sub_add_cancel]⟩) rfl)
      simp only at h1
      linarith
    have hx0 : reebFlow 0 x = x := by simp [reebFlow]
    have hx' : reebFlow 0 x ∈ unitConormal K := hx0.symm ▸ hx
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b a with hb | rfl | hb
      · exact absurd (key hz hb (hb.trans ha) hy hx') ha.ne
      · exact .inr (.inr rfl)
      · exact .inr (.inl (by rw [← key hy ha hb hx' hz, hx0]))
    · exact .inl hx0.symm
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · exact absurd (key hz (hb.trans ha) hb hy hx') ha.ne'
      · exact .inr (.inl hx0.symm)
      · exact .inr (.inr (by rw [key hx' ha hb hy hz]))
  · have hne (c : ReebChord K) : c.start ≠ c.finish := fun h => by
      obtain ⟨s, t, hs, ht, hst, -⟩ := binormal_of_chord K c
      exact hst (hs.trans ((congrArg Prod.fst h).trans ht.symm))
    have hp (c : ReebChord K) : projection c.start = projection c.finish :=
      (projection_eq_iff (hn c.start_mem)).2 ⟨_, rfl⟩
    rcases h _ c.start_mem _ c.finish_mem _ c'.finish_mem (hp c)
      ((congrArg projection hcc).trans (hp c')) with e | e | e
    · exact absurd e (hne c)
    · exact absurd (hcc.symm.trans e) (hne c')
    · exact chord_ext K (congrArg Prod.fst hcc) (congrArg Prod.fst e)

/-! ### An ellipse and a waist -/

/-- The ends of a chord of the ellipse are opposite, on one of the two axes. -/
theorem ellipse_chord_params (c : ReebChord ellipse) :
    ∃ s t, ellipse 0 s = c.start.1 ∧ ellipse 0 t = c.finish.1 ∧
      sin t = -sin s ∧ cos t = -cos s ∧ sin s * cos s = 0 := by
  obtain ⟨s, t, hs, ht, hne, -, h1, h2⟩ := binormal_of_chord ellipse c
  rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec] at h1 h2
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  set a := sin s with ha
  set b := cos s with hb
  set a' := sin t with ha'
  set b' := cos t with hb'
  have e1 : -4 * a * (b' - b) + b * (a' - a) = 0 := by linarith
  have e2 : -4 * a' * (b' - b) + b' * (a' - a) = 0 := by linarith
  have hdet : a * b' - a' * b = 0 := by
    by_contra h
    have hx : b' - b = 0 := by
      have : (b' - b) * (-4 * (a * b' - a' * b)) = 0 := by linear_combination b' * e1 - b * e2
      exact (mul_eq_zero.1 this).resolve_right (by simpa using h)
    have hy : a' - a = 0 := by
      have : (a' - a) * (a * b' - a' * b) = 0 := by linear_combination a * e2 - a' * e1
      exact (mul_eq_zero.1 this).resolve_right h
    refine hne ?_
    rw [ellipse_apply, ellipse_apply, ← ha, ← hb, ← ha', ← hb', show b' = b by linarith,
      show a' = a by linarith]
  have hu : (a * a' + b * b') ^ 2 = 1 := by nlinarith
  have hu' : a * a' + b * b' = -1 := by
    rcases sq_eq_one_iff.1 hu with h | h
    · exfalso
      have z1 : a' = a := by nlinarith [sq_nonneg (a' - a), sq_nonneg (b' - b)]
      have z2 : b' = b := by nlinarith [sq_nonneg (a' - a), sq_nonneg (b' - b)]
      refine hne ?_
      rw [ellipse_apply, ellipse_apply, ← ha, ← hb, ← ha', ← hb', z1, z2]
    · exact h
  have z1 : a' = -a := by nlinarith [sq_nonneg (a' + a), sq_nonneg (b' + b)]
  have z2 : b' = -b := by nlinarith [sq_nonneg (a' + a), sq_nonneg (b' + b)]
  refine ⟨s, t, hs, ht, z1, z2, ?_⟩
  rw [z1, z2] at e1
  linarith

/-- The Hessian at a chord of the ellipse. -/
theorem ellipse_hessian (c : ReebChord ellipse) {s t : ℝ} (hs : ellipse 0 s = c.start.1)
    (ht : ellipse 0 t = c.finish.1) (h1 : sin t = -sin s) (h2 : cos t = -cos s) :
    c.hessian = !![2 * sin s ^ 2 - 7 * cos s ^ 2, 4 * sin s ^ 2 + cos s ^ 2;
      4 * sin s ^ 2 + cos s ^ 2, 2 * sin s ^ 2 - 7 * cos s ^ 2] := by
  rw [hessian_eq c hs ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [deriv_ellipse, deriv_deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, h1, h2,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- The ellipse is in general position. -/
theorem nondegenerate_ellipse : HasNondegenerateChords ellipse where
  encard_le_two := encard_le_two_iff_injective_start.2 fun c c' h => by
    obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_params c
    obtain ⟨s', t', hs', ht', h1', h2', -⟩ := ellipse_chord_params c'
    have h0 := hs.trans ((congrArg Prod.fst h).trans hs'.symm)
    refine chord_ext _ (congrArg Prod.fst h) (ht.symm.trans (Eq.trans ?_ ht'))
    have e (u : ℝ) (u' : ℝ) (a : sin u = -sin u') (b : cos u = -cos u') :
        ellipse 0 u = -ellipse 0 u' := by
      ext i
      fin_cases i <;> simp [ellipse_apply, a, b]
    rw [e _ _ h1 h2, e _ _ h1' h2', h0]
  det_ne_zero c := by
    obtain ⟨s, t, hs, ht, h1, h2, h3⟩ := ellipse_chord_params c
    have h := sin_sq_add_cos_sq s
    rw [ellipse_hessian c hs ht h1 h2, Matrix.det_fin_two_of]
    rcases mul_eq_zero.1 h3 with e | e <;> rw [e] at h <;>
      · simp only [zero_pow two_ne_zero, zero_add, add_zero] at h
        rw [e, h]
        norm_num

/-- The chords of the knot with a common normal at three points are nondegenerate. -/
theorem det_hessian_commonNormal (c : ReebChord CommonNormal.knot) : c.hessian.det ≠ 0 := by
  obtain ⟨s, t, hs, ht, hne, -, h1, h2⟩ := binormal_of_chord _ c
  rw [CommonNormal.deriv_knot, CommonNormal.knot_apply, ← neg_sub (CommonNormal.curve s),
    inner_neg_left, neg_eq_zero] at h1 h2
  rw [hessian_eq c hs ht, Matrix.det_fin_two_of, CommonNormal.deriv_deriv_knot,
    CommonNormal.deriv_knot, CommonNormal.knot_apply, inner_sub_left, inner_sub_left]
  have r2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have r3 : √3 ^ 2 = 3 := sq_sqrt zero_le_three
  have sq {x a : ℝ} (h : x ^ 2 = a) : x ^ 4 = a ^ 2 := by rw [← h, ← pow_mul]
  have hsin (u : ℝ) : sin u ^ 2 = 1 - cos u ^ 2 := sin_sq u
  simp only [CommonNormal.curve, CommonNormal.velocity, CommonNormal.acceleration, inner_vec]
  rcases CommonNormal.cos_eq_of_inner_eq_zero hne h1 h2 with
    ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd, hb⟩
  · have ha : sin s = 0 := by simpa [hc] using hsin s
    have hb : sin t = 0 := by simpa [hd] using hsin t
    simp only [hc, hd, ha, hb]
    ring_nf
    norm_num [r2, r3, sq r3]
  · have ha : sin s = 0 := by simpa [hc] using hsin s
    have hb : sin t = 0 := by simpa [hd] using hsin t
    simp only [hc, hd, ha, hb]
    ring_nf
    norm_num [r2, r3, sq r3]
  · have ha : sin s = 0 := by simpa [hc] using hsin s
    simp only [hc, hd, ha]
    ring_nf
    norm_num [r2, r3, hsin t, hd]
  · have hb : sin t = 0 := by simpa [hd] using hsin t
    simp only [hc, hd, hb]
    ring_nf
    norm_num [r2, r3, hsin s, hc]
  · simp only [hc, hd, hb]
    ring_nf
    norm_num [r2, r3, sq r2, sq (hsin s), hsin s, hc]

/-- **Three points on one line of the flow**: a line that is normal to a knot at three points gives
a triple point, so nondegenerate chords alone are no general position. -/
theorem not_nondegenerate_commonNormal :
    (∀ c : ReebChord CommonNormal.knot, c.hessian.det ≠ 0) ∧
      ¬ HasNondegenerateChords CommonNormal.knot := by
  refine ⟨det_hessian_commonNormal, fun h => ?_⟩
  have hc : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    norm_num
  have hs : 0 < sin (2 * π / 3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hmem (t : ℝ) (ht : cos t = 1 ∨ cos t = -1 / 2) :
      ((!₂[3 * √2 * sin t, 0, 0], !₂[1, 0, 0]) : Phase) ∈ unitConormal CommonNormal.knot := by
    refine ⟨t, CommonNormal.curve_eq ht, norm_vec_eq_one (by ring), ?_⟩
    rw [CommonNormal.deriv_knot, CommonNormal.velocity, inner_vec]
    rcases ht with e | e <;> rw [e] <;> norm_num
  have e (a b : ℝ) : reebFlow b (!₂[a, 0, 0], !₂[1, 0, 0]) = (!₂[a + b, 0, 0], !₂[1, 0, 0]) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [reebFlow]
  have h0 := hmem (-(2 * π / 3)) (.inr (by rw [cos_neg, hc]))
  have h1 := hmem 0 (.inl cos_zero)
  have h2 := hmem (2 * π / 3) (.inr hc)
  set ℓ : ℝ := 3 * √2 * sin (2 * π / 3) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  rw [sin_neg, mul_neg, ← hℓ] at h0
  have := congrArg ReebChord.length (h.start_injective
    (a₁ := ⟨_, ℓ, hℓ0, h0, by rw [e]; simpa using h1⟩)
    (a₂ := ⟨_, 2 * ℓ, by positivity, h0, by rw [e]; convert h2 using 5; ring⟩) rfl)
  simp only at this
  linarith

/-- The long axis of the ellipse has degree two. -/
theorem degree_long_axis (c : ReebChord ellipse) (h : c.start.1 = !₂[2, 0, 0]) : c.degree = 2 := by
  obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_params c
  have e : cos s = 1 ∧ sin s = 0 := by
    rw [h, ellipse_apply] at hs
    have a := congrArg (fun v : Space => v 0) hs
    have b := congrArg (fun v : Space => v 1) hs
    simp at a b
    exact ⟨a, b⟩
  simp [ReebChord.degree, ellipse_hessian c hs ht h1 h2, e, Matrix.det_fin_two_of,
    Matrix.trace_fin_two_of]
  norm_num

/-- The short axis of the ellipse has degree one. -/
theorem degree_short_axis (c : ReebChord ellipse) (h : c.start.1 = !₂[0, 1, 0]) :
    c.degree = 1 := by
  obtain ⟨s, t, hs, ht, h1, h2, -⟩ := ellipse_chord_params c
  have e : cos s = 0 ∧ sin s = 1 := by
    rw [h, ellipse_apply] at hs
    have a := congrArg (fun v : Space => v 0) hs
    have b := congrArg (fun v : Space => v 1) hs
    simp at a b
    exact ⟨a, b⟩
  simp [ReebChord.degree, ellipse_hessian c hs ht h1 h2, e, Matrix.det_fin_two_of]
  norm_num

/-- Both axes of the ellipse are chords. -/
theorem exists_axes : (∃ c : ReebChord ellipse, c.start.1 = !₂[2, 0, 0]) ∧
    ∃ c : ReebChord ellipse, c.start.1 = !₂[0, 1, 0] := by
  constructor
  · obtain ⟨c, h1, -, -⟩ := exists_chord_of_binormal ellipse (s := 0) (t := π)
      (fun h => by
        have := congrArg (fun v : Space => v 0) h
        simp [ellipse_apply] at this
        linarith)
      (by rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec]
          simp)
      (by rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec]
          simp)
    exact ⟨c, by simpa [ellipse_apply] using h1⟩
  · obtain ⟨c, h1, -, -⟩ := exists_chord_of_binormal ellipse (s := π / 2) (t := -(π / 2))
      (fun h => by
        have := congrArg (fun v : Space => v 1) h
        simp [ellipse_apply] at this
        linarith)
      (by rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec]
          simp)
      (by rw [deriv_ellipse, inner_sub_left, ellipse_apply, ellipse_apply, inner_vec, inner_vec]
          simp)
    exact ⟨c, by simpa [ellipse_apply] using h1⟩

/-- The chord across the waist of the curve `(cos t, sin t (1 + cos² t), 0)` has degree zero. -/
theorem degree_waist (c : ReebChord (ovalKnot 1 1 one_pos zero_le_one))
    (hs : c.start.1 = !₂[0, -1, 0]) (ht : c.finish.1 = !₂[0, 1, 0]) : c.degree = 0 := by
  have e1 : ovalKnot 1 1 one_pos zero_le_one 0 (-(π / 2)) = c.start.1 := by
    simp [hs, ovalKnot_apply, ovalCurve]
  have e2 : ovalKnot 1 1 one_pos zero_le_one 0 (π / 2) = c.finish.1 := by
    simp [ht, ovalKnot_apply, ovalCurve]
  have hdd := deriv_deriv_ovalCurve 1 1
  have a1 : ‖(!₂[1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have a2 : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  rw [ReebChord.degree, hessian_eq c e1 e2]
  simp [ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, hdd, inner_sub_left, ovalCurve,
    inner_vec, Matrix.det_fin_two_of, Matrix.trace_fin_two_of, a1, a2]
  norm_num

/-- The waist is a chord. -/
theorem exists_waist : ∃ c : ReebChord (ovalKnot 1 1 one_pos zero_le_one),
    c.start.1 = !₂[0, -1, 0] ∧ c.finish.1 = !₂[0, 1, 0] := by
  obtain ⟨c, h1, h2, -⟩ := exists_chord_of_binormal (ovalKnot 1 1 one_pos zero_le_one)
    (s := -(π / 2)) (t := π / 2)
    (fun h => by
      have := congrArg (fun v : Space => v 1) h
      simp [ovalKnot_apply, ovalCurve] at this
      linarith)
    (by simp [ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, inner_sub_left, ovalCurve,
      inner_vec])
    (by simp [ovalKnot_apply, (hasDerivAt_ovalCurve 1 1 _).deriv, inner_sub_left, ovalCurve,
      inner_vec])
  exact ⟨c, by simpa [ovalKnot_apply, ovalCurve] using h1,
    by simpa [ovalKnot_apply, ovalCurve] using h2⟩

/-- **The degree is the Morse index**: at a nondegenerate chord it is the Morse index of half the
squared distance of two points of the knot, at the parameters of the two ends. -/
theorem degree_eq_morseIndex {K : SpaceKnot} (c : ReebChord K) (hc : c.hessian.det ≠ 0) {s t : ℝ}
    (hs : K 0 s = c.start.1) (ht : K 0 t = c.finish.1) :
    c.degree = Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ => ‖K 0 x.1 - K 0 x.2‖ ^ 2 / 2) (s, t) :=
  Checks.ReebChordIndex.degree_eq_morseIndex c hc hs ht

/-- The Hessian of a chord is invertible exactly if the parameters of its ends are a nondegenerate
critical point of half the squared distance. -/
theorem det_hessian_ne_zero_iff {K : SpaceKnot} (c : ReebChord K) {s t : ℝ}
    (hs : K 0 s = c.start.1) (ht : K 0 t = c.finish.1) :
    c.hessian.det ≠ 0 ↔ Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ)
      (fun x : ℝ × ℝ => ‖K 0 x.1 - K 0 x.2‖ ^ 2 / 2) (s, t) :=
  (Checks.ReebChordIndex.isNondegenerateCriticalPoint_iff c hs ht).symm

/-- A degree is at most two. -/
theorem degree_le_two (K : SpaceKnot) (c : ReebChord K) : c.degree ≤ 2 := by
  unfold ReebChord.degree
  split_ifs <;> omega

end KnotContact.ConormalSanity

end
