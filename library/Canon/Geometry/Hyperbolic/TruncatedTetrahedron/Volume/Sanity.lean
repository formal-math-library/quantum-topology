/-
Tests for the volume and the dihedral angles of truncated tetrahedra.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.FurtherTheory.TruncatedTetrahedron.Compact
import Canon.Lemmas.Geometry.Hyperbolic.TruncatedTetrahedronAngles
import Canon.Lemmas.Hyperbolic.OctahedronVolume
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.HyperbolicType
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PieceVolume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Tests of volumes and angles of truncated tetrahedra

* the symmetric tetrahedra `cube a`: the faces have normals `(a, s)` for the four sign vectors
  `s` with product `1`; their six angles have cosine `(a² + 1)/(3 - a²)`;
* `cube 1` is the regular ideal octahedron: all angles `0` and volume `v₈ = 8 Λ(π/4) = 3.66…`;
* volumes are finite and invariant under isometries, so the angles determine them;
* the angles at each truncation face have sum below `π`, and an asymmetric example;
* examples and non-examples of 6-tuples of hyperbolic type, and the tetrahedra of such tuples;
* hyperideal tetrahedra are those with six angles other than `0`, and the compact ones;
* the tetrahedron of a 6-tuple, with entries on both sides of `1/2` or equal to it: it exists for
  the tuples of hyperbolic type, by inequalities and by the angles, and is unique; it is compact
  when no entry is `1/2`;
* congruence is an equivalence relation; a mirror image is isometric, and `cube 1`, `cube (4/5)`
  are not.
-/

noncomputable section

open Real

namespace UpperHalfSpace.TruncatedTetrahedronSanity

/-- The four sign vectors with product `1`. -/
def signs : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Their scalar products. -/
theorem signs_dot (i j : Fin 4) :
    signs i 0 * signs j 0 + signs i 1 * signs j 1 + signs i 2 * signs j 2 =
      if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [signs] <;> norm_num

/-- The vector of a point is future timelike of square one. -/
theorem toMinkowski_props (p : UpperHalfSpace) :
    0 < toMinkowski p 0 ∧ toMinkowski p 1 ^ 2 + toMinkowski p 2 ^ 2 + toMinkowski p 3 ^ 2 + 1 =
      toMinkowski p 0 ^ 2 := by
  have h := p.height_pos
  constructor
  · simp only [toMinkowski, Matrix.cons_val_zero]
    positivity
  · simp [toMinkowski]
    field_simp
    ring

/-- The point `(0, 0, h)`. -/
def axisPoint (h : ℝ) (hh : 0 < h) : UpperHalfSpace :=
  ⟨!₂[0, 0, h], by simpa using hh⟩

theorem toMinkowski_axisPoint (h : ℝ) (hh : 0 < h) :
    toMinkowski (axisPoint h hh) = ![(h ^ 2 + 1) / (2 * h), 0, 0, (h ^ 2 - 1) / (2 * h)] := by
  ext i
  fin_cases i <;> simp [toMinkowski, axisPoint]

/-- The symmetric truncated tetrahedron with parameter `a`. -/
def cube (a : ℝ) (h0 : 1 / 3 < a ^ 2) (hp : 0 < a) (h1 : a ≤ 1) : TruncatedTetrahedron where
  normal i := ![a, signs i 0, signs i 1, signs i 2]
  vertex i := ![1, -(a * signs i 0), -(a * signs i 1), -(a * signs i 2)]
  normal_spacelike i := by
    have := signs_dot i i
    simp [minkowskiPairing] at this ⊢
    nlinarith
  vertex_orthogonal i t h := by
    have := signs_dot t i
    simp [minkowskiPairing, Ne.symm h] at this ⊢
    linear_combination a * this
  vertex_pairing_pos t := by
    have := signs_dot t t
    simp [minkowskiPairing] at this ⊢
    nlinarith
  vertex_hyperideal t := by
    have := signs_dot t t
    simp [minkowskiPairing] at this ⊢
    nlinarith
  nonempty := ⟨axisPoint 1 one_pos, fun i => by
    simp [minkowskiPairing, toMinkowski_axisPoint]; linarith⟩
  faces_meet i j h := by
    refine ⟨![1, a * (signs i 0 + signs j 0) / 2, a * (signs i 1 + signs j 1) / 2,
      a * (signs i 2 + signs j 2) / 2], fun e => by simpa using congrFun e 0, ?_, ?_, ?_,
      fun k => ?_⟩
    · have h1 := signs_dot i i; have h2 := signs_dot j j; have h3 := signs_dot i j
      simp [minkowskiPairing, h] at h1 h2 h3 ⊢
      nlinarith
    · have h1 := signs_dot i i; have h3 := signs_dot j i
      simp [minkowskiPairing, Ne.symm h] at h1 h3 ⊢
      linear_combination -a / 2 * h1 - a / 2 * h3
    · have h1 := signs_dot i j; have h3 := signs_dot j j
      simp [minkowskiPairing, h] at h1 h3 ⊢
      linear_combination -a / 2 * h1 - a / 2 * h3
    · have h1 := signs_dot i k; have h2 := signs_dot j k
      simp [minkowskiPairing] at h1 h2 ⊢
      split_ifs at h1 h2 with e1 e2 e3
      · exact absurd (e1.trans e2.symm) h
      all_goals nlinarith
  truncations_disjoint i j h p := by
    rintro ⟨h1, h2⟩
    obtain ⟨ht, hsq⟩ := toMinkowski_props p
    simp [minkowskiPairing] at h1 h2
    revert h h1 h2
    generalize toMinkowski p 0 = t, toMinkowski p 1 = x, toMinkowski p 2 = y,
      toMinkowski p 3 = z at ht hsq ⊢
    intro h h1 h2
    have key : ∀ u : ℝ, u ^ 2 < t ^ 2 → t + u * a ≠ 0 := fun u hu e => by
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - a ^ 2) (sq_nonneg u)]
    have k1 := key x (by nlinarith); have k2 := key (-x) (by nlinarith)
    have k3 := key y (by nlinarith); have k4 := key (-y) (by nlinarith)
    have k5 := key z (by nlinarith); have k6 := key (-z) (by nlinarith)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl h
      | (simp [signs] at h1 h2
         first
         | (apply k1; linarith) | (apply k2; linarith) | (apply k3; linarith)
         | (apply k4; linarith) | (apply k5; linarith) | (apply k6; linarith))

theorem cube_dihedralAngle (a : ℝ) (h0 : 1 / 3 < a ^ 2) (hp : 0 < a) (h1 : a ≤ 1) {i j : Fin 4}
    (h : i ≠ j) :
    (cube a h0 hp h1).dihedralAngle i j = arccos ((a ^ 2 + 1) / (3 - a ^ 2)) := by
  have hii := signs_dot i i; have hjj := signs_dot j j; have hij := signs_dot i j
  simp [h] at hii hjj hij
  have e : ∀ x y z : ℝ, x + y + z = 3 → a * a - x - y - z = -(3 - a ^ 2) := fun x y z e => by
    linear_combination -e
  have e' : a * a - signs i 0 * signs j 0 - signs i 1 * signs j 1 - signs i 2 * signs j 2 =
      a ^ 2 + 1 := by linear_combination -hij
  simp only [TruncatedTetrahedron.dihedralAngle, minkowskiPairing, cube, Matrix.cons_val]
  rw [e _ _ _ hii, e _ _ _ hjj, e', neg_mul_neg, Real.sqrt_mul_self (by nlinarith)]

theorem cube_hasDihedralAngles (a : ℝ) (h0 : 1 / 3 < a ^ 2) (hp : 0 < a) (h1 : a ≤ 1) :
    (cube a h0 hp h1).HasDihedralAngles fun _ => arccos ((a ^ 2 + 1) / (3 - a ^ 2)) := by
  funext i
  fin_cases i <;> simp [TruncatedTetrahedron.angles, cube_dihedralAngle]

/-- The tetrahedron whose vertices are ideal: the regular ideal octahedron. -/
def ideal : TruncatedTetrahedron := cube 1 (by norm_num) one_pos le_rfl

/-- A compact example. -/
def compactExample : TruncatedTetrahedron :=
  cube (4 / 5) (by norm_num) (by norm_num) (by norm_num)

theorem ideal_hasDihedralAngles : ideal.HasDihedralAngles fun _ => 0 := by
  have e : ((1 : ℝ) ^ 2 + 1) / (3 - 1 ^ 2) = 1 := by norm_num
  have h := cube_hasDihedralAngles 1 (by norm_num) one_pos le_rfl
  rw [e, arccos_one] at h
  exact h

theorem compactExample_hasDihedralAngles :
    compactExample.HasDihedralAngles fun _ => arccos (41 / 59) := by
  have h := cube_hasDihedralAngles (4 / 5) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((4 / 5 : ℝ) ^ 2 + 1) / (3 - (4 / 5) ^ 2) = 41 / 59 by norm_num] at h
  exact h

theorem not_ideal_hasDihedralAngles : ¬ideal.HasDihedralAngles fun _ => arccos (41 / 59) := by
  intro h
  have h' := congrFun (ideal_hasDihedralAngles.symm.trans h) 0
  have : 0 < arccos (41 / 59 : ℝ) := arccos_pos.2 (by norm_num)
  linarith

/-- Angle `i` sits at the edge `eᵢ`: the opposite pairs are `01|23`, `02|13`, `12|03`. -/
theorem hasDihedralAngles_edges {T : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) :
    α 0 = T.dihedralAngle 0 1 ∧ α 3 = T.dihedralAngle 2 3 ∧ α 1 = T.dihedralAngle 0 2 ∧
      α 4 = T.dihedralAngle 1 3 ∧ α 2 = T.dihedralAngle 1 2 ∧ α 5 = T.dihedralAngle 0 3 := by
  subst h
  simp [TruncatedTetrahedron.angles]

/-- Angles are non-negative, and the three at each truncation face have sum below `π`. -/
theorem hasDihedralAngles_vertex_sum {T : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) :
    (∀ k, 0 ≤ α k) ∧ α 0 + α 1 + α 2 < π ∧ α 0 + α 4 + α 5 < π ∧ α 1 + α 3 + α 5 < π ∧
      α 2 + α 3 + α 4 < π := by
  obtain rfl : T.angles = α := h
  have h0 : ∀ k, 0 ≤ T.angles k := fun k => by
    fin_cases k <;>
      simp [TruncatedTetrahedron.angles, TruncatedTetrahedron.dihedralAngle, arccos_nonneg]
  have hs := TruncatedTetrahedron.isHyperidealAngles_iff.1 T.isHyperidealAngles_angles
  simp only [abs_of_nonneg (h0 _)] at hs
  exact ⟨h0, hs⟩

/-- An asymmetric example: `e₃, e₄, e₅` bound a face, so their angles may have sum above `π`. -/
theorem exists_hasDihedralAngles_asymmetric :
    ∃ T : TruncatedTetrahedron, T.HasDihedralAngles ![0, 0, 0, 6 / 5, 6 / 5, 6 / 5] := by
  have := pi_gt_three
  refine TruncatedTetrahedron.exists_angles_eq
    (TruncatedTetrahedron.isHyperidealAngles_iff.2 ?_) fun k => ?_
  · simp [abs_of_pos]
    constructor <;> linarith
  · fin_cases k <;> simp <;> first | positivity | (constructor <;> linarith)

/-- The angle is the interior one: it is acute, right or obtuse as the inward normals of the
two faces pair positively, to zero or negatively. -/
theorem hasDihedralAngles_sign {T : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) :
    (α 0 < π / 2 ↔ 0 < minkowskiPairing (T.normal 0) (T.normal 1)) ∧
      (α 0 = π / 2 ↔ minkowskiPairing (T.normal 0) (T.normal 1) = 0) ∧
      (α 0 ≤ π / 2 ↔ 0 ≤ minkowskiPairing (T.normal 0) (T.normal 1)) := by
  subst h
  have hs : 0 < √(minkowskiPairing (T.normal 0) (T.normal 0) *
      minkowskiPairing (T.normal 1) (T.normal 1)) :=
    Real.sqrt_pos.2 (mul_pos_of_neg_of_neg (T.normal_spacelike 0) (T.normal_spacelike 1))
  simp only [TruncatedTetrahedron.angles, Matrix.cons_val_zero, TruncatedTetrahedron.dihedralAngle]
  exact ⟨arccos_lt_pi_div_two.trans (div_pos_iff_of_pos_right hs),
    arccos_eq_pi_div_two.trans ⟨fun e => (div_eq_zero_iff.1 e).resolve_right hs.ne',
      fun e => by rw [e, zero_div]⟩,
    arccos_le_pi_div_two.trans (le_div_iff₀ hs |>.trans (by rw [zero_mul]))⟩

/-- With `e₃, e₄, e₅` in place of `e₀, e₁, e₂` there is none: `e₀, e₁, e₂` meet at one vertex. -/
theorem not_hasDihedralAngles_asymmetric (T : TruncatedTetrahedron) :
    ¬T.HasDihedralAngles ![6 / 5, 6 / 5, 6 / 5, 0, 0, 0] := fun h => by
  have := (hasDihedralAngles_vertex_sum h).2.1
  simp at this
  linarith [pi_lt_d2]

/-! ### Hyperbolic 6-tuples -/

/-- Six numbers all `1/2`: the regular ideal octahedron. -/
theorem isHyperbolicAngleTuple_half : IsHyperbolicAngleTuple fun _ => 1 / 2 := by
  norm_num [IsHyperbolicAngleTuple, IsHyperbolicAngleTriple]

/-- Above `1/2`: the angles of the compact example. -/
theorem isHyperbolicAngleTuple_above :
    IsHyperbolicAngleTuple fun _ => 1 / 2 + arccos (41 / 59) / (2 * π) := by
  refine isHyperbolicAngleTuple_iff_exists.2
    ⟨fun _ => by have := arccos_nonneg (41 / 59 : ℝ); positivity, compactExample, ?_⟩
  simp only [add_sub_cancel_left, mul_div_cancel₀ _ two_pi_pos.ne',
    abs_of_nonneg (arccos_nonneg _)]
  exact compactExample_hasDihedralAngles

/-- Below `1/2`: the same tetrahedron. -/
theorem isHyperbolicAngleTuple_below :
    IsHyperbolicAngleTuple fun _ => 1 / 2 - arccos (41 / 59) / (2 * π) := by
  refine isHyperbolicAngleTuple_iff_exists.2 ⟨fun _ => ?_, compactExample, ?_⟩
  · have h : arccos (41 / 59 : ℝ) < π := by
      rw [← arccos_neg_one]
      exact strictAntiOn_arccos (by norm_num) (by norm_num) (by norm_num)
    have : arccos (41 / 59 : ℝ) / (2 * π) < 1 / 2 := by
      rw [div_lt_iff₀ two_pi_pos]; linarith
    linarith
  · simp only [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ two_pi_pos.ne', abs_neg,
      abs_of_nonneg (arccos_nonneg _)]
    exact compactExample_hasDihedralAngles

/-- Entries on both sides of `1/2`; `θ₃, θ₄, θ₅` bound a face. -/
theorem isHyperbolicAngleTuple_mixed :
    IsHyperbolicAngleTuple ![1 / 2, 1 / 2, 1 / 2, 7 / 10, 7 / 10, 3 / 10] := by
  simp [IsHyperbolicAngleTuple, IsHyperbolicAngleTriple, Fin.forall_fin_succ]
  norm_num

/-- The same numbers with `θ₀, θ₁, θ₂`, which belong to one vertex, far from `1/2`. -/
theorem not_isHyperbolicAngleTuple_mixed :
    ¬IsHyperbolicAngleTuple ![7 / 10, 7 / 10, 3 / 10, 1 / 2, 1 / 2, 1 / 2] := fun h => by
  have := h.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- Only the triple `(θ₀, θ₁, θ₂)` fails. -/
theorem not_isHyperbolicAngleTuple_012 :
    ¬IsHyperbolicAngleTuple ![7 / 10, 7 / 10, 7 / 10, 1 / 2, 1 / 2, 1 / 2] := fun h => by
  have := h.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- Only the triple `(θ₀, θ₄, θ₅)` fails. -/
theorem not_isHyperbolicAngleTuple_045 :
    ¬IsHyperbolicAngleTuple ![7 / 10, 1 / 2, 1 / 2, 1 / 2, 7 / 10, 7 / 10] := fun h => by
  have := h.2.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- Only the triple `(θ₃, θ₁, θ₅)` fails; `(θ₃, θ₂, θ₅)` would not. -/
theorem not_isHyperbolicAngleTuple_315 :
    ¬IsHyperbolicAngleTuple ![1 / 2, 7 / 10, 1 / 2, 7 / 10, 1 / 2, 7 / 10] := fun h => by
  have := h.2.2.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- Only the triple `(θ₃, θ₄, θ₂)` fails. -/
theorem not_isHyperbolicAngleTuple_342 :
    ¬IsHyperbolicAngleTuple ![1 / 2, 1 / 2, 7 / 10, 7 / 10, 7 / 10, 1 / 2] := fun h => by
  have := h.2.2.2.2
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- The sum of a triple is not `2`: six numbers `2/3` give angle sums `π`. -/
theorem not_isHyperbolicAngleTuple_two_thirds : ¬IsHyperbolicAngleTuple fun _ => 2 / 3 := fun h => by
  have := h.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- The sum of a triple is not `1`. -/
theorem not_isHyperbolicAngleTuple_third : ¬IsHyperbolicAngleTuple fun _ => 1 / 3 := fun h => by
  have := h.2.1
  simp [IsHyperbolicAngleTriple] at this
  norm_num at this

/-- The sum of two entries less the third is not `1`, whichever is the third. -/
theorem not_isHyperbolicAngleTuple_excess :
    ¬IsHyperbolicAngleTuple ![7 / 10, 7 / 10, 2 / 5, 1 / 2, 1 / 2, 1 / 2] ∧
      ¬IsHyperbolicAngleTuple ![7 / 10, 2 / 5, 7 / 10, 1 / 2, 1 / 2, 1 / 2] ∧
      ¬IsHyperbolicAngleTuple ![2 / 5, 7 / 10, 7 / 10, 1 / 2, 1 / 2, 1 / 2] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := h.2.1 <;> simp [IsHyperbolicAngleTriple] at this <;> norm_num at this

/-- The triangle inequalities are strict, whichever entry is the greatest. -/
theorem not_isHyperbolicAngleTuple_degenerate :
    ¬IsHyperbolicAngleTuple ![3 / 10, 3 / 10, 3 / 5, 1 / 2, 1 / 2, 1 / 2] ∧
      ¬IsHyperbolicAngleTuple ![3 / 10, 3 / 5, 3 / 10, 1 / 2, 1 / 2, 1 / 2] ∧
      ¬IsHyperbolicAngleTuple ![3 / 5, 3 / 10, 3 / 10, 1 / 2, 1 / 2, 1 / 2] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := h.2.1 <;> simp [IsHyperbolicAngleTriple] at this <;> norm_num at this

/-- A tuple of Reshetikhin–Turaev type, with the sums of its triples below `1`, is never of
hyperbolic type: one such sum is enough. -/
theorem not_isHyperbolicAngleTuple_of_sum_lt_one {θ : Fin 6 → ℝ} (h : θ 0 + θ 1 + θ 2 < 1) :
    ¬IsHyperbolicAngleTuple θ := fun hθ =>
  lt_asymm h hθ.2.1.2.1.1

/-- Six zeros are not of hyperbolic type. -/
theorem not_isHyperbolicAngleTuple_zero : ¬IsHyperbolicAngleTuple fun _ => 0 := fun h => by
  have := h.2.1
  simp [IsHyperbolicAngleTriple] at this

/-- Hyperbolic type is the existence of a truncated tetrahedron with the angles `|2π(θᵢ - 1/2)|`
at the edges `eᵢ`. -/
theorem isHyperbolicAngleTuple_iff_tetrahedron (θ : Fin 6 → ℝ) :
    IsHyperbolicAngleTuple θ ↔ (∀ i, 0 < θ i) ∧
      ∃ T : TruncatedTetrahedron, T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)| :=
  isHyperbolicAngleTuple_iff_exists

/-- No truncated tetrahedron has six equal angles below `π` with cosine at most `1/3`. -/
theorem not_hasDihedralAngles_const (T : TruncatedTetrahedron) {c : ℝ} (hπ : c < π)
    (hc : arccos (1 / 3) ≤ c) : ¬T.HasDihedralAngles fun _ => c :=
  TruncatedTetrahedron.angles_ne_const T hπ hc

/-- Six numbers `3/4` would need six right angles. -/
theorem not_isHyperbolicAngleTuple_large : ¬IsHyperbolicAngleTuple fun _ => 3 / 4 := by
  intro h
  obtain ⟨-, T, hT⟩ := isHyperbolicAngleTuple_iff_exists.1 h
  refine not_hasDihedralAngles_const T (c := π / 2) (by linarith [pi_pos]) ?_ ?_
  · exact arccos_le_pi_div_two.2 (by norm_num)
  · convert hT using 2
    rw [abs_of_pos (by positivity)]
    ring

/-! ### Hyperideal tetrahedra -/

/-- A tetrahedron is hyperideal exactly when none of its six angles is `0`. -/
theorem isHyperideal_iff (T : TruncatedTetrahedron) : T.IsHyperideal ↔ ∀ k, T.angles k ≠ 0 := by
  constructor
  · intro h k
    obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : Fin 4, p ≠ q ∧ TruncatedTetrahedron.edgeIndex p q = k := by
      revert k
      decide
    exact (T.edge_nonempty_iff hpq).1 (h p q hpq)
  · exact fun h p q hpq => (T.edge_nonempty_iff hpq).2 (h _)

/-- The compact truncated tetrahedra are the hyperideal ones: an edge at infinity is an ideal vertex
of the polyhedron. -/
theorem isHyperideal_iff_isCompact (T : TruncatedTetrahedron) :
    T.IsHyperideal ↔ IsCompact T.toSet :=
  FurtherTheory.isCompact_toSet_iff.symm

/-- The compact example is hyperideal. -/
theorem isHyperideal_compactExample : compactExample.IsHyperideal :=
  (isHyperideal_iff _).2 fun k => by
    rw [show compactExample.angles = _ from compactExample_hasDihedralAngles]
    exact (arccos_pos.2 (by norm_num)).ne'

/-- The regular ideal octahedron is not: every edge is a point at infinity. -/
theorem not_isHyperideal_ideal : ¬ideal.IsHyperideal := fun h =>
  (isHyperideal_iff _).1 h 0 (congrFun ideal_hasDihedralAngles 0)

/-- One angle `0` is enough to spoil it. -/
theorem not_isHyperideal_asymmetric (T : TruncatedTetrahedron)
    (hT : T.HasDihedralAngles ![0, 0, 0, 6 / 5, 6 / 5, 6 / 5]) : ¬T.IsHyperideal := fun h =>
  (isHyperideal_iff _).1 h 0 (congrFun hT 0)

/-! ### Hyperbolic 6-tuples -/

/-- The angle of the compact example as a multiple of `2π`; it lies in `(0, 1/4)`. -/
def excess : ℝ := arccos (41 / 59) / (2 * π)

theorem excess_pos : 0 < excess :=
  div_pos (arccos_pos.2 (by norm_num)) (by positivity)

theorem excess_lt : excess < 1 / 4 := by
  rw [excess, div_lt_iff₀ (by positivity)]
  have : arccos (41 / 59 : ℝ) < π / 2 := arccos_lt_pi_div_two.2 (by norm_num)
  linarith

theorem two_pi_mul_excess : 2 * π * excess = arccos (41 / 59) := by
  have := pi_ne_zero
  rw [excess]
  field_simp

/-- The entries are positive as soon as there is a tetrahedron: its angles are below `π`. -/
theorem pos_of_hasDihedralAngles {θ : Fin 6 → ℝ} {T : TruncatedTetrahedron}
    (hT : T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)|) (i : Fin 6) : 0 < θ i := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hasDihedralAngles_vertex_sum hT
  have hlt : |2 * π * (θ i - 1 / 2)| < π := by
    have n : ∀ k, 0 ≤ |2 * π * (θ k - 1 / 2)| := fun k => abs_nonneg _
    have := n 0; have := n 1; have := n 2; have := n 3; have := n 4; have := n 5
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> linarith
  have := (abs_lt.1 hlt).1
  nlinarith [pi_pos]

/-- Six numbers `1/2 + c`, where `2πc` is the angle of the compact example. -/
theorem isHyperidealAngleTuple_above :
    IsHyperidealAngleTuple (fun _ => 1 / 2 + excess) compactExample := by
  refine compactExample_hasDihedralAngles.trans ?_
  simp only [add_sub_cancel_left, two_pi_mul_excess, abs_of_nonneg (arccos_nonneg _)]

/-- Six numbers `1/2 - c` have the same tetrahedron: only the distance from `1/2` matters. -/
theorem isHyperidealAngleTuple_below :
    IsHyperidealAngleTuple (fun _ => 1 / 2 - excess) compactExample := by
  refine compactExample_hasDihedralAngles.trans ?_
  simp only [sub_sub_cancel_left, mul_neg, two_pi_mul_excess, abs_neg,
    abs_of_nonneg (arccos_nonneg _)]

/-- The entries may lie on both sides of `1/2`. -/
theorem isHyperidealAngleTuple_mixed :
    IsHyperidealAngleTuple (fun i => if i.val < 3 then 1 / 2 + excess else 1 / 2 - excess)
      compactExample := by
  refine compactExample_hasDihedralAngles.trans (funext fun i => ?_)
  beta_reduce
  split_ifs <;> simp [mul_neg, two_pi_mul_excess, abs_of_nonneg (arccos_nonneg _)]

/-- Six numbers `1/2` belong to the regular ideal octahedron, whose faces are tangent at infinity,
and not to the compact example. -/
theorem isHyperidealAngleTuple_half : IsHyperidealAngleTuple (fun _ => 1 / 2) ideal ∧
    ¬IsHyperidealAngleTuple (fun _ => 1 / 2) compactExample := by
  refine ⟨ideal_hasDihedralAngles.trans (by simp), fun h => ?_⟩
  exact (isHyperideal_iff _).1 isHyperideal_compactExample 0 ((congrFun h 0).trans (by simp))

/-- A tuple has a tetrahedron exactly when it is of hyperbolic type, by the inequalities. -/
theorem exists_isHyperidealAngleTuple_iff {θ : Fin 6 → ℝ} :
    (∃ T, IsHyperidealAngleTuple θ T) ↔ IsHyperbolicAngleTuple θ := by
  rw [isHyperbolicAngleTuple_iff_exists]
  exact ⟨fun ⟨T, hT⟩ => ⟨pos_of_hasDihedralAngles hT, T, hT⟩, And.right⟩

/-- A tuple has only one tetrahedron, up to isometry, and all tetrahedra of that isometry class
belong to the tuple when their angles are the same. -/
theorem isIsometric_of_isHyperidealAngleTuple {θ : Fin 6 → ℝ} {T T' : TruncatedTetrahedron}
    (h : IsHyperidealAngleTuple θ T) :
    (IsHyperidealAngleTuple θ T' → T.IsIsometric T') ∧
      (T'.angles = T.angles → IsHyperidealAngleTuple θ T') :=
  ⟨fun h' => TruncatedTetrahedron.isIsometric_of_angles_eq (Eq.trans h (Eq.symm h')),
    fun h' => h'.trans h⟩

/-- The tetrahedron of a tuple has its edges in hyperbolic space, and is compact, exactly when no
entry is `1/2`. -/
theorem isHyperideal_iff_of_isHyperidealAngleTuple {θ : Fin 6 → ℝ} {T : TruncatedTetrahedron}
    (h : IsHyperidealAngleTuple θ T) :
    (T.IsHyperideal ↔ ∀ i, θ i ≠ 1 / 2) ∧ (IsCompact T.toSet ↔ ∀ i, θ i ≠ 1 / 2) := by
  rw [← isHyperideal_iff_isCompact, and_self, isHyperideal_iff, show T.angles = _ from h]
  simp [pi_ne_zero, sub_eq_zero]

/-- Six equal numbers: the range is `(1/3, 2/3)`. -/
theorem isHyperidealAngleTuple_const_iff {t : ℝ} :
    (∃ T, IsHyperidealAngleTuple (fun _ => t) T) ↔ t ∈ Set.Ioo (1 / 3) (2 / 3) := by
  rw [exists_isHyperidealAngleTuple_iff]
  constructor
  · intro h
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.2.1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have ht : IsHyperbolicAngleTriple t t t := by
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    exact ⟨fun _ => ⟨by linarith, by linarith⟩, ht, ht, ht, ht⟩

/-- Six numbers `3/4` would need six right angles. -/
theorem not_isHyperidealAngleTuple_large (T : TruncatedTetrahedron) :
    ¬IsHyperidealAngleTuple (fun _ => 3 / 4) T :=
  fun h => not_isHyperbolicAngleTuple_large (exists_isHyperidealAngleTuple_iff.1 ⟨T, h⟩)

/-- Every truncated tetrahedron belongs to a tuple, with no entry below `1/2`. -/
theorem isHyperidealAngleTuple_of_angles (T : TruncatedTetrahedron) :
    IsHyperidealAngleTuple (fun i => 1 / 2 + T.angles i / (2 * π)) T := by
  refine funext fun i => ?_
  rw [add_sub_cancel_left, mul_div_cancel₀ _ two_pi_pos.ne',
    abs_of_nonneg ((hasDihedralAngles_vertex_sum (T := T) rfl).1 i)]

/-- The entries lie strictly between `0` and `1`, and the angles in `[0, π)`. -/
theorem isHyperidealAngleTuple_bounds {θ : Fin 6 → ℝ} {T : TruncatedTetrahedron}
    (h : IsHyperidealAngleTuple θ T) (i : Fin 6) :
    θ i ∈ Set.Ioo 0 1 ∧ T.angles i ∈ Set.Ico 0 π := by
  have hi := (exists_isHyperidealAngleTuple_iff.1 ⟨T, h⟩).mem_Ioo i
  rw [congrFun h i]
  refine ⟨hi, abs_nonneg _, abs_lt.2 ⟨?_, ?_⟩⟩ <;> nlinarith [pi_pos, hi.1, hi.2]

/-- In terms of six angles `α`: a tetrahedron exists for those in `[0, π)` with the three at each
truncation face summing to less than `π`, whichever of the two parameters `1/2 ± αᵢ/2π` is taken at
each edge. -/
theorem isHyperidealAngleTuple_iff_angles {α : Fin 6 → ℝ} (hα : ∀ i, α i ∈ Set.Ico 0 π)
    (up : Fin 6 → Bool) :
    (∃ T, IsHyperidealAngleTuple
        (fun i => if up i then 1 / 2 + α i / (2 * π) else 1 / 2 - α i / (2 * π)) T) ↔
      α 0 + α 1 + α 2 < π ∧ α 0 + α 4 + α 5 < π ∧ α 3 + α 1 + α 5 < π ∧ α 3 + α 4 + α 2 < π := by
  have hπ := pi_pos
  have hb : ∀ i, α i / (2 * π) < 1 / 2 := fun i => by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(hα i).2]
  have h0 : ∀ i, 0 ≤ α i / (2 * π) := fun i => div_nonneg (hα i).1 (by positivity)
  set θ : Fin 6 → ℝ := fun i => if up i then 1 / 2 + α i / (2 * π) else 1 / 2 - α i / (2 * π)
  have habs : ∀ i, |θ i - 1 / 2| = α i / (2 * π) := fun i => by
    simp only [θ]
    split_ifs <;> simp [abs_of_nonneg (h0 i)]
  have key : ∀ i j k, IsHyperbolicAngleTriple (θ i) (θ j) (θ k) ↔ α i + α j + α k < π := by
    intro i j k
    rw [isHyperbolicAngleTriple_iff, habs, habs, habs, ← add_div, ← add_div,
      div_lt_iff₀ (by positivity), show 1 / 2 * (2 * π) = π by ring]
  have hI : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := fun i => by
    have := hb i; have := h0 i
    simp only [θ]
    split_ifs <;> constructor <;> linarith
  rw [exists_isHyperidealAngleTuple_iff]
  exact (and_iff_right hI).trans <| and_congr (key _ _ _) <| and_congr (key _ _ _) <|
    and_congr (key _ _ _) (key _ _ _)

/-- The parametrisation is two-to-one at each edge: the tuples of a tetrahedron arise from one of
them by replacing some of the `θᵢ` by `1 - θᵢ`. -/
theorem isHyperidealAngleTuple_flip {θ θ' : Fin 6 → ℝ} {T : TruncatedTetrahedron}
    (h : IsHyperidealAngleTuple θ T) :
    IsHyperidealAngleTuple θ' T ↔ ∀ i, θ' i = θ i ∨ θ' i = 1 - θ i := by
  have key (i : Fin 6) : |2 * π * (θ i - 1 / 2)| = |2 * π * (θ' i - 1 / 2)| ↔
      θ' i = θ i ∨ θ' i = 1 - θ i := by
    rw [abs_mul (2 * π), abs_mul (2 * π), mul_right_inj' (abs_ne_zero.2 two_pi_pos.ne'), abs_eq_abs]
    constructor <;> rintro (e | e) <;> first | (left; linarith) | (right; linarith)
  constructor
  · exact fun h' i => (key i).1 (congrFun (Eq.trans (Eq.symm h) h') i)
  · exact fun h' => Eq.trans h (funext fun i => (key i).2 (h' i))

/-- The tuples of hyperbolic type, by the distances of their entries to `1/2`. -/
theorem isHyperbolicAngleTuple_iff_abs {θ : Fin 6 → ℝ} :
    IsHyperbolicAngleTuple θ ↔
      |θ 0 - 1 / 2| + |θ 1 - 1 / 2| + |θ 2 - 1 / 2| < 1 / 2 ∧
      |θ 0 - 1 / 2| + |θ 4 - 1 / 2| + |θ 5 - 1 / 2| < 1 / 2 ∧
      |θ 3 - 1 / 2| + |θ 1 - 1 / 2| + |θ 5 - 1 / 2| < 1 / 2 ∧
      |θ 3 - 1 / 2| + |θ 4 - 1 / 2| + |θ 2 - 1 / 2| < 1 / 2 := by
  simp only [IsHyperbolicAngleTuple, isHyperbolicAngleTriple_iff]
  refine and_iff_right_of_imp fun ⟨h1, h2, h3, h4⟩ i => ?_
  have n : ∀ k, 0 ≤ |θ k - 1 / 2| := fun k => abs_nonneg _
  have hi : |θ i - 1 / 2| ≤ 1 / 2 := by
    have := n 0; have := n 1; have := n 2; have := n 3; have := n 4; have := n 5
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> linarith
  have := abs_le.1 hi
  constructor <;> linarith

/-- The tuples of hyperbolic type form an open convex set. -/
theorem isOpen_and_convex_isHyperbolicAngleTuple :
    IsOpen {θ | IsHyperbolicAngleTuple θ} ∧ Convex ℝ {θ | IsHyperbolicAngleTuple θ} := by
  simp only [isHyperbolicAngleTuple_iff_abs]
  have ho (i j k : Fin 6) :
      IsOpen {θ : Fin 6 → ℝ | |θ i - 1 / 2| + |θ j - 1 / 2| + |θ k - 1 / 2| < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hc (i j k : Fin 6) :
      Convex ℝ {θ : Fin 6 → ℝ | |θ i - 1 / 2| + |θ j - 1 / 2| + |θ k - 1 / 2| < 1 / 2} := by
    intro θ hθ θ' hθ' a b ha hb hab
    have tri (l : Fin 6) :
        |(a • θ + b • θ') l - 1 / 2| ≤ a * |θ l - 1 / 2| + b * |θ' l - 1 / 2| := by
      rw [show (a • θ + b • θ') l - 1 / 2 = a * (θ l - 1 / 2) + b * (θ' l - 1 / 2) by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (1 / 2 : ℝ) * hab]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 := tri i
    have h2 := tri j
    have h3 := tri k
    simp only [Set.mem_ofPred_eq] at *
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith
  exact ⟨(ho 0 1 2).inter ((ho 0 4 5).inter ((ho 3 1 5).inter (ho 3 4 2))),
    (hc 0 1 2).inter ((hc 0 4 5).inter ((hc 3 1 5).inter (hc 3 4 2)))⟩

/-- The tuples of hyperbolic type are those that have a tetrahedron; the ones with a hyperideal
tetrahedron, all edges in hyperbolic space, are dense in them. -/
theorem subset_closure_isHyperideal :
    {θ | IsHyperbolicAngleTuple θ} ⊆
      closure {θ | ∃ T, IsHyperidealAngleTuple θ T ∧ T.IsHyperideal} := by
  intro θ hθ
  have hl : Filter.Tendsto
      (fun n : ℕ => fun i => if θ i = 1 / 2 then 1 / 2 + 1 / ((n : ℝ) + 1) else θ i)
      Filter.atTop (nhds θ) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    split_ifs with h
    · rw [h]
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [hl.eventually (isOpen_and_convex_isHyperbolicAngleTuple.1.mem_nhds hθ)] with n hn
  obtain ⟨T, hT⟩ := exists_isHyperidealAngleTuple_iff.2 hn
  refine ⟨T, hT, (isHyperideal_iff_of_isHyperidealAngleTuple hT).1.2 fun i => ?_⟩
  split_ifs with h
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · exact h

/-! ### The octahedron, boundedness and isometries -/

theorem mem_ideal_iff (p : UpperHalfSpace) : p ∈ ideal.toSet ↔
    |toMinkowski p 1| + |toMinkowski p 2| + |toMinkowski p 3| ≤ toMinkowski p 0 := by
  generalize hm : toMinkowski p = m
  simp only [TruncatedTetrahedron.toSet, Set.mem_ofPred_eq, hm, ideal, cube, minkowskiPairing,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp [signs]
  constructor
  · intro h
    rcases abs_choice (m 1) with e1 | e1 <;> rcases abs_choice (m 2) with e2 | e2 <;>
      rcases abs_choice (m 3) with e3 | e3 <;> rw [e1, e2, e3] <;> linarith
  · intro h
    have := le_abs_self (m 1); have := neg_le_abs (m 1)
    have := le_abs_self (m 2); have := neg_le_abs (m 2)
    have := le_abs_self (m 3); have := neg_le_abs (m 3)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- In the coordinates of `toMinkowski` the Hermitian matrix is `[[t + z, x + iy], [x - iy, t - z]]`. -/
theorem hermitianMatrix_eq (p : UpperHalfSpace) : hermitianMatrix p =
    !![((toMinkowski p 0 + toMinkowski p 3 : ℝ) : ℂ), ⟨toMinkowski p 1, toMinkowski p 2⟩;
      ⟨toMinkowski p 1, -toMinkowski p 2⟩, ((toMinkowski p 0 - toMinkowski p 3 : ℝ) : ℂ)] := by
  have := p.height_pos.ne'
  simp [hermitianMatrix, toMinkowski]
  constructor <;> field_simp <;> ring

/-- `cube 1` is the regular ideal octahedron. -/
theorem ideal_toSet : ideal.toSet = regularIdealOctahedron := by
  ext p
  rw [mem_ideal_iff, regularIdealOctahedron, Set.mem_ofPred_eq, hermitianMatrix_eq]
  generalize toMinkowski p 0 = t, toMinkowski p 1 = x, toMinkowski p 2 = y,
    toMinkowski p 3 = z
  constructor
  · intro h
    refine ⟨![t + z - |x| - |y|, t - z - |x| - |y|, max x 0, max (-x) 0, max y 0, max (-y) 0],
      fun i => ?_, ?_⟩
    · have := neg_abs_le z; have := le_abs_self z
      fin_cases i <;> simp <;> linarith
    · have hx : max x 0 + max (-x) 0 = |x| ∧ max x 0 - max (-x) 0 = x := by
        rcases le_total 0 x with hx | hx <;> simp [hx, abs_of_nonneg, abs_of_nonpos]
      have hy : max y 0 + max (-y) 0 = |y| ∧ max y 0 - max (-y) 0 = y := by
        rcases le_total 0 y with hy | hy <;> simp [hy, abs_of_nonneg, abs_of_nonpos]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_six, regularIdealOctahedronVertex, idealPointMatrix, Complex.ext_iff,
          Complex.normSq] <;> (first | constructor | skip) <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rintro ⟨c, hc, h⟩
    have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
    have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
    have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    have h01' := congrArg Complex.im (congrFun (congrFun h 0) 1)
    simp [Fin.sum_univ_six, regularIdealOctahedronVertex, idealPointMatrix, Complex.normSq]
      at h00 h11 h01 h01'
    have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4; have := hc 5
    rcases abs_choice x with e1 | e1 <;> rcases abs_choice y with e2 | e2 <;>
      rcases abs_choice z with e3 | e3 <;> rw [e1, e2, e3] <;> linarith

/-- The octahedron gives `v₈`. -/
theorem ideal_volume : ideal.volume = volRegularIdealOctahedron := by
  rw [TruncatedTetrahedron.volume, ideal_toSet, volRegularIdealOctahedron]

/-- The octahedron's volume is `8 Λ(π/4)`, Λ the Lobachevsky function. -/
theorem ideal_volume_eq_lobachevsky : ideal.volume = 8 * Hyperbolic.lobachevsky (π / 4) :=
  ideal_volume.trans volRegularIdealOctahedron_eq

/-- Numerically `3.663 < v₈ < 3.666`. -/
theorem ideal_volume_bounds : 3.663 < ideal.volume ∧ ideal.volume < 3.666 := by
  rw [ideal_volume_eq_lobachevsky]
  obtain ⟨h1, h2⟩ := Hyperbolic.lobachevsky_pi_div_four_bounds
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- The measure of a truncated tetrahedron is finite, so the real number loses nothing. -/
theorem volume_finite (T : TruncatedTetrahedron) :
    hyperbolicMeasure T.toSet < ⊤ ∧ ENNReal.ofReal T.volume = hyperbolicMeasure T.toSet :=
  ⟨T.hyperbolicMeasure_toSet_lt_top,
    ENNReal.ofReal_toReal T.hyperbolicMeasure_toSet_lt_top.ne⟩

/-- Isometric truncated tetrahedra have the same volume. -/
theorem volume_eq_of_isIsometric {T T' : TruncatedTetrahedron} (h : T.IsIsometric T') :
    T.volume = T'.volume := by
  obtain ⟨f, hf, hset⟩ := h
  have hm : MeasurableSet T.toSet := by
    simp only [TruncatedTetrahedron.toSet, Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const
        (TruncatedTetrahedron.measurable_toMinkowski_pairing _)).inter
        (measurableSet_le measurable_const (TruncatedTetrahedron.measurable_toMinkowski_pairing _))
  rw [TruncatedTetrahedron.volume, TruncatedTetrahedron.volume, ← hset,
    hyperbolicMeasure_image_of_pairing f hf hm]

/-- The six angles determine the volume. -/
theorem volume_eq_of_hasDihedralAngles {T T' : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) (h' : T'.HasDihedralAngles α) : T.volume = T'.volume :=
  volume_eq_of_isIsometric (TruncatedTetrahedron.isIsometric_of_angles_eq (Eq.trans h (Eq.symm h')))

/-- The tetrahedra of a tuple have one volume; for six numbers `1/2` it is `v₈`. -/
theorem volume_of_isHyperidealAngleTuple {θ : Fin 6 → ℝ} {T T' : TruncatedTetrahedron}
    (h : IsHyperidealAngleTuple θ T) (h' : IsHyperidealAngleTuple θ T') :
    T.volume = T'.volume ∧ ((∀ i, θ i = 1 / 2) → T.volume = volRegularIdealOctahedron) := by
  refine ⟨volume_eq_of_hasDihedralAngles h h', fun hθ => ?_⟩
  rw [← ideal_volume]
  exact volume_eq_of_hasDihedralAngles h (by simpa [hθ] using ideal_hasDihedralAngles)

/-- The squares of numbers in `[0, 4t/5]` with sum at most `5t/4` add up to at most `97t²/100`. -/
theorem sq_sum_le {t u v w : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (u1 : u ≤ 4 / 5 * t) (v1 : v ≤ 4 / 5 * t) (w1 : w ≤ 4 / 5 * t) (h : u + v + w ≤ 5 / 4 * t) :
    u ^ 2 + v ^ 2 + w ^ 2 ≤ 97 / 100 * t ^ 2 := by
  have eu := mul_nonneg hu (sub_nonneg.2 u1)
  have ev := mul_nonneg hv (sub_nonneg.2 v1)
  have ew := mul_nonneg hw (sub_nonneg.2 w1)
  have eh := mul_nonneg ht (sub_nonneg.2 h)
  rcases le_or_gt (u + v + w) (6 / 5 * t) with hs | hs
  · nlinarith [mul_nonneg ht (sub_nonneg.2 hs), mul_nonneg ht ht]
  have mid : ∀ x, t / 20 ≤ x → x ≤ 3 / 4 * t → 3 / 80 * t ^ 2 ≤ x * (4 / 5 * t - x) :=
    fun x a b => by nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
  rcases le_or_gt (t / 20) u with a | a
  · rcases le_or_gt u (3 / 4 * t) with b | b
    · nlinarith [mid u a b]
    · rcases le_or_gt (t / 20) v with a' | a'
      · nlinarith [mid v a' (by linarith)]
      · nlinarith [mid w (by linarith) (by linarith)]
  · rcases le_or_gt (t / 20) v with a' | a'
    · rcases le_or_gt v (3 / 4 * t) with b | b
      · nlinarith [mid v a' b]
      · nlinarith [mid w (by linarith) (by linarith)]
    · linarith

/-- The compact example is bounded. -/
theorem compactExample_bounded {p : UpperHalfSpace} (hp : p ∈ compactExample.toSet) :
    toMinkowski p 0 ≤ 6 := by
  obtain ⟨ht, hsq⟩ := toMinkowski_props p
  generalize hm : toMinkowski p = m at *
  simp only [TruncatedTetrahedron.toSet, Set.mem_ofPred_eq, hm, compactExample, cube,
    minkowskiPairing, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] at hp
  simp [signs] at hp
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := hp
  have l1 : |m 1| + |m 2| + |m 3| ≤ 5 / 4 * m 0 := by
    rcases abs_choice (m 1) with e1 | e1 <;> rcases abs_choice (m 2) with e2 | e2 <;>
      rcases abs_choice (m 3) with e3 | e3 <;> rw [e1, e2, e3] <;> linarith
  have u1 : |m 1| ≤ 4 / 5 * m 0 := abs_le.2 ⟨by linarith, by linarith⟩
  have u2 : |m 2| ≤ 4 / 5 * m 0 := abs_le.2 ⟨by linarith, by linarith⟩
  have u3 : |m 3| ≤ 4 / 5 * m 0 := abs_le.2 ⟨by linarith, by linarith⟩
  have := sq_sum_le ht.le (abs_nonneg (m 1)) (abs_nonneg (m 2)) (abs_nonneg (m 3)) u1 u2 u3 l1
  rw [sq_abs, sq_abs, sq_abs] at this
  nlinarith

/-- The dihedral angles determine a truncated tetrahedron up to isometry, also in the limit cases
where some of them are `0`. -/
theorem isIsometric_of_hasDihedralAngles {T T' : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (hT : T.HasDihedralAngles α) (hT' : T'.HasDihedralAngles α) : T.IsIsometric T' :=
  TruncatedTetrahedron.isIsometric_of_angles_eq (Eq.trans hT (Eq.symm hT'))

theorem isIsometric_refl (T : TruncatedTetrahedron) : T.IsIsometric T :=
  ⟨Equiv.refl _, fun _ _ => rfl, Set.image_id _⟩

/-- Congruence is symmetric. -/
theorem isIsometric_symm {T T' : TruncatedTetrahedron} (h : T.IsIsometric T') :
    T'.IsIsometric T := by
  obtain ⟨f, hf, hset⟩ := h
  refine ⟨f.symm, fun p q => ?_, ?_⟩
  · rw [← hf (f.symm p) (f.symm q), f.apply_symm_apply, f.apply_symm_apply]
  · rw [← hset, f.symm_image_image]

/-- Congruence is transitive. -/
theorem isIsometric_trans {T T' T'' : TruncatedTetrahedron} (h : T.IsIsometric T')
    (h' : T'.IsIsometric T'') : T.IsIsometric T'' := by
  obtain ⟨f, hf, hset⟩ := h
  obtain ⟨g, hg, hset'⟩ := h'
  refine ⟨f.trans g, fun p q => (hg _ _).trans (hf p q), ?_⟩
  rw [← hset', ← hset, Set.image_image]
  rfl

/-- An isometry carries a hyperideal tetrahedron to a hyperideal one, and never to one with two
faces tangent at infinity, whatever their volumes. -/
theorem isHyperideal_iff_of_isIsometric {T T' : TruncatedTetrahedron} (h : T.IsIsometric T') :
    T.IsHyperideal ↔ T'.IsHyperideal := by
  have key : ∀ {T T' : TruncatedTetrahedron}, T.IsIsometric T' → T.IsHyperideal →
      T'.IsHyperideal := by
    rintro T T' ⟨f, hf, hset⟩ hT
    rw [isHyperideal_iff_isCompact] at hT ⊢
    obtain ⟨C, hC⟩ := hT.bddAbove_image (FurtherTheory.continuous_toMinkowski_pairing
      (toMinkowski (f.symm (axisPoint 1 one_pos)))).continuousOn
    refine (FurtherTheory.isCompact_toMinkowski_le C).of_isClosed_subset
      (FurtherTheory.isClosed_toSet T') ?_
    rw [← hset]
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hC ⟨p, hp, rfl⟩
    have h2 := hf p (f.symm (axisPoint 1 one_pos))
    rw [f.apply_symm_apply, toMinkowski_axisPoint] at h2
    have h3 : toMinkowski (f p) 0 = minkowskiPairing (toMinkowski (f p))
        ![((1 : ℝ) ^ 2 + 1) / (2 * 1), 0, 0, (1 ^ 2 - 1) / (2 * 1)] := by simp [minkowskiPairing]
    exact h3.trans_le (h2.trans_le h1)
  exact ⟨key h, key (isIsometric_symm h)⟩

/-- The reflection `(x, y, z) ↦ (-x, y, z)`. -/
def reflect : UpperHalfSpace ≃ UpperHalfSpace where
  toFun p := ⟨!₂[-p.1 0, p.1 1, p.1 2], by simpa using p.height_pos⟩
  invFun p := ⟨!₂[-p.1 0, p.1 1, p.1 2], by simpa using p.height_pos⟩
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

theorem toMinkowski_reflect (p : UpperHalfSpace) : toMinkowski (reflect p) =
    ![toMinkowski p 0, -toMinkowski p 1, toMinkowski p 2, toMinkowski p 3] := by
  ext i
  fin_cases i <;> simp [toMinkowski, reflect, neg_div]

/-- Negation of the first space coordinate. -/
def negFirst (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0, -v 1, v 2, v 3]

theorem pairing_negFirst (v w : Fin 4 → ℝ) :
    minkowskiPairing (negFirst v) (negFirst w) = minkowskiPairing v w := by
  simp [minkowskiPairing, negFirst]

theorem pairing_reflect (p : UpperHalfSpace) (v : Fin 4 → ℝ) :
    minkowskiPairing (toMinkowski (reflect p)) (negFirst v) =
      minkowskiPairing (toMinkowski p) v := by
  rw [toMinkowski_reflect]
  exact pairing_negFirst _ _

/-- The mirror image. -/
def mirror (T : TruncatedTetrahedron) : TruncatedTetrahedron where
  normal i := negFirst (T.normal i)
  vertex i := negFirst (T.vertex i)
  normal_spacelike i := by rw [pairing_negFirst]; exact T.normal_spacelike i
  vertex_orthogonal i t h := by rw [pairing_negFirst]; exact T.vertex_orthogonal i t h
  vertex_pairing_pos t := by rw [pairing_negFirst]; exact T.vertex_pairing_pos t
  vertex_hyperideal t := by rw [pairing_negFirst]; exact T.vertex_hyperideal t
  nonempty := by
    obtain ⟨p, hp⟩ := T.nonempty
    exact ⟨reflect p, fun i => by rw [pairing_reflect]; exact hp i⟩
  faces_meet i j h := by
    obtain ⟨w, hw, h1, h2, h3, h4⟩ := T.faces_meet i j h
    refine ⟨negFirst w, fun e => hw ?_, ?_, ?_, ?_, fun k => ?_⟩
    · ext k
      have := congrFun e k
      fin_cases k <;> simpa [negFirst] using this
    all_goals rw [pairing_negFirst]
    exacts [h1, h2, h3, h4 k]
  truncations_disjoint i j h p := by
    obtain ⟨q, rfl⟩ := reflect.surjective p
    simpa only [pairing_reflect] using T.truncations_disjoint i j h q

/-- A mirror image is isometric, by a map reversing the orientation, and has the same angles. -/
theorem isIsometric_mirror (T : TruncatedTetrahedron) :
    T.IsIsometric (mirror T) ∧ (mirror T).HasDihedralAngles T.angles := by
  refine ⟨⟨reflect, fun p q => ?_, ?_⟩, ?_⟩
  · rw [toMinkowski_reflect, toMinkowski_reflect]
    exact pairing_negFirst _ _
  · ext p
    obtain ⟨q, rfl⟩ := reflect.surjective p
    rw [reflect.injective.mem_set_image]
    simp [TruncatedTetrahedron.toSet, mirror, pairing_reflect]
  · funext i
    fin_cases i <;>
      simp [TruncatedTetrahedron.angles, TruncatedTetrahedron.dihedralAngle, mirror,
        pairing_negFirst]

/-- The octahedron is unbounded and the compact example is not. -/
theorem not_isIsometric : ¬ideal.IsIsometric compactExample := by
  rintro ⟨f, hf, hset⟩
  have mem : ∀ h (hh : 0 < h), axisPoint h hh ∈ ideal.toSet := fun h hh => by
    rw [mem_ideal_iff, toMinkowski_axisPoint]
    simp
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
  have b0 := compactExample_bounded (hset ▸ Set.mem_image_of_mem f (mem 1 one_pos))
  have b1 := compactExample_bounded (hset ▸ Set.mem_image_of_mem f (mem 1000 (by norm_num)))
  have key := hf (axisPoint 1 one_pos) (axisPoint 1000 (by norm_num))
  rw [toMinkowski_axisPoint, toMinkowski_axisPoint] at key
  obtain ⟨t0, q0⟩ := toMinkowski_props (f (axisPoint 1 one_pos))
  obtain ⟨t1, q1⟩ := toMinkowski_props (f (axisPoint 1000 (by norm_num)))
  simp [minkowskiPairing] at key
  norm_num at key
  generalize toMinkowski (f (axisPoint 1 one_pos)) = u at *
  generalize toMinkowski (f (axisPoint 1000 _)) = v at *
  nlinarith [sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2), sq_nonneg (u 3 + v 3),
    mul_le_mul b0 b1 t1.le (by norm_num : (0 : ℝ) ≤ 6)]

end UpperHalfSpace.TruncatedTetrahedronSanity

end
