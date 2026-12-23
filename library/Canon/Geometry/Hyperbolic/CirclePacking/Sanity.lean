import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Canon.Geometry.Hyperbolic.CirclePacking
import Canon.Hyperbolic.QuasiFuchsian.Sanity
import Canon.Lemmas.ComplementaryLemmas.QuasiFuchsian.InfiniteDihedral
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.SurfaceSubgroupExamples
import Mathlib.Geometry.Euclidean.Sphere.Basic

noncomputable section

open scoped MatrixGroups UpperHalfPlane
open Topology

namespace CirclePacking.Sanity

open CirclePacking

/-- A unit circle of `ℂ` bounds on both sides: `c + 2` lies outside its closed disc. -/
theorem exterior_nonempty_of_complex (c : ℂ) : (Metric.closedBall c 1)ᶜ.Nonempty :=
  ⟨c + 2, by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_comm, dist_self_add_right]
    norm_num⟩

/-- Two unit circles centred at `0` and `2`, tangent at `1`; the nerve is one edge.
Thurston §13.6, p. 330: this is an instance of Corollary 13.6.2 with γ a single edge
(`tangentPair_adj`). -/
def tangentPair : CirclePacking ℂ (Fin 2) where
  center := ![0, 2]
  radius := fun _ => 1
  radius_pos _ := one_pos
  exterior_nonempty _ := exterior_nonempty_of_complex _
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact Metric.ball_disjoint_ball (by norm_num [Complex.dist_eq])

/-- Two unit circles centred at `0` and `3`, disjoint. -/
def farPair : CirclePacking ℂ (Fin 2) where
  center := ![0, 3]
  radius := fun _ => 1
  radius_pos _ := one_pos
  exterior_nonempty _ := exterior_nonempty_of_complex _
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact Metric.ball_disjoint_ball (by norm_num [Complex.dist_eq])

/-- Tangent circles have disjoint interiors: the unit circles about `0` and `2` form a packing.
Catalogue: qt-def-circle-packing. -/
theorem exists_tangent_packing :
    ∃ P : CirclePacking ℂ (Fin 2), P.center = ![0, 2] ∧ P.radius = fun _ => 1 :=
  ⟨tangentPair, rfl, rfl⟩

/-- Overlapping circles are not a packing: the unit circles about `0` and `1` share `1/2`.
Catalogue: qt-def-circle-packing. -/
theorem not_exists_overlapping_packing :
    ¬ ∃ P : CirclePacking ℂ (Fin 2), P.center = ![0, 1] ∧ P.radius = fun _ => 1 := by
  rintro ⟨P, hc, hr⟩
  have h := P.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)
  simp only [hc, hr] at h
  exact Set.disjoint_left.1 h
    (by norm_num [Metric.mem_ball, Complex.dist_eq] : (1 / 2 : ℂ) ∈ Metric.ball 0 1)
    (by norm_num [Metric.mem_ball, Complex.dist_eq] : (1 / 2 : ℂ) ∈ Metric.ball 1 1)

/-- The empty family of circles is a packing.
Catalogue: qt-def-circle-packing. -/
theorem nonempty_circlePacking_empty : Nonempty (CirclePacking ℂ Empty) :=
  ⟨{ center := Empty.elim
     radius := Empty.elim
     radius_pos := fun i => i.elim
     exterior_nonempty := fun i => i.elim
     pairwise_disjoint := fun i => i.elim }⟩

/-- On the unit sphere of `ℝ³` a ⸢circle⸣ of radius `3` is empty (every two points are at distance
at most `2`): it bounds nothing, and no packing has such a circle.
Catalogue: qt-def-circle-packing. -/
theorem not_exists_sphere_packing_radius_three :
    ¬ ∃ P : CirclePacking (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Unit,
      P.radius () = 3 := by
  rintro ⟨P, hr⟩
  obtain ⟨x, hx⟩ := P.exterior_nonempty ()
  apply hx
  rw [Metric.mem_closedBall, hr, Subtype.dist_eq]
  have h1 := x.2
  have h2 := (P.center ()).2
  rw [mem_sphere_zero_iff_norm] at h1 h2
  calc dist (x : EuclideanSpace ℝ (Fin 3)) (P.center ())
      ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖ + ‖(P.center () : EuclideanSpace ℝ (Fin 3))‖ :=
        dist_le_norm_add_norm _ _
    _ ≤ 3 := by rw [h1, h2]; norm_num

/-- The north pole `(0, 0, 1)` of the unit sphere of `ℝ³`. -/
def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The south pole `(0, 0, -1)` of the unit sphere of `ℝ³`. -/
def southPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

/-- The two poles of the unit sphere of `ℝ³` are at distance `2`. -/
theorem dist_northPole_southPole : dist northPole southPole = 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq,
    Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two]
  norm_num [northPole, southPole, Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

/-- Two circles of chordal radius `1` about the poles of the unit sphere of `ℝ³`, with disjoint
interiors. On the sphere, a bounded space, the clause that a circle bounds on both sides is not
automatic: the opposite pole lies outside each closed disc. -/
def polarPair : CirclePacking (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) where
  center := ![northPole, southPole]
  radius := fun _ => 1
  radius_pos _ := one_pos
  exterior_nonempty i := ⟨![southPole, northPole] i, by
    rw [Set.mem_compl_iff, Metric.mem_closedBall]
    fin_cases i
    · show ¬ dist southPole northPole ≤ 1
      rw [dist_comm, dist_northPole_southPole]; norm_num
    · show ¬ dist northPole southPole ≤ 1
      rw [dist_northPole_southPole]; norm_num⟩
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Metric.ball_disjoint_ball (by
        show 1 + 1 ≤ dist northPole southPole
        rw [dist_northPole_southPole]; norm_num)
    · exact Metric.ball_disjoint_ball (by
        show 1 + 1 ≤ dist southPole northPole
        rw [dist_comm, dist_northPole_southPole]; norm_num)
    · exact absurd rfl hij

/-- The nerve of two tangent circles has an edge: Thurston's Corollary 13.6.2 (printed p. 330) at
γ a single edge.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem tangentPair_adj : tangentPair.nerve.Adj 0 1 := by
  rw [nerve, SimpleGraph.fromRel_adj]
  refine ⟨by decide, Or.inl ⟨1, ?_, ?_⟩⟩ <;>
    norm_num [tangentPair, Metric.mem_sphere, Complex.dist_eq]

/-- The nerve of two disjoint, non-tangent circles has no edge.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem farPair_not_adj (i j : Fin 2) : ¬ farPair.nerve.Adj i j := by
  have key : ∀ a b : Fin 2, a ≠ b → ∀ z : ℂ, z ∈ Metric.sphere (farPair.center a) 1 →
      z ∈ Metric.sphere (farPair.center b) 1 → False := by
    intro a b hab z ha hb
    rw [Metric.mem_sphere] at ha hb
    have h3 : dist (farPair.center a) (farPair.center b) = 3 := by
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | norm_num [farPair, Complex.dist_eq]
    linarith [dist_triangle_left (farPair.center a) (farPair.center b) z]
  rw [nerve, SimpleGraph.fromRel_adj]
  rintro ⟨hij, ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩⟩
  · exact key i j hij z hz1 hz2
  · exact key j i hij.symm z hz1 hz2

/-- The realised nerve of two tangent circles contains their point of tangency.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem one_mem_tangentPair_nerveRealization : (1 : ℂ) ∈ tangentPair.nerveRealization := by
  simp only [nerveRealization, Set.mem_union, Set.mem_iUnion]
  refine Or.inr ⟨0, 1, tangentPair_adj, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [tangentPair, Complex.real_smul]

/-- The realised nerve of two far apart circles is only their centres: it misses `3/2`.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem farPair_nerveRealization_not_mem : (3 / 2 : ℂ) ∉ farPair.nerveRealization := by
  simp only [nerveRealization, Set.mem_union, Set.mem_range, Set.mem_iUnion, not_or, not_exists]
  refine ⟨fun i h => ?_, fun i j h _ => farPair_not_adj i j h⟩
  fin_cases i <;> norm_num [farPair] at h

/-- Euclidean tangency: with all angles `0` the sides of the triangle of centres are `x + y`,
`x + z`, `y + z`, and the angle is the tangency law of cosines.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem triangleAngle_zero_tangent {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    triangleAngle 0 0 0 0 x y z =
      Real.arccos (((x + y) ^ 2 + (x + z) ^ 2 - (y + z) ^ 2) / (2 * (x + y) * (x + z))) := by
  have h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → centerDist 0 0 a b = a + b := fun a b ha hb => by
    show √(a ^ 2 + b ^ 2 + 2 * a * b * Real.cos 0) = a + b
    rw [Real.cos_zero, show a ^ 2 + b ^ 2 + 2 * a * b * 1 = (a + b) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  show Real.arccos ((centerDist 0 0 x y ^ 2 + centerDist 0 0 x z ^ 2 - centerDist 0 0 y z ^ 2) /
    (2 * centerDist 0 0 x y * centerDist 0 0 x z)) = _
  rw [h x y hx hy, h x z hx hz, h y z hy hz]

/-- Hyperbolic tangency: with all angles `0` the sides are `x + y`, `x + z`, `y + z`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem triangleAngle_neg_one_tangent {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    triangleAngle (-1) 0 0 0 x y z =
      Real.arccos ((Real.cosh (x + y) * Real.cosh (x + z) - Real.cosh (y + z)) /
        (Real.sinh (x + y) * Real.sinh (x + z))) := by
  have h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → centerDist (-1) 0 a b = a + b := fun a b ha hb => by
    show Real.arcosh (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b * Real.cos 0) = a + b
    rw [Real.cos_zero, mul_one, ← Real.cosh_add, Real.arcosh_cosh (by positivity)]
  show Real.arccos ((Real.cosh (centerDist (-1) 0 x y) * Real.cosh (centerDist (-1) 0 x z) -
    Real.cosh (centerDist (-1) 0 y z)) /
    (Real.sinh (centerDist (-1) 0 x y) * Real.sinh (centerDist (-1) 0 x z))) = _
  rw [h x y hx hy, h x z hx hz, h y z hy hz]

/-- Circles meeting at right angles: unit circles at `x` meeting those at `y` and `z` at angle
`π/2`, and tangent to each other, have centres at distances `√2`, `√2`, `2`, so the angle at `x`
is `π/2` (tangent circles would give `π/3`).
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem triangleAngle_zero_pi_div_two :
    triangleAngle 0 (Real.pi / 2) (Real.pi / 2) 0 1 1 1 = Real.pi / 2 := by
  have h1 : centerDist 0 (Real.pi / 2) 1 1 = √2 := by
    show √(1 ^ 2 + 1 ^ 2 + 2 * 1 * 1 * Real.cos (Real.pi / 2)) = √2
    rw [Real.cos_pi_div_two]; norm_num
  have h2 : centerDist 0 0 1 1 = 2 := by
    show √(1 ^ 2 + 1 ^ 2 + 2 * 1 * 1 * Real.cos 0) = 2
    rw [Real.cos_zero, show (1 : ℝ) ^ 2 + 1 ^ 2 + 2 * 1 * 1 * 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  show Real.arccos ((centerDist 0 (Real.pi / 2) 1 1 ^ 2 + centerDist 0 (Real.pi / 2) 1 1 ^ 2 -
    centerDist 0 0 1 1 ^ 2) / (2 * centerDist 0 (Real.pi / 2) 1 1 *
      centerDist 0 (Real.pi / 2) 1 1)) = _
  rw [h1, h2, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Three mutually tangent unit circles: the Euclidean angle is `π/3`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem triangleAngle_zero_one : triangleAngle 0 0 0 0 1 1 1 = Real.pi / 3 := by
  rw [triangleAngle_zero_tangent zero_le_one zero_le_one zero_le_one]
  have h : ((1 + 1 : ℝ) ^ 2 + (1 + 1) ^ 2 - (1 + 1) ^ 2) / (2 * (1 + 1) * (1 + 1)) =
      Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; norm_num
  rw [h, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `π / 3 = arccos (1 / 2)`. -/
theorem pi_div_three_eq_arccos : Real.pi / 3 = Real.arccos (1 / 2) := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Hyperbolic triangles have angle deficit: three tangent hyperbolic unit circles meet at an
angle less than `π/3`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem triangleAngle_neg_one_lt : triangleAngle (-1) 0 0 0 1 1 1 < Real.pi / 3 := by
  rw [triangleAngle_neg_one_tangent zero_le_one zero_le_one zero_le_one]
  have hC : 1 < Real.cosh (1 + 1) := Real.one_lt_cosh.2 (by norm_num)
  have hS : 0 < Real.sinh (1 + 1) * Real.sinh (1 + 1) := by
    have := Real.sinh_pos_iff.2 (show (0 : ℝ) < 1 + 1 by norm_num); positivity
  have hsq : Real.sinh (1 + 1) * Real.sinh (1 + 1) = Real.cosh (1 + 1) ^ 2 - 1 := by
    linarith [Real.cosh_sq (1 + 1 : ℝ)]
  rw [pi_div_three_eq_arccos]
  refine Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨?_, ?_⟩ ?_
  · rw [le_div_iff₀ hS]; nlinarith
  · rw [div_le_one hS]; nlinarith
  · rw [lt_div_iff₀ hS, hsq]
    have h := mul_pos (sub_pos.2 hC) (sub_pos.2 hC)
    generalize Real.cosh (1 + 1) = C at h ⊢
    nlinarith

/-- A Euclidean angle against two unit neighbours is at most `π/3` exactly from radius `1` on. -/
theorem triangleAngle_zero_le_iff {s : ℝ} (hs : 0 < s) :
    triangleAngle 0 0 0 0 s 1 1 ≤ Real.pi / 3 ↔ 1 ≤ s := by
  have hd : 0 < 2 * (s + 1) * (s + 1) := by positivity
  rw [triangleAngle_zero_tangent hs.le zero_le_one zero_le_one]
  have hmem : ((s + 1) ^ 2 + (s + 1) ^ 2 - (1 + 1) ^ 2) / (2 * (s + 1) * (s + 1)) ∈
      Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hd]; nlinarith
    · rw [div_le_one hd]; nlinarith
  rw [pi_div_three_eq_arccos, Real.strictAntiOn_arccos.le_iff_ge hmem ⟨by norm_num, by norm_num⟩,
    le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- The single triangle `(0, 1, 2)`. -/
def T₁ : Finset (Fin 3 × Fin 3 × Fin 3) := {(0, 1, 2)}

/-- The angle sum at the second vertex of a triangle of unit circles is `π/3`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem angleSum_T₁_one : angleSum 0 T₁ (fun _ _ => 0) (fun _ => 1) 1 = Real.pi / 3 := by
  simp [angleSum, T₁, triangleAngle_zero_one]

/-- A flat vertex: six unit circles around a unit circle have angle sum `2π` at the centre.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem angleSum_hexagon :
    angleSum 0 ({(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 1)} :
      Finset (Fin 7 × Fin 7 × Fin 7)) (fun _ _ => 0) (fun _ => 1) 0 = 2 * Real.pi := by
  simp [angleSum, triangleAngle_zero_one]
  ring

/-- One adjustment at vertex `0` of a triangle of tangent circles with unit neighbours and target
`π/3` sets the radius to `1`, whatever its starting value.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem adjustRadius_T₁ (r : Fin 3 → ℝ) (h1 : r 1 = 1) (h2 : r 2 = 1) :
    adjustRadius 0 T₁ (fun _ _ => 0) (fun _ => Real.pi / 3) r 0 0 = 1 := by
  have hset : {s : ℝ | 0 < s ∧
      angleSum 0 T₁ (fun _ _ => 0) (Function.update r 0 s) 0 ≤ Real.pi / 3} = Set.Ici 1 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, angleSum, T₁, Finset.sum_singleton,
      Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide), h1, h2]
    simp only [if_true, show ((1 : Fin 3) = 0) = False by decide,
      show ((2 : Fin 3) = 0) = False by decide, if_false, add_zero]
    constructor
    · rintro ⟨hs, h⟩; exact (triangleAngle_zero_le_iff hs).1 h
    · intro h; exact ⟨by linarith, (triangleAngle_zero_le_iff (by linarith)).2 h⟩
  simp only [adjustRadius, Function.update_self, hset, csInf_Ici]

/-- The degenerate case: with target `π` at vertex `0` every positive radius qualifies (an
angle is at most `π`), so the infimum, and the adjusted radius, is `0`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem adjustRadius_T₁_pi (r : Fin 3 → ℝ) :
    adjustRadius 0 T₁ (fun _ _ => 0) (fun _ => Real.pi) r 0 0 = 0 := by
  have hset : {s : ℝ | 0 < s ∧
      angleSum 0 T₁ (fun _ _ => 0) (Function.update r 0 s) 0 ≤ Real.pi} = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, angleSum, T₁, Finset.sum_singleton,
      Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [if_true, show ((1 : Fin 3) = 0) = False by decide,
      show ((2 : Fin 3) = 0) = False by decide, if_false, add_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, Real.arccos_le_pi _⟩⟩
  simp only [adjustRadius, Function.update_self, hset, csInf_Ioi]

/-- One sweep of the algorithm from radii `(3, 1, 1)` reaches the equilateral radius `1`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem radiusAdjustment_one_sweep :
    radiusAdjustment 0 T₁ (fun _ _ => 0) (fun _ => Real.pi / 3) [0] ![3, 1, 1] 1 0 = 1 := by
  simpa [radiusAdjustment] using adjustRadius_T₁ ![3, 1, 1] rfl rfl

/-- The unit radii are a fixed point of every number of sweeps.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem radiusAdjustment_fixed (n : ℕ) :
    radiusAdjustment 0 T₁ (fun _ _ => 0) (fun _ => Real.pi / 3) [0] (fun _ => 1) n =
      fun _ => 1 := by
  apply Function.iterate_fixed
  funext w
  simp only [List.foldl_cons, List.foldl_nil]
  by_cases hw : w = 0
  · subst hw; exact adjustRadius_T₁ _ rfl rfl
  · simp only [adjustRadius, Function.update_of_ne hw]

/-- The angles `θ` are read on the edges at `v`: in a triangle of unit circles, the circle at `0`
meeting the other two at angle `π/2` and those two tangent, the angle sum at `0` is `π/2`.
Catalogue: qt-con-iterative-radius-adjustment-algorithm-for-circle-packings. -/
theorem angleSum_T₁_right :
    angleSum 0 T₁ (fun u w => if u = 0 ∨ w = 0 then Real.pi / 2 else 0) (fun _ => 1) 0 =
      Real.pi / 2 := by
  simp [angleSum, T₁, triangleAngle_zero_pi_div_two]

/-- The square with vertices `(1, 1), (1, -1), (-1, -1), (-1, 1)`. -/
def square : Fin 4 → ℝ × ℝ
  | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, -1) | 3 => (-1, 1)

/-- Height `1` at the vertex `(1, 1)`, `0` at the others. -/
def bump : Fin 4 → ℝ
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0

/-- The affine function `(x, y) ↦ (y + 1) / 2`. -/
def diagonalFace : ℝ × ℝ →ᵃ[ℝ] ℝ where
  toFun x := (x.2 + 1) / 2
  linear := (1 / 2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  map_vadd' p v := by simp only [vadd_eq_add, Prod.snd_add, LinearMap.smul_apply,
    LinearMap.snd_apply, smul_eq_mul]; ring

theorem diagonalFace_apply (x : ℝ × ℝ) : diagonalFace x = (x.2 + 1) / 2 := rfl

/-- The top of `C_f` over the centre of the square is at height `1/2` (on the ridge from the raised
vertex to the opposite one): `((0, 0), 1/2) ∈ C_f`.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem center_mem_heightHull : (((0 : ℝ), (0 : ℝ)), (1 / 2 : ℝ)) ∈ heightHull square bump := by
  refine segment_subset_convexHull (s := Set.range fun v => (square v, bump v))
    (x := (square 0, bump 0)) (y := (square 2, bump 2)) ⟨0, rfl⟩ ⟨2, rfl⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [square, bump]

/-- Nothing of `C_f` lies above the top: `((0, 0), 1) ∉ C_f`.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem center_high_not_mem_heightHull :
    (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) ∉ heightHull square bump := by
  have hlin : IsLinearMap ℝ fun q : (ℝ × ℝ) × ℝ => q.2 - q.1.1 / 2 :=
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have hsub : heightHull square bump ⊆ {q | q.2 - q.1.1 / 2 ≤ 1 / 2} :=
    convexHull_min (by rintro _ ⟨v, rfl⟩; fin_cases v <;> norm_num [square, bump])
      (convex_halfSpace_le hlin _)
  intro h
  have := hsub h
  norm_num at this

/-- The triangle on the ridge `(1, 1)`–`(-1, -1)` and the vertex `(1, -1)` is a cell.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem diagonal_mem_heightSubdivision :
    ({0, 1, 2} : Set (Fin 4)) ∈ heightSubdivision square bump := by
  refine ⟨⟨0, by simp⟩, diagonalFace, fun v => ?_, ?_⟩
  · fin_cases v <;> norm_num [diagonalFace_apply, square, bump]
  · ext v; fin_cases v <;> norm_num [diagonalFace_apply, square, bump] <;> decide

/-- No cell contains the two vertices `(1, -1)` and `(-1, 1)` off the ridge.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem not_antidiagonal_heightSubdivision (S : Set (Fin 4))
    (hS : S ∈ heightSubdivision square bump) : ¬ (1 ∈ S ∧ 3 ∈ S) := by
  obtain ⟨-, a, ha, rfl⟩ := hS
  rintro ⟨h1, h3⟩
  have h0 := ha 0
  have h2 := ha 2
  have hsum : a (1, 1) + a (-1, -1) = a (1, -1) + a (-1, 1) := by
    have e1 : ((-1 : ℝ), (-1 : ℝ)) = -((1 : ℝ), (1 : ℝ)) := by ext <;> simp
    have e2 : ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (-1 : ℝ)) := by ext <;> simp
    rw [e1, e2, AffineMap.decomp a]
    simp only [Pi.add_apply, map_neg]
    ring
  simp only [Set.mem_ofPred_eq] at h1 h3
  norm_num [square, bump] at h0 h1 h2 h3
  linarith

/-- Cells are nonempty: the empty set is not a cell.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem empty_not_mem_heightSubdivision : (∅ : Set (Fin 4)) ∉ heightSubdivision square bump :=
  fun h => Set.not_nonempty_empty h.1

/-- The subdivision is unchanged when an affine function is added to the heights.
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem heightSubdivision_add_affine {V E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : V → E) (f : V → ℝ) (g : E →ᵃ[ℝ] ℝ) :
    heightSubdivision p (fun v => f v + g (p v)) = heightSubdivision p f := by
  ext S
  constructor
  · rintro ⟨hne, a, ha, rfl⟩
    refine ⟨hne, a - g, fun v => ?_, ?_⟩
    · have h : f v + g (p v) ≤ a (p v) := ha v
      simp only [AffineMap.coe_sub, Pi.sub_apply]; linarith
    · ext v
      simp only [Set.mem_ofPred_eq, AffineMap.coe_sub, Pi.sub_apply]
      constructor <;> intro h <;> linarith
  · rintro ⟨hne, a, ha, rfl⟩
    refine ⟨hne, a + g, fun v => ?_, ?_⟩
    · have h : f v ≤ a (p v) := ha v
      simp only [AffineMap.coe_add, Pi.add_apply]; linarith
    · ext v
      simp only [Set.mem_ofPred_eq, AffineMap.coe_add, Pi.add_apply]
      constructor <;> intro h <;> linarith

/-- The square with vertices `(1, 1), (1, -1), (-1, -1), (-1, 1)` of the Euclidean plane. -/
def squareE : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 1] | 1 => !₂[1, -1] | 2 => !₂[-1, -1] | 3 => !₂[-1, 1]

/-- An affine function on the plane is determined by its values at three vertices of the square. -/
theorem linear_squareE (a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    a.linear x = x 0 / 2 * (a (squareE 1) - a (squareE 2)) +
      x 1 / 2 * (a (squareE 0) - a (squareE 1)) := by
  have hx : x = (x 0 / 2) • (squareE 1 -ᵥ squareE 2) + (x 1 / 2) • (squareE 0 -ᵥ squareE 1) := by
    ext i; fin_cases i <;> simp [squareE] <;> ring
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, AffineMap.linearMap_vsub, AffineMap.linearMap_vsub]
  simp only [vsub_eq_sub, smul_eq_mul]

/-- Affine functions take equal sums at the two pairs of opposite vertices of the square. -/
theorem squareE_add (a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    a (squareE 0) + a (squareE 2) = a (squareE 1) + a (squareE 3) := by
  have h : squareE 0 -ᵥ squareE 1 = squareE 3 -ᵥ squareE 2 := by
    ext i; fin_cases i <;> simp [squareE]
  have := congrArg a.linear h
  rw [AffineMap.linearMap_vsub, AffineMap.linearMap_vsub] at this
  simp only [vsub_eq_sub] at this
  linarith

/-- Two vectors `(2, 0)`, `(0, 2)` in the vector span of a set make it all of the plane. -/
theorem vectorSpan_eq_top_of_mem {s : Set (EuclideanSpace ℝ (Fin 2))}
    (h₁ : !₂[2, 0] ∈ vectorSpan ℝ s) (h₂ : !₂[0, 2] ∈ vectorSpan ℝ s) : vectorSpan ℝ s = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = (x 0 / 2) • (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) + (x 1 / 2) • !₂[0, 2] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

/-- A majorant of `bump` touching at the ridge `{0, 2}` whose contact set spans the plane takes
the value `0` or `1` at the vertex `(1, -1)`: its cell is `{0, 1, 2}` or `{0, 2, 3}`. -/
theorem squareE_one_eq (a : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hs : vectorSpan ℝ (squareE '' {v | a (squareE v) = bump v}) = ⊤)
    (h0 : a (squareE 0) = 1) (h2 : a (squareE 2) = 0) :
    a (squareE 1) = 0 ∨ a (squareE 1) = 1 := by
  by_contra h
  push Not at h
  have hrel := squareE_add a
  have h3 : a (squareE 3) ≠ 0 := fun h3 => h.2 (by linarith)
  have hC : {v | a (squareE v) = bump v} = {0, 2} := by
    ext v
    fin_cases v <;> simp [bump, h0, h2, h.1, h3]
  rw [hC, Set.image_insert_eq, Set.image_singleton, vectorSpan_pair] at hs
  have hm : (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) ∈ (⊤ : Submodule ℝ _) := trivial
  rw [← hs, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hc
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hc
  simp [squareE] at e0 e1
  linarith

/-- The crease weight of two majorants of `bump` with distinct spanning cells through the ridge. -/
theorem norm_sub_linear_squareE (a₁ a₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hs₁ : vectorSpan ℝ (squareE '' {v | a₁ (squareE v) = bump v}) = ⊤)
    (hs₂ : vectorSpan ℝ (squareE '' {v | a₂ (squareE v) = bump v}) = ⊤)
    (hne : {v | a₁ (squareE v) = bump v} ≠ {v | a₂ (squareE v) = bump v})
    (h0₁ : a₁ (squareE 0) = 1) (h2₁ : a₁ (squareE 2) = 0)
    (h0₂ : a₂ (squareE 0) = 1) (h2₂ : a₂ (squareE 2) = 0) :
    ‖LinearMap.toContinuousLinearMap (a₁ - a₂).linear‖ = √2 / 2 := by
  have ht : a₁ (squareE 1) - a₂ (squareE 1) = 1 ∨ a₁ (squareE 1) - a₂ (squareE 1) = -1 := by
    have hr₁ := squareE_add a₁
    have hr₂ := squareE_add a₂
    rcases squareE_one_eq a₁ hs₁ h0₁ h2₁ with h₁ | h₁ <;>
      rcases squareE_one_eq a₂ hs₂ h0₂ h2₂ with h₂ | h₂
    · have h3 : a₁ (squareE 3) = a₂ (squareE 3) := by linarith
      refine absurd (Set.ext fun v => ?_) hne
      fin_cases v <;> simp [h0₁, h0₂, h2₁, h2₂, h₁, h₂, h3]
    · right; linarith
    · left; linarith
    · have h3 : a₁ (squareE 3) = a₂ (squareE 3) := by linarith
      refine absurd (Set.ext fun v => ?_) hne
      fin_cases v <;> simp [h0₁, h0₂, h2₁, h2₂, h₁, h₂, h3]
  set t := a₁ (squareE 1) - a₂ (squareE 1) with ht_def
  have hL : LinearMap.toContinuousLinearMap (a₁ - a₂).linear =
      innerSL ℝ (!₂[t / 2, -(t / 2)] : EuclideanSpace ℝ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [LinearMap.coe_toContinuousLinearMap', AffineMap.sub_linear, LinearMap.sub_apply,
      linear_squareE, linear_squareE, innerSL_apply_apply]
    simp [PiLp.inner_apply, Fin.sum_univ_two, h0₁, h0₂, h2₁, h2₂, ht_def]
    ring
  rw [hL, innerSL_apply_norm, EuclideanSpace.norm_eq]
  have ht2 : t ^ 2 = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (t / 2) ^ 2 + (-(t / 2)) ^ 2 = (√2 / 2) ^ 2 by
    rw [div_pow, div_pow, neg_sq, div_pow, Real.sq_sqrt (by norm_num), ht2]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- The cell `{0, 1, 2}`: the affine function `(x, y) ↦ (y + 1) / 2`. -/
def riseY : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := (x 1 + 1) / 2
  linear := (1 / 2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  map_vadd' p v := by simp; ring

/-- The cell `{0, 2, 3}`: the affine function `(x, y) ↦ (x + 1) / 2`. -/
def riseX : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := (x 0 + 1) / 2
  linear := (1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  map_vadd' p v := by simp; ring

theorem riseY_apply (x : EuclideanSpace ℝ (Fin 2)) : riseY x = (x 1 + 1) / 2 := rfl

theorem riseX_apply (x : EuclideanSpace ℝ (Fin 2)) : riseX x = (x 0 + 1) / 2 := rfl

/-- For the square with one vertex raised, the top of `C_f` is bent along the diagonal `{0, 2}`
between the faces `(y + 1) / 2` and `(x + 1) / 2`, with weight the change in slope `√2 / 2`
across it (the gradients `(0, 1/2)` and `(1/2, 0)` differ by a vector of length `√2 / 2`).
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem heightBending_squareE_bump : heightBending squareE bump {0, 2} = √2 / 2 := by
  unfold heightBending
  refine Eq.trans (congrArg sSup (Set.ext fun w => ?_)) (csSup_singleton (√2 / 2 : ℝ))
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a₁, a₂, -, -, hs₁, hs₂, hne, he, -, rfl⟩
    have h0 : (0 : Fin 4) ∈ {v | a₁ (squareE v) = bump v} ∩ {v | a₂ (squareE v) = bump v} :=
      he ▸ by simp
    have h2 : (2 : Fin 4) ∈ {v | a₁ (squareE v) = bump v} ∩ {v | a₂ (squareE v) = bump v} :=
      he ▸ by simp
    exact norm_sub_linear_squareE a₁ a₂ hs₁ hs₂ hne h0.1 h2.1 h0.2 h2.2
  · rintro rfl
    have hY : {v | riseY (squareE v) = bump v} = {0, 1, 2} := by
      ext v; fin_cases v <;> norm_num [riseY_apply, squareE, bump] <;> decide
    have hX : {v | riseX (squareE v) = bump v} = {0, 2, 3} := by
      ext v; fin_cases v <;> norm_num [riseX_apply, squareE, bump] <;> decide
    have hsY : vectorSpan ℝ (squareE '' {v | riseY (squareE v) = bump v}) = ⊤ := by
      rw [hY]
      refine vectorSpan_eq_top_of_mem ?_ ?_
      · rw [show (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) = squareE 1 -ᵥ squareE 2 by
          ext k; fin_cases k <;> norm_num [squareE]]
        exact vsub_mem_vectorSpan ℝ
          (Set.mem_image_of_mem squareE (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))))
          (Set.mem_image_of_mem squareE (by simp : (2 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))))
      · rw [show (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) = squareE 0 -ᵥ squareE 1 by
          ext k; fin_cases k <;> norm_num [squareE]]
        exact vsub_mem_vectorSpan ℝ
          (Set.mem_image_of_mem squareE (by simp : (0 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))))
          (Set.mem_image_of_mem squareE (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))))
    have hsX : vectorSpan ℝ (squareE '' {v | riseX (squareE v) = bump v}) = ⊤ := by
      rw [hX]
      refine vectorSpan_eq_top_of_mem ?_ ?_
      · rw [show (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) = squareE 0 -ᵥ squareE 3 by
          ext k; fin_cases k <;> norm_num [squareE]]
        exact vsub_mem_vectorSpan ℝ
          (Set.mem_image_of_mem squareE (by simp : (0 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))))
          (Set.mem_image_of_mem squareE (by simp : (3 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))))
      · rw [show (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) = squareE 3 -ᵥ squareE 2 by
          ext k; fin_cases k <;> norm_num [squareE]]
        exact vsub_mem_vectorSpan ℝ
          (Set.mem_image_of_mem squareE (by simp : (3 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))))
          (Set.mem_image_of_mem squareE (by simp : (2 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4))))
    have hne : {v | riseY (squareE v) = bump v} ≠ {v | riseX (squareE v) = bump v} := by
      rw [hY, hX]
      intro h
      have h1 : (1 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) := h ▸ by simp
      simp at h1
    refine ⟨riseY, riseX, fun v => ?_, fun v => ?_, hsY, hsX, hne, ?_, ?_, ?_⟩
    · fin_cases v <;> norm_num [riseY_apply, squareE, bump]
    · fin_cases v <;> norm_num [riseX_apply, squareE, bump]
    · rw [hY, hX]; ext v; fin_cases v <;> simp
    · rw [Set.image_insert_eq, Set.image_singleton, vectorSpan_pair,
        finrank_span_singleton, finrank_euclideanSpace_fin]
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      norm_num [squareE] at this
    · exact (norm_sub_linear_squareE riseY riseX hsY hsX hne (by norm_num [riseY_apply, squareE])
        (by norm_num [riseY_apply, squareE]) (by norm_num [riseX_apply, squareE])
        (by norm_num [riseX_apply, squareE])).symm

/-- The crease weights are unchanged when an affine function is added to the heights (so the lift
factors through `ℝ^V / ℝ^3`, like the subdivision).
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem heightBending_add_affine {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : V → E) (f : V → ℝ) (g : E →ᵃ[ℝ] ℝ) (e : Set V) :
    heightBending p (fun v => f v + g (p v)) e = heightBending p f e := by
  have hc : ∀ a : E →ᵃ[ℝ] ℝ, {v | (a - g) (p v) = f v} = {v | a (p v) = f v + g (p v)} := by
    intro a; ext v
    simp only [Set.mem_ofPred_eq, AffineMap.coe_sub, Pi.sub_apply]
    constructor <;> intro h <;> linarith
  unfold heightBending
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a₁, a₂, h₁, h₂, hs₁, hs₂, hne, he, hr, rfl⟩
    refine ⟨a₁ - g, a₂ - g, fun v => ?_, fun v => ?_, by rwa [hc], by rwa [hc],
      by rwa [hc, hc], by rwa [hc, hc], hr, by rw [sub_sub_sub_cancel_right]⟩
    · have := h₁ v; simp only [AffineMap.coe_sub, Pi.sub_apply]; linarith
    · have := h₂ v; simp only [AffineMap.coe_sub, Pi.sub_apply]; linarith
  · rintro ⟨a₁, a₂, h₁, h₂, hs₁, hs₂, hne, he, hr, rfl⟩
    have hc' : ∀ a : E →ᵃ[ℝ] ℝ, {v | (a + g) (p v) = f v + g (p v)} = {v | a (p v) = f v} := by
      intro a; ext v
      simp only [Set.mem_ofPred_eq, AffineMap.coe_add, Pi.add_apply]
      constructor <;> intro h <;> linarith
    refine ⟨a₁ + g, a₂ + g, fun v => ?_, fun v => ?_, by rwa [hc'], by rwa [hc'],
      by rwa [hc', hc'], by rwa [hc', hc'], hr, by rw [add_sub_add_right_eq_sub]⟩
    · have := h₁ v; simp only [AffineMap.coe_add, Pi.add_apply]; linarith
    · have := h₂ v; simp only [AffineMap.coe_add, Pi.add_apply]; linarith

/-- Affine heights are not bent: every crease weight of `f = g ∘ p`, `g` affine, vanishes (a
majorant touching on a spanning set is `g` itself, so there are no two distinct top cells).
Catalogue: qt-con-convex-hull-subdivision-c-f-of-a-polygon-from-a-height-funct. -/
theorem heightBending_affine {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : V → E) (g : E →ᵃ[ℝ] ℝ) (e : Set V) :
    heightBending p (fun v => g (p v)) e = 0 := by
  have h0 : heightBending p (fun v => g (p v)) e = heightBending p (fun _ => 0) e := by
    simpa using heightBending_add_affine p (fun _ => 0) g e
  rw [h0]
  have key : ∀ a : E →ᵃ[ℝ] ℝ, (∀ v, (0 : ℝ) ≤ a (p v)) →
      vectorSpan ℝ (p '' {v | a (p v) = 0}) = ⊤ → Module.finrank ℝ E ≠ 0 →
      ∀ v, a (p v) = 0 := by
    intro a _ hs hE v
    have hker : vectorSpan ℝ (p '' {v | a (p v) = 0}) ≤ LinearMap.ker a.linear := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      rw [Set.mem_ofPred_eq] at hx hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, AffineMap.linearMap_vsub, hx, hy, vsub_self]
    obtain ⟨u, hu⟩ : {v | a (p v) = 0}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro hemp
      rw [hemp, Set.image_empty, vectorSpan_empty] at hs
      have := congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) hs
      simp only [finrank_bot, finrank_top] at this
      exact hE this.symm
    have hv : a.linear (p v -ᵥ p u) = 0 := hker (hs ▸ Submodule.mem_top)
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, hu, sub_zero] at hv
    exact hv
  unfold heightBending
  refine Eq.trans (congrArg sSup (Set.eq_empty_of_forall_notMem fun w hw => ?_)) Real.sSup_empty
  obtain ⟨a₁, a₂, h₁, h₂, hs₁, hs₂, hne, -, hr, -⟩ := hw
  have hE : Module.finrank ℝ E ≠ 0 := by omega
  refine hne (Set.ext fun v => ?_)
  simp only [Set.mem_ofPred_eq, key a₁ h₁ hs₁ hE v, key a₂ h₂ hs₂ hE v]

/-- The distance of two points of `ℂ` from the squares of their coordinate differences. -/
theorem dist_eq_of_sq (z w : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (h : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = d ^ 2) : dist z w = d := by
  rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) hd,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← h]
  ring

/-- Two open discs of `ℂ` whose centres are at distance the sum of the radii are disjoint. -/
theorem disjoint_ball_of_sq (z w : ℂ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = (r + s) ^ 2) :
    Disjoint (Metric.ball z r) (Metric.ball w s) :=
  Metric.ball_disjoint_ball (dist_eq_of_sq z w (r + s) (by linarith) h).ge

/-- A point of `ℂ` at distance `r` from `z` lies on the circle of radius `r` about `z`. -/
theorem mem_sphere_of_sq (p z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : (p.re - z.re) ^ 2 + (p.im - z.im) ^ 2 = r ^ 2) : p ∈ Metric.sphere z r :=
  Metric.mem_sphere.2 (dist_eq_of_sq p z r hr h)

/-- A circle of positive radius in `ℂ` bounds on both sides: `c + (r + 1)` lies outside its
closed disc. -/
theorem exterior_nonempty_of_pos {c : ℂ} {r : ℝ} (hr : 0 < r) :
    (Metric.closedBall c r)ᶜ.Nonempty :=
  ⟨c + ((r + 1 : ℝ) : ℂ), by
    have hd : dist (c + ((r + 1 : ℝ) : ℂ)) c = r + 1 :=
      dist_eq_of_sq _ _ _ (by linarith) (by
        rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring)
    rw [Set.mem_compl_iff, Metric.mem_closedBall, hd]
    linarith⟩

/-- The centres of the tetrahedral packing: `0`, `3`, `4i` and the inner Soddy centre
`(21 + 20i)/23`. -/
def soddyCenter : Fin 4 → ℂ := ![0, ⟨3, 0⟩, ⟨0, 4⟩, ⟨21 / 23, 20 / 23⟩]

/-- The radii of the tetrahedral packing: `1`, `2`, `3` and the inner Soddy radius `6/23`. -/
def soddyRadius : Fin 4 → ℝ := ![1, 2, 3, 6 / 23]

theorem soddyRadius_pos (i : Fin 4) : 0 < soddyRadius i := by
  fin_cases i <;> simp only [soddyRadius, Fin.isValue, Matrix.cons_val] <;> norm_num

/-- The tetrahedral packing: four mutually tangent circles in `ℂ`, of radii `1`, `2`, `3` about
`0`, `3`, `4i` and the inner Soddy circle of radius `6/23` about `(21 + 20i)/23`. Its nerve is
`K₄`, the one-skeleton of the tetrahedron, the smallest triangulation of `S²` (Thurston,
Corollary 13.6.2 (printed p. 330)).
Catalogue: qt-def-circle-packing. -/
def soddy : CirclePacking ℂ (Fin 4) where
  center := soddyCenter
  radius := soddyRadius
  radius_pos := soddyRadius_pos
  exterior_nonempty i := exterior_nonempty_of_pos (soddyRadius_pos i)
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact disjoint_ball_of_sq _ _ _ _
          (by simp only [soddyRadius, Fin.isValue, Matrix.cons_val]; norm_num)
          (by simp only [soddyRadius, Fin.isValue, Matrix.cons_val]; norm_num)
          (by simp only [soddyCenter, soddyRadius, Fin.isValue, Matrix.cons_val]; norm_num)

/-- Two circles of the tetrahedral packing with a common point are adjacent in its nerve. -/
theorem soddy_adj_of_mem {i j : Fin 4} (hij : i ≠ j) (p : ℂ)
    (hi : p ∈ Metric.sphere (soddyCenter i) (soddyRadius i))
    (hj : p ∈ Metric.sphere (soddyCenter j) (soddyRadius j)) : soddy.nerve.Adj i j := by
  rw [nerve, SimpleGraph.fromRel_adj]
  exact ⟨hij, Or.inl ⟨p, hi, hj⟩⟩

/-- A point on the `i`-th circle of the tetrahedral packing, by its coordinates. -/
theorem soddy_mem_sphere (p : ℂ) (i : Fin 4)
    (h : (p.re - (soddyCenter i).re) ^ 2 + (p.im - (soddyCenter i).im) ^ 2 = soddyRadius i ^ 2) :
    p ∈ Metric.sphere (soddyCenter i) (soddyRadius i) :=
  mem_sphere_of_sq _ _ _ (soddyRadius_pos i).le h

/-- Circles `0` and `1` of the tetrahedral packing touch at `1`. -/
theorem soddy_tangent₀₁ : (⟨1, 0⟩ : ℂ) ∈ Metric.sphere (soddyCenter 0) (soddyRadius 0) ∩
    Metric.sphere (soddyCenter 1) (soddyRadius 1) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Circles `0` and `2` of the tetrahedral packing touch at `i`. -/
theorem soddy_tangent₀₂ : (⟨0, 1⟩ : ℂ) ∈ Metric.sphere (soddyCenter 0) (soddyRadius 0) ∩
    Metric.sphere (soddyCenter 2) (soddyRadius 2) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Circles `0` and `3` of the tetrahedral packing touch at `(21 + 20i)/29`. -/
theorem soddy_tangent₀₃ : (⟨21 / 29, 20 / 29⟩ : ℂ) ∈
    Metric.sphere (soddyCenter 0) (soddyRadius 0) ∩ Metric.sphere (soddyCenter 3) (soddyRadius 3) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Circles `1` and `2` of the tetrahedral packing touch at `(9 + 8i)/5`. -/
theorem soddy_tangent₁₂ : (⟨9 / 5, 8 / 5⟩ : ℂ) ∈
    Metric.sphere (soddyCenter 1) (soddyRadius 1) ∩ Metric.sphere (soddyCenter 2) (soddyRadius 2) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Circles `1` and `3` of the tetrahedral packing touch at `(15 + 10i)/13`. -/
theorem soddy_tangent₁₃ : (⟨15 / 13, 10 / 13⟩ : ℂ) ∈
    Metric.sphere (soddyCenter 1) (soddyRadius 1) ∩ Metric.sphere (soddyCenter 3) (soddyRadius 3) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Circles `2` and `3` of the tetrahedral packing touch at `(21 + 28i)/25`. -/
theorem soddy_tangent₂₃ : (⟨21 / 25, 28 / 25⟩ : ℂ) ∈
    Metric.sphere (soddyCenter 2) (soddyRadius 2) ∩ Metric.sphere (soddyCenter 3) (soddyRadius 3) :=
  ⟨soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num),
    soddy_mem_sphere _ _ (by simp only [soddyCenter, soddyRadius, Matrix.cons_val]; norm_num)⟩

/-- Every two circles of the tetrahedral packing are tangent: at `1`, `i`, `(21 + 20i)/29`,
`(9 + 8i)/5`, `(15 + 10i)/13` and `(21 + 28i)/25`.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem soddy_nerve_adj (i j : Fin 4) (hij : i ≠ j) : soddy.nerve.Adj i j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₁.1 soddy_tangent₀₁.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₂.1 soddy_tangent₀₂.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₃.1 soddy_tangent₀₃.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₁.2 soddy_tangent₀₁.1
  · exact absurd rfl hij
  · exact soddy_adj_of_mem hij _ soddy_tangent₁₂.1 soddy_tangent₁₂.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₁₃.1 soddy_tangent₁₃.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₂.2 soddy_tangent₀₂.1
  · exact soddy_adj_of_mem hij _ soddy_tangent₁₂.2 soddy_tangent₁₂.1
  · exact absurd rfl hij
  · exact soddy_adj_of_mem hij _ soddy_tangent₂₃.1 soddy_tangent₂₃.2
  · exact soddy_adj_of_mem hij _ soddy_tangent₀₃.2 soddy_tangent₀₃.1
  · exact soddy_adj_of_mem hij _ soddy_tangent₁₃.2 soddy_tangent₁₃.1
  · exact soddy_adj_of_mem hij _ soddy_tangent₂₃.2 soddy_tangent₂₃.1
  · exact absurd rfl hij

/-- The nerve of the tetrahedral packing is the complete graph `K₄`, the one-skeleton of the
tetrahedron: Thurston's Corollary 13.6.2 (printed p. 330) at γ = K₄.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem soddy_nerve_eq_top : soddy.nerve = ⊤ := by
  ext i j
  rw [SimpleGraph.top_adj]
  exact ⟨fun h => h.ne, soddy_nerve_adj i j⟩

end CirclePacking.Sanity

namespace UpperHalfSpace.Sanity

open UpperHalfSpace

/-- At `t = 0` normal coordinates embed `ℍ` as the vertical plane over `ℝ`, `x + iy ↦ (x, 0, y)`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem normalCoordinates_zero (z : ℍ) :
    (normalCoordinates z 0 : EuclideanSpace ℝ (Fin 3)) = !₂[z.re, 0, z.im] := by
  show !₂[z.re, z.im * Real.sinh 0 / Real.cosh 0, z.im / Real.cosh 0] = _
  simp

/-- `t` is the hyperbolic distance from `i`: `cosh d(j, N(i, t)) = 1 + ‖N(i, t) - j‖² / (2 z)`
equals `cosh t`, `j = (0, 0, 1)`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem normalCoordinates_I_coshDist (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x = normalCoordinates UpperHalfPlane.I t) :
    1 + (x 0 ^ 2 + x 1 ^ 2 + (x 2 - 1) ^ 2) / (2 * x 2) = Real.cosh t := by
  subst hx
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hs2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq t]
  show 1 + (UpperHalfPlane.I.re ^ 2 + (UpperHalfPlane.I.im * Real.sinh t / Real.cosh t) ^ 2 +
    (UpperHalfPlane.I.im / Real.cosh t - 1) ^ 2) / (2 * (UpperHalfPlane.I.im / Real.cosh t)) = _
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, one_mul, div_pow, hs2]
  field_simp
  ring

/-- `t` is the height coordinate along the vertical geodesics:
`cosh d((z, t), (z, s)) = cosh (t - s)`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem horosphericalCoordinates_coshDist (z : ℂ) (t s : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : x = horosphericalCoordinates z t) (hy : y = horosphericalCoordinates z s) :
    1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) / (2 * x 2 * y 2) =
      Real.cosh (t - s) := by
  subst hx hy
  show 1 + ((z.re - z.re) ^ 2 + (z.im - z.im) ^ 2 + (Real.exp t - Real.exp s) ^ 2) /
    (2 * Real.exp t * Real.exp s) = _
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_sub]
  field_simp
  ring

/-- The homeomorphism `ℂ × ℝ ≃ₜ H³` of horospherical coordinates. -/
def horoHomeomorph : ℂ × ℝ ≃ₜ UpperHalfSpace where
  toFun q := horosphericalCoordinates q.1 q.2
  invFun p := ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I, Real.log (p.1 2))
  left_inv q := by
    obtain ⟨z, t⟩ := q
    refine Prod.ext ?_ ?_
    · show ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z
      exact Complex.re_add_im z
    · show Real.log (Real.exp t) = t
      exact Real.log_exp t
  right_inv p := by
    apply UpperHalfSpace.ext
    ext i
    fin_cases i
    · show (((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)).re = p.1 0
      simp
    · show (((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)).im = p.1 1
      simp
    · show Real.exp (Real.log (p.1 2)) = p.1 2
      exact Real.exp_log p.height_pos
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp
      ((Complex.continuous_re.comp continuous_fst).matrixVecCons
        ((Complex.continuous_im.comp continuous_fst).matrixVecCons
          ((Real.continuous_exp.comp continuous_snd).matrixVecCons continuous_const)))
  continuous_invFun := by
    have hi : ∀ i, Continuous fun p : UpperHalfSpace => p.1 i := fun i =>
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_induced_dom)
    exact ((Complex.continuous_ofReal.comp (hi 0)).add
      ((Complex.continuous_ofReal.comp (hi 1)).mul continuous_const)).prodMk
      ((hi 2).log fun p => p.height_pos.ne')

/-- The components of `g • p` are those of the quaternion `(a p + b)(c p + d)⁻¹`. -/
theorem smul_val (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g • p).1 = !₂[(g.moebiusQuaternion p.toQuaternion).re,
      (g.moebiusQuaternion p.toQuaternion).imI, (g.moebiusQuaternion p.toQuaternion).imJ] := rfl

/-- The Möbius transformation `(a, b; 0, a⁻¹)`, `z ↦ a² z + a b`; for `|a| = 1` a Euclidean
motion. -/
def euclideanMotion (a b : ℂ) (ha : a ≠ 0) : SL(2, ℂ) :=
  ⟨!![a, b; 0, a⁻¹], by simp [Matrix.det_fin_two, ha]⟩

/-- `isom(E²) ⊂ isom(H³)`: horospherical coordinates are equivariant for the motions
`z ↦ a² z + a b`, `|a| = 1`, acting on `H³` by `(a, b; 0, a⁻¹)`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem horosphericalCoordinates_euclideanMotion (a b : ℂ) (ha : ‖a‖ = 1) (z : ℂ) (t : ℝ) :
    horosphericalCoordinates (a ^ 2 * z + a * b) t =
      euclideanMotion a b (norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)) •
        horosphericalCoordinates z t := by
  have hn : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at this
    nlinarith
  have hinv : ((a⁻¹ : ℂ) : Quaternion ℝ)⁻¹ = (a : Quaternion ℝ) := by
    rw [← Quaternion.coe_ofComplex, map_inv₀, inv_inv]
  apply UpperHalfSpace.ext
  rw [smul_val]
  simp only [Matrix.SpecialLinearGroup.moebiusQuaternion, euclideanMotion,
    Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Quaternion.coeComplex_zero,
    zero_mul, zero_add, hinv]
  ext i; fin_cases i
  all_goals simp [horosphericalCoordinates,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, sq, Complex.mul_re,
      Complex.mul_im]
  all_goals first | ring1 | linear_combination (-Real.exp t) * hn

/-- `isom(H²) ⊂ isom(H³)`: normal coordinates are equivariant for `SL(2, ℝ)`, acting on `ℍ` and,
through `SL(2, ℝ) ⊆ SL(2, ℂ)`, on `H³`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem normalCoordinates_smul (g : SL(2, ℝ)) (z : ℍ) (t : ℝ) :
    normalCoordinates (g • z) t = (g.map Complex.ofRealHom) • normalCoordinates z t := by
  have hSC : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq t]
  have hC := Real.cosh_pos t
  have hy := z.im_pos
  have hz := UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hq : Quaternion.normSq (((g 1 0 : ℝ) : Quaternion ℝ) *
      (normalCoordinates z t).toQuaternion + ((g 1 1 : ℝ) : Quaternion ℝ)) =
      Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    simp [Quaternion.normSq_def', normalCoordinates, Complex.normSq_apply,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    field_simp
    linear_combination ((g 1 0 : ℝ) ^ 2 * z.im ^ 2) * hSC
  have hD : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ≠ 0 := by
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [Complex.normSq_apply]
    intro h
    obtain ⟨h1, h2⟩ := mul_self_add_mul_self_eq_zero.1 h
    simp at h1 h2
    rcases h2 with h2 | h2
    · rw [h2] at h1 hdet; simp at h1; rw [h1] at hdet; simp at hdet
    · exact hy.ne' h2
  apply UpperHalfSpace.ext
  rw [smul_val]
  simp only [Matrix.SpecialLinearGroup.moebiusQuaternion, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Quaternion.coeComplex_coe, Quaternion.inv_def]
  rw [hq]
  simp only [normalCoordinates, ← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, hz]
  ext i; fin_cases i
  all_goals simp [Complex.div_re, Complex.div_im,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
  all_goals field_simp
  all_goals first | ring1 | linear_combination (-((g 0 0 : ℝ) * g 1 0 * z.im ^ 2)) * hSC

/-- The translations `z ↦ z + b` of `ℂ` (a subgroup of `isom(E²)`) in `SL(2, ℂ)`,
`b ↦ (1, b; 0, 1)`. -/
def translationHom : Multiplicative ℂ →* SL(2, ℂ) where
  toFun b := euclideanMotion 1 b.toAdd one_ne_zero
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [euclideanMotion]
  map_mul' b c := by
    apply Subtype.ext
    show !![(1 : ℂ), (b * c).toAdd; 0, 1⁻¹] =
      !![(1 : ℂ), b.toAdd; 0, 1⁻¹] * !![(1 : ℂ), c.toAdd; 0, 1⁻¹]
    rw [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Horospherical coordinates are equivariant for the translations of `ℂ`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem horosphericalCoordinates_translation (b : Multiplicative ℂ) (z : ℂ) (t : ℝ) :
    horosphericalCoordinates (b • z) t = translationHom b • horosphericalCoordinates z t := by
  have h : b • z = 1 ^ 2 * z + 1 * b.toAdd := by
    rw [one_pow, one_mul, one_mul, add_comm]; rfl
  rw [h]
  exact horosphericalCoordinates_euclideanMotion 1 b.toAdd (by simp) z t

/-- A subsingleton space is discrete. -/
theorem discreteTopology_of_subsingleton {α : Type*} [TopologicalSpace α] [Subsingleton α] :
    DiscreteTopology α :=
  discreteTopology_iff_forall_isOpen.2 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isOpen_empty
    · rw [show s = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]
      exact isOpen_univ

/-- The plane with no cone points, `ℂ ∖ ∅ ≃ₜ ℂ`. -/
def planeChart : ↥(∅ : Set ℂ)ᶜ ≃ₜ ℂ :=
  (Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ ℂ)

/-- Horospherical coordinates reach `ℂ ⊆ ∂H³` as `t → -∞`: `(z, eᵗ) → (z, 0)`, so their trace
at infinity is the identity of `ℂ`. -/
theorem tendsto_horosphericalCoordinates_atBot (z : ℂ) :
    Filter.Tendsto (fun t => (horosphericalCoordinates z t).1) Filter.atBot
      (𝓝 !₂[z.re, z.im, 0]) := by
  have hc : Continuous fun s : ℝ => (!₂[z.re, z.im, s] : EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_const.matrixVecCons (continuous_const.matrixVecCons
        (continuous_id.matrixVecCons continuous_const)))
  exact (hc.tendsto 0).comp Real.tendsto_exp_atBot

/-- `H³` as the circle-pattern manifold of the flat plane with no cone points and the single unit
circle about `0`, in horospherical coordinates (the product chart is a single global chart). -/
def horoPlaneManifold :
    CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom horosphericalCoordinates where
  equivariant := horosphericalCoordinates_translation
  traceEnd := Filter.atBot
  traceEnd_eq := Or.inr rfl
  trace := id
  tendsto_trace := tendsto_horosphericalCoordinates_atBot
  singular := ∅
  isClosed_singular := isClosed_empty
  discreteTopology_singular := discreteTopology_of_subsingleton
  surface :=
    { atlas := {planeChart.toPartialHomeomorph}
      isOpen_source := by rintro φ rfl; simp
      target_subset_closure_interior := by rintro φ rfl; simp
      exists_mem_source := fun x => ⟨_, rfl, by simp⟩
      transition := by
        rintro φ rfl ψ rfl x -
        exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩ }
  hyperbolic :=
    { atlas := {((planeChart.prodCongr (Homeomorph.refl ℝ)).trans
        horoHomeomorph).toPartialHomeomorph}
      isOpen_source := by rintro φ rfl; simp
      target_subset_closure_interior := by rintro φ rfl; simp
      exists_mem_source := fun x => ⟨_, rfl, by simp⟩
      transition := by
        rintro φ rfl ψ rfl x -
        exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩ }
  isLocallyProduct := by
    rintro ψ rfl p -
    exact ⟨_, rfl, by simp, 1, Filter.Eventually.of_forall fun q => by rw [one_smul]; rfl⟩
  circle _ := planeChart ⁻¹' Metric.sphere 0 1
  circleRadius _ := 1
  circleRadius_pos _ := one_pos
  isCompact_circle _ := planeChart.isCompact_preimage.2 (isCompact_sphere 0 1)
  isConnected_circle _ := planeChart.isConnected_preimage.2
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)
  disc _ := planeChart ⁻¹' Metric.ball 0 1
  isOpen_disc _ := Metric.isOpen_ball.preimage planeChart.continuous
  frontier_disc _ := by rw [← planeChart.preimage_frontier, frontier_ball 0 one_ne_zero]
  isLocallyCircle _ _ _ :=
    ⟨_, rfl, by simp, 0, Filter.Eventually.of_forall fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- `H³` itself is the circle-pattern manifold of the flat plane (translations, coupled to `H³`
by `b ↦ (1, b; 0, 1)`) with no cone points and one unit circle, in horospherical coordinates.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem exists_horospherical_circlePatternManifold :
    ∃ M : CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom
      horosphericalCoordinates, M.singular = ∅ ∧ M.circleRadius () = 1 :=
  ⟨{ horoPlaneManifold with
      isLocallyProduct := by
        rintro ψ rfl p -
        exact ⟨_, rfl, trivial, 1, Filter.Eventually.of_forall fun q => by rw [one_smul]; rfl⟩ },
    rfl, rfl⟩

/-- The top `(0, 0, 1)` of the hemisphere over the unit circle lies on the plane of that circle: the
point `(0, 0)` of `M_S = ℂ × ℝ`, whose horospherical coordinates are `(0, e⁰)`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem mem_plane_horoPlaneManifold :
    ((planeChart.symm 0, 0) : ↥(∅ : Set ℂ)ᶜ × ℝ) ∈ horoPlaneManifold.plane () := by
  have hK : IsPreconnected (planeChart.toPartialHomeomorph.source ∩
      (horoPlaneManifold.disc () ∪ horoPlaneManifold.circle ())) := by
    show IsPreconnected (planeChart.toPartialHomeomorph.source ∩
      (planeChart ⁻¹' Metric.ball 0 1 ∪ planeChart ⁻¹' Metric.sphere 0 1))
    rw [Homeomorph.toPartialHomeomorph_source, Set.univ_inter, ← Set.preimage_union,
      Metric.ball_union_sphere, planeChart.isPreconnected_preimage]
    exact (convex_closedBall 0 1).isPreconnected
  refine ⟨show planeChart (planeChart.symm 0) ∈ Metric.ball 0 1 by simp,
    planeChart.toPartialHomeomorph, isOpen_univ, ?_, hK, trivial, planeChart.symm 1,
    show planeChart (planeChart.symm 1) ∈ Metric.sphere 0 1 by simp, trivial, 0,
    Filter.Eventually.of_forall fun _ => Iff.rfl, 0, 1, one_pos, by simp [horoPlaneManifold], ?_⟩
  · rintro ψ rfl y -
    exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩
  show ((horosphericalCoordinates (planeChart (planeChart.symm 0)) 0).1 0 - (0 : ℂ).re) ^ 2 +
    ((horosphericalCoordinates (planeChart (planeChart.symm 0)) 0).1 1 - (0 : ℂ).im) ^ 2 +
    (horosphericalCoordinates (planeChart (planeChart.symm 0)) 0).1 2 ^ 2 = 1 ^ 2
  rw [Homeomorph.apply_symm_apply]
  simp [horosphericalCoordinates]

/-- A round circle of radius `1` of `ℂ` is not a round circle of radius more than `1`. -/
theorem le_one_of_sphere_eq {c c' : ℂ} {r : ℝ} (hr : 0 < r)
    (h : Metric.sphere c 1 = Metric.sphere c' r) : r ≤ 1 := by
  have hmem : ∀ w ∈ Metric.sphere c' r, dist w c = 1 := fun w hw => by rwa [← h] at hw
  have h1 := hmem (c' + r) (by simp [abs_of_pos hr])
  have h2 := hmem (c' - r) (by simp [abs_of_pos hr])
  have h3 := dist_triangle_right (c' + r) (c' - r) c
  rw [h1, h2, Complex.dist_eq, show c' + r - (c' - r) = 2 * (r : ℂ) by ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h3
  norm_num at h3
  linarith

/-- No point at height `2` lies on the plane of the unit circle (the hemisphere over it has height
at most `1`): the point `(0, log 2)` of `M_S = ℂ × ℝ`, whose horospherical coordinates are
`(0, 2)`, the top of the hemisphere over the circle of radius `2`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem not_mem_plane_horoPlaneManifold :
    ((planeChart.symm 0, Real.log 2) : ↥(∅ : Set ℂ)ᶜ × ℝ) ∉ horoPlaneManifold.plane () := by
  rintro ⟨-, φ, -, -, -, -, x, -, -, c, -, c', r, hr, heq, hq⟩
  have hr1 : r ≤ 1 := le_one_of_sphere_eq hr ((Set.image_id _).symm.trans heq)
  have key : ∀ z : ℂ, (horosphericalCoordinates z (Real.log 2)).1 2 = 2 := fun z => by
    simp [horosphericalCoordinates, Real.exp_log two_pos]
  dsimp only at hq
  rw [key] at hq
  nlinarith [sq_nonneg
      ((horosphericalCoordinates (φ (planeChart.symm 0)) (Real.log 2)).1 0 - c'.re),
    sq_nonneg ((horosphericalCoordinates (φ (planeChart.symm 0)) (Real.log 2)).1 1 - c'.im)]

/-- The cone points are isolated: the whole plane is not the singular set of a circle-pattern
manifold, whatever the coupling `ι`, `Φ`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem not_exists_circlePatternManifold_singular_univ {G I : Type*} [Group G] [MulAction G ℂ]
    (ι : G →* SL(2, ℂ)) (Φ : ℂ → ℝ → UpperHalfSpace) :
    ¬ ∃ M : CirclePatternManifold G ℂ ℂ I ι Φ, M.singular = Set.univ := by
  rintro ⟨M, hM⟩
  have h := M.discreteTopology_singular
  rw [hM] at h
  have hopen : IsOpen ((Homeomorph.Set.univ ℂ) '' {⟨0, trivial⟩}) :=
    (Homeomorph.Set.univ ℂ).isOpenMap _ (isOpen_discrete _)
  rw [Set.image_singleton] at hopen
  exact not_isOpen_singleton (0 : ℂ) hopen

/-- Squaring, from the right half-plane onto the slit plane; the inverse is the principal square
root. -/
def sqChart : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z ^ 2
  invFun w := w ^ (2⁻¹ : ℂ)
  source := {z | 0 < z.re}
  target := Complex.slitPlane
  map_source' z hz := by
    have hz : 0 < z.re := hz
    show 0 < (z ^ 2).re ∨ (z ^ 2).im ≠ 0
    simp only [sq, Complex.mul_re, Complex.mul_im]
    by_cases h : z.im = 0
    · left
      rw [h]
      nlinarith
    · right
      intro h'
      exact mul_ne_zero hz.ne' h (by linarith)
  map_target' w hw := by
    show 0 < (w ^ (2⁻¹ : ℂ)).re
    rw [Complex.cpow_inv_two_re]
    refine Real.sqrt_pos.2 (div_pos ?_ two_pos)
    rcases hw with h | h
    · linarith [norm_nonneg w]
    · linarith [neg_abs_le w.re, Complex.abs_re_lt_norm.2 h]
  left_inv' z hz := Complex.sq_cpow_two_inv hz
  right_inv' w _ := Complex.cpow_ofNat_inv_pow w 2
  open_source := isOpen_lt continuous_const Complex.continuous_re
  open_target := Complex.isOpen_slitPlane
  continuousOn_toFun := (continuous_pow 2).continuousOn
  continuousOn_invFun w hw := (continuousAt_cpow_const hw).continuousWithinAt

/-- Squaring on the half-plane `{z | 0 < re (u z)}`, as `z ↦ u⁻² (u z)²`. -/
def sqChartAt (u : ℂˣ) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ (u : ℂ) u.ne_zero).toOpenPartialHomeomorph.trans
    (sqChart.trans (Homeomorph.mulLeft₀ ((u : ℂ) ^ 2)⁻¹ (by simp)).toOpenPartialHomeomorph)

/-- The plane punctured at its cone point `0`, as an open set. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The chart at `u` of the plane punctured at its cone point `0`: `z ↦ z²` on `0 < re (u z)`. -/
def coneChart (u : ℂˣ) : OpenPartialHomeomorph ↥({0} : Set ℂ)ᶜ ℂ :=
  (puncturedPlane.openPartialHomeomorphSubtypeCoe ⟨⟨1, one_ne_zero⟩⟩).trans (sqChartAt u)

theorem coneChart_apply (u : ℂˣ) (x : ↥({0} : Set ℂ)ᶜ) : coneChart u x = (x : ℂ) ^ 2 := by
  show ((u : ℂ) ^ 2)⁻¹ * ((u : ℂ) * x) ^ 2 = (x : ℂ) ^ 2
  rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 u.ne_zero), one_mul]

theorem mem_coneChart_source {u : ℂˣ} {x : ↥({0} : Set ℂ)ᶜ} :
    x ∈ (coneChart u).source ↔ 0 < ((u : ℂ) * x).re := by
  simp [coneChart, sqChartAt, sqChart]
  exact Iff.rfl

/-- The chart of `M_S` at `u`: horospherical coordinates over the chart `coneChart u`. -/
def coneProductChart (u : ℂˣ) :
    OpenPartialHomeomorph (↥({0} : Set ℂ)ᶜ × ℝ) UpperHalfSpace :=
  ((coneChart u).prod (OpenPartialHomeomorph.refl ℝ)).trans
    horoHomeomorph.toOpenPartialHomeomorph

theorem coneProductChart_apply (u : ℂˣ) (q : ↥({0} : Set ℂ)ᶜ × ℝ) :
    coneProductChart u q = horosphericalCoordinates (coneChart u q.1) q.2 := rfl

theorem mem_coneProductChart_source {u : ℂˣ} {q : ↥({0} : Set ℂ)ᶜ × ℝ} :
    q ∈ (coneProductChart u).source ↔ q.1 ∈ (coneChart u).source := by
  simp [coneProductChart]

/-- Every point of the punctured plane lies in some chart `coneChart u`. -/
theorem exists_mem_coneChart_source (x : ↥({0} : Set ℂ)ᶜ) :
    ∃ u, x ∈ (coneChart u).source :=
  ⟨Units.mk0 _ (inv_ne_zero x.2), by
    rw [mem_coneChart_source, Units.val_mk0, inv_mul_cancel₀ x.2]
    exact one_pos⟩

/-- Open charts satisfy `target ⊆ closure (interior target)`. -/
theorem target_subset_closure_interior {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : OpenPartialHomeomorph α β) :
    e.target ⊆ closure (interior e.target) := by
  rw [e.open_target.interior_eq]
  exact subset_closure

/-- The chart `coneChart u` maps the unit circle about the cone point onto the unit circle. -/
theorem coneChart_mem_sphere_iff (u : ℂˣ) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.sphere (0 : ℂ) 1 ↔ (y : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [coneChart_apply, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The chart `coneChart u` maps the punctured unit disc about the cone point into the unit disc. -/
theorem coneChart_mem_ball_iff (u : ℂˣ) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.ball (0 : ℂ) 1 ↔ (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [coneChart_apply, mem_ball_zero_iff, mem_ball_zero_iff, norm_pow,
    pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The unit circle of `ℂ` lies in the punctured plane. -/
theorem sphere_subset_compl_zero : Metric.sphere (0 : ℂ) 1 ⊆ ({0} : Set ℂ)ᶜ := fun z hz h => by
  rw [Set.mem_singleton_iff.1 h] at hz
  simp at hz

/-- Thurston's `M_S` for the flat plane with one cone point of angle `4π` at `0`, the branched
structure pulled back by `z ↦ z²`, in horospherical coordinates: `H³` branched twice along the
vertical geodesic over `0`, cone-singular along `Σ × ℝ = {0} × ℝ`, with the unit circle about the
cone point (of length `4π`), which no single chart contains.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
def conePlaneManifold :
    CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom horosphericalCoordinates where
  equivariant := horosphericalCoordinates_translation
  traceEnd := Filter.atBot
  traceEnd_eq := Or.inr rfl
  trace := id
  tendsto_trace := tendsto_horosphericalCoordinates_atBot
  singular := {0}
  isClosed_singular := isClosed_singleton
  discreteTopology_singular := discreteTopology_of_subsingleton
  surface :=
    { atlas := Set.range fun u => (coneChart u).toPartialHomeomorph
      isOpen_source := by rintro _ ⟨u, rfl⟩; exact (coneChart u).open_source
      target_subset_closure_interior := by
        rintro _ ⟨u, rfl⟩; exact target_subset_closure_interior (coneChart u)
      exists_mem_source := fun x =>
        let ⟨u, hu⟩ := exists_mem_coneChart_source x
        ⟨_, ⟨u, rfl⟩, hu⟩
      transition := by
        rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ x -
        exact ⟨1, Filter.Eventually.of_forall fun y => by
          rw [one_smul]
          exact (coneChart_apply v y).trans (coneChart_apply u y).symm⟩ }
  hyperbolic :=
    { atlas := Set.range fun u => (coneProductChart u).toPartialHomeomorph
      isOpen_source := by rintro _ ⟨u, rfl⟩; exact (coneProductChart u).open_source
      target_subset_closure_interior := by
        rintro _ ⟨u, rfl⟩; exact target_subset_closure_interior (coneProductChart u)
      exists_mem_source := fun q =>
        let ⟨u, hu⟩ := exists_mem_coneChart_source q.1
        ⟨_, ⟨u, rfl⟩, mem_coneProductChart_source.2 hu⟩
      transition := by
        rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ x -
        exact ⟨1, Filter.Eventually.of_forall fun y => by
          rw [one_smul]
          show coneProductChart v y = coneProductChart u y
          rw [coneProductChart_apply, coneProductChart_apply, coneChart_apply,
            coneChart_apply]⟩ }
  isLocallyProduct := by
    rintro _ ⟨u, rfl⟩ p hp
    exact ⟨_, ⟨u, rfl⟩, mem_coneProductChart_source.1 hp, 1,
      Filter.Eventually.of_forall fun q => (one_smul _ _).symm⟩
  circle _ := Subtype.val ⁻¹' Metric.sphere 0 1
  circleRadius _ := 1
  circleRadius_pos _ := one_pos
  isCompact_circle _ := Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_sphere 0 1)
    (by rw [Subtype.range_coe]; exact sphere_subset_compl_zero)
  isConnected_circle _ := by
    refine ⟨⟨⟨1, one_ne_zero⟩, by simp⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 sphere_subset_compl_zero]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).2
  disc _ := Subtype.val ⁻¹' Metric.ball 0 1
  isOpen_disc _ := Metric.isOpen_ball.preimage continuous_subtype_val
  frontier_disc _ := by
    rw [← isOpen_compl_singleton.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, frontier_ball 0 one_ne_zero]
  isLocallyCircle _ x _ := by
    obtain ⟨u, hu⟩ := exists_mem_coneChart_source x
    exact ⟨_, ⟨u, rfl⟩, hu, 0, Filter.Eventually.of_forall fun y =>
      ⟨(coneChart_mem_sphere_iff u y).symm, (coneChart_mem_ball_iff u y).symm⟩⟩

theorem conePlaneManifold_singular : conePlaneManifold.singular = {0} := rfl

/-- The flat plane with a cone point of angle `4π` at `0` and the unit circle about the cone point
is a circle-pattern manifold (its circle surrounds the cone point).
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem exists_conePlaneManifold_unitCircle :
    ∃ M : CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom
      horosphericalCoordinates, M.singular = {0} ∧
      M.circle () = Subtype.val ⁻¹' Metric.sphere 0 1 ∧ M.circleRadius () = 1 :=
  ⟨conePlaneManifold, rfl, rfl, rfl⟩

/-- A point of the plane of the unit circle about the cone point: over `1/2`, whose image in the
chart `z ↦ z²` is `1/4`, at the height `√15 / 4` of the hemisphere over the unit circle.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem mem_plane_conePlaneManifold :
    ((⟨1 / 2, by norm_num⟩ : ↥({0} : Set ℂ)ᶜ), Real.log (√15 / 4)) ∈
      conePlaneManifold.plane () := by
  have hK : IsPreconnected ((coneChart 1).toPartialHomeomorph.source ∩
      (conePlaneManifold.disc () ∪ conePlaneManifold.circle ())) := by
    have he : (coneChart 1).toPartialHomeomorph.source ∩
        (conePlaneManifold.disc () ∪ conePlaneManifold.circle ()) =
        Subtype.val ⁻¹' ({z : ℂ | 0 < z.re} ∩ Metric.closedBall 0 1) := by
      ext y
      show y ∈ (coneChart 1).source ∧ ((y : ℂ) ∈ Metric.ball 0 1 ∨ (y : ℂ) ∈ Metric.sphere 0 1) ↔
        0 < (y : ℂ).re ∧ (y : ℂ) ∈ Metric.closedBall 0 1
      rw [mem_coneChart_source, ← Set.mem_union, Metric.ball_union_sphere, Units.val_one, one_mul]
    rw [he, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (by rintro z hz (rfl : z = 0); simp at hz)]
    exact ((convex_halfSpace_re_gt 0).inter (convex_closedBall 0 1)).isPreconnected
  refine ⟨show (1 / 2 : ℂ) ∈ Metric.ball 0 1 by norm_num, (coneChart 1).toPartialHomeomorph,
    (coneChart 1).open_source, ?_, hK, ?_, (⟨1, one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ),
    show (1 : ℂ) ∈ Metric.sphere 0 1 by simp, ?_, 0,
    Filter.Eventually.of_forall fun y => (coneChart_mem_sphere_iff 1 y).symm, 0, 1, one_pos,
    Set.image_id _, ?_⟩
  · rintro _ ⟨v, rfl⟩ y -
    exact ⟨1, Filter.Eventually.of_forall fun y' => by
      rw [one_smul]
      exact (coneChart_apply 1 y').trans (coneChart_apply v y').symm⟩
  · show (⟨1 / 2, by norm_num⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart 1).source
    rw [mem_coneChart_source]; norm_num
  · show (⟨1, one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart 1).source
    rw [mem_coneChart_source]; norm_num
  show ((horosphericalCoordinates (coneChart 1 ⟨1 / 2, by norm_num⟩) (Real.log (√15 / 4))).1 0 -
      (0 : ℂ).re) ^ 2 +
    ((horosphericalCoordinates (coneChart 1 ⟨1 / 2, by norm_num⟩) (Real.log (√15 / 4))).1 1 -
      (0 : ℂ).im) ^ 2 +
    (horosphericalCoordinates (coneChart 1 ⟨1 / 2, by norm_num⟩) (Real.log (√15 / 4))).1 2 ^ 2 =
      1 ^ 2
  rw [coneChart_apply]
  simp only [horosphericalCoordinates, Real.exp_log (show (0 : ℝ) < √15 / 4 by positivity),
    Matrix.cons_val, Fin.isValue]
  have h15 : (√15 / 4 : ℝ) ^ 2 = 15 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h15]
  norm_num

/-- The cone point is genuine: no chart `coneChart u` contains both `1` and `-1` (which have the
same image `1`), so the charts only cover the punctured plane twice over: the developing map is
`z ↦ z²`, of degree `2` around `0`, and the cone angle is `4π`.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem not_one_neg_one_mem_coneChart_source (u : ℂˣ) :
    ¬ ((⟨1, one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart u).source ∧
      (⟨-1, neg_ne_zero.2 one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart u).source) := by
  rintro ⟨h1, h2⟩
  rw [mem_coneChart_source] at h1 h2
  simp only [mul_one, mul_neg, Complex.neg_re] at h1 h2
  linarith

/-- The group of the sphere with three punctures, the integer matrices congruent to `1` modulo `2`
with diagonal entries congruent to `1` modulo `4`, represented in `PSL(2, ℂ)`. -/
def puncturedSphereRep : FareySet.Modular.sanov →* PSL(2, ℂ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
    ((Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).comp
      (Subgroup.subtype FareySet.Modular.sanov))

/-- The representation of the group of the three-punctured sphere is faithful: `-1` is not in the
group. -/
theorem injective_puncturedSphereRep : Function.Injective puncturedSphereRep := by
  refine (injective_iff_map_eq_one _).2 fun A hA => Subtype.ext ?_
  have h1 : Hyperbolic.moebius
      (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ) A) = 1 :=
    (congrArg Hyperbolic.pslIsometry hA).trans (map_one _)
  obtain ⟨⟨a, ha⟩, -⟩ := FareySet.Modular.mem_sanov.1 A.2
  rcases (Hyperbolic.moebius_eq_one_iff _).1 h1 with h | h
  · ext i j
    have h2 := congrArg (fun B : SL(2, ℂ) => B i j) h
    simp only [Hyperbolic.QuasiFuchsianExamples.map_entry] at h2
    fin_cases i <;> fin_cases j <;> simpa using h2
  · have h2 := congrArg (fun B : SL(2, ℂ) => B 0 0) h
    simp only [Hyperbolic.QuasiFuchsianExamples.map_entry] at h2
    have h3 : (A : SL(2, ℤ)) 0 0 = -1 := by
      have : (((A : SL(2, ℤ)) 0 0 : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by simpa using h2
      exact_mod_cast this
    omega

/-- The Fuchsian representation of the group of the three-punctured sphere is quasi-Fuchsian: its
limit set is the extended real line.  The loops around the punctures are parabolic.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem isQuasiFuchsianRep_puncturedSphereRep : IsQuasiFuchsianRep puncturedSphereRep := by
  have hr : (Hyperbolic.pslIsometry.comp puncturedSphereRep).range =
      Hyperbolic.QuasiFuchsianExamples.sanovGroup := by
    ext f
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨_, ⟨A, A.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨⟨A, hA⟩, rfl⟩
  have hL := Hyperbolic.SurfaceSubgroupExamples.limitSet_sanovGroup
  refine ⟨injective_puncturedSphereRep, ?_⟩
  rw [hr]
  refine ⟨Hyperbolic.QuasiFuchsianExamples.map_le_orientationPreserving _,
    Hyperbolic.SurfaceSubgroupExamples.finite_sanovGroup,
    hL ▸ Hyperbolic.QuasiFuchsianExamples.isSimpleClosedCurve_realCircle, fun g hg p hp => ?_⟩
  rw [hL] at hp ⊢
  exact Hyperbolic.QuasiFuchsianExamples.component_eq_of_real
    (Hyperbolic.QuasiFuchsianExamples.im_eq_zero_of_moebius_mem
      (Hyperbolic.QuasiFuchsianExamples.sanovGroup_le_modularGroup hg)) hp

/-- A quasi-Fuchsian group of isometries gives a quasi-Fuchsian representation of every group
isomorphic to it. -/
theorem exists_isQuasiFuchsianRep_of_mulEquiv
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (h : Hyperbolic.IsQuasiFuchsian Γ) {π : Type*} [Group π] (e : π ≃* Γ) :
    ∃ ρ : π →* PSL(2, ℂ), IsQuasiFuchsianRep ρ ∧ (Hyperbolic.pslIsometry.comp ρ).range = Γ := by
  let ρ : π →* PSL(2, ℂ) := (Hyperbolic.pslOfMem h.le_orientationPreserving).comp e.toMonoidHom
  have hq : ∀ x, Hyperbolic.pslIsometry (ρ x) = e x :=
    fun x => Hyperbolic.pslIsometry_pslOfMem h.le_orientationPreserving _
  have hr : (Hyperbolic.pslIsometry.comp ρ).range = Γ := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact (hq x) ▸ (e x).2
    · intro hf
      exact ⟨e.symm ⟨f, hf⟩, (hq _).trans (by simp)⟩
  exact ⟨ρ, ⟨fun x y hxy => e.injective (Subtype.ext (by rw [← hq, ← hq, hxy])), hr ▸ h⟩, hr⟩

/-- The group of the closed surface of each genus at least two has a quasi-Fuchsian
representation.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem exists_isQuasiFuchsianRep_surfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    ∃ ρ : SurfaceGroup g →* PSL(2, ℂ), IsQuasiFuchsianRep ρ := by
  obtain ⟨H, ⟨e⟩, -, hH, -⟩ :=
    Hyperbolic.QuasiFuchsianSanity.exists_isQuasiFuchsian_surfaceGroup hg
  obtain ⟨ρ, hρ, -⟩ := exists_isQuasiFuchsianRep_of_mulEquiv hH e.symm
  exact ⟨ρ, hρ⟩

/-- Some closed surface group has a quasi-Fuchsian representation that is not Fuchsian: its limit
set is no circle, that is, the image of the extended real line under no Möbius transformation.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem exists_isQuasiFuchsianRep_not_circle : ∃ (g : ℕ) (ρ : SurfaceGroup g →* PSL(2, ℂ)),
    2 ≤ g ∧ IsQuasiFuchsianRep ρ ∧ ∀ a : SL(2, ℂ),
      Hyperbolic.limitSet (Hyperbolic.pslIsometry.comp ρ).range ≠
        Hyperbolic.moebiusAtInfinity a '' Hyperbolic.QuasiFuchsianExamples.realCircle := by
  obtain ⟨H, hH, ⟨g, hg, ⟨e⟩⟩, hL⟩ :=
    Hyperbolic.QuasiFuchsianSanity.exists_isQuasiFuchsian_not_circle
  obtain ⟨ρ, hρ, hr⟩ := exists_isQuasiFuchsianRep_of_mulEquiv hH e.symm
  exact ⟨g, ρ, hg, hρ, fun a => hr ▸ hL a⟩

/-- A non-injective representation is not quasi-Fuchsian: the trivial representation of `ℤ`.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem not_isQuasiFuchsianRep_one_int :
    ¬ IsQuasiFuchsianRep (1 : Multiplicative ℤ →* PSL(2, ℂ)) := fun h =>
  absurd (h.1 (a₁ := Multiplicative.ofAdd 1) (a₂ := 1) (by simp)) (by simp)

/-- No representation of a finite group is quasi-Fuchsian: its limit set is empty.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem not_isQuasiFuchsianRep_of_finite {π : Type*} [Group π] [Finite π] (ρ : π →* PSL(2, ℂ)) :
    ¬ IsQuasiFuchsianRep ρ := fun h =>
  have : Finite (Hyperbolic.pslIsometry.comp ρ).range := Set.finite_range _
  Hyperbolic.QuasiFuchsianSanity.not_isQuasiFuchsian_of_finite _ h.2

/-- Being quasi-Fuchsian depends only on the image and on injectivity: for a surjection `f`,
`ρ ∘ f` is quasi-Fuchsian exactly when `ρ` is and `f` is injective.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem isQuasiFuchsianRep_comp_iff {π π' : Type*} [Group π] [Group π'] (ρ : π →* PSL(2, ℂ))
    (f : π' →* π) (hf : Function.Surjective f) :
    IsQuasiFuchsianRep (ρ.comp f) ↔ IsQuasiFuchsianRep ρ ∧ Function.Injective f := by
  have hr : (Hyperbolic.pslIsometry.comp (ρ.comp f)).range =
      (Hyperbolic.pslIsometry.comp ρ).range := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, rfl⟩
  simp only [IsQuasiFuchsianRep, hr, MonoidHom.coe_comp]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨⟨fun a b hab => ?_, h⟩, hi.of_comp⟩
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    exact congrArg f (hi hab)
  · rintro ⟨⟨hi, h⟩, hf'⟩
    exact ⟨hi.comp hf', h⟩

/-- A conjugate of a quasi-Fuchsian representation is quasi-Fuchsian.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem isQuasiFuchsianRep_conj {π : Type*} [Group π] {ρ : π →* PSL(2, ℂ)}
    (h : IsQuasiFuchsianRep ρ) (a : PSL(2, ℂ)) :
    IsQuasiFuchsianRep ((MulAut.conj a).toMonoidHom.comp ρ) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨(MulAut.conj _).injective.comp h.1, ?_⟩
  have hr := Hyperbolic.QuasiFuchsianSanity.isQuasiFuchsian_map_conj h.2 a
  convert hr
  rw [← MonoidHom.range_comp]
  refine congrArg MonoidHom.range (MonoidHom.ext fun x => ?_)
  simp
  rfl

/-- A simple closed curve has more than two points. -/
theorem not_isSimpleClosedCurve_of_subset_pair {C : Set (OnePoint ℂ)} {p q : OnePoint ℂ}
    (h : C ⊆ {p, q}) : ¬ Surface.IsSimpleClosedCurve C := by
  rintro ⟨γ, hγ, rfl⟩
  have : Infinite Circle :=
    Circle.argEquiv.infinite_iff.2 (Set.Ioc.infinite (neg_lt_self Real.pi_pos))
  exact Set.infinite_range_of_injective hγ.injective ((Set.toFinite {p, q}).subset h)

/-- The parabolic `(1, 1; 0, 1)` of `SL(2, ℂ)`. -/
def parabolic : SL(2, ℂ) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The parabolic representation of `ℤ`, `1 ↦ ±(1, 1; 0, 1)`. -/
def parabolicRep : Multiplicative ℤ →* PSL(2, ℂ) :=
  zpowersHom PSL(2, ℂ) (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) parabolic)

/-- The parabolic representation of `ℤ`, `1 ↦ (1, 1; 0, 1)`, is not quasi-Fuchsian: it is
injective and discrete and preserves the extended real line and both half-planes, but `∞` is its
only limit point.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem not_isQuasiFuchsianRep_parabolic_int : ¬ IsQuasiFuchsianRep parabolicRep := by
  have hr : (Hyperbolic.pslIsometry.comp parabolicRep).range =
      Hyperbolic.QuasiFuchsianExamples.translationGroup := by
    have hT : Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ModularGroup.T = parabolic := by
      ext i j
      rw [Hyperbolic.QuasiFuchsianExamples.map_entry]
      fin_cases i <;> fin_cases j <;> simp [parabolic, ModularGroup.T]
    rw [Hyperbolic.QuasiFuchsianExamples.translationGroup, MonoidHom.map_zpowers,
      MonoidHom.map_zpowers, hT]
    ext f
    simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff, ← map_zpow]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n.toAdd, by simp [parabolicRep]; rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd n, by simp [parabolicRep]; rfl⟩
  intro h
  exact Hyperbolic.QuasiFuchsianSanity.not_isQuasiFuchsian_translationGroup (hr ▸ h.2)

/-- The group generated by `z ↦ 4 z` and `z ↦ -1/z` is not quasi-Fuchsian: it is discrete and
preserves the extended real line and both half-planes, but its only limit points are `0` and `∞`.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem not_isQuasiFuchsianRep_dihedral :
    ¬ IsQuasiFuchsianRep ComplementaryLemmas.InfiniteDihedral.rho := fun h =>
  not_isSimpleClosedCurve_of_subset_pair ComplementaryLemmas.InfiniteDihedral.limitSet_subset_pair
    h.2.isSimpleClosedCurve_limitSet

/-- The quasi-Fuchsian domain of the group of the three-punctured sphere holds its Fuchsian
representation and not the trivial one.
Catalogue: qt-def-quasi-fuchsian-representation. -/
theorem mem_quasiFuchsianDomain_puncturedSphere :
    puncturedSphereRep ∈ quasiFuchsianDomain FareySet.Modular.sanov ∧
      1 ∉ quasiFuchsianDomain FareySet.Modular.sanov := by
  refine ⟨isQuasiFuchsianRep_puncturedSphereRep, fun h => ?_⟩
  have h1 := congrArg Subtype.val (h.1 (a₁ := ⟨ModularGroup.T ^ 2,
    Hyperbolic.SurfaceSubgroupExamples.generators_mem.1⟩) (a₂ := 1) (by simp))
  have h2 : ((ModularGroup.T ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
    congrArg (fun A : SL(2, ℤ) => (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h1
  rw [Hyperbolic.SurfaceSubgroupExamples.coe_translation_sq] at h2
  simp at h2

/-- The radii `1` and `2` of the two circles about the cone point, in the punctured plane. -/
def coneRadius : Fin 2 → ℝ := ![1, 2]

/-- The radii of the two circles about the cone point are positive. -/
theorem coneRadius_pos (i : Fin 2) : 0 < coneRadius i := by
  fin_cases i <;> norm_num [coneRadius]

/-- A circle of positive radius about `0` lies in the punctured plane. -/
theorem sphere_subset_compl_zero' {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : ℂ) r ⊆ ({0} : Set ℂ)ᶜ := fun z hz h => by
  rw [Set.mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hz
  exact hr.ne hz

/-- The chart `coneChart u` sends a point to the circle of radius `r²` exactly when it lies on the
circle of radius `r` about the cone point. -/
theorem coneChart_mem_sphere_sq_iff (u : ℂˣ) {r : ℝ} (hr : 0 ≤ r) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.sphere (0 : ℂ) (r ^ 2) ↔ (y : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
  rw [coneChart_apply, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_pow,
    pow_left_inj₀ (norm_nonneg _) hr two_ne_zero]

/-- The chart `coneChart u` maps the punctured disc of radius `r` about the cone point into the
disc of radius `r²`. -/
theorem coneChart_mem_ball_sq_iff (u : ℂˣ) {r : ℝ} (hr : 0 ≤ r) (y : ↥({0} : Set ℂ)ᶜ) :
    coneChart u y ∈ Metric.ball (0 : ℂ) (r ^ 2) ↔ (y : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [coneChart_apply, mem_ball_zero_iff, mem_ball_zero_iff, norm_pow,
    pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

/-- Thurston's `M_S` for the flat plane with one cone point of angle `4π` at `0`, the branched
structure pulled back by `z ↦ z²`, in horospherical coordinates (`H³` branched twice along the
vertical geodesic over `0`), with the two concentric circles `|z| = 1` and `|z| = 2` (not a
pattern of Theorem 13.7.1: they do not meet, and `S` is not closed) centred at the cone point, of
radii `1` and `4` in the charts (lengths `4π` and `16π`); no chart contains either
(`conePlaneTwoCircles_circle_not_subset_source`). This applies Thurston's construction of the
hyperbolic 3-manifold associated to a pattern of circles (p. 345) to this example.
See more: Thurston's notes, §13.7, unnumbered construction, p. 345-346.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
def conePlaneTwoCircles :
    CirclePatternManifold (Multiplicative ℂ) ℂ ℂ (Fin 2) translationHom
      horosphericalCoordinates where
  equivariant := conePlaneManifold.equivariant
  traceEnd := Filter.atBot
  traceEnd_eq := Or.inr rfl
  trace := id
  tendsto_trace := tendsto_horosphericalCoordinates_atBot
  singular := {0}
  isClosed_singular := isClosed_singleton
  discreteTopology_singular := discreteTopology_of_subsingleton
  surface := conePlaneManifold.surface
  hyperbolic := conePlaneManifold.hyperbolic
  isLocallyProduct := conePlaneManifold.isLocallyProduct
  circle i := Subtype.val ⁻¹' Metric.sphere 0 (coneRadius i)
  circleRadius i := coneRadius i ^ 2
  circleRadius_pos i := pow_pos (coneRadius_pos i) 2
  isCompact_circle i := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_sphere 0 _)
    (by rw [Subtype.range_coe]; exact sphere_subset_compl_zero' (coneRadius_pos i))
  isConnected_circle i := by
    refine ⟨⟨⟨(coneRadius i : ℂ), by
      show (coneRadius i : ℂ) ≠ 0; exact_mod_cast (coneRadius_pos i).ne'⟩, by
      simp [Complex.norm_real, abs_of_pos (coneRadius_pos i)]⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (sphere_subset_compl_zero' (coneRadius_pos i))]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
      (coneRadius_pos i).le).2
  disc i := Subtype.val ⁻¹' Metric.ball 0 (coneRadius i)
  isOpen_disc _ := Metric.isOpen_ball.preimage continuous_subtype_val
  frontier_disc i := by
    rw [← isOpen_compl_singleton.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, frontier_ball 0 (coneRadius_pos i).ne']
  isLocallyCircle i x _ := by
    obtain ⟨u, hu⟩ := exists_mem_coneChart_source x
    exact ⟨_, ⟨u, rfl⟩, hu, 0, Filter.Eventually.of_forall fun y =>
      ⟨(coneChart_mem_sphere_sq_iff u (coneRadius_pos i).le y).symm,
        (coneChart_mem_ball_sq_iff u (coneRadius_pos i).le y).symm⟩⟩

/-- Field values of the term, by `rfl` (no evidence): the cone point is `0`, the `i`-th circle is
`|z| = coneRadius i` about it (`1` and `2`), its region the punctured disc, and its radius in the
charts `z ↦ z²` is `coneRadius i ^ 2` (`1` and `4`). -/
theorem conePlaneTwoCircles_eq (i : Fin 2) :
    conePlaneTwoCircles.singular = {0} ∧
      conePlaneTwoCircles.circle i = Subtype.val ⁻¹' Metric.sphere 0 (coneRadius i) ∧
      conePlaneTwoCircles.disc i = Subtype.val ⁻¹' Metric.ball 0 (coneRadius i) ∧
      conePlaneTwoCircles.circleRadius i = coneRadius i ^ 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two circles of `conePlaneTwoCircles` are distinct. -/
theorem conePlaneTwoCircles_circle_ne :
    conePlaneTwoCircles.circle 0 ≠ conePlaneTwoCircles.circle 1 := by
  intro h
  have hx : (⟨1, one_ne_zero⟩ : ↥({0} : Set ℂ)ᶜ) ∈ conePlaneTwoCircles.circle 0 := by
    show (1 : ℂ) ∈ Metric.sphere 0 (coneRadius 0)
    simp [coneRadius]
  rw [h] at hx
  change (1 : ℂ) ∈ Metric.sphere 0 (coneRadius 1) at hx
  norm_num [coneRadius] at hx

/-- The point of the punctured plane at `coneRadius i / 2` (`1/2` and `1`), inside the `i`-th
circle. -/
def halfPoint (i : Fin 2) : ↥({0} : Set ℂ)ᶜ :=
  ⟨((coneRadius i / 2 : ℝ) : ℂ), by
    show ((coneRadius i / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (half_pos (coneRadius_pos i)).ne'⟩

/-- One explicit point on the plane of each circle (Thurston p. 345 describes the plane attached
to each circle; that the plane is totally geodesic is not stated here): for each
of the two circles, the point over `coneRadius i / 2`, whose image in the chart `z ↦ z²` is
`coneRadius i ^ 2 / 4`, at the height `√15 · coneRadius i ^ 2 / 4` of the hemisphere
over the circle of chart radius `coneRadius i ^ 2`, lies on the plane of that circle.
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem mem_plane_conePlaneTwoCircles (i : Fin 2) :
    (halfPoint i, Real.log (√15 * coneRadius i ^ 2 / 4)) ∈ conePlaneTwoCircles.plane i := by
  have hR := coneRadius_pos i
  have hK : IsPreconnected ((coneChart 1).toPartialHomeomorph.source ∩
      (conePlaneTwoCircles.disc i ∪ conePlaneTwoCircles.circle i)) := by
    have he : (coneChart 1).toPartialHomeomorph.source ∩
        (conePlaneTwoCircles.disc i ∪ conePlaneTwoCircles.circle i) =
        Subtype.val ⁻¹' ({z : ℂ | 0 < z.re} ∩ Metric.closedBall 0 (coneRadius i)) := by
      ext y
      show y ∈ (coneChart 1).source ∧ ((y : ℂ) ∈ Metric.ball 0 (coneRadius i) ∨
          (y : ℂ) ∈ Metric.sphere 0 (coneRadius i)) ↔
        0 < (y : ℂ).re ∧ (y : ℂ) ∈ Metric.closedBall 0 (coneRadius i)
      rw [mem_coneChart_source, ← Set.mem_union, Metric.ball_union_sphere, Units.val_one, one_mul]
    rw [he, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (by rintro z hz (rfl : z = 0); simp at hz)]
    exact ((convex_halfSpace_re_gt 0).inter (convex_closedBall 0 _)).isPreconnected
  have hx : (coneRadius i : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨?_, (coneChart 1).toPartialHomeomorph, (coneChart 1).open_source, ?_, hK, ?_,
    (⟨(coneRadius i : ℂ), hx⟩ : ↥({0} : Set ℂ)ᶜ), ?_, ?_, 0,
    Filter.Eventually.of_forall fun y => (coneChart_mem_sphere_sq_iff 1 hR.le y).symm, 0,
    coneRadius i ^ 2, pow_pos hR 2, Set.image_id _, ?_⟩
  · show ((coneRadius i / 2 : ℝ) : ℂ) ∈ Metric.ball 0 (coneRadius i)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]
    linarith
  · rintro _ ⟨v, rfl⟩ y -
    exact ⟨1, Filter.Eventually.of_forall fun y' => by
      rw [one_smul]
      exact (coneChart_apply 1 y').trans (coneChart_apply v y').symm⟩
  · show halfPoint i ∈ (coneChart 1).source
    rw [mem_coneChart_source, Units.val_one, one_mul]
    show 0 < ((coneRadius i / 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact half_pos hR
  · show (coneRadius i : ℂ) ∈ Metric.sphere 0 (coneRadius i)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · show (⟨(coneRadius i : ℂ), hx⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart 1).source
    rw [mem_coneChart_source, Units.val_one, one_mul, Complex.ofReal_re]
    exact hR
  show ((horosphericalCoordinates (coneChart 1 (halfPoint i))
      (Real.log (√15 * coneRadius i ^ 2 / 4))).1 0 - (0 : ℂ).re) ^ 2 +
    ((horosphericalCoordinates (coneChart 1 (halfPoint i))
      (Real.log (√15 * coneRadius i ^ 2 / 4))).1 1 - (0 : ℂ).im) ^ 2 +
    (horosphericalCoordinates (coneChart 1 (halfPoint i))
      (Real.log (√15 * coneRadius i ^ 2 / 4))).1 2 ^ 2 = (coneRadius i ^ 2) ^ 2
  rw [coneChart_apply]
  have hpos : (0 : ℝ) < √15 * coneRadius i ^ 2 / 4 := by positivity
  have h15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hc : ((halfPoint i : ℂ)) ^ 2 = (((coneRadius i / 2) ^ 2 : ℝ) : ℂ) := by
    show ((coneRadius i / 2 : ℝ) : ℂ) ^ 2 = _
    push_cast; ring
  simp only [horosphericalCoordinates, Real.exp_log hpos, Matrix.cons_val, Fin.isValue, hc,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  rw [mul_div_assoc, mul_pow, h15]
  ring

/-- The point over `1`, at height `√15`, is not on the plane of the inner circle: it lies outside
the unit disc. -/
theorem halfPoint_one_not_mem_plane_zero :
    (halfPoint 1, Real.log (√15 * coneRadius 1 ^ 2 / 4)) ∉ conePlaneTwoCircles.plane 0 := by
  rintro ⟨h, -⟩
  change ((coneRadius 1 / 2 : ℝ) : ℂ) ∈ Metric.ball 0 (coneRadius 0) at h
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h
  norm_num [coneRadius] at h

/-- No chart of the surface contains a whole circle of `conePlaneTwoCircles`: the points
`coneRadius i` and `-coneRadius i` of the `i`-th circle never lie in one chart `coneChart u`. -/
theorem conePlaneTwoCircles_circle_not_subset_source (i : Fin 2) :
    ∀ φ ∈ conePlaneTwoCircles.surface.atlas, ¬ conePlaneTwoCircles.circle i ⊆ φ.source := by
  rintro _ ⟨u, rfl⟩ h
  have hR := coneRadius_pos i
  have hx : (coneRadius i : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hx' : -(coneRadius i : ℂ) ≠ 0 := neg_ne_zero.2 hx
  have h1 := h (show (⟨(coneRadius i : ℂ), hx⟩ : ↥({0} : Set ℂ)ᶜ) ∈
      conePlaneTwoCircles.circle i by
    show (coneRadius i : ℂ) ∈ Metric.sphere 0 (coneRadius i)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR])
  have h2 := h (show (⟨-(coneRadius i : ℂ), hx'⟩ : ↥({0} : Set ℂ)ᶜ) ∈
      conePlaneTwoCircles.circle i by
    show -(coneRadius i : ℂ) ∈ Metric.sphere 0 (coneRadius i)
    rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR])
  have h1' : 0 < ((u : ℂ) * (coneRadius i : ℂ)).re := mem_coneChart_source.1 h1
  have h2' : 0 < ((u : ℂ) * -(coneRadius i : ℂ)).re := mem_coneChart_source.1 h2
  rw [mul_neg, Complex.neg_re] at h2'
  linarith

/-- The point over `1/2`, inside both discs, at the height `√255/4` of the hemisphere over the
outer circle (chart radius `4`; its chart image is `1/4`, and `1/16 + 255/16 = 16`), lies on the
plane of the outer circle. -/
theorem halfPoint_zero_mem_plane_one :
    (halfPoint 0, Real.log (√255 / 4)) ∈ conePlaneTwoCircles.plane 1 := by
  have hR := coneRadius_pos 1
  have hK : IsPreconnected ((coneChart 1).toPartialHomeomorph.source ∩
      (conePlaneTwoCircles.disc 1 ∪ conePlaneTwoCircles.circle 1)) := by
    have he : (coneChart 1).toPartialHomeomorph.source ∩
        (conePlaneTwoCircles.disc 1 ∪ conePlaneTwoCircles.circle 1) =
        Subtype.val ⁻¹' ({z : ℂ | 0 < z.re} ∩ Metric.closedBall 0 (coneRadius 1)) := by
      ext y
      show y ∈ (coneChart 1).source ∧ ((y : ℂ) ∈ Metric.ball 0 (coneRadius 1) ∨
          (y : ℂ) ∈ Metric.sphere 0 (coneRadius 1)) ↔
        0 < (y : ℂ).re ∧ (y : ℂ) ∈ Metric.closedBall 0 (coneRadius 1)
      rw [mem_coneChart_source, ← Set.mem_union, Metric.ball_union_sphere, Units.val_one, one_mul]
    rw [he, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (by rintro z hz (rfl : z = 0); simp at hz)]
    exact ((convex_halfSpace_re_gt 0).inter (convex_closedBall 0 _)).isPreconnected
  have hx : (coneRadius 1 : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨?_, (coneChart 1).toPartialHomeomorph, (coneChart 1).open_source, ?_, hK, ?_,
    (⟨(coneRadius 1 : ℂ), hx⟩ : ↥({0} : Set ℂ)ᶜ), ?_, ?_, 0,
    Filter.Eventually.of_forall fun y => (coneChart_mem_sphere_sq_iff 1 hR.le y).symm, 0,
    coneRadius 1 ^ 2, pow_pos hR 2, Set.image_id _, ?_⟩
  · show ((coneRadius 0 / 2 : ℝ) : ℂ) ∈ Metric.ball 0 (coneRadius 1)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    norm_num [coneRadius]
  · rintro _ ⟨v, rfl⟩ y -
    exact ⟨1, Filter.Eventually.of_forall fun y' => by
      rw [one_smul]
      exact (coneChart_apply 1 y').trans (coneChart_apply v y').symm⟩
  · show halfPoint 0 ∈ (coneChart 1).source
    rw [mem_coneChart_source, Units.val_one, one_mul]
    show 0 < ((coneRadius 0 / 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact half_pos (coneRadius_pos 0)
  · show (coneRadius 1 : ℂ) ∈ Metric.sphere 0 (coneRadius 1)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · show (⟨(coneRadius 1 : ℂ), hx⟩ : ↥({0} : Set ℂ)ᶜ) ∈ (coneChart 1).source
    rw [mem_coneChart_source, Units.val_one, one_mul, Complex.ofReal_re]
    exact hR
  show ((horosphericalCoordinates (coneChart 1 (halfPoint 0)) (Real.log (√255 / 4))).1 0 -
      (0 : ℂ).re) ^ 2 +
    ((horosphericalCoordinates (coneChart 1 (halfPoint 0)) (Real.log (√255 / 4))).1 1 -
      (0 : ℂ).im) ^ 2 +
    (horosphericalCoordinates (coneChart 1 (halfPoint 0)) (Real.log (√255 / 4))).1 2 ^ 2 =
      (coneRadius 1 ^ 2) ^ 2
  rw [coneChart_apply]
  have hpos : (0 : ℝ) < √255 / 4 := by positivity
  have h255 : (√255 : ℝ) ^ 2 = 255 := Real.sq_sqrt (by norm_num)
  have hc : ((halfPoint 0 : ℂ)) ^ 2 = (((coneRadius 0 / 2) ^ 2 : ℝ) : ℂ) := by
    show ((coneRadius 0 / 2 : ℝ) : ℂ) ^ 2 = _
    push_cast; ring
  simp only [horosphericalCoordinates, Real.exp_log hpos, Matrix.cons_val, Fin.isValue, hc,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  rw [show (√255 / 4 : ℝ) ^ 2 = 255 / 16 by rw [div_pow, h255]; norm_num]
  norm_num [coneRadius]

/-- The same point, over `1/2` and inside the unit disc, is not on the plane of the inner circle:
it lies above the hemisphere over that circle (height `√255/4 > 1`, the hemisphere's radius). -/
theorem halfPoint_zero_not_mem_plane_zero :
    (halfPoint 0, Real.log (√255 / 4)) ∉ conePlaneTwoCircles.plane 0 := by
  rintro ⟨-, φ, -, -, -, -, x, -, -, c, -, c', r, hr, heq, hq⟩
  have h1 : conePlaneTwoCircles.circleRadius 0 = 1 := by
    show coneRadius 0 ^ 2 = 1
    norm_num [coneRadius]
  rw [h1] at heq
  have hr1 : r ≤ 1 := le_one_of_sphere_eq hr ((Set.image_id _).symm.trans heq)
  have hpos : (0 : ℝ) < √255 / 4 := by positivity
  have h255 : (√255 : ℝ) ^ 2 = 255 := Real.sq_sqrt (by norm_num)
  have key : ∀ z : ℂ, (horosphericalCoordinates z (Real.log (√255 / 4))).1 2 = √255 / 4 :=
    fun z => by simp [horosphericalCoordinates, Real.exp_log hpos]
  dsimp only at hq
  rw [key, show (√255 / 4 : ℝ) ^ 2 = 255 / 16 by rw [div_pow, h255]; norm_num] at hq
  nlinarith [sq_nonneg
      ((horosphericalCoordinates (φ (halfPoint 0)) (Real.log (√255 / 4))).1 0 - c'.re),
    sq_nonneg ((horosphericalCoordinates (φ (halfPoint 0)) (Real.log (√255 / 4))).1 1 - c'.im)]

/-- The two circles of `conePlaneTwoCircles` are distinct, and their planes differ at a point over
`1/2`, inside both discs, at height `√255/4`: it lies on the hemisphere over the outer circle and
above the hemisphere over the inner one (no field of the structure relates two circles).
Catalogue: qt-con-hyperbolic-3-manifold-associated-to-a-pattern-of-circles. -/
theorem conePlaneTwoCircles_separation :
    conePlaneTwoCircles.circle 0 ≠ conePlaneTwoCircles.circle 1 ∧
      (halfPoint 0, Real.log (√255 / 4)) ∈ conePlaneTwoCircles.plane 1 ∧
      (halfPoint 0, Real.log (√255 / 4)) ∉ conePlaneTwoCircles.plane 0 :=
  ⟨conePlaneTwoCircles_circle_ne, halfPoint_zero_mem_plane_one, halfPoint_zero_not_mem_plane_zero⟩

end UpperHalfSpace.Sanity

namespace CirclePacking.Sanity

open CirclePacking

/-- The centres of a circle packing are distinct, so the vertex map of the canonical embedding of
the nerve is injective: two circles about one centre would share it as an interior point.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem center_injective {X ι : Type*} [MetricSpace X] (P : CirclePacking X ι) :
    Function.Injective P.center := by
  intro i j h
  by_contra hij
  refine Set.disjoint_left.1 (P.pairwise_disjoint hij) (Metric.mem_ball_self (P.radius_pos i)) ?_
  rw [h]
  exact Metric.mem_ball_self (P.radius_pos j)

/-- For a packing in a real normed space, two circles are adjacent in the nerve exactly when they
are distinct and their centres are at distance the sum of their radii (disjoint open discs keep
the centres at least that far apart, and a common point brings them no farther).
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem nerve_adj_iff {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CirclePacking E ι) (i j : ι) :
    P.nerve.Adj i j ↔ i ≠ j ∧ dist (P.center i) (P.center j) = P.radius i + P.radius j := by
  have key : ∀ a b : ι, a ≠ b → ((Metric.sphere (P.center a) (P.radius a) ∩
      Metric.sphere (P.center b) (P.radius b)).Nonempty ↔
      dist (P.center a) (P.center b) = P.radius a + P.radius b) := by
    intro a b hab
    have hge : P.radius a + P.radius b ≤ dist (P.center a) (P.center b) :=
      (disjoint_ball_ball_iff (P.radius_pos a) (P.radius_pos b)).1 (P.pairwise_disjoint hab)
    constructor
    · rintro ⟨z, hza, hzb⟩
      rw [Metric.mem_sphere] at hza hzb
      rw [dist_comm] at hza
      linarith [dist_triangle (P.center a) z (P.center b)]
    · intro h
      obtain ⟨z, hz1, hz2⟩ := exists_dist_le_le (P.radius_pos a).le (P.radius_pos b).le
        (x := P.center a) (z := P.center b) (by rw [h, add_comm])
      have htri := dist_triangle (P.center a) z (P.center b)
      refine ⟨z, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_comm]
        linarith
      · rw [Metric.mem_sphere]
        linarith
  rw [nerve, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, (key i j hij).1 h⟩
    · refine ⟨hij, ?_⟩
      rw [dist_comm, add_comm]
      exact (key j i (Ne.symm hij)).1 h
  · rintro ⟨hij, h⟩
    exact ⟨hij, Or.inl ((key i j hij).2 h)⟩

/-- In a strictly convex real normed space (the plane), a common point of two adjacent circles of
a packing, their point of tangency, lies on the segment between their centres: the edge of the
canonical embedding passes through it.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem mem_segment_of_mem_sphere {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (P : CirclePacking E ι) {i j : ι} (hij : P.nerve.Adj i j) {z : E}
    (hi : z ∈ Metric.sphere (P.center i) (P.radius i))
    (hj : z ∈ Metric.sphere (P.center j) (P.radius j)) :
    z ∈ segment ℝ (P.center i) (P.center j) := by
  rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, ((nerve_adj_iff P i j).1 hij).2]
  rw [Metric.mem_sphere] at hi hj
  rw [dist_comm, hi, hj]

/-- For a packing in a real normed space, no centre of a third circle lies on the segment between
the centres of two adjacent circles: a point of that segment is within the closed disc of one of
its two ends, and every other centre is outside both closed discs.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem center_not_mem_segment {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CirclePacking E ι) {i j k : ι} (hij : P.nerve.Adj i j) (hki : k ≠ i) (hkj : k ≠ j) :
    P.center k ∉ segment ℝ (P.center i) (P.center j) := by
  intro hk
  have hs := dist_add_dist_of_mem_segment hk
  rw [((nerve_adj_iff P i j).1 hij).2] at hs
  have h1 := (disjoint_ball_ball_iff (P.radius_pos i) (P.radius_pos k)).1
    (P.pairwise_disjoint hki.symm)
  have h2 := (disjoint_ball_ball_iff (P.radius_pos k) (P.radius_pos j)).1
    (P.pairwise_disjoint hkj)
  linarith [P.radius_pos k]

/-- Two distinct neighbours `j`, `l` of a circle `i` of a packing in a real normed space do not
lie on one ray from the centre of `i`: their centres would be at distance `|rⱼ - rₗ|`, less than
the sum of their radii. -/
theorem false_of_smul_sub_center_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CirclePacking E ι) {i j l : ι} (hj : P.nerve.Adj i j) (hl : P.nerve.Adj i l)
    (hjl : j ≠ l) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s • (P.center j - P.center i) = t • (P.center l - P.center i)) : False := by
  have hri := P.radius_pos i
  have hrj := P.radius_pos j
  have hrl := P.radius_pos l
  have dj : ‖P.center j - P.center i‖ = P.radius i + P.radius j := by
    rw [← dist_eq_norm, dist_comm]
    exact ((nerve_adj_iff P i j).1 hj).2
  have dl : ‖P.center l - P.center i‖ = P.radius i + P.radius l := by
    rw [← dist_eq_norm, dist_comm]
    exact ((nerve_adj_iff P i l).1 hl).2
  have hB : P.center l - P.center i = (s / t) • (P.center j - P.center i) := by
    rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hn : s / t * (P.radius i + P.radius j) = P.radius i + P.radius l := by
    rw [← dl, hB, norm_smul, Real.norm_of_nonneg (div_pos hs ht).le, dj]
  have hd : P.center j - P.center l = (1 - s / t) • (P.center j - P.center i) := by
    rw [sub_smul, one_smul, ← hB]
    abel
  have e : (1 - s / t) * (P.radius i + P.radius j) = P.radius j - P.radius l := by
    rw [sub_mul, one_mul, hn]
    ring
  have hge := (disjoint_ball_ball_iff (P.radius_pos j) (P.radius_pos l)).1
    (P.pairwise_disjoint hjl)
  rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, dj, ← abs_of_pos (add_pos hri hrj),
    ← abs_mul, e] at hge
  rcases abs_cases (P.radius j - P.radius l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith

/-- Two segments from the centre of a circle `a` of a packing in a real normed space to the
centres of two distinct neighbours meet only at the centre of `a`. -/
theorem false_of_mem_segment_of_mem_segment {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : CirclePacking E ι) {a b d : ι} (hab : P.nerve.Adj a b)
    (had : P.nerve.Adj a d) (hbd : b ≠ d) {x : E}
    (h1 : x ∈ segment ℝ (P.center a) (P.center b)) (h2 : x ∈ segment ℝ (P.center a) (P.center d))
    (hx : x ≠ P.center a) : False := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨s, ⟨hs0, -⟩, hs⟩ := h1
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := h2
  dsimp only at hs ht
  have hs' : 0 < s := by
    refine lt_of_le_of_ne hs0 fun h => hx ?_
    rw [← hs, ← h, zero_smul, add_zero]
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => hx ?_
    rw [← ht, ← h, zero_smul, add_zero]
  refine false_of_smul_sub_center_eq P hab had hbd hs' ht' ?_
  have e1 : s • (P.center b - P.center a) = x - P.center a := by
    rw [← hs]
    abel
  have e2 : t • (P.center d - P.center a) = x - P.center a := by
    rw [← ht]
    abel
  rw [e1, e2]

/-- In a strictly convex real normed space, no point lies on three circles of a packing. -/
theorem false_of_mem_sphere_three {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (P : CirclePacking E ι) {a b d : ι} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) {x : E} (ha : x ∈ Metric.sphere (P.center a) (P.radius a))
    (hb : x ∈ Metric.sphere (P.center b) (P.radius b))
    (hd : x ∈ Metric.sphere (P.center d) (P.radius d)) : False := by
  have adj_ab : P.nerve.Adj a b := by
    rw [nerve, SimpleGraph.fromRel_adj]
    exact ⟨hab, Or.inl ⟨x, ha, hb⟩⟩
  have adj_ad : P.nerve.Adj a d := by
    rw [nerve, SimpleGraph.fromRel_adj]
    exact ⟨had, Or.inl ⟨x, ha, hd⟩⟩
  have hx : x ≠ P.center a := by
    rintro rfl
    rw [Metric.mem_sphere, dist_self] at ha
    exact (P.radius_pos a).ne ha
  exact false_of_mem_segment_of_mem_segment P adj_ab adj_ad hbd
    (mem_segment_of_mem_sphere P adj_ab ha hb) (mem_segment_of_mem_sphere P adj_ad ha hd) hx

/-- A common point of the segments of two distinct edges `(a, b)`, `(c, d)` of the nerve of a
packing in a strictly convex real normed space, within the closed discs of `a` and of `c`, is the
centre of `a`, and `a = c`. -/
theorem eq_center_of_mem_segment_near {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (P : CirclePacking E ι) {a b c d : ι} (hab : P.nerve.Adj a b)
    (hcd : P.nerve.Adj c d) {x : E} (hx1 : x ∈ segment ℝ (P.center a) (P.center b))
    (hx2 : x ∈ segment ℝ (P.center c) (P.center d)) (ha : dist (P.center a) x ≤ P.radius a)
    (hc : dist (P.center c) x ≤ P.radius c) (hne : ¬ (a = c ∧ b = d))
    (hne' : ¬ (a = d ∧ b = c)) : a = c ∧ x = P.center a := by
  by_cases hac : a = c
  · refine ⟨hac, ?_⟩
    by_contra hx
    have hbd : b ≠ d := fun h => hne ⟨hac, h⟩
    rw [← hac] at hx2 hcd
    exact false_of_mem_segment_of_mem_segment P hab hcd hbd hx1 hx2 hx
  · exfalso
    have hge := (disjoint_ball_ball_iff (P.radius_pos a) (P.radius_pos c)).1
      (P.pairwise_disjoint hac)
    have htri := dist_triangle_right (P.center a) (P.center c) x
    have ea : dist (P.center a) x = P.radius a := by linarith
    have ec : dist (P.center c) x = P.radius c := by linarith
    have hsa : x ∈ Metric.sphere (P.center a) (P.radius a) := by
      rw [Metric.mem_sphere, dist_comm]
      exact ea
    have hsc : x ∈ Metric.sphere (P.center c) (P.radius c) := by
      rw [Metric.mem_sphere, dist_comm]
      exact ec
    have hs1 := dist_add_dist_of_mem_segment hx1
    rw [((nerve_adj_iff P a b).1 hab).2, ea] at hs1
    have hsb : x ∈ Metric.sphere (P.center b) (P.radius b) := by
      rw [Metric.mem_sphere]
      linarith
    have hs2 := dist_add_dist_of_mem_segment hx2
    rw [((nerve_adj_iff P c d).1 hcd).2, ec] at hs2
    have hsd : x ∈ Metric.sphere (P.center d) (P.radius d) := by
      rw [Metric.mem_sphere]
      linarith
    have hab' : a ≠ b := ((nerve_adj_iff P a b).1 hab).1
    by_cases hbc : b = c
    · have hda : a ≠ d := fun h => hne' ⟨h, hbc⟩
      have hbd : b ≠ d := hbc ▸ ((nerve_adj_iff P c d).1 hcd).1
      exact false_of_mem_sphere_three P hab' hda hbd hsa hsb hsd
    · exact false_of_mem_sphere_three P hab' hac hbc hsa hsb hsc

/-- In a strictly convex real normed space (the plane), the segments of two distinct edges of the
nerve of a packing meet only in a common end: a common point is the centre of a circle at an end
of both edges. With `center_not_mem_segment`, the realised nerve is an embedded graph.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem eq_center_of_mem_segment_inter {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (P : CirclePacking E ι) {i j k l : ι} (hij : P.nerve.Adj i j)
    (hkl : P.nerve.Adj k l) (hne : ¬ (i = k ∧ j = l)) (hne' : ¬ (i = l ∧ j = k)) {x : E}
    (hx1 : x ∈ segment ℝ (P.center i) (P.center j))
    (hx2 : x ∈ segment ℝ (P.center k) (P.center l)) :
    ∃ m, (m = i ∨ m = j) ∧ (m = k ∨ m = l) ∧ x = P.center m := by
  have near : ∀ {a b : ι}, P.nerve.Adj a b → x ∈ segment ℝ (P.center a) (P.center b) →
      dist (P.center a) x ≤ P.radius a ∨ dist (P.center b) x ≤ P.radius b := by
    intro a b hab hx
    have hs := dist_add_dist_of_mem_segment hx
    rw [((nerve_adj_iff P a b).1 hab).2, dist_comm x] at hs
    by_contra h
    rw [not_or, not_le, not_le] at h
    linarith [h.1, h.2]
  have hx1' : x ∈ segment ℝ (P.center j) (P.center i) := by rwa [segment_symm]
  have hx2' : x ∈ segment ℝ (P.center l) (P.center k) := by rwa [segment_symm]
  rcases near hij hx1 with hi | hj <;> rcases near hkl hx2 with hk | hl
  · obtain ⟨hik, h⟩ := eq_center_of_mem_segment_near P hij hkl hx1 hx2 hi hk hne hne'
    exact ⟨i, Or.inl rfl, Or.inl hik, h⟩
  · obtain ⟨hil, h⟩ := eq_center_of_mem_segment_near P hij hkl.symm hx1 hx2' hi hl hne' hne
    exact ⟨i, Or.inl rfl, Or.inr hil, h⟩
  · obtain ⟨hjk, h⟩ := eq_center_of_mem_segment_near P hij.symm hkl hx1' hx2 hj hk
      (fun h => hne' ⟨h.2, h.1⟩) (fun h => hne ⟨h.2, h.1⟩)
    exact ⟨j, Or.inr rfl, Or.inl hjk, h⟩
  · obtain ⟨hjl, h⟩ := eq_center_of_mem_segment_near P hij.symm hkl.symm hx1' hx2' hj hl
      (fun h => hne ⟨h.2, h.1⟩) (fun h => hne' ⟨h.2, h.1⟩)
    exact ⟨j, Or.inr rfl, Or.inr hjl, h⟩

/-- The point of tangency `(21 + 20i)/29` of the unit circle about `0` and the inner Soddy circle
lies on the realised nerve of the tetrahedral packing, on the edge between their centres.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem soddy_tangent₀₃_mem_nerveRealization :
    (⟨21 / 29, 20 / 29⟩ : ℂ) ∈ soddy.nerveRealization := by
  simp only [nerveRealization, Set.mem_union, Set.mem_iUnion]
  exact Or.inr ⟨0, 3, soddy_nerve_adj 0 3 (by decide), mem_segment_of_mem_sphere soddy
    (soddy_nerve_adj 0 3 (by decide)) soddy_tangent₀₃.1 soddy_tangent₀₃.2⟩

/-- The centre `(21 + 20i)/23` of the inner Soddy circle does not lie on the edge between the
circles of indices `0` and `1` of the tetrahedral packing.
Catalogue: qt-def-nerve-of-a-circle-packing. -/
theorem soddy_center_three_not_mem_segment :
    soddy.center 3 ∉ segment ℝ (soddy.center 0) (soddy.center 1) :=
  center_not_mem_segment soddy (soddy_nerve_adj 0 1 (by decide)) (by decide) (by decide)

end CirclePacking.Sanity
