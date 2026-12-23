import Canon.Geometry.Hyperbolic.ConeManifold

noncomputable section

open scoped MatrixGroups NNReal Real
open MeasureTheory Complex

namespace ConeManifoldSanity

/-- The lifted holonomy with generalized Dehn surgery invariant `(4, 2)`:
`H̃(a) = 1 + i`, `H̃(b) = -2 + (π - 2) i`, so `4 H̃(a) + 2 H̃(b) = 2πi`. -/
def dehnHolonomy : (Fin 2 → ℤ) →+ ℂ where
  toFun v := (v 0 : ℂ) * (1 + I) + (v 1 : ℂ) * (-2 + (π - 2) * I)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, Int.cast_add]; ring

/-- A lifted holonomy whose kernel generator `a` rotates by `-2π`:
`H̃(a) = -2πi`, `H̃(b) = 3 + i`. -/
def smoothHolonomy : (Fin 2 → ℤ) →+ ℂ where
  toFun v := (v 0 : ℂ) * (-2 * π * I) + (v 1 : ℂ) * (3 + I)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, Int.cast_add]; ring

/-- The 7-vertex (Möbius) triangulation of the torus, fourteen faces indexed by `Fin 2 × Fin 7`:
`(0, i) ↦ (i, i+1, i+3)` and `(1, i) ↦ (i, i+2, i+3)`. -/
def torusTriangulation (f : Fin 2 × Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if f.1 = 0 then (f.2, f.2 + 1, f.2 + 3) else (f.2, f.2 + 2, f.2 + 3)

/-- The 7-vertex torus has fourteen faces. -/
lemma torus_card : Fintype.card (Fin 2 × Fin 7) = 14 := by simp

/-- Every vertex of the 7-vertex torus is a corner of exactly six faces (counted with corners). -/
lemma torus_corners (v : Fin 7) : (∑ f, ((if (torusTriangulation f).1 = v then 1 else 0) +
    (if (torusTriangulation f).2.1 = v then 1 else 0) +
    (if (torusTriangulation f).2.2 = v then 1 else 0) : ℕ)) = 6 := by
  revert v; decide

/-- Three mutually tangent Euclidean circles of equal radius `c > 0` form an equilateral triangle of
centres: each angle is `π/3`. -/
lemma triangleAngle_equilateral {c : ℝ} (hc : 0 < c) :
    CirclePacking.triangleAngle 0 0 0 0 c c c = π / 3 := by
  have hd : CirclePacking.centerDist 0 0 c c = 2 * c := by
    change √(c ^ 2 + c ^ 2 + 2 * c * c * Real.cos 0) = 2 * c
    rw [Real.cos_zero, show c ^ 2 + c ^ 2 + 2 * c * c * 1 = (2 * c) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  change Real.arccos ((CirclePacking.centerDist 0 0 c c ^ 2 + CirclePacking.centerDist 0 0 c c ^ 2 -
    CirclePacking.centerDist 0 0 c c ^ 2) /
    (2 * CirclePacking.centerDist 0 0 c c * CirclePacking.centerDist 0 0 c c)) = π / 3
  rw [hd, show ((2 * c) ^ 2 + (2 * c) ^ 2 - (2 * c) ^ 2) / (2 * (2 * c) * (2 * c)) = 1 / 2 by
    field_simp; ring, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Two vertices with one face for each of the eight ordered triples: `χ = 2 - 8 / 2 = -2`,
hyperbolic. -/
def hyp2 : Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2 × Fin 2 := id

/-- The one-vertex torus of §13.7: one vertex, two faces with corners `(v, v, v)`, three edges. -/
def oneVertexTorus : Fin 2 → Fin 1 × Fin 1 × Fin 1 := fun _ => (0, 0, 0)

/-- The radius at which three tangent hyperbolic circles meet at angles `π/6`. -/
def hypRadius : ℝ := Real.arcosh (3 + 2 * √3) / 2

/-- Three mutually tangent hyperbolic circles of radius `hypRadius` form a triangle of centres with
sides `arcosh (3 + 2√3)`: each angle is `π/6`. -/
lemma triangleAngle_hyp :
    CirclePacking.triangleAngle (-1) 0 0 0 hypRadius hypRadius hypRadius = π / 6 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hC1 : (1 : ℝ) ≤ 3 + 2 * √3 := by linarith
  have hℓ : CirclePacking.centerDist (-1) 0 hypRadius hypRadius = Real.arcosh (3 + 2 * √3) := by
    show Real.arcosh (Real.cosh hypRadius * Real.cosh hypRadius +
      Real.sinh hypRadius * Real.sinh hypRadius * Real.cos 0) = _
    rw [Real.cos_zero, mul_one, ← Real.cosh_add, hypRadius, add_halves, Real.cosh_arcosh hC1]
  show Real.arccos ((Real.cosh (CirclePacking.centerDist (-1) 0 hypRadius hypRadius) *
      Real.cosh (CirclePacking.centerDist (-1) 0 hypRadius hypRadius) -
      Real.cosh (CirclePacking.centerDist (-1) 0 hypRadius hypRadius)) /
      (Real.sinh (CirclePacking.centerDist (-1) 0 hypRadius hypRadius) *
      Real.sinh (CirclePacking.centerDist (-1) 0 hypRadius hypRadius))) = π / 6
  have hsinh : Real.sinh (Real.arcosh (3 + 2 * √3)) * Real.sinh (Real.arcosh (3 + 2 * √3)) =
      (3 + 2 * √3) ^ 2 - 1 := by
    rw [Real.sinh_arcosh hC1, ← sq, Real.sq_sqrt (by nlinarith)]
  rw [hℓ, Real.cosh_arcosh hC1, hsinh]
  have hq : ((3 + 2 * √3) * (3 + 2 * √3) - (3 + 2 * √3)) / ((3 + 2 * √3) ^ 2 - 1) =
      √3 / 2 := by
    rw [div_eq_iff (by nlinarith)]
    linear_combination (-(2 * √3 + 2)) * hs
  rw [hq, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

end ConeManifoldSanity

open ConeManifoldSanity

/-- Two polar points at angular distance at least `π` are joined through the apex:
`d((r, a), (s, 0)) = r + s`.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.dist_eq_add_of_pi_le {θ : ℝ} (r s : ℝ≥0) (a : AddCircle θ) (ha : π ≤ ‖a‖) :
    HyperbolicCone.dist θ (Quot.mk (HyperbolicCone.Rel θ) (r, a))
      (Quot.mk (HyperbolicCone.Rel θ) (s, 0)) = r + s := by
  change Real.arcosh (Real.cosh r * Real.cosh s -
    Real.sinh r * Real.sinh s * Real.cos (min ‖a - 0‖ π)) = r + s
  have h : Real.cosh r * Real.cosh s - Real.sinh r * Real.sinh s * -1 =
      Real.cosh ((r : ℝ) + s) := by
    rw [Real.cosh_add]; ring
  rw [sub_zero, min_eq_right ha, Real.cos_pi, h, Real.arcosh_cosh (by positivity)]

/-- The apex of `C_θ` is one point: radius-zero points of every direction coincide.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.apex_eq (θ : ℝ) (a b : AddCircle θ) :
    (Quot.mk (HyperbolicCone.Rel θ) ((0 : ℝ≥0), a) : HyperbolicCone θ) =
      Quot.mk (HyperbolicCone.Rel θ) ((0 : ℝ≥0), b) :=
  Quot.sound ⟨rfl, rfl⟩

/-- `C_{2π}` is `H²`: opposite points at radius `r` are at distance `2r`.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.dist_opposite_twoPi (r : ℝ≥0) :
    HyperbolicCone.dist (2 * π)
      (Quot.mk (HyperbolicCone.Rel (2 * π)) (r, ((π : ℝ) : AddCircle (2 * π))))
      (Quot.mk (HyperbolicCone.Rel (2 * π)) (r, 0)) = 2 * r := by
  have h : ‖((π : ℝ) : AddCircle (2 * π))‖ = |π| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * π) (by positivity)).2
      (by rw [abs_of_pos Real.pi_pos, abs_of_pos (by positivity)]; linarith)
  rw [abs_of_pos Real.pi_pos] at h
  rw [HyperbolicCone.dist_eq_add_of_pi_le r r _ h.ge, two_mul]

/-- In `C_{3π}` (cone angle `> 2π`) the points at radius `1` and angular distance `3π/2` are joined
through the apex: their distance is `2`.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.dist_threePi :
    HyperbolicCone.dist (3 * π)
      (Quot.mk (HyperbolicCone.Rel (3 * π)) (1, ((3 * π / 2 : ℝ) : AddCircle (3 * π))))
      (Quot.mk (HyperbolicCone.Rel (3 * π)) (1, 0)) = 2 := by
  have h : ‖((3 * π / 2 : ℝ) : AddCircle (3 * π))‖ = |3 * π / 2| :=
    (AddCircle.norm_coe_eq_abs_iff (3 * π) (by positivity)).2
      (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)])
  rw [abs_of_pos (by positivity)] at h
  rw [HyperbolicCone.dist_eq_add_of_pi_le 1 1 _ (by rw [h]; linarith [Real.pi_pos])]
  norm_num

/-- The distance of a point of `C_θ` to itself is `0` (the law-of-cosines branch, `δ = 0`).
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.dist_self (θ : ℝ) (x : HyperbolicCone θ) :
    HyperbolicCone.dist θ x x = 0 := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  have h : Real.cosh (p.1 : ℝ) * Real.cosh p.1 - Real.sinh p.1 * Real.sinh p.1 = 1 := by
    rw [← Real.cosh_sq_sub_sinh_sq (p.1 : ℝ)]; ring
  simp only [HyperbolicCone.dist, Quot.lift₂_mk, sub_self, norm_zero, min_eq_left Real.pi_pos.le,
    Real.cos_zero, mul_one, h, Real.arcosh_zero]

/-- The apex of `C_θ` is at distance `r` from the polar point `(r, b)`, whatever the direction.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem HyperbolicCone.dist_apex (θ : ℝ) (a b : AddCircle θ) (r : ℝ≥0) :
    HyperbolicCone.dist θ (Quot.mk (HyperbolicCone.Rel θ) (0, a))
      (Quot.mk (HyperbolicCone.Rel θ) (r, b)) = r := by
  simp only [HyperbolicCone.dist, Quot.lift₂_mk, NNReal.coe_zero, Real.cosh_zero, Real.sinh_zero,
    one_mul, zero_mul, sub_zero]
  exact Real.arcosh_cosh r.2

/-- Thurston §4.5: for the Dehn surgery invariant `(4, 2) = 2 (2, 1)` the cone angle is
`2π · 2 / 4 = π`, the rotation of `2a + b`, whatever the argument of `H̃(a)`.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem UpperHalfSpace.coneAngle_dehnHolonomy : UpperHalfSpace.coneAngle dehnHolonomy = π := by
  apply IsLeast.csInf_eq
  refine ⟨⟨Real.pi_pos, ![2, 1], ?_⟩, ?_⟩
  · simp [dehnHolonomy]; ring
  · rintro t ⟨ht, v, hv⟩
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp [dehnHolonomy] at hre him
    have htv : t = (v 1 : ℝ) * π := by linarith
    have h1 : (0 : ℝ) < v 1 := by
      by_contra h
      nlinarith [Real.pi_pos, not_lt.mp h]
    have h2 : (1 : ℝ) ≤ v 1 := by exact_mod_cast (show (1 : ℤ) ≤ v 1 by exact_mod_cast h1)
    nlinarith [Real.pi_pos]

/-- The non-singular case: a kernel generator rotating by `-2π` gives cone angle `2π`.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem UpperHalfSpace.coneAngle_smoothHolonomy :
    UpperHalfSpace.coneAngle smoothHolonomy = 2 * π := by
  apply IsLeast.csInf_eq
  refine ⟨⟨by positivity, ![-1, 0], ?_⟩, ?_⟩
  · simp [smoothHolonomy]
  · rintro t ⟨ht, v, hv⟩
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp [smoothHolonomy] at hre him
    have hv1 : (v 1 : ℝ) = 0 := by exact_mod_cast hre
    have htv : t = -2 * π * (v 0 : ℝ) := by rw [hv1] at him; linarith
    have h1 : (v 0 : ℝ) < 0 := by
      by_contra h
      nlinarith [Real.pi_pos, not_lt.mp h]
    have h2 : (v 0 : ℝ) ≤ -1 := by
      have h : v 0 < 0 := by exact_mod_cast h1
      exact_mod_cast (show v 0 ≤ -1 by omega)
    nlinarith [Real.pi_pos]

/-- Outside Case 2 (no nonzero pure rotation) the cone angle is `sInf ∅ = 0`: the zero holonomy.
Catalogue: qt-con-cone-angle-of-a-hyperbolic-cone-manifold. -/
theorem UpperHalfSpace.coneAngle_zero (Λ : Type*) [AddCommGroup Λ] :
    UpperHalfSpace.coneAngle (0 : Λ →+ ℂ) = 0 := by
  unfold UpperHalfSpace.coneAngle
  convert Real.sInf_empty
  ext t
  simp only [Set.mem_ofPred_eq, AddMonoidHom.zero_apply, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ht ⟨_, h⟩
  have := congrArg Complex.im h
  simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at this
  linarith

/-- A smooth point (cone angle `2π`) carries no curvature.
Catalogue: qt-def-cone-angle-curvature-angle-defect. -/
theorem ConeSurface.curvatureMeasure_insert_smooth {S ι : Type*} [MeasurableSpace S] [DecidableEq S]
    [Fintype ι]
    (area : Measure S) (K : S → ℝ) (seam : ι → Measure S) (k₁ k₂ : ι → S → ℝ) (cone : Finset S)
    (angle : S → ℝ) (v : S) (hv : v ∉ cone) (h2π : angle v = 2 * π) :
    ConeSurface.curvatureMeasure area K seam k₁ k₂ (insert v cone) angle =
      ConeSurface.curvatureMeasure area K seam k₁ k₂ cone angle := by
  simp only [ConeSurface.curvatureMeasure, Finset.sum_insert hv, h2π, ConeSurface.angleDefect,
    sub_self, zero_smul, zero_add]

/-- Gauss–Bonnet for the flat regular tetrahedron: four cone points of angle `π`, total curvature
`4π = 2π χ(S²)`.
Catalogue: qt-def-cone-angle-curvature-angle-defect. -/
theorem ConeSurface.curvatureMeasure_flatTetrahedron :
    ConeSurface.curvatureMeasure (0 : Measure (Fin 4)) 0 (Empty.elim : Empty → Measure (Fin 4))
      (fun _ _ => 0) (fun _ _ => 0) Finset.univ (fun _ => π) Set.univ = 4 * π := by
  simp [ConeSurface.curvatureMeasure, ConeSurface.angleDefect, withDensityᵥ_zero,
    measureReal_def]
  ring_nf

/-- Gauss–Bonnet for the double of a hyperbolic triangle of angles `a, b, c`: area
`2(π - a - b - c)` at curvature `-1` and cone angles `2a, 2b, 2c`, total `4π`.
Catalogue: qt-def-cone-angle-curvature-angle-defect. -/
theorem ConeSurface.curvatureMeasure_doubledTriangle {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (μ : Measure S) [IsFiniteMeasure μ] (a b c : ℝ) (hμ : μ.real Set.univ = 2 * (π - a - b - c))
    (p q r : S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (angle : S → ℝ)
    (hp : angle p = 2 * a) (hq : angle q = 2 * b) (hr : angle r = 2 * c) :
    ConeSurface.curvatureMeasure μ (fun _ => -1) (Empty.elim : Empty → Measure S)
      (fun _ _ => 0) (fun _ _ => 0) {p, q, r} angle Set.univ = 4 * π := by
  simp only [ConeSurface.curvatureMeasure, _root_.add_apply,
    withDensityᵥ_apply (integrable_const (-1 : ℝ)) MeasurableSet.univ, setIntegral_const]
  rw [hμ]
  simp [Finset.sum_insert, hpq, hpr, hqr, hp, hq, hr, ConeSurface.angleDefect, measureReal_def]
  ring

/-- Gauss–Bonnet for the double of a flat disc of radius `ρ`: one seam of length `2πρ` with
geodesic curvatures `1/ρ` and `-1/ρ` for one coorientation, total `4π`.
Catalogue: qt-def-cone-angle-curvature-angle-defect. -/
theorem ConeSurface.curvatureMeasure_doubledDisc {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsFiniteMeasure ν] (ρ : ℝ) (hρ : 0 < ρ) (hν : ν.real Set.univ = 2 * π * ρ) :
    ConeSurface.curvatureMeasure (0 : Measure S) 0 (fun _ : Unit => ν) (fun _ _ => 1 / ρ)
      (fun _ _ => -(1 / ρ)) ∅ (fun _ => 0) Set.univ = 4 * π := by
  have hk : ((fun _ => 1 / ρ) - fun _ => -(1 / ρ) : S → ℝ) = fun _ => 2 / ρ := by
    funext x; simp only [Pi.sub_apply]; ring
  simp only [ConeSurface.curvatureMeasure, hk, withDensityᵥ_zero, Finset.sum_empty, add_zero,
    zero_add, Finset.univ_unique, Finset.sum_singleton,
    withDensityᵥ_apply (integrable_const (2 / ρ)) MeasurableSet.univ, setIntegral_const, hν]
  have h : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  try simp only [smul_eq_mul, div_eq_mul_inv]
  linear_combination (4 * π) * h

/-- The 7-vertex torus has Euler characteristic `7 - 21 + 14 = 0`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.triangulationEulerChar_torus :
    CirclePacking.triangulationEulerChar (Fin 7) (Fin 2 × Fin 7) = 0 := by
  rw [CirclePacking.triangulationEulerChar, torus_card, Fintype.card_fin]; norm_num

/-- With no faces every vertex is a cone point of angle `0`: curvature `2π`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.discreteCurvature_empty {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [IsEmpty F] (t : F → V × V × V) (Θ : F → Fin 3 → ℝ) (R : V → ℝ) (v : V) :
    CirclePacking.discreteCurvature t Θ R v = 2 * π := by
  simp [CirclePacking.discreteCurvature, CirclePacking.faceAngleSum, ConeSurface.angleDefect]

/-- The flat torus: on the 7-vertex torus with tangent circles of equal radius every triangle is
equilateral, every vertex has six corners of angle `π/3`, and the curvature vanishes.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.discreteCurvature_torus {c : ℝ} (hc : 0 < c) :
    CirclePacking.discreteCurvature torusTriangulation (fun _ _ => 0) (fun _ => c) = 0 := by
  funext v
  rw [CirclePacking.discreteCurvature, CirclePacking.triangulationEulerChar_torus, sign_zero]
  simp only [CirclePacking.faceAngleSum, triangleAngle_equilateral hc]
  have key : ∀ t : Fin 7 × Fin 7 × Fin 7, ((if t.1 = v then π / 3 else 0) +
      (if t.2.1 = v then π / 3 else 0) + (if t.2.2 = v then π / 3 else 0)) =
      π / 3 * (((if t.1 = v then 1 else 0) + (if t.2.1 = v then 1 else 0) +
        (if t.2.2 = v then 1 else 0) : ℕ) : ℝ) := by
    intro t; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun f _ => key (torusTriangulation f), ← Finset.mul_sum,
    ← Nat.cast_sum, torus_corners v, ConeSurface.angleDefect, Pi.zero_apply]
  push_cast; ring

/-- The normalized domain of the torus contains the constant radii `1/7` (sum `1`) but not the
constant radii `1`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.normalizedDomain_torus :
    (fun _ => 1 / 7) ∈ CirclePacking.normalizedDomain torusTriangulation (fun _ _ => 0) ∧
      (fun _ => 1) ∉ CirclePacking.normalizedDomain torusTriangulation (fun _ _ => 0) := by
  simp only [CirclePacking.normalizedDomain, Set.mem_ofPred_eq,
    CirclePacking.triangulationEulerChar_torus, lt_irrefl, false_imp_iff, and_true, forall_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The Gauss–Bonnet locus contains a nonzero vector of total `0`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.mem_curvatureLocus : ![1, -1] ∈ CirclePacking.curvatureLocus (Fin 2) := by
  simp [CirclePacking.curvatureLocus, Fin.sum_univ_two]

/-- The Gauss–Bonnet locus excludes the constant vector `1` on two vertices (total `2`).
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.notMem_curvatureLocus :
    (fun _ : Fin 2 => (1 : ℝ)) ∉ CirclePacking.curvatureLocus (Fin 2) := by
  simp only [CirclePacking.curvatureLocus, Set.mem_ofPred_eq, Fin.sum_univ_two]
  norm_num

/-- Two vertices with eight faces: Euler characteristic `2 - 8 / 2 = -2` (real division).
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.triangulationEulerChar_hyp2 :
    CirclePacking.triangulationEulerChar (Fin 2) (Fin 2 × Fin 2 × Fin 2) = -2 := by
  simp [CirclePacking.triangulationEulerChar]
  norm_num

/-- The hyperbolic branch of `Δ`: on `hyp2` (`χ = -2`) with `Θ = 0` and constant radius
`arcosh (3 + 2√3) / 2` every angle is `π/6`, the area is `8π - 4π = 4π = 2π|χ|`, so the radii lie
in `Δ`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.normalizedDomain_hyperbolic :
    (fun _ => hypRadius) ∈ CirclePacking.normalizedDomain hyp2 (fun _ _ => 0) := by
  have hr : 0 < hypRadius := by
    unfold hypRadius
    exact div_pos (Real.arcosh_pos (by nlinarith [Real.sqrt_nonneg 3])) two_pos
  simp only [CirclePacking.normalizedDomain, Set.mem_ofPred_eq,
    CirclePacking.triangulationEulerChar_hyp2]
  refine ⟨fun _ => hr, fun h => by norm_num at h, fun _ => ?_⟩
  simp [CirclePacking.faceAngleSum, hyp2, triangleAngle_hyp, Fin.sum_univ_two,
    Fintype.sum_prod_type]
  ring

/-- The hyperbolic branch of the discrete curvature: on `hyp2` with radius `arcosh (3 + 2√3) / 2`
each vertex has twelve corners of angle `π/6`, so the curvature vanishes.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.discreteCurvature_hyp2 :
    CirclePacking.discreteCurvature hyp2 (fun _ _ => 0) (fun _ => hypRadius) = 0 := by
  funext v
  rw [CirclePacking.discreteCurvature, CirclePacking.triangulationEulerChar_hyp2]
  simp [CirclePacking.faceAngleSum, hyp2, triangleAngle_hyp, Fin.sum_univ_two,
    Fintype.sum_prod_type, ConeSurface.angleDefect]
  fin_cases v <;> simp <;> ring

/-- The one-vertex torus (one vertex, two faces, three edges) has Euler characteristic
`1 - 3 + 2 = 1 - 2 / 2 = 0`.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.triangulationEulerChar_oneVertexTorus :
    CirclePacking.triangulationEulerChar (Fin 1) (Fin 2) = 0 := by
  rw [CirclePacking.triangulationEulerChar, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- The flat one-vertex torus: its two faces `(v, v, v)` with tangent circles of equal radius are
equilateral, so `v` carries six corners of angle `π/3` and the curvature vanishes.
Catalogue: qt-con-discrete-curvature-map-and-its-normalized-domain-for-the-pro. -/
theorem CirclePacking.discreteCurvature_oneVertexTorus {c : ℝ} (hc : 0 < c) :
    CirclePacking.discreteCurvature oneVertexTorus (fun _ _ => 0) (fun _ => c) = 0 := by
  funext v
  rw [CirclePacking.discreteCurvature, CirclePacking.triangulationEulerChar_oneVertexTorus,
    sign_zero]
  rw [Subsingleton.elim v 0]
  simp only [CirclePacking.faceAngleSum, oneVertexTorus, triangleAngle_equilateral hc,
    if_true, Fin.sum_univ_two, ConeSurface.angleDefect, Pi.zero_apply]
  ring
