/-
Tests for hyperbolic 3-space as a metric space.
-/
import Canon.Hyperbolic.Manifold.HyperbolicSpace
import Canon.Lemmas.Checks.ArcLength
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tests for hyperbolic 3-space

The tests say which points hyperbolic 3-space `ComparisonTheorems.H3` has, that its distance is the
geodesic distance of the first fundamental form `(dx² + dy² + dt²) / t²`, which curves are its
geodesics and which maps its isometries, that it is the hyperbolic space of dimension 3 of
`Hyperbolic.Space`, and that it is not a Euclidean space.
-/

namespace ComparisonTheorems.HyperbolicSpaceSanity

open ComplexConjugate Filter Hyperbolic Topology

/-- Distances and isometries in this file are those of the metric that belongs to `H3`. -/
noncomputable local instance (priority := high) metricSpace : MetricSpace H3 :=
  H3.str

/-- The topology in this file is that of the metric that belongs to `H3`. -/
noncomputable local instance (priority := high) topologicalSpace : TopologicalSpace H3 :=
  metricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-! ### Points and topology -/

/-- For each complex number `z` and each `t > 0` there is exactly one point `(z, t)`. -/
theorem existsUnique_point (z : ℂ) {t : ℝ} (ht : 0 < t) : ∃! p : H3, p.z = z ∧ p.t = t :=
  ⟨⟨(z, t), ht⟩, ⟨rfl, rfl⟩, fun _ h => Subtype.ext (Prod.ext h.1 h.2)⟩

/-- The height of each point is positive. -/
theorem t_pos (p : H3) : 0 < p.t :=
  p.2

/-- The metric defines the topology of an open subset of `ℂ × ℝ`. -/
theorem isOpenEmbedding_coordinates : IsOpenEmbedding fun p : H3 => (p.z, p.t) :=
  (isOpen_lt continuous_const continuous_snd).isOpenEmbedding_subtypeVal

/-- Hyperbolic 3-space is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace H3 :=
  inferInstanceAs (SimplyConnectedSpace UpperHalfSpace)

/-- The closed balls of hyperbolic 3-space are compact, so that it is a complete metric space. -/
theorem properSpace : ProperSpace H3 :=
  inferInstanceAs (ProperSpace UpperHalfSpace)

/-! ### The metric -/

/-- Near a point `p` the distance is that of the first fundamental form `(dx² + dy² + dt²) / t²`:
the quotient of the distance by the Euclidean distance tends to `1 / t`. -/
theorem tendsto_dist_div (p : H3) :
    Tendsto (fun q : H3 => dist p q / √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2))
      (𝓝[≠] p) (𝓝 (1 / p.t)) :=
  HalfSpaceAux.tendsto_rawDist_div p

/-- The distance of two points is the least length `∫ |γ'| / t` of a smooth curve `γ` that joins
them, for the first fundamental form `(dx² + dy² + dt²) / t²`. -/
theorem isLeast_length (p q : H3) :
    IsLeast {l : ℝ | ∃ γ : ℝ → H3, ContDiff ℝ 1 (fun s => (γ s).z) ∧
      ContDiff ℝ 1 (fun s => (γ s).t) ∧ γ 0 = p ∧ γ 1 = q ∧
      ∫ s in (0 : ℝ)..1, √(Complex.normSq (deriv (fun u => (γ u).z) s) +
        deriv (fun u => (γ u).t) s ^ 2) / (γ s).t = l} (dist p q) := by
  refine ⟨?_, fun l ⟨γ, h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨γ, h, hl⟩ := (Checks.ArcLength.isLeast_arcLength p q).1
    exact ⟨γ, h.contDiff_z, h.contDiff_t, h.zero, h.one, hl⟩
  · exact (Checks.ArcLength.isLeast_arcLength p q).2 ⟨γ, ⟨h1, h2, h3, h4⟩, h5⟩

/-- The hyperbolic cosine of the distance of `(z, t)` and `(w, s)` is
`1 + (|z - w|² + (t - s)²) / (2 t s)`. -/
theorem cosh_dist (p q : H3) :
    Real.cosh (dist p q) =
      1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) :=
  HalfSpaceAux.cosh_rawDist p.z q.z p.2 q.2

/-- The vertical lines are geodesics: `s ↦ (z, exp s)` keeps distances. -/
theorem isometry_vertical (z : ℂ) {γ : ℝ → H3} (hz : ∀ s, (γ s).z = z)
    (ht : ∀ s, (γ s).t = Real.exp s) : Isometry γ := by
  refine Isometry.of_dist_eq fun s u => ?_
  have h := HalfSpaceAux.rawDist_vertical z (Real.exp_pos s) (Real.exp_pos u)
  rw [Real.log_exp, Real.log_exp] at h
  refine Eq.trans ?_ h
  change HalfSpaceAux.rawDist (γ s).z (γ s).t (γ u).z (γ u).t = _
  rw [hz, hz, ht, ht]

/-- The geodesics of hyperbolic 3-space, the sets that a map from `ℝ` that keeps distances runs
through, are the vertical half-lines and the half-circles that meet the boundary plane `ℂ` at right
angles: for a centre `c`, a direction `u ≠ 0` and a radius `r ≠ 0` the points `(z, t)` with `z` on
the line through `c` in the direction `u` and `|z - c|² + t² = r²`. -/
theorem exists_isometry_range_eq_iff (L : Set H3) :
    (∃ γ : ℝ → H3, Isometry γ ∧ Set.range γ = L) ↔
      (∃ b : ℂ, L = {p | p.z = b}) ∨ ∃ (c u : ℂ) (r : ℝ), u ≠ 0 ∧ r ≠ 0 ∧
        L = {p | (∃ s : ℝ, p.z = c + s * u) ∧
          Complex.normSq (p.z - c) + p.t * p.t = r * r} := by
  refine Iff.trans ?_ (Geodesic.verticalLine_or_halfCircle_iff L).symm
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact Geodesic.exists_range_eq_image_axis_of_isometry hγ
  · rintro ⟨g, rfl⟩
    exact Geodesic.exists_isometry_range_eq g

/-- Pythagoras' theorem for curvature `-1`: the vertical line over `0` and the unit semicircle over
the real axis meet at right angles in `(0, 1)`, and the points at the distances `a` and `b` from
there on the two lines have a distance with hyperbolic cosine `cosh a cosh b`. -/
theorem cosh_dist_of_right_angle (a b : ℝ) {p q : H3} (hp : p.z = 0 ∧ p.t = Real.exp a)
    (hq : q.z = Real.tanh b ∧ q.t = 1 / Real.cosh b) :
    Real.cosh (dist p q) = Real.cosh a * Real.cosh b := by
  have hb := (Real.cosh_pos b).ne'
  rw [cosh_dist, hp.1, hp.2, hq.1, hq.2, zero_sub, Complex.normSq_neg, Complex.normSq_ofReal,
    Real.tanh_eq_sinh_div_cosh, Real.cosh_eq a, Real.exp_neg]
  field_simp
  linear_combination -Real.cosh_sq b

/-! ### Isometries -/

/-- The isometry group consists of the Möbius transformations of `SL(2, ℂ)`, extended to the upper
half-space, and their composites with the reflection `(z, t) ↦ (conj z, t)`. -/
theorem exists_eq_moebius (f : H3 ≃ᵢ H3) : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    f = moebius g ∨ ∀ p q : H3, q.z = conj p.z → q.t = p.t → f p = moebius g q := by
  obtain ⟨g, h | h⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact ⟨g, .inl h⟩
  · refine ⟨g, .inr fun p q hz ht => ?_⟩
    rw [h]
    exact congrArg (moebius g) (UpperHalfSpace.ext hz.symm ht.symm)

/-- Hyperbolic 3-space is the space `Hyperbolic.Space 3`, the upper half-space of `ℝ³`: the map
`(x + i y, t) ↦ (x, y, t)` keeps distances. -/
theorem exists_isometryEquiv_space :
    ∃ e : H3 ≃ᵢ Space 3, ∀ p, (e p).1 = !₂[p.z.re, p.z.im, p.t] :=
  ⟨upperHalfSpaceIsometryEquiv, fun _ => rfl⟩

/-- The vertical plane over the real axis is a hyperbolic plane: the map `x + i t ↦ (x, t)` from
the upper half-plane keeps distances. -/
theorem isometry_upperHalfPlane {e : UpperHalfPlane → H3} (hz : ∀ w, (e w).z = w.re)
    (ht : ∀ w, (e w).t = w.im) : Isometry e := by
  refine Isometry.of_dist_eq fun v w => HalfSpaceAux.eq_of_cosh_eq dist_nonneg dist_nonneg ?_
  rw [cosh_dist, UpperHalfPlane.cosh_dist, hz, hz, ht, ht, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- Hyperbolic 3-space is not isometric to a Euclidean space. -/
theorem isEmpty_isometryEquiv_euclideanSpace (n : ℕ) :
    IsEmpty (H3 ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun e => ?_⟩
  -- `m` is the middle of the segment from `γ (-4)` to `γ 4`, and `c` lies over `m` at distance 4
  obtain ⟨γ, hγz, hγt⟩ : ∃ γ : ℝ → H3, (∀ s, (γ s).z = 0) ∧ ∀ s, (γ s).t = Real.exp s :=
    ⟨fun s => UpperHalfSpace.mk 0 (Real.exp s) (Real.exp_pos s), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : H3, c.z = Real.tanh 4 ∧ c.t = 1 / Real.cosh 4 :=
    ⟨UpperHalfSpace.mk (Real.tanh 4) (1 / Real.cosh 4) (one_div_pos.2 (Real.cosh_pos 4)), rfl, rfl⟩
  have hγ := isometry_vertical 0 hγz hγt
  have hcγ (s : ℝ) : Real.cosh (dist c (γ s)) = Real.cosh s * Real.cosh 4 := by
    rw [dist_comm, cosh_dist_of_right_angle s 4 ⟨hγz s, hγt s⟩ hc]
  have h0 : dist c (γ 0) = 4 :=
    HalfSpaceAux.eq_of_cosh_eq dist_nonneg (by norm_num) (by rw [hcγ, Real.cosh_zero, one_mul])
  have h1 : dist c (γ (-4)) = dist c (γ 4) :=
    HalfSpaceAux.eq_of_cosh_eq dist_nonneg dist_nonneg (by rw [hcγ, hcγ, Real.cosh_neg])
  have hm : e (γ 0) = midpoint ℝ (e (γ (-4))) (e (γ 4)) := by
    refine eq_midpoint_of_dist_eq_half ?_ ?_ <;>
    · simp only [e.dist_eq, hγ.dist_eq, Real.dist_eq]
      norm_num
  have h2 := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (e c) (e (γ (-4))) (e (γ 4))
  rw [← hm, e.dist_eq, e.dist_eq, e.dist_eq, e.dist_eq, hγ.dist_eq, h0, h1, Real.dist_eq] at h2
  have h3 : dist c (γ 4) ≤ 6 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    norm_num at h2
    linarith
  have h4 : Real.cosh 4 * Real.cosh 4 ≤ Real.cosh 6 := by
    rw [← hcγ]
    exact Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (by norm_num)])
  have h5 : Real.cosh 4 * Real.cosh 4 = (Real.cosh 8 + 1) / 2 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.cosh_two_mul, Real.sinh_sq]
    ring
  have h6 : Real.exp 8 = Real.exp 6 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h7 : 1 + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
  rw [h5, Real.cosh_eq, Real.cosh_eq, h6] at h4
  nlinarith [Real.exp_pos 6, Real.exp_pos (-8),
    Real.exp_le_one_iff.2 (show (-6 : ℝ) ≤ 0 by norm_num),
    mul_pos (Real.exp_pos 6) (Real.exp_pos 1)]

end ComparisonTheorems.HyperbolicSpaceSanity
