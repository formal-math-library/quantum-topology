import Canon.Lemmas.ComplementaryLemmas.Clutching.Curvature
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The turn of a loop along the equator

The radial projection of a tetrahedron around the origin is a fundamental cycle of the two-sphere,
with one face below the equator. The turn of a loop in the circle along the boundary of this face is
the increment of an argument of the loop in one negative period.
-/

open Set CategoryTheory Simplicial AlgebraicTopology CircleLevel Manifold
  FurtherTheory.FirstChernClass
open scoped Real ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The vertices of a tetrahedron around the origin: the north pole and three points below the
equatorial plane, clockwise when seen from the north pole. -/
def vertex : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 1], !₂[1, 0, -1], !₂[0, -1, -1], !₂[-1, 1, -1]]

/-- The determinant of the lower face. -/
theorem det_vertex :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (vertex ∘ Fin.succAbove 0) = 3 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, vertex]
  norm_num

/-- The tetrahedron surrounds the origin. -/
theorem surrounds_vertex : Surrounds vertex := by
  refine ⟨⟨![3, 1, 1, 1], fun i => by fin_cases i <;> simp, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_four]
    ext i
    fin_cases i <;> simp [vertex]
    norm_num
  · have h := ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (v := vertex ∘ Fin.succAbove 0)).2 (by rw [det_vertex]; simp)).2
    exact top_le_iff.1 (h.ge.trans (Submodule.span_mono (range_comp_subset_range _ _)))

/-- The horizontal part of a point, as a complex number. -/
def horizontal (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0, x 1⟩

/-- The direction of a complex number, a point of the circle. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

/-- The direction of a nonzero complex number is the quotient by its norm. -/
theorem coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / ‖z‖ := by
  rw [direction, Circle.coe_exp, eq_div_iff (by simpa using hz), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The direction depends continuously on a nonzero complex number. -/
theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine (ContinuousOn.div continuousOn_id (by fun_prop) fun z hz => ?_).congr
    fun z hz => coe_direction hz
  simpa using hz

/-- The direction of a product. -/
theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * w) = direction z * direction w :=
  Circle.ext (by
    rw [coe_direction (mul_ne_zero hz hw), Circle.coe_mul, coe_direction hz, coe_direction hw,
      norm_mul, Complex.ofReal_mul, mul_div_mul_comm])

/-- The direction does not change under positive multiples. -/
theorem direction_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) : direction (r * z) = direction z := by
  rw [direction, direction, Complex.arg_real_mul z hr]

/-- The faces of the tetrahedron miss the origin. -/
theorem toMap_affSimplex_vertex_ne_zero (j : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.toMap (affSimplex (vertex ∘ j.succAbove)) t ≠ 0 := by
  rw [toMap_affSimplex]
  exact surrounds_vertex.sum_smul_succAbove_ne_zero finrank_euclideanSpace_fin j t

/-- A face of the tetrahedron, projected to the sphere. -/
def face (j : Fin 4) :
    (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) _⦋2⦌ :=
  radialSimplex (affSimplex (vertex ∘ j.succAbove)) (toMap_affSimplex_vertex_ne_zero j)

/-- The faces of the tetrahedron are a fundamental cycle of the sphere. -/
theorem isFundamentalCycle_face : IsFundamentalCycle (sphereOrientation 2)
    (Finsupp.single (face 0) 1 +
      ∑ j : Fin 3, Finsupp.single (face j.succ) ((-1) ^ (j.succ : ℕ))) := by
  have h := isFundamentalCycle_sphereBoundaryChain 2 surrounds_vertex (det_vertex ▸ three_pos)
  rwa [sphereBoundaryChain_eq_sum _ toMap_affSimplex_vertex_ne_zero, Fin.sum_univ_succ] at h

/-- The points of a face are positive multiples of the points of the tetrahedron. -/
theorem exists_toMap_face (j : Fin 4) (t : stdSimplex ℝ (Fin 3)) : ∃ r : ℝ, 0 < r ∧
    (SingularSimplex.toMap (face j) t : EuclideanSpace ℝ (Fin 3)) =
      r • ∑ i, t.1 i • vertex (j.succAbove i) := by
  refine ⟨_, inv_pos.2 (norm_pos_iff.2 (toMap_affSimplex_vertex_ne_zero j t)), ?_⟩
  rw [face, toMap_radialSimplex, toMap_affSimplex]
  rfl

/-- The first face lies in the lower hemisphere. -/
theorem face_zero_mem (t : stdSimplex ℝ (Fin 3)) :
    (SingularSimplex.toMap (face 0) t : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := by
  obtain ⟨r, hr, h⟩ := exists_toMap_face 0 t
  have ht (i : Fin 3) : 0 ≤ r * t.1 i := mul_nonneg hr.le (t.2.1 i)
  rw [h, Fin.sum_univ_three]
  simp [vertex]
  linarith [ht 0, ht 1, ht 2]

/-- The other faces miss the south pole. -/
theorem face_succ_mem (j : Fin 3) (t : stdSimplex ℝ (Fin 3))
    (h0 : horizontal (SingularSimplex.toMap (face j.succ) t : EuclideanSpace ℝ (Fin 3)) = 0) :
    0 < (SingularSimplex.toMap (face j.succ) t : EuclideanSpace ℝ (Fin 3)) 2 := by
  obtain ⟨r, hr, h⟩ := exists_toMap_face j.succ t
  have ht : r * t.1 0 + r * t.1 1 + r * t.1 2 = r := by
    rw [← mul_add, ← mul_add, ← Fin.sum_univ_three (fun i => t.1 i), t.2.2, mul_one]
  rw [h, Fin.sum_univ_three] at h0 ⊢
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
  have e1 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 ∧ Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 :=
    ⟨rfl, rfl⟩
  have e2 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 ∧ Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 :=
    ⟨rfl, rfl⟩
  have e3 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 ∧ Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 :=
    ⟨rfl, rfl⟩
  fin_cases j
  · simp [-mul_eq_zero, vertex, horizontal, e1] at h1 h2 ⊢
    linarith
  · simp [-mul_eq_zero, vertex, horizontal, e2] at h1 h2 ⊢
    linarith
  · simp [-mul_eq_zero, vertex, horizontal, e3] at h1 h2 ⊢
    linarith

/-- The points of an edge of the first face are positive multiples of the points of an edge of the
tetrahedron. -/
theorem exists_coordMap_edge (i : Fin 3) {x : Fin 1 → ℝ} (hx : x ∈ affineSimplex 1) :
    ∃ r : ℝ, 0 < r ∧ (coordMap ((TopCat.toSSet.obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).δ i (face 0)) x).1 =
      r • ((1 - x 0) • vertex (i.succAbove 0).succ + x 0 • vertex (i.succAbove 1).succ) := by
  set t := affineSimplex.toStdSimplex ⟨x, hx⟩ with ht
  refine ⟨_, inv_pos.2 (norm_pos_iff.2
    (toMap_affSimplex_vertex_ne_zero 0 (stdSimplex.map i.succAbove t))), ?_⟩
  rw [coordMap_of_mem _ hx]
  refine (congrArg Subtype.val (toMap_δ (face 0) i t)).trans ?_
  rw [face, toMap_radialSimplex]
  congr 1
  have h0 : t.1 0 = 1 - x 0 := congrArg (1 - ·) (Fin.sum_univ_one x)
  rw [← toMap_δ, δ_affSimplex, toMap_affSimplex, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg (· • vertex (i.succAbove 0).succ) h0) rfl

/-- **The turn along an edge.** Along an edge whose horizontal part runs on a segment from `u` to
`u * w` the turn of a loop in the circle is the increment of its argument. -/
theorem turn_eq_sub {g : Circle → Circle} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hg : ∀ φ, Circle.exp (θ φ) = g (Circle.exp φ))
    {e : (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) _⦋1⦌}
    {u w : ℂ} (hu : u ≠ 0) (hw : w ∈ Complex.slitPlane) {α : ℝ} (hα : Circle.exp α = direction u)
    (he : ∀ x ∈ affineSimplex 1, ∃ r : ℝ, 0 < r ∧
      horizontal (coordMap e x).1 = r * (u * ((1 - x 0) + x 0 * w))) :
    turn (fun x => g (direction (horizontal x.1))) e = θ (α + w.arg) - θ α := by
  have hx0 (x : Fin 1 → ℝ) (hx : x ∈ affineSimplex 1) : 0 ≤ x 0 ∧ x 0 ≤ 1 :=
    ⟨hx.1 0, (Fin.sum_univ_one x).symm.trans_le hx.2⟩
  have hs (x : Fin 1 → ℝ) (hx : x ∈ affineSimplex 1) :
      ((1 - x 0) + x 0 * w : ℂ) ∈ Complex.slitPlane := by
    have h := Complex.starConvex_one_slitPlane hw (sub_nonneg.2 (hx0 x hx).2) (hx0 x hx).1
      (sub_add_cancel 1 (x 0))
    simpa using h
  rw [turn_eq (θ := fun x => θ (α + ((1 - x 0) + x 0 * w : ℂ).arg)) ⟨?_, fun x hx => ?_⟩]
  · simp [increment, vertexPoint, Fin.tail]
  · refine hθ.comp_continuousOn (continuousOn_const.add fun x hx => ?_)
    exact (Complex.continuousAt_arg (hs x hx)).comp_continuousWithinAt
      (f := fun x : Fin 1 → ℝ => ((1 - x 0) + x 0 * w : ℂ)) (by fun_prop)
  · obtain ⟨r, hr, h⟩ := he x hx
    have hne := Complex.slitPlane_ne_zero (hs x hx)
    rw [hg, Circle.exp_add, hα, h, direction_ofReal_mul hr, direction_mul hu hne]
    rfl

/-- The argument of `-1 + i`. -/
theorem arg_neg_one_add_I : (-1 + Complex.I).arg = 3 * π / 4 := by
  have h : -1 + Complex.I = (√2 : ℝ) *
      (Real.cos (3 * π / 4) + Real.sin (3 * π / 4) * Complex.I) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    push_cast
    linear_combination (1 - Complex.I) / 2 * h2
  rw [h, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I (by simp)]
  constructor <;> linarith [Real.pi_pos]

/-- The argument of `-1 - i`. -/
theorem arg_neg_one_sub_I : (-1 - Complex.I).arg = -(3 * π / 4) := by
  have h : -1 - Complex.I = (starRingEnd ℂ) (-1 + Complex.I) := by
    simp [sub_eq_add_neg]
  rw [h, Complex.arg_conj, arg_neg_one_add_I, if_neg (by linarith [Real.pi_pos])]

/-- The turn along the boundary of the lower face, which runs once round clockwise. -/
theorem linearCombination_turn_face {g : Circle → Circle} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hg : ∀ φ, Circle.exp (θ φ) = g (Circle.exp φ)) :
    Finsupp.linearCombination ℤ
      (turn fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        g (direction (horizontal x.1)))
      (singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2
        (Finsupp.single (face 0) 1)) = θ (-(2 * π)) - θ 0 := by
  have h0 := turn_eq_sub hθ hg (u := -Complex.I) (w := -1 - Complex.I) (α := -(π / 2))
    (neg_ne_zero.2 Complex.I_ne_zero) (Or.inr (by simp)) (by rw [direction, Complex.arg_neg_I])
    (fun x hx => by
      obtain ⟨r, hr, h⟩ := exists_coordMap_edge 0 hx
      refine ⟨r, hr, ?_⟩
      rw [h]
      apply Complex.ext <;> simp [horizontal, vertex]
      ring)
  have h1 := turn_eq_sub hθ hg (u := 1) (w := -1 + Complex.I) (α := -(2 * π))
    one_ne_zero (Or.inr (by simp)) (by simp [direction])
    (fun x hx => by
      obtain ⟨r, hr, h⟩ := exists_coordMap_edge 1 hx
      refine ⟨r, hr, ?_⟩
      rw [h]
      apply Complex.ext <;> simp [horizontal, vertex]
      ring)
  have h2 := turn_eq_sub hθ hg (u := 1) (w := -Complex.I) (α := 0)
    one_ne_zero (Or.inr (by simp)) (by simp [direction])
    (fun x hx => by
      obtain ⟨r, hr, h⟩ := exists_coordMap_edge 2 hx
      refine ⟨r, hr, ?_⟩
      have e : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := rfl
      rw [h]
      apply Complex.ext <;> simp [horizontal, vertex, e])
  rw [arg_neg_one_sub_I, show -(π / 2) + -(3 * π / 4) = -(2 * π) + 3 * π / 4 by ring] at h0
  rw [arg_neg_one_add_I] at h1
  rw [Complex.arg_neg_I, zero_add] at h2
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul,
    map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, h0, h1, h2]
  simp

/-- A smooth chain whose underlying singular chain is a cycle is a cycle. -/
theorem chainBoundary_eq_zero {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {k : ℕ} {z : SmoothSimplex I X (k + 1) →₀ ℤ}
    (hz : singularChainBoundary X (k + 1) (toSingularChain (k + 1) z) = 0) :
    chainBoundary k z = 0 := by
  refine Finsupp.mapDomain_injective (f := SmoothSimplex.toSingular (I := I) (M := X))
    (fun σ τ h => Subtype.ext (funext fun x => ?_)) ?_
  · rw [← σ.toSingular_apply, ← τ.toSingular_apply, h]
  · exact (singularChainBoundary_toSingularChain k z).symm.trans
      (hz.trans Finsupp.mapDomain_zero.symm)

end ComplementaryLemmas.Clutching
