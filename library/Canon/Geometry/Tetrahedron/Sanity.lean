/-
Tests for Euclidean and spherical tetrahedra.
-/
import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Kontsevich.LevelSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Tests for Euclidean and spherical tetrahedra

The numbering of edges, dihedral angles between explicit half-spaces, the orthoscheme of volume
`1/6`, the corner of a cube, the spherical orthant of volume `π²/8`, the Gram matrix as a matrix of
inner products, and examples that fail.  The Euclidean volume is a sixth of the absolute value of
a determinant; the spherical volume is invariant under isometries and reordering, vanishes on a
great sphere and halves on half an orthant; an exterior angle with inclined opposite vertices.
-/

noncomputable section

open MeasureTheory InnerProductGeometry Real
open scoped RealInnerProductSpace Pointwise

namespace Tetrahedron.Sanity

/-- Euclidean three-space. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean four-space. -/
abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-! ### Numbering -/

/-- An edge and the edge three further on have no common vertex. -/
theorem edgeEnds_opposite : ∀ e : Fin 6,
    ({(edgeEnds e).1, (edgeEnds e).2, (edgeEnds (e + 3)).1, (edgeEnds (e + 3)).2} : Finset (Fin 4))
      = Finset.univ := by
  decide

/-- The edges `{0,1,2}`, `{0,4,5}`, `{3,1,5}`, `{3,4,2}` avoid the vertices `3, 0, 1, 2`. -/
theorem edgeEnds_faces :
    (∀ e ∈ ([0, 1, 2] : List (Fin 6)), (edgeEnds e).1 ≠ 3 ∧ (edgeEnds e).2 ≠ 3) ∧
    (∀ e ∈ ([0, 4, 5] : List (Fin 6)), (edgeEnds e).1 ≠ 0 ∧ (edgeEnds e).2 ≠ 0) ∧
    (∀ e ∈ ([3, 1, 5] : List (Fin 6)), (edgeEnds e).1 ≠ 1 ∧ (edgeEnds e).2 ≠ 1) ∧
    (∀ e ∈ ([3, 4, 2] : List (Fin 6)), (edgeEnds e).1 ≠ 2 ∧ (edgeEnds e).2 ≠ 2) := by
  decide

/-! ### Dihedral angles -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Submodule ℝ V)
  [FiniteDimensional ℝ W]

/-- The component orthogonal to `W` of `x' + w` with `x' ⊥ W`, `w ∈ W` is `x'`. -/
theorem starProjection_orthogonal_add {x' w : V} (hx : x' ∈ Wᗮ) (hw : w ∈ W) :
    Wᗮ.starProjection (x' + w) = x' := by
  rw [map_add, Submodule.starProjection_eq_self_iff.2 hx,
    (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.le_orthogonal_orthogonal W hw),
    add_zero]

/-- The dihedral angle is the angle of the components orthogonal to `W`. -/
theorem dihedralAngle_decompose {x y x' y' : V} (hx : x - x' ∈ W) (hy : y - y' ∈ W)
    (hx' : x' ∈ Wᗮ) (hy' : y' ∈ Wᗮ) : dihedralAngle W x y = angle x' y' := by
  rw [dihedralAngle, ← add_sub_cancel x' x, ← add_sub_cancel y' y,
    starProjection_orthogonal_add W hx' hx, starProjection_orthogonal_add W hy' hy]

/-- The two half-spaces through `x` and `-x + w`, `w ∈ W`, make a straight angle. -/
theorem dihedralAngle_opposite {x w : V} (hx : x ∈ Wᗮ) (hx0 : x ≠ 0) (hw : w ∈ W) :
    dihedralAngle W x (-x + w) = π := by
  rw [dihedralAngle_decompose W (x' := x) (y' := -x) (by simp) (by simpa using hw) hx
    (Submodule.neg_mem _ hx), angle_self_neg_of_nonzero hx0]

/-- A half-space makes the angle `0` with itself. -/
theorem dihedralAngle_self {x w : V} (hx : x ∈ Wᗮ) (hx0 : x ≠ 0) (hw : w ∈ W) :
    dihedralAngle W x (x + w) = 0 := by
  rw [dihedralAngle_decompose W (x' := x) (y' := x) (by simp) (by simpa using hw) hx hx,
    angle_self hx0]

/-- The half-planes through `(1,0,1)` and `(1,0,0)` at the third axis coincide. -/
theorem dihedralAngle_axis : dihedralAngle (ℝ ∙ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single 2 1)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  rw [dihedralAngle_decompose _ (x' := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (y' := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (by simp [Submodule.mem_span_singleton_self]) (by simp)]
  · exact angle_self (by simp)
  all_goals
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (by simp [EuclideanSpace.inner_single_left])

/-! ### A point set with given coordinates -/

/-- A point of `E₃` by its coordinates. -/
def point (x y z : ℝ) : E₃ := WithLp.toLp 2 ![x, y, z]

/-- The inner product of two points of `E₃` in coordinates. -/
theorem inner_point (x y z a b c : ℝ) : ⟪point x y z, point a b c⟫ = x * a + y * b + z * c := by
  simp [point, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The difference of two points of `E₃` in coordinates. -/
theorem point_sub (x y z a b c : ℝ) :
    point x y z - point a b c = point (x - a) (y - b) (z - c) := by
  ext i
  fin_cases i <;> simp [point]

/-- The corner of a cube. -/
def corner : Fin 4 → E₃ := ![point 0 0 0, point 1 0 0, point 0 1 0, point 0 0 1]

/-- The exterior angle at an edge on an axis of the corner of a cube is `π / 2`. -/
theorem euclideanExteriorAngle_corner_axis : euclideanExteriorAngle corner 2 = π / 2 := by
  have he : edgeEnds 2 = (0, 1) ∧ edgeEnds (2 + 3 : Fin 6) = (2, 3) := by decide
  simp only [euclideanExteriorAngle, he.1, he.2, corner, Matrix.cons_val, point_sub]
  norm_num
  rw [dihedralAngle_decompose _ (x' := point 0 1 0) (y' := point 0 0 1) (by simp) (by simp)]
  · rw [show angle (point 0 1 0) (point 0 0 1) = π / 2 from
      (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 (by rw [inner_point]; norm_num)]
    ring
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [inner_point]; norm_num)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [inner_point]; norm_num)

/-- The exterior angle at an edge opposite to the corner of a cube is `π - arccos (1/√3)`. -/
theorem euclideanExteriorAngle_corner_face :
    euclideanExteriorAngle corner 0 = π - arccos (1 / √3) := by
  have he : edgeEnds 0 = (1, 2) ∧ edgeEnds (0 + 3 : Fin 6) = (0, 3) := by decide
  simp only [euclideanExteriorAngle, he.1, he.2, corner, Matrix.cons_val, point_sub]
  norm_num
  rw [dihedralAngle_decompose _ (x' := point (-(1 / 2)) (-(1 / 2)) 0)
    (y' := point (-(1 / 2)) (-(1 / 2)) 1)]
  · rw [angle, inner_point, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_point,
      inner_point, ← Real.sqrt_mul (by norm_num)]
    norm_num
    congr 1
    field_simp
  · exact Submodule.mem_span_singleton.2 ⟨1 / 2, by ext i; fin_cases i <;> simp [point] <;> ring⟩
  · exact Submodule.mem_span_singleton.2 ⟨1 / 2, by ext i; fin_cases i <;> simp [point] <;> ring⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [inner_point]; norm_num)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [inner_point]; norm_num)

/-- A flat tetrahedron, two faces on the two sides of their edge: the exterior angle there is `0`. -/
theorem euclideanExteriorAngle_flat : ∀ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
    p 0 = 0 → p 1 = EuclideanSpace.single 0 1 → p 2 = EuclideanSpace.single 1 1 →
      p 3 = -EuclideanSpace.single 1 1 → euclideanExteriorAngle p 2 = 0 := by
  intro p h0 h1 h2 h3
  have he : edgeEnds 2 = (0, 1) ∧ edgeEnds (2 + 3 : Fin 6) = (2, 3) := by decide
  simp only [euclideanExteriorAngle, he.1, he.2, h0, h1, h2, h3, sub_zero]
  have hw : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
      (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (by simp [EuclideanSpace.inner_single_left])
  rw [dihedralAngle_decompose _ (by simp) (by simp) hw (Submodule.neg_mem _ hw),
    angle_self_neg_of_nonzero (by simp), sub_self]

/-! ### Euclidean volume -/

/-- The orthoscheme with the vertices `0`, `(1,0,0)`, `(1,1,0)`, `(1,1,1)`. -/
def orthoscheme : Fin 4 → E₃ := ![point 0 0 0, point 1 0 0, point 1 1 0, point 1 1 1]

/-- The closed set `1 ≥ x ≥ y ≥ z ≥ 0` of triples. -/
def chainSet : Set (Fin 3 → ℝ) := {x | x 0 ≤ 1 ∧ x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ 0 ≤ x 2}

/-- The convex hull of the orthoscheme is the chain set. -/
theorem convexHull_orthoscheme :
    convexHull ℝ (Set.range orthoscheme) = WithLp.ofLp ⁻¹' chainSet := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · rintro - ⟨i, rfl⟩
    fin_cases i <;> simp [orthoscheme, chainSet, point]
  · intro x hx y hy s t hs ht hst
    obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨b1, b2, b3, b4⟩ := hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] <;> nlinarith
  · obtain ⟨a1, a2, a3, a4⟩ := hx
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - x.ofLp 0, x.ofLp 0 - x.ofLp 1, x.ofLp 1 - x.ofLp 2, x.ofLp 2],
      fun i _ => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_four])]
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four, orthoscheme, point]

/-- The orthoscheme has volume `1/6`. -/
theorem euclideanVolume_orthoscheme : euclideanVolume orthoscheme = 1 / 6 := by
  have hm : MeasurableSet chainSet :=
    ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      ((measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
        ((measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
          (measurableSet_le measurable_const (measurable_pi_apply 2)))))
  rw [euclideanVolume, convexHull_orthoscheme,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have lower : ENNReal.ofReal (1 / 6) ≤ volume chainSet := by
    have h := Kontsevich.volume_levelSimplex 3 (h := 1) zero_le_one
    rw [one_pow, h6] at h
    rw [← h]
    refine measure_mono fun x hx => ?_
    exact ⟨(hx.2 0).2.le, (hx.1 (by decide : (0 : Fin 3) < 1)).le,
      (hx.1 (by decide : (1 : Fin 3) < 2)).le, (hx.2 2).1.le⟩
  have upper : ∀ δ : ℝ, 0 < δ → volume chainSet ≤ ENNReal.ofReal ((1 + 4 * δ) ^ 3 / 6) := by
    intro δ hδ
    have h := Kontsevich.volume_levelSimplex 3 (h := 1 + 4 * δ) (by linarith)
    rw [h6] at h
    rw [← h, ← measure_preimage_add volume ![3 * δ, 2 * δ, δ] (Kontsevich.levelSimplex 3 _)]
    refine measure_mono fun x hx => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hx
    refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · fin_cases j <;> simp <;> constructor <;> linarith
  have hfin : volume chainSet ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper 1 one_pos)
  refine le_antisymm ?_ ((ENNReal.ofReal_le_iff_le_toReal hfin).1 lower)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min ε (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ ε := min_le_left ε (1 / 8 : ℝ)
  have hδ2 : δ ≤ 1 / 8 := min_le_right _ _
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper (δ / 8) (by linarith))
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_left hδ2 hδ.le]

/-- The orthoscheme, its vertices written out, has volume `1/6`. -/
theorem euclideanVolume_orthoscheme_points : ∀ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
    p 0 = WithLp.toLp 2 ![0, 0, 0] → p 1 = WithLp.toLp 2 ![1, 0, 0] →
      p 2 = WithLp.toLp 2 ![1, 1, 0] → p 3 = WithLp.toLp 2 ![1, 1, 1] →
        euclideanVolume p = 1 / 6 := by
  intro p h0 h1 h2 h3
  rw [show p = orthoscheme from funext fun i => by
    fin_cases i <;> simp [orthoscheme, point, h0, h1, h2, h3]]
  exact euclideanVolume_orthoscheme

/-- Four equal points span a tetrahedron of volume `0`. -/
theorem euclideanVolume_const (x : E₃) : euclideanVolume (fun _ => x) = 0 := by
  simp [euclideanVolume, Set.range_const, measure_singleton]

/-! ### Spherical tetrahedra -/

/-- A point of `S³` by its coordinates. -/
def spherePoint (v : Fin 4 → ℝ) (h : ∑ i, v i ^ 2 = 1) : Metric.sphere (0 : E₄) 1 :=
  ⟨WithLp.toLp 2 v, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [h]⟩

/-- The four unit coordinate vectors. -/
def orthant (i : Fin 4) : Metric.sphere (0 : E₄) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- The coordinate vectors are the vertices of a tetrahedron with all edges `π / 2`. -/
theorem isSphericalWith_orthant : IsSphericalWith orthant fun _ => π / 2 := by
  refine ⟨(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).linearIndependent, fun e => ?_⟩
  refine (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 ?_
  fin_cases e <;> simp [orthant, edgeEnds, EuclideanSpace.inner_single_left]

/-- Its exterior angles are all `π / 2`. -/
theorem sphericalExteriorAngle_orthant (e : Fin 6) : sphericalExteriorAngle orthant e = π / 2 := by
  rw [sphericalExteriorAngle]
  rw [dihedralAngle_decompose _ (x' := (orthant (edgeEnds (e + 3)).1 : E₄))
    (y' := (orthant (edgeEnds (e + 3)).2 : E₄)) (by simp) (by simp)]
  · rw [(inner_eq_zero_iff_angle_eq_pi_div_two _ _).1]
    · ring
    · fin_cases e <;> simp [orthant, edgeEnds, EuclideanSpace.inner_single_left]
  all_goals
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    fin_cases e <;> simp [orthant, edgeEnds, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left]

/-- A tetrahedron with one oblique edge. -/
def oblique : Fin 4 → Metric.sphere (0 : E₄) 1 :=
  ![orthant 0, orthant 1, orthant 2, spherePoint ![√2 / 2, 0, 0, √2 / 2] (by
    simp [Fin.sum_univ_four, div_pow]; norm_num)]

/-- The oblique tetrahedron has the exterior angle `3π/4` opposite to its short edge. -/
theorem sphericalExteriorAngle_oblique : sphericalExteriorAngle oblique 0 = 3 * π / 4 := by
  have he : edgeEnds 0 = (1, 2) ∧ edgeEnds (0 + 3 : Fin 6) = (0, 3) := by decide
  simp only [sphericalExteriorAngle, he.1, he.2]
  rw [dihedralAngle_decompose _ (x' := (oblique 0 : E₄)) (y' := (oblique 3 : E₄))
    (by simp) (by simp)]
  · have : angle (oblique 0 : E₄) (oblique 3 : E₄) = π / 4 := by
      rw [angle, show (π / 4 : ℝ) = arccos (√2 / 2) by
        rw [← Real.cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]]
      congr 1
      simp [oblique, orthant, spherePoint, EuclideanSpace.inner_single_left,
        EuclideanSpace.norm_eq, Fin.sum_univ_four, div_pow]
      norm_num
    rw [this]
    ring
  all_goals
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    simp [oblique, orthant, spherePoint, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]

/-- Four points with the unit coordinates span a tetrahedron with all edges `π / 2`. -/
theorem isSphericalWith_single : ∀ p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ i, (p i : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single i 1) →
      IsSphericalWith p fun _ => π / 2 := by
  intro p hp
  rw [show p = orthant from funext fun i => Subtype.ext (hp i)]
  exact isSphericalWith_orthant

/-- A flat spherical tetrahedron, two faces on the two sides of their edge: exterior angle `0`. -/
theorem sphericalExteriorAngle_flat :
    ∀ p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (p 0 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 →
      (p 1 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 1 1 →
      (p 2 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 2 1 →
      (p 3 : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 2 1 →
        sphericalExteriorAngle p 2 = 0 := by
  intro p h0 h1 h2 h3
  have he : edgeEnds 2 = (0, 1) ∧ edgeEnds (2 + 3 : Fin 6) = (2, 3) := by decide
  simp only [sphericalExteriorAngle, he.1, he.2, h0, h1, h2, h3]
  have hw : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    simp [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  rw [dihedralAngle_decompose _ (by simp) (by simp) hw (Submodule.neg_mem _ hw),
    angle_self_neg_of_nonzero (by simp), sub_self]

/-- Four equal points are no non-degenerate tetrahedron. -/
theorem not_isSphericalWith_const (x : Metric.sphere (0 : E₄) 1) (l : Fin 6 → ℝ) :
    ¬ IsSphericalWith (fun _ => x) l :=
  fun h => absurd (h.1.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Four equal points have all distances `0`, but are linearly dependent. -/
theorem not_isSphericalWith_const_zero (x : Metric.sphere (0 : E₄) 1) :
    (∀ e, angle (x : E₄) x = (fun _ : Fin 6 => (0 : ℝ)) e) ∧
      ¬ IsSphericalWith (fun _ => x) (fun _ => 0) :=
  ⟨fun _ => angle_self (ne_zero_of_mem_unit_sphere x), not_isSphericalWith_const x _⟩

/-- The orthant does not have all edges `π / 3`. -/
theorem not_isSphericalWith_orthant : ¬ IsSphericalWith orthant fun _ => π / 3 := fun h => by
  have h1 := h.2 0
  have h2 := isSphericalWith_orthant.2 0
  linarith [pi_pos]

/-- The entries of `G(l)` are the inner products of the vertices. -/
theorem edgeGram_eq_inner {p : Fin 4 → Metric.sphere (0 : E₄) 1} {l : Fin 6 → ℝ}
    (h : IsSphericalWith p l) (i j : Fin 4) :
    edgeGram l i j = ⟪(p i : E₄), (p j : E₄)⟫ := by
  have key : ∀ e, cos (l e) = ⟪(p (edgeEnds e).1 : E₄), (p (edgeEnds e).2 : E₄)⟫ := fun e => by
    rw [← h.2 e, cos_angle]
    simp
  have h0 : cos (l 0) = ⟪(p 1 : E₄), (p 2 : E₄)⟫ := key 0
  have h1 : cos (l 1) = ⟪(p 2 : E₄), (p 0 : E₄)⟫ := key 1
  have h2 : cos (l 2) = ⟪(p 0 : E₄), (p 1 : E₄)⟫ := key 2
  have h3 : cos (l 3) = ⟪(p 0 : E₄), (p 3 : E₄)⟫ := key 3
  have h4 : cos (l 4) = ⟪(p 1 : E₄), (p 3 : E₄)⟫ := key 4
  have h5 : cos (l 5) = ⟪(p 2 : E₄), (p 3 : E₄)⟫ := key 5
  fin_cases i <;> fin_cases j <;>
    simp [edgeGram, h0, h1, h2, h3, h4, h5] <;> rw [real_inner_comm]

/-- The entry of `G(l)` at the two ends of the edge `e` is the cosine of the length of `e`. -/
theorem edgeGram_edgeEnds : ∀ (l : Fin 6 → ℝ) (e : Fin 6),
    edgeGram l (edgeEnds e).1 (edgeEnds e).2 = cos (l e) := by
  intro l e
  fin_cases e <;> rfl

/-- The Gram matrix is symmetric. -/
theorem edgeGram_transpose : ∀ (l : Fin 6 → ℝ) (i j : Fin 4), edgeGram l i j = edgeGram l j i := by
  intro l i j
  fin_cases i <;> fin_cases j <;> simp [edgeGram]

/-- The Gram matrix of six right edges is the identity, which is positive definite. -/
theorem edgeGram_right : edgeGram (fun _ => π / 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeGram]

/-- Six edges of length `2π/3` make no positive definite matrix. -/
theorem not_posDef_edgeGram : ¬ (edgeGram fun _ => 2 * π / 3).PosDef := fun h => by
  have h' := h.dotProduct_mulVec_pos (x := fun _ => (1 : ℝ))
    (fun he => one_ne_zero (congrFun he 0))
  have : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  simp [edgeGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four, this] at h'
  linarith

/-! ### Spherical volume -/

/-- The reflection of the `i`-th coordinate. -/
def flip (i : Fin 4) : E₄ ≃ₗᵢ[ℝ] E₄ :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of a reflected point. -/
theorem flip_apply (i j : Fin 4) (x : E₄) :
    (flip i x).ofLp j = if j = i then -x.ofLp j else x.ofLp j := by
  simp only [flip, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp]
  split <;> rfl

/-- The points of the unit ball with the coordinates in `s` not negative. -/
def ballPart (s : Finset (Fin 4)) : Set E₄ := {x | ‖x‖ < 1 ∧ ∀ i ∈ s, 0 ≤ x.ofLp i}

/-- Each condition on a coordinate halves the volume of the ball. -/
theorem volume_ballPart (s : Finset (Fin 4)) :
    2 ^ s.card * volume (ballPart s) = volume (Metric.ball (0 : E₄) 1) := by
  induction s using Finset.induction_on with
  | empty => simp [ballPart, Metric.ball, dist_zero_right]
  | insert i s hi ih =>
    have hm : MeasurableSet {x : E₄ | 0 ≤ x.ofLp i} :=
      measurableSet_le measurable_const (by fun_prop)
    have hnull : volume {x : E₄ | x.ofLp i = 0} = 0 := by
      have : {x : E₄ | x.ofLp i = 0} =
          (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i) : Set E₄) := by
        ext x
        simp
      rw [this]
      refine Measure.addHaar_submodule _ _ fun htop => ?_
      have : EuclideanSpace.single i (1 : ℝ) ∈
          LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i) := htop ▸ trivial
      simp at this
    have hA : ballPart s ∩ {x | 0 ≤ x.ofLp i} = ballPart (insert i s) := by
      ext x
      simp only [ballPart, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    have hB : volume (ballPart s \ {x | 0 ≤ x.ofLp i}) = volume (ballPart (insert i s)) := by
      have hpre : flip i ⁻¹' ballPart (insert i s) = ballPart s ∩ {x | x.ofLp i ≤ 0} := by
        ext x
        simp only [Set.mem_preimage, ballPart, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Finset.forall_mem_insert, LinearIsometryEquiv.norm_map, flip_apply, ↓reduceIte,
          neg_nonneg]
        refine ⟨fun h => ⟨⟨h.1, fun j hj => ?_⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, fun j hj => ?_⟩⟩
        · simpa [show j ≠ i from fun he => hi (he ▸ hj)] using h.2.2 j hj
        · simpa [show j ≠ i from fun he => hi (he ▸ hj)] using h.1.2 j hj
      rw [← (flip i).measurePreserving.measure_preimage_equiv (f :=
        (flip i).toHomeomorph.toMeasurableEquiv) (ballPart (insert i s))]
      change _ = volume (flip i ⁻¹' ballPart (insert i s))
      rw [hpre]
      refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
      · refine measure_mono_null (fun x hx => ?_) hnull
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx ⊢
        exact le_antisymm (le_of_lt (not_le.1 hx.1.2)) (not_le.1 fun h => hx.2 ⟨hx.1.1, h⟩).le
      · refine measure_mono_null (fun x hx => ?_) hnull
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx ⊢
        exact le_antisymm hx.1.2 (not_not.1 fun h => hx.2 ⟨hx.1.1, h⟩)
    rw [← ih, ← measure_inter_add_sdiff (μ := volume) (ballPart s) hm, hA, hB,
      Finset.card_insert_of_notMem hi]
    ring

/-- The spherical orthant has volume `π²/8`, a sixteenth of `S³`. -/
theorem sphericalVolume_orthant : sphericalVolume orthant = π ^ 2 / 8 := by
  have hset : {x : Metric.sphere (0 : E₄) 1 | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧
      (x : E₄) = ∑ i, c i • (orthant i : E₄)} =
      {x : Metric.sphere (0 : E₄) 1 | ∀ i, 0 ≤ (x : E₄).ofLp i} := by
    ext x
    refine ⟨fun ⟨c, hc, hx⟩ i => ?_, fun h => ⟨fun i => (x : E₄).ofLp i, h, ?_⟩⟩
    · rw [hx]
      fin_cases i <;> simp [orthant, Fin.sum_univ_four, hc _]
    · ext i
      fin_cases i <;> simp [orthant, Fin.sum_univ_four]
  have hmeas : MeasurableSet {x : Metric.sphere (0 : E₄) 1 | ∀ i, 0 ≤ (x : E₄).ofLp i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  have hcone : volume (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {x : Metric.sphere (0 : E₄) 1 | ∀ i, 0 ≤ (x : E₄).ofLp i} : Set E₄)) =
      volume (ballPart Finset.univ) := by
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : E₄))
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨t, ht, -, ⟨⟨y, hy⟩, hy', rfl⟩, rfl⟩ := hx1
      refine absurd ⟨?_, fun i _ => ?_⟩ hx2
      · rw [norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_eq_abs,
          abs_of_pos ht.1]
        exact ht.2
      · simpa using mul_nonneg ht.1.le (hy' i)
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : E₄))
      by_contra hne
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hne
      have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E₄) 1 := by simp [norm_smul, hn]
      refine hx.2 ⟨‖x‖, ⟨norm_pos_iff.2 hne, hx.1.1⟩, ‖x‖⁻¹ • x, ⟨⟨_, hs⟩, fun i => ?_, rfl⟩, ?_⟩
      · simpa using mul_nonneg (inv_nonneg.2 (norm_nonneg x)) (hx.1.2 i (Finset.mem_univ i))
      · simp [smul_smul, hn]
  have hball : volume (Metric.ball (0 : E₄) 1) = ENNReal.ofReal (π ^ 2 / 2) := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    congr 1
    rw [show (√π) ^ 4 = (√π ^ 2) ^ 2 by ring, Real.sq_sqrt pi_pos.le,
      show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have h16 := congrArg ENNReal.toReal (volume_ballPart Finset.univ)
  rw [Finset.card_fin, hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h16
  norm_num at h16
  rw [sphericalVolume, hset, Measure.toSphere_apply' _ hmeas, hcone, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul]
  norm_num
  linarith

/-- Four points with the unit coordinates span a tetrahedron of volume `π²/8`. -/
theorem sphericalVolume_single : ∀ p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ i, (p i : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single i 1) →
      sphericalVolume p = π ^ 2 / 8 := by
  intro p hp
  rw [show p = orthant from funext fun i => Subtype.ext (hp i)]
  exact sphericalVolume_orthant

/-! ### Euclidean volume: the determinant formula -/

/-- The columns are the three edge vectors at the vertex `0`. -/
def edgeMatrix (p : Fin 4 → E₃) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (p j.succ - p 0).ofLp i

/-- The volume is a sixth of the absolute value of the determinant of three concurrent edges. -/
theorem euclideanVolume_eq_abs_det (p : Fin 4 → E₃) :
    euclideanVolume p = |(edgeMatrix p).det| / 6 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (p j.succ - p j.castSucc).ofLp i
  let L : E₃ →ₗ[ℝ] E₃ := Matrix.toEuclideanLin M
  let f : E₃ →ᵃ[ℝ] E₃ := (AffineMap.const ℝ E₃ (p 0)) + L.toAffineMap
  have hf : ∀ x, f x = p 0 + L x := fun x => rfl
  have hr : Set.range p = f '' Set.range orthoscheme := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun i => ?_)
    simp only [Function.comp_apply, hf]
    ext k
    fin_cases i <;>
      simp [L, M, orthoscheme, point, Matrix.vecHead, Matrix.vecTail, Matrix.toLpLin_apply]
  have hdet : M.det = (edgeMatrix p).det := by
    simp [M, edgeMatrix, Matrix.det_fin_three]
    ring
  have hL : LinearMap.det L = M.det := by
    simp [L, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  have himg : f '' convexHull ℝ (Set.range orthoscheme) =
      (fun x => p 0 + x) '' (L '' convexHull ℝ (Set.range orthoscheme)) := by
    rw [Set.image_image]
    rfl
  rw [euclideanVolume, hr, ← f.image_convexHull, himg, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, hL, hdet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  have := euclideanVolume_orthoscheme
  rw [euclideanVolume] at this
  rw [this]
  ring

/-- Reordering the vertices does not change the volume. -/
theorem euclideanVolume_reorder (p : Fin 4 → E₃) (σ : Equiv.Perm (Fin 4)) :
    euclideanVolume (fun i => p (σ i)) = euclideanVolume p := by
  simp only [euclideanVolume]
  rw [show (fun i => p (σ i)) = p ∘ σ from rfl, EquivLike.range_comp]

/-- The orthoscheme with two vertices exchanged, negatively ordered, still has volume `1/6`. -/
theorem euclideanVolume_negatively_ordered : ∀ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
    p 0 = 0 → p 1 = EuclideanSpace.single 1 1 → p 2 = EuclideanSpace.single 0 1 →
      p 3 = EuclideanSpace.single 2 1 → euclideanVolume p = 1 / 6 := by
  intro p h0 h1 h2 h3
  rw [euclideanVolume_eq_abs_det]
  simp [edgeMatrix, Matrix.det_fin_three, h0, h1, h2, h3]

/-! ### Exterior angles -/

/-- An exterior angle lies in `[0, π]`. -/
theorem sphericalExteriorAngle_mem_Icc (p : Fin 4 → Metric.sphere (0 : E₄) 1) (e : Fin 6) :
    sphericalExteriorAngle p e ∈ Set.Icc 0 π :=
  ⟨sub_nonneg.2 (angle_le_pi _ _), sub_le_self _ (angle_nonneg _ _)⟩

/-- The two vertices off an edge enter its angle symmetrically. -/
theorem sphericalExteriorAngle_swap (p : Fin 4 → Metric.sphere (0 : E₄) 1) (e : Fin 6) :
    sphericalExteriorAngle
        (fun i => p (Equiv.swap (edgeEnds (e + 3)).1 (edgeEnds (e + 3)).2 i)) e =
      sphericalExteriorAngle p e := by
  fin_cases e <;>
    simp [sphericalExteriorAngle, dihedralAngle, edgeEnds, Equiv.swap_apply_def, angle_comm]

/-- Opposite vertices with components along the plane of the edge: at the edge through `e₀`, `e₁`
the vertices `(e₀ + e₂)/√2` and `(e₀ + e₃)/√2`, a third of `π` apart, give the angle `π/2`. -/
theorem sphericalExteriorAngle_inclined :
    ∀ p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (p 0 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 1 →
      (p 1 : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 1 1 →
      (p 2 : EuclideanSpace ℝ (Fin 4)) =
        (√2 / 2) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1) →
      (p 3 : EuclideanSpace ℝ (Fin 4)) =
        (√2 / 2) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 3 1) →
        sphericalExteriorAngle p 2 = π / 2 := by
  intro p h0 h1 h2 h3
  have he : edgeEnds 2 = (0, 1) ∧ edgeEnds (2 + 3 : Fin 6) = (2, 3) := by decide
  simp only [sphericalExteriorAngle, he.1, he.2, h0, h1, h2, h3]
  rw [dihedralAngle_decompose _ (x' := (√2 / 2) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
    (y' := (√2 / 2) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))]
  · rw [(inner_eq_zero_iff_angle_eq_pi_div_two _ _).1
      (by simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left])]
    ring
  · exact Submodule.mem_span_pair.2 ⟨√2 / 2, 0, by simp [smul_add]⟩
  · exact Submodule.mem_span_pair.2 ⟨√2 / 2, 0, by simp [smul_add]⟩
  all_goals
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    simp [inner_add_left, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]

/-! ### Spherical volume -/

/-- The non-negative combinations of the vertices. -/
def vertexCone (p : Fin 4 → Metric.sphere (0 : E₄) 1) : Set E₄ :=
  {x | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • (p i : E₄)}

/-- The cone is a countable union of compact sets. -/
theorem measurableSet_vertexCone (p : Fin 4 → Metric.sphere (0 : E₄) 1) :
    MeasurableSet (vertexCone p) := by
  have : vertexCone p = ⋃ n : ℕ, (fun c : Fin 4 → ℝ => ∑ i, c i • (p i : E₄)) ''
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => (n : ℝ)) := by
    ext x
    simp only [vertexCone, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, c i)
      exact ⟨n, c, ⟨hc, fun i =>
        (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans hn⟩, rfl⟩
    · rintro ⟨n, c, hc, rfl⟩
      exact ⟨c, hc.1, rfl⟩
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (isCompact_Icc.image (by fun_prop)).measurableSet

/-- The volume is four times that of the cone in the unit ball. -/
theorem sphericalVolume_eq_cone (p : Fin 4 → Metric.sphere (0 : E₄) 1) :
    sphericalVolume p = 4 * (volume (vertexCone p ∩ Metric.ball 0 1)).toReal := by
  have hm : MeasurableSet {x : Metric.sphere (0 : E₄) 1 | (x : E₄) ∈ vertexCone p} :=
    measurable_subtype_coe (measurableSet_vertexCone p)
  have hsmul : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ vertexCone p, t • x ∈ vertexCone p := by
    rintro t ht x ⟨c, hc, rfl⟩
    exact ⟨fun i => t * c i, fun i => mul_nonneg ht (hc i), by simp [Finset.smul_sum, smul_smul]⟩
  have hcone : volume (Set.Ioo (0 : ℝ) 1 •
      ((↑) '' {x : Metric.sphere (0 : E₄) 1 | (x : E₄) ∈ vertexCone p} : Set E₄)) =
      volume (vertexCone p ∩ Metric.ball 0 1) := by
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : E₄))
      obtain ⟨⟨t, ht, -, ⟨⟨y, hy⟩, hy', rfl⟩, rfl⟩, hx2⟩ := hx
      refine absurd ⟨hsmul t ht.1.le y hy', ?_⟩ hx2
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact ht.2
    · refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : E₄))
      by_contra hne
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hne
      have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E₄) 1 := by simp [norm_smul, hn]
      exact hx.2 ⟨‖x‖, ⟨norm_pos_iff.2 hne, mem_ball_zero_iff.1 hx.1.2⟩, ‖x‖⁻¹ • x,
        ⟨⟨_, hs⟩, hsmul _ (by positivity) x hx.1.1, rfl⟩, by simp [smul_smul, hn]⟩
  change (((volume : Measure E₄).toSphere
    {x : Metric.sphere (0 : E₄) 1 | (x : E₄) ∈ vertexCone p}).toReal) = _
  rw [Measure.toSphere_apply' _ hm, hcone, finrank_euclideanSpace_fin, ENNReal.toReal_mul]
  simp

/-- Reordering the vertices does not change the volume. -/
theorem sphericalVolume_reorder (p : Fin 4 → Metric.sphere (0 : E₄) 1) (σ : Equiv.Perm (Fin 4)) :
    sphericalVolume (fun i => p (σ i)) = sphericalVolume p := by
  rw [sphericalVolume_eq_cone, sphericalVolume_eq_cone]
  congr 3
  refine congrArg (· ∩ _) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => c (σ.symm i), fun i => hc _, (Fintype.sum_equiv σ _ _ (fun i => by simp))⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => c (σ i), fun i => hc _, (Fintype.sum_equiv σ _ _ (fun i => rfl)).symm⟩

/-- An isometry of `ℝ⁴` does not change the volume. -/
theorem sphericalVolume_isometry (U : E₄ ≃ₗᵢ[ℝ] E₄) (p : Fin 4 → Metric.sphere (0 : E₄) 1) :
    sphericalVolume (fun i => ⟨U (p i), by simp⟩) = sphericalVolume p := by
  rw [sphericalVolume_eq_cone, sphericalVolume_eq_cone,
    ← U.measurePreserving.measure_preimage_equiv (f := U.toHomeomorph.toMeasurableEquiv)
      (vertexCone (fun i => ⟨U (p i), by simp⟩) ∩ Metric.ball 0 1)]
  congr 3
  ext x
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
    Set.mem_preimage, Set.mem_inter_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map,
    vertexCone, Set.mem_ofPred_eq, ← map_smul, ← map_sum, U.injective.eq_iff]

/-- Four points on one great sphere span no volume. -/
theorem sphericalVolume_coplanar (p : Fin 4 → Metric.sphere (0 : E₄) 1)
    (hp : ∀ i, (p i : E₄).ofLp 3 = 0) : sphericalVolume p = 0 := by
  have hW : volume (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (3 : Fin 4)) : Set E₄) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (3 : Fin 4)) := htop ▸ trivial
    simp at this
  rw [sphericalVolume_eq_cone,
    measure_mono_null (fun x hx => ?_) hW, ENNReal.toReal_zero, mul_zero]
  obtain ⟨⟨c, -, rfl⟩, -⟩ := hx
  simp [Fin.sum_univ_four, hp]

/-- The coordinate swap `0 ↔ 3`. -/
def swapThree : E₄ ≃ₗᵢ[ℝ] E₄ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 3)

/-- The oblique tetrahedron is half of the orthant: its volume is `π²/16`. -/
theorem sphericalVolume_oblique : sphericalVolume oblique = π ^ 2 / 16 := by
  have ho : vertexCone orthant = {x | ∀ i, 0 ≤ x.ofLp i} := by
    ext x
    refine ⟨fun ⟨c, hc, hx⟩ i => ?_, fun h => ⟨fun i => x.ofLp i, h, ?_⟩⟩
    · rw [hx]
      fin_cases i <;> simp [orthant, Fin.sum_univ_four, hc _]
    · ext i
      fin_cases i <;> simp [orthant, Fin.sum_univ_four]
  have hb : vertexCone oblique = {x | ∀ i, 0 ≤ x.ofLp i} ∩ {x | x.ofLp 3 ≤ x.ofLp 0} := by
    have hs : (0 : ℝ) < √2 / 2 := by positivity
    ext x
    refine ⟨fun ⟨c, hc, hx⟩ => ?_, fun ⟨h, h3⟩ =>
      ⟨![x.ofLp 0 - x.ofLp 3, x.ofLp 1, x.ofLp 2, x.ofLp 3 / (√2 / 2)], fun i => ?_, ?_⟩⟩
    · have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
      have h4 := mul_nonneg h3 hs.le
      refine ⟨fun i => ?_, ?_⟩
      · rw [hx]
        fin_cases i <;> simp [oblique, orthant, spherePoint, Fin.sum_univ_four] <;> linarith
      · simp only [Set.mem_ofPred_eq, hx]
        simp [oblique, orthant, spherePoint, Fin.sum_univ_four]
        linarith
    · fin_cases i
      · simpa using h3
      · simpa using h 1
      · simpa using h 2
      · simpa using div_nonneg (h 3) hs.le
    · ext i
      fin_cases i <;> simp [oblique, orthant, spherePoint, Fin.sum_univ_four]
  have hdiag : volume {x : E₄ | x.ofLp 3 = x.ofLp 0} = 0 := by
    have : {x : E₄ | x.ofLp 3 = x.ofLp 0} = (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ)
        (3 : Fin 4) - EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 4)) : Set E₄) := by
      ext x
      simp [sub_eq_zero]
    rw [this]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ)
        (3 : Fin 4) - EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 4)) := htop ▸ trivial
    simp at this
  have hswap : volume ((vertexCone orthant ∩ Metric.ball 0 1) \ {x | x.ofLp 3 ≤ x.ofLp 0}) =
      volume (vertexCone oblique ∩ Metric.ball 0 1) := by
    rw [← swapThree.measurePreserving.measure_preimage_equiv
      (f := swapThree.toHomeomorph.toMeasurableEquiv) (vertexCone oblique ∩ Metric.ball 0 1)]
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx => ?_) hdiag
      exfalso
      obtain ⟨⟨⟨hx1, hball⟩, hlt⟩, hn⟩ := hx
      rw [ho] at hx1
      refine hn ?_
      simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
        Set.mem_preimage, Set.mem_inter_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map, hb,
        Set.mem_ofPred_eq]
      refine ⟨⟨fun i => ?_, ?_⟩, mem_ball_zero_iff.1 hball⟩
      · simpa [swapThree, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using hx1 _
      · simp [swapThree, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
        exact (not_le.1 hlt).le
    · refine measure_mono_null (fun x hx => ?_) hdiag
      obtain ⟨hx1, hn⟩ := hx
      simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
        Set.mem_preimage, Set.mem_inter_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map, hb,
        Set.mem_ofPred_eq] at hx1
      obtain ⟨⟨hpos, hle⟩, hball⟩ := hx1
      simp [swapThree, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] at hle
      refine le_antisymm (not_lt.1 fun hlt => hn ⟨⟨?_, mem_ball_zero_iff.2 hball⟩, not_le.2 hlt⟩)
        hle
      rw [ho]
      intro i
      simpa [swapThree, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using
        hpos (Equiv.swap 0 3 i)
  have hadd : 2 * volume (vertexCone oblique ∩ Metric.ball 0 1) =
      volume (vertexCone orthant ∩ Metric.ball 0 1) := by
    rw [← measure_inter_add_sdiff (μ := volume) (vertexCone orthant ∩ Metric.ball 0 1)
      (measurableSet_le (f := fun x : E₄ => x.ofLp 3) (g := fun x => x.ofLp 0)
        (by fun_prop) (by fun_prop)), hswap, two_mul]
    congr 2
    rw [hb, ho, Set.inter_right_comm]
  have h := sphericalVolume_orthant
  rw [sphericalVolume_eq_cone, ← hadd, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  rw [sphericalVolume_eq_cone]
  linarith

end Tetrahedron.Sanity

end
