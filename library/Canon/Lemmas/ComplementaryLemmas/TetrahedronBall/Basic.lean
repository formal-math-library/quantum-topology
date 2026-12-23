/-
A homeomorphism from the standard tetrahedron onto the closed unit ball.
-/
import Canon.Lemmas.SimplicialComplex.StellarPoint
import Canon.Lemmas.SimplicialComplex.ImageBoundary
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold

/-!
# The tetrahedron as a ball

The standard tetrahedron in `ℝ⁴`, stored as a single simplex with its faces, is mapped onto the
closed unit ball of `ℝ³` by an explicit homeomorphism.

## Main definitions

* `ComplementaryLemmas.TetrahedronBall.complex`: the tetrahedron with all its faces.
* `ComplementaryLemmas.TetrahedronBall.toClosedBall`: the homeomorphism onto the closed unit ball.
* `ComplementaryLemmas.TetrahedronBall.tetrahedron`: the closed unit ball as a piecewise linear manifold
  that is given as a single tetrahedron.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- Finitely supported functions on four points as points of Euclidean space. -/
def coords : (Fin (3 + 1) →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).trans (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm

/-- The coordinates are the values of the function. -/
@[simp]
theorem coords_apply (x : Fin (3 + 1) →₀ ℝ) (i : Fin 4) : coords x i = x i := rfl

open scoped Classical in
/-- The standard tetrahedron in `ℝ⁴` with all its faces. -/
def complex : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (stdSimplex 3).imageOfInjOn coords.toLinearMap coords.injective.injOn

/-- The tetrahedron consists of the points with nonnegative coordinates of sum one. -/
theorem mem_space (p : EuclideanSpace ℝ (Fin 4)) : p ∈ complex.space ↔
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  classical
  rw [complex, space_imageOfInjOn]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact sum_eq_one_of_mem_space_onFinsupp hz
  · rintro ⟨h0, h1⟩
    refine ⟨coords.symm p, (mem_space_onFinsupp _ _).2
      ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_, ?_⟩, coords.apply_symm_apply p⟩
    · intro j; exact h0 j
    · exact h1
    · intro j hj; exact absurd (Finset.mem_univ j) hj

/-- In the standard tetrahedron the faces disjoint from a vertex that span a face with it are
those of the opposite triangle. -/
theorem link_stdSimplex_three_aux : ∀ (k : Fin 4) (u : Finset (Fin 4)),
    (∃ w : Finset (Fin 3), w.Nonempty ∧ w.image k.succAbove = u) ↔
      u.Nonempty ∧ Disjoint {k} u ∧ ({k} ∪ u).Nonempty := by
  decide

/-- The standard tetrahedron is a combinatorial manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex_three :
    (stdSimplex 3).IsCombinatorialManifoldWithBoundary 3 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [SimplicialComplex.stdSimplex, link_single_onFinsupp ⊤
    ((⊤ : PreAbstractSimplicialComplex (Fin 3)).map k.succAbove) k (link_stdSimplex_three_aux k)]
  exact Or.inr (nonempty_plEquiv_onFinsupp_map ⊤ (Fin.succAbove_right_injective (p := k)))

open scoped Classical in
/-- The tetrahedron is a combinatorial manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary : complex.IsCombinatorialManifoldWithBoundary 3 :=
  isCombinatorialManifoldWithBoundary_stdSimplex_three.imageOfInjOn _ coords.injective

/-! ### The projection to space -/

/-- The linear map of `ℝ⁴` to `ℝ³` which takes the basis vectors to the vertices of a regular
tetrahedron with centre `0`. -/
def toSpace : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0 + p 1 - p 2 - p 3, p 0 - p 1 + p 2 - p 3, p 0 - p 1 - p 2 + p 3]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp <;> ring }

/-- The coordinates of the image of a point. -/
theorem toSpace_apply (p : EuclideanSpace ℝ (Fin 4)) : toSpace p =
    !₂[p 0 + p 1 - p 2 - p 3, p 0 - p 1 + p 2 - p 3, p 0 - p 1 - p 2 + p 3] := rfl

/-- The linear section of `toSpace` whose values have coordinate sum `0`. -/
def lift : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[(y 0 + y 1 + y 2) / 4, (y 0 - y 1 - y 2) / 4, (-y 0 + y 1 - y 2) / 4,
        (-y 0 - y 1 + y 2) / 4]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp <;> ring }

/-- The coordinates of the lift of a point. -/
theorem lift_apply (y : EuclideanSpace ℝ (Fin 3)) : lift y =
    !₂[(y 0 + y 1 + y 2) / 4, (y 0 - y 1 - y 2) / 4, (-y 0 + y 1 - y 2) / 4,
        (-y 0 - y 1 + y 2) / 4] := rfl

/-- `lift` is a section of `toSpace`. -/
@[simp]
theorem toSpace_lift (y : EuclideanSpace ℝ (Fin 3)) : toSpace (lift y) = y := by
  ext i
  fin_cases i <;> simp [toSpace_apply, lift_apply] <;> ring

/-- The lift of a point has coordinate sum `0`. -/
theorem sum_lift (y : EuclideanSpace ℝ (Fin 3)) : ∑ i, lift y i = 0 := by
  simp [lift_apply, Fin.sum_univ_four]
  ring

/-- The centre of the tetrahedron. -/
def centre : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => 4⁻¹

/-- The coordinates of the centre are `1/4`. -/
@[simp]
theorem centre_apply (i : Fin 4) : centre i = 4⁻¹ := rfl

/-- The centre goes to the origin. -/
@[simp]
theorem toSpace_centre : toSpace centre = 0 := by
  ext i
  fin_cases i <;> simp [toSpace_apply]

/-- On points of coordinate sum `1` the map `toSpace` is inverted by `lift` and the centre. -/
theorem lift_toSpace {p : EuclideanSpace ℝ (Fin 4)} (hp : ∑ i, p i = 1) :
    lift (toSpace p) = p - centre := by
  rw [Fin.sum_univ_four] at hp
  ext i
  fin_cases i <;> simp [toSpace_apply, lift_apply] <;> linarith

/-! ### The homeomorphism onto the ball -/

/-- The least coordinate of a point of `ℝ⁴`. -/
def least (p : EuclideanSpace ℝ (Fin 4)) : ℝ := min (min (p 0) (p 1)) (min (p 2) (p 3))

/-- The least coordinate is continuous. -/
theorem continuous_least : Continuous least := by
  unfold least
  fun_prop

/-- The least coordinate is at most each coordinate. -/
theorem least_le (p : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : least p ≤ p i := by
  fin_cases i <;> simp [least]

/-- A number is at most the least coordinate when it is at most each coordinate. -/
theorem le_least_iff {p : EuclideanSpace ℝ (Fin 4)} {c : ℝ} : c ≤ least p ↔ ∀ i, c ≤ p i :=
  ⟨fun h i => h.trans (least_le p i), fun h => by simp [least, h]⟩

/-- One of the coordinates is the least. -/
theorem exists_eq_least (p : EuclideanSpace ℝ (Fin 4)) : ∃ i, p i = least p := by
  unfold least
  rcases min_choice (min (p 0) (p 1)) (min (p 2) (p 3)) with h | h <;> rw [h]
  · rcases min_choice (p 0) (p 1) with h | h <;> rw [h]
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · rcases min_choice (p 2) (p 3) with h | h <;> rw [h]
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The coordinate `i` is the least when it is at most each coordinate. -/
theorem least_eq_iff {p : EuclideanSpace ℝ (Fin 4)} {i : Fin 4} : least p = p i ↔ ∀ j, p i ≤ p j :=
  ⟨fun h j => h ▸ least_le p j, fun h => le_antisymm (least_le p i) (le_least_iff.2 h)⟩

/-- The least coordinate of a point of the ray from the centre in the direction `v`. -/
theorem least_centre_add_smul {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin 4)) :
    least (centre + s • v) = 4⁻¹ + s * least v := by
  refine le_antisymm ?_ (le_least_iff.2 fun i => ?_)
  · obtain ⟨i, hi⟩ := exists_eq_least v
    refine (least_le _ i).trans (le_of_eq ?_)
    simp [hi]
  · simpa using mul_le_mul_of_nonneg_left (least_le v i) hs

/-- The square of the factor by which a point of the tetrahedron is scaled. -/
def size (p : EuclideanSpace ℝ (Fin 4)) : ℝ := ‖toSpace p‖ ^ 2 + 4 * least p

/-- The square of the scaling factor is continuous. -/
theorem continuous_size : Continuous size := by
  have := continuous_least
  unfold size
  fun_prop

/-- The square of the scaling factor is positive on the tetrahedron. -/
theorem size_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) : 0 < size p := by
  obtain ⟨h0, h1⟩ := (mem_space p).1 hp
  have hl : 0 ≤ least p := le_least_iff.2 h0
  refine lt_of_le_of_ne (by unfold size; positivity) fun h => ?_
  have h2 : ‖toSpace p‖ ^ 2 = 0 := by unfold size at h; nlinarith [sq_nonneg ‖toSpace p‖]
  have h3 : least p = 0 := by unfold size at h; nlinarith [sq_nonneg ‖toSpace p‖]
  have h4 : p = centre := by
    rw [← sub_eq_zero, ← lift_toSpace h1, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2),
      map_zero]
  rw [h4] at h3
  norm_num [least] at h3

/-- The map of the tetrahedron onto the ball. -/
def toBall (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) := (√(size p))⁻¹ • toSpace p

/-- The image of the tetrahedron lies in the ball. -/
theorem norm_toBall_le {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) : ‖toBall p‖ ≤ 1 :=
    by
  have h := size_pos hp
  have hl : 0 ≤ least p := le_least_iff.2 ((mem_space p).1 hp).1
  rw [toBall, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_le_one₀ (Real.sqrt_pos.2 h)]
  refine Real.le_sqrt_of_sq_le ?_
  unfold size
  linarith

/-- The reciprocal of the factor by which a point of the ball is scaled. -/
def depth (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    -(2 * least (lift y)) + √(4 * least (lift y) ^ 2 + 1 - ‖y‖ ^ 2)

/-- The least coordinate of a lift is at most `0`. -/
theorem least_lift_nonpos (y : EuclideanSpace ℝ (Fin 3)) : least (lift y) ≤ 0 := by
  have h := sum_lift y
  rw [Fin.sum_univ_four] at h
  have := least_le (lift y)
  linarith [this 0, this 1, this 2, this 3]

/-- The reciprocal factor is continuous. -/
theorem continuous_depth : Continuous depth := by
  have := continuous_least
  unfold depth
  fun_prop

/-- The reciprocal factor is positive. -/
theorem depth_pos (y : EuclideanSpace ℝ (Fin 3)) : 0 < depth y := by
  have h0 := least_lift_nonpos y
  have h1 := Real.sqrt_nonneg (4 * least (lift y) ^ 2 + 1 - ‖y‖ ^ 2)
  refine lt_of_le_of_ne (by unfold depth; linarith) fun h => ?_
  have h2 : least (lift y) = 0 := by unfold depth at h; linarith
  have h3 : √(4 * least (lift y) ^ 2 + 1 - ‖y‖ ^ 2) = 0 := by unfold depth at h; linarith
  have h4 : y = 0 := by
    rw [← toSpace_lift y]
    suffices lift y = 0 by rw [this, map_zero]
    have hs := sum_lift y
    rw [Fin.sum_univ_four] at hs
    have := least_le (lift y)
    ext i
    have h5 := this 0
    have h6 := this 1
    have h7 := this 2
    have h8 := this 3
    fin_cases i <;> simp <;> linarith
  rw [h4] at h3
  norm_num [h2, least] at h3

/-- The quadratic equation of the reciprocal factor. -/
theorem depth_sq {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) :
    depth y ^ 2 = -(4 * least (lift y)) * depth y + (1 - ‖y‖ ^ 2) := by
  have h : 0 ≤ 4 * least (lift y) ^ 2 + 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y, hy]
  have := Real.sq_sqrt h
  unfold depth
  nlinarith

/-- The map of the ball onto the tetrahedron. -/
def ofBall (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
    centre + (depth y)⁻¹ • lift y

/-- The ball goes into the tetrahedron. -/
theorem ofBall_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : ofBall y ∈ complex.space := by
  have hd := depth_pos y
  refine (mem_space _).2 ⟨le_least_iff.1 ?_, ?_⟩
  · rw [ofBall, least_centre_add_smul (by positivity)]
    have h : -(4 * least (lift y)) ≤ depth y := by
      have h1 : -(2 * least (lift y)) ≤ √(4 * least (lift y) ^ 2 + 1 - ‖y‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg y])
      unfold depth
      linarith
    have h2 : (depth y)⁻¹ * -(4 * least (lift y)) ≤ 1 := by
      rwa [inv_mul_le_one₀ hd]
    linarith
  · have := sum_lift y
    simp [ofBall, Finset.sum_add_distrib, ← Finset.mul_sum, this]

/-- The scaling factor at the image of a point of the ball. -/
theorem size_ofBall {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : size (ofBall y) =
    (depth y)⁻¹ ^ 2 := by
  have hd := depth_pos y
  have h2 := depth_sq hy
  have h1 : toSpace (ofBall y) = (depth y)⁻¹ • y := by simp [ofBall]
  rw [size, h1, ofBall, least_centre_add_smul (by positivity), norm_smul, norm_inv,
    Real.norm_of_nonneg hd.le]
  field_simp
  linarith

/-- Going from the ball to the tetrahedron and back is the identity. -/
theorem toBall_ofBall {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ 1) : toBall (ofBall y) = y := by
  have hd := depth_pos y
  have h1 : toSpace (ofBall y) = (depth y)⁻¹ • y := by simp [ofBall]
  rw [toBall, size_ofBall hy, Real.sqrt_sq (by positivity), h1, inv_inv, smul_smul,
    mul_inv_cancel₀ hd.ne', one_smul]

/-- The reciprocal factor at the image of a point of the tetrahedron. -/
theorem depth_toBall {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) : depth (toBall p) =
    (√(size p))⁻¹ := by
  have hs := size_pos hp
  have hr := Real.sqrt_pos.2 hs
  have hsq := Real.sq_sqrt hs.le
  have h1 := ((mem_space p).1 hp).2
  have hl : 0 ≤ least p := le_least_iff.2 ((mem_space p).1 hp).1
  have h2 : least (lift (toBall p)) = (√(size p))⁻¹ * (least p - 4⁻¹) := by
    have h3 := least_centre_add_smul (s := √(size p)) hr.le (lift (toBall p))
    rw [toBall, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, lift_toSpace h1,
      add_sub_cancel] at h3
    rw [toBall, map_smul, lift_toSpace h1, eq_inv_mul_iff_mul_eq₀ hr.ne']
    linarith
  have h3 : ‖toBall p‖ ^ 2 = (√(size p))⁻¹ ^ 2 * ‖toSpace p‖ ^ 2 := by
    rw [toBall, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hr.le]
  have h4 : 4 * least (lift (toBall p)) ^ 2 + 1 - ‖toBall p‖ ^ 2 =
      ((√(size p))⁻¹ * (2 * (least p + 4⁻¹))) ^ 2 := by
    rw [h2, h3]
    field_simp
    rw [hsq]
    unfold size
    ring
  rw [depth, h4, Real.sqrt_sq (by positivity), h2]
  ring

/-- Going from the tetrahedron to the ball and back is the identity. -/
theorem ofBall_toBall {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) :
    ofBall (toBall p) = p := by
  have hr := Real.sqrt_pos.2 (size_pos hp)
  rw [ofBall, depth_toBall hp, inv_inv, toBall, map_smul, smul_smul, mul_inv_cancel₀ hr.ne',
    one_smul, lift_toSpace ((mem_space p).1 hp).2, add_sub_cancel]

/-- **The tetrahedron is a ball.** -/
def toClosedBall : complex.space ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p := ⟨toBall p, mem_closedBall_zero_iff.2 (norm_toBall_le p.2)⟩
  invFun y := ⟨ofBall y, ofBall_mem (mem_closedBall_zero_iff.1 y.2)⟩
  left_inv p := Subtype.ext (ofBall_toBall p.2)
  right_inv y := Subtype.ext (toBall_ofBall (mem_closedBall_zero_iff.1 y.2))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀ ?_ fun p => (Real.sqrt_pos.2 (size_pos p.2)).ne') ?_
    · exact (continuous_size.comp continuous_subtype_val).sqrt
    · exact toSpace.continuous.comp continuous_subtype_val
  continuous_invFun := by
    have h : Continuous ofBall := continuous_const.add
      ((continuous_depth.inv₀ fun y => (depth_pos y).ne').smul lift.continuous)
    exact (h.comp continuous_subtype_val).subtype_mk _

open scoped Classical in
/-- The closed unit ball, given as a single tetrahedron. -/
def tetrahedron : PLManifold 3 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  N := 4
  complex := complex
  isCombinatorialManifoldWithBoundary := isCombinatorialManifoldWithBoundary
  homeo := toClosedBall

end ComplementaryLemmas.TetrahedronBall
