import Canon.Bordism.Higher.LinearAction.Sanity
import Canon.Bordism.Higher.SignedPoint
import Canon.Geometry.Manifold.Bordism.Corners.Duality
import Canon.Lemmas.Bordism.Higher.LinearAction

/-!
# Tests of the `+` point and the `−` point

The matrix of a sign is computed: its entries, its action on vectors, its determinant, which
is the sign, and its products; it is orthogonal, and the matrix of the sign `−` is the
reflection in the hyperplane orthogonal to the first coordinate vector.  The `+` point is the
point with its standard framing, and the `−` point is another object with the same underlying
manifold; the graphs of their framings are computed, in general and over the centre of the
interval and of the square; the reflection exchanges the two points, and both lie in the orbit
of the point under the orthogonal group.

The reversed coordinate is the first.  The unit cube with the framing reversed on another
coordinate is a third object, neither the `+` point nor the `−` point, and the choice is
harmless: that object is joined to the `−` point by an edge of the space of objects.  The
choice is the one for which the framings of the two points of one dimension extend to those of
the next, the new direction being the last coordinate.  The `−` point of the model of framed
points, whose summands are listed in the order of the source, has the same frame with the
coordinates read in the reverse order.
-/

namespace HigherBord

namespace SignedPointSanity

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle

open HigherCat

variable (l : ℕ) [NeZero l]

/-! ### The matrix of a sign -/

/-- The entries of the matrix of a sign. -/
theorem firstSignMatrix_apply (ε : ℤˣ) (i j : Fin l) :
    (firstSignMatrix l ε : Matrix (Fin l) (Fin l) ℝ) i j =
      if i = j then (if i = 0 then ((ε : ℤ) : ℝ) else 1) else 0 := by
  show Matrix.diagonal _ i j = _
  rw [Matrix.diagonal_apply]

/-- The matrix of a sign multiplies the first coordinate of a vector by the sign and keeps the
other coordinates. -/
theorem firstSignMatrix_mulVec (ε : ℤˣ) (w : Fin l → ℝ) :
    (firstSignMatrix l ε : Matrix (Fin l) (Fin l) ℝ).mulVec w =
      fun i => if i = 0 then ((ε : ℤ) : ℝ) * w i else w i := by
  funext i
  show (Matrix.diagonal _).mulVec w i = _
  rw [Matrix.mulVec_diagonal]
  split_ifs
  · rfl
  · exact one_mul _

/-- The matrix of the sign `+` is the unit matrix. -/
theorem firstSignMatrix_one : firstSignMatrix l 1 = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

/-- The matrix of a product of signs is the product of the matrices. -/
theorem firstSignMatrix_mul (ε ε' : ℤˣ) :
    firstSignMatrix l (ε * ε') = firstSignMatrix l ε * firstSignMatrix l ε' := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs
  · rw [Units.val_mul, Int.cast_mul]
  · exact (mul_one 1).symm

/-- The matrix of the sign `−` is not the unit matrix: its first entry is `-1`. -/
theorem firstSignMatrix_neg_one_ne : firstSignMatrix l (-1) ≠ 1 := by
  intro h
  have h' := congrArg (fun g : Matrix.GeneralLinearGroup (Fin l) ℝ =>
    (g : Matrix (Fin l) (Fin l) ℝ) 0 0) h
  simp only [firstSignMatrix_apply, Units.val_one, Matrix.one_apply_eq, if_true] at h'
  norm_num at h'

/-- The matrices of the two signs are different. -/
theorem firstSignMatrix_injective : Function.Injective (firstSignMatrix l) := by
  intro ε ε' h
  have h' := congrArg (fun g : Matrix.GeneralLinearGroup (Fin l) ℝ =>
    (g : Matrix (Fin l) (Fin l) ℝ) 0 0) h
  simp only [firstSignMatrix_apply, if_true] at h'
  exact Units.ext (Int.cast_injective h')

/-- The determinant of the matrix of a sign is the sign: the matrix of the sign `−` reverses
the orientation. -/
theorem det_firstSignMatrix (ε : ℤˣ) :
    (firstSignMatrix l ε : Matrix (Fin l) (Fin l) ℝ).det = ((ε : ℤ) : ℝ) := by
  show (Matrix.diagonal _).det = _
  rw [Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin l)]
  simp

/-! ### The two points -/

/-- The signed point is the point with its framing changed by the matrix of the sign. -/
theorem signedPoint_eq_reframe (ε : ℤˣ) :
    PBordFrGamma.signedPoint l ε =
      StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix l ε))
        (PBordFrGamma.point l) :=
  rfl

/-- The `+` point is the point with its standard framing. -/
theorem signedPoint_one : PBordFrGamma.signedPoint l 1 = PBordFrGamma.point l := by
  rw [signedPoint_eq_reframe, firstSignMatrix_one]
  exact StableStrTuple.reframe_one (PBordFrGamma.point l)

/-- The `+` point and the `−` point are the unit cube with a framing: over each point of the
open unit cube every vector `w` of `ℝ^l` is a tangent vector, and the framing of the point of
sign `ε` sends it to the vector with the first coordinate `ε w_1` and with the other
coordinates those of `w`. -/
theorem mem_signedPoint_graph (ε : ℤˣ)
    (z : GraphInf (EuclideanSpace ℝ (Fin l)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin l)))
      l 0) :
    z ∈ (PBordFrGamma.signedPoint l ε).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2
          (fun i => if i = 0 then ((ε : ℤ) : ℝ) * z.1.2.2 i else z.1.2.2 i)⟩ := by
  rw [← firstSignMatrix_mulVec]
  exact PBordFrGamma.mem_reframe_point_graph l (firstSignMatrix l ε) z

/-- The `−` point is not the `+` point. -/
theorem signedPoint_neg_one_ne : PBordFrGamma.signedPoint l (-1) ≠ PBordFrGamma.point l :=
  PBordFrGamma.reframe_point_ne l (firstSignMatrix_neg_one_ne l)

/-- The two signs give two different objects. -/
theorem signedPoint_injective : Function.Injective (PBordFrGamma.signedPoint l) :=
  fun _ _ h => firstSignMatrix_injective l (PBordFrGamma.reframe_point_injective l h)

/-- The `+` point and the `−` point are the same manifold: the signed points have the
underlying bordism of the point. -/
theorem forget_signedPoint (ε : ℤˣ) :
    (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin l))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin l))) l l).app (1 : ℕ)).app
          (op (zeroIndex l))).app (op ⦋0⦌) (PBordFrGamma.signedPoint l ε) =
      (((PBordStrGamma.forget (EuclideanSpace ℝ (Fin l))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin l))) l l).app (1 : ℕ)).app
          (op (zeroIndex l))).app (op ⦋0⦌) (PBordFrGamma.point l) :=
  StableStrTuple.forget_reframe _ (PBordFrGamma.point l)

/-- Reversing the framing of a signed point on the first coordinate gives the point of the
other sign: the matrix of a sign sends the point of the sign `ε'` to the point of the product
of the signs. -/
theorem smul_signedPoint (ε ε' : ℤˣ) :
    (((PBordFrGamma.glMod l l).obj (1 : ℕ)).obj (op (zeroIndex l))).mod.smul.app (op ⦋0⦌)
        (LinearActionSanity.vertexAt (firstSignMatrix l ε), PBordFrGamma.signedPoint l ε') =
      PBordFrGamma.signedPoint l (ε * ε') := by
  rw [signedPoint_eq_reframe l (ε * ε'), firstSignMatrix_mul]
  exact (StableStrTuple.reframe_mul (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix l ε))
    (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix l ε')) (PBordFrGamma.point l)).symm

/-- The reflection sends the `−` point back to the `+` point. -/
theorem smul_signedPoint_neg_one :
    (((PBordFrGamma.glMod l l).obj (1 : ℕ)).obj (op (zeroIndex l))).mod.smul.app (op ⦋0⦌)
        (LinearActionSanity.vertexAt (firstSignMatrix l (-1)),
          PBordFrGamma.signedPoint l (-1)) =
      PBordFrGamma.point l := by
  rw [smul_signedPoint, ← signedPoint_one]
  rfl

/-! ### Reflections in other directions -/

/-- The reflection of `ℝ^l` in the hyperplane orthogonal to a unit vector `v`, as an invertible
matrix: the matrix `1 - 2 v vᵀ`, which is its own inverse. -/
noncomputable def hyperplaneReflection {l : ℕ} (v : Fin l → ℝ) (hv : v ⬝ᵥ v = 1) :
    Matrix.GeneralLinearGroup (Fin l) ℝ :=
  have h : (1 - 2 • Matrix.vecMulVec v v) * (1 - 2 • Matrix.vecMulVec v v) = 1 := by
    have hP : Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
      rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
    have h1 : (1 - 2 • Matrix.vecMulVec v v) * (1 - 2 • Matrix.vecMulVec v v) =
        1 - 4 • Matrix.vecMulVec v v + 4 • (Matrix.vecMulVec v v * Matrix.vecMulVec v v) := by
      noncomm_ring
    rw [h1, hP, sub_add_cancel]
  ⟨1 - 2 • Matrix.vecMulVec v v, 1 - 2 • Matrix.vecMulVec v v, h, h⟩

/-- The entries of the reflection in the hyperplane orthogonal to a unit vector. -/
theorem hyperplaneReflection_apply {l : ℕ} (v : Fin l → ℝ) (hv : v ⬝ᵥ v = 1) (i j : Fin l) :
    (hyperplaneReflection v hv : Matrix (Fin l) (Fin l) ℝ) i j =
      (if i = j then 1 else 0) - 2 * (v i * v j) := by
  show (1 - 2 • Matrix.vecMulVec v v : Matrix (Fin l) (Fin l) ℝ) i j = _
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, nsmul_eq_mul]
  norm_num

/-- The reflection of `ℝ^l` that negates the coordinate of index `j` only: the reflection in
the hyperplane orthogonal to the `j`-th coordinate vector. -/
noncomputable def coordReflection {l : ℕ} (j : Fin l) : Matrix.GeneralLinearGroup (Fin l) ℝ :=
  hyperplaneReflection (Pi.single j 1) (by simp)

/-- The entries of the reflection in a coordinate: the diagonal matrix with the entry `-1` at
the index `j` and the entry `1` at the others. -/
theorem coordReflection_apply {l : ℕ} (j i i' : Fin l) :
    (coordReflection j : Matrix (Fin l) (Fin l) ℝ) i i' =
      if i = i' then (if i = j then -1 else 1) else 0 := by
  unfold coordReflection
  rw [hyperplaneReflection_apply]
  by_cases h : i = i'
  · subst h
    by_cases h' : i = j
    · subst h'
      norm_num
    · simp [h']
  · by_cases h' : i = j
    · subst h'
      simp [h, Ne.symm h]
    · simp [h, h']

/-- The matrix of the sign `−` is the reflection in the hyperplane orthogonal to the first
coordinate vector: the matrix `1 - 2 e₁ e₁ᵀ`. -/
theorem firstSignMatrix_neg_one : firstSignMatrix l (-1) = coordReflection (0 : Fin l) := by
  refine Units.ext (Matrix.ext fun i i' => ?_)
  rw [firstSignMatrix_apply, coordReflection_apply]
  norm_num

/-- A reflection in a coordinate other than the first is the matrix of neither sign. -/
theorem coordReflection_ne_firstSignMatrix {j : Fin l} (hj : j ≠ 0) (ε : ℤˣ) :
    coordReflection j ≠ firstSignMatrix l ε := by
  intro h
  have h' := congrArg (fun g : Matrix.GeneralLinearGroup (Fin l) ℝ =>
    (g : Matrix (Fin l) (Fin l) ℝ) j j) h
  simp only [firstSignMatrix_apply, coordReflection_apply, if_true, if_neg hj] at h'
  norm_num at h'

/-- The unit cube with the framing reversed on a coordinate other than the first is neither the
`+` point nor the `−` point. -/
theorem smul_coordReflection_point_ne {j : Fin l} (hj : j ≠ 0) (ε : ℤˣ) :
    (((PBordFrGamma.glMod l l).obj (1 : ℕ)).obj (op (zeroIndex l))).mod.smul.app (op ⦋0⦌)
        (LinearActionSanity.vertexAt (coordReflection j), PBordFrGamma.point l) ≠
      PBordFrGamma.signedPoint l ε :=
  fun h => coordReflection_ne_firstSignMatrix l hj ε (PBordFrGamma.reframe_point_injective l h)

/-- The reflection in the hyperplane orthogonal to a unit vector depends on the vector only. -/
theorem hyperplaneReflection_congr {l : ℕ} {v w : Fin l → ℝ} (h : v = w) (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) : hyperplaneReflection v hv = hyperplaneReflection w hw := by
  subst h
  rfl

/-- The vector of the plane of the first and the `j`-th coordinate at the angle `θ` from the
first coordinate vector. -/
noncomputable def planeVector (j : Fin l) (θ : ℝ) : Fin l → ℝ :=
  Real.cos θ • Pi.single 0 1 + Real.sin θ • Pi.single j 1

/-- The vectors of the plane of the first and of another coordinate are unit vectors. -/
theorem planeVector_dotProduct {j : Fin l} (hj : j ≠ 0) (θ : ℝ) :
    planeVector l j θ ⬝ᵥ planeVector l j θ = 1 := by
  unfold planeVector
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj,
    Pi.single_eq_of_ne (Ne.symm hj), smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [← sq, ← sq]
  exact Real.cos_sq_add_sin_sq θ

/-- The path of reflections from the reflection in the first coordinate to the reflection in
another coordinate `j`: at the parameter `s` the reflection in the hyperplane orthogonal to the
vector of the plane of the two coordinates at the angle `s_1 π / 2`. -/
noncomputable def reflectionPath {j : Fin l} (hj : j ≠ 0) :
    C(ExtSimplex 1, Matrix.GeneralLinearGroup (Fin l) ℝ) where
  toFun s := hyperplaneReflection (planeVector l j (s.1 1 * (Real.pi / 2)))
    (planeVector_dotProduct l hj _)
  continuous_toFun := by
    have hθ : Continuous fun s : ExtSimplex 1 => s.1 1 * (Real.pi / 2) :=
      ((continuous_apply 1).comp continuous_subtype_val).mul continuous_const
    have hv : Continuous fun s : ExtSimplex 1 => planeVector l j (s.1 1 * (Real.pi / 2)) :=
      ((Real.continuous_cos.comp hθ).smul continuous_const).add
        ((Real.continuous_sin.comp hθ).smul continuous_const)
    have hA : Continuous fun s : ExtSimplex 1 =>
        (1 - 2 • Matrix.vecMulVec (planeVector l j (s.1 1 * (Real.pi / 2)))
          (planeVector l j (s.1 1 * (Real.pi / 2))) : Matrix (Fin l) (Fin l) ℝ) :=
      continuous_const.sub ((hv.matrix_vecMulVec hv).const_smul 2)
    exact Units.continuous_iff.2 ⟨hA, hA⟩

/-- The path of reflections starts at the matrix of the sign `−`. -/
theorem reflectionPath_vertex_zero {j : Fin l} (hj : j ≠ 0) :
    reflectionPath l hj (ExtSimplex.vertex 0) = firstSignMatrix l (-1) := by
  rw [firstSignMatrix_neg_one]
  have h : planeVector l j ((ExtSimplex.vertex 0 : ExtSimplex 1).1 1 * (Real.pi / 2)) =
      Pi.single 0 1 := by
    show planeVector l j ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 * (Real.pi / 2)) = _
    unfold planeVector
    simp
  exact hyperplaneReflection_congr h (planeVector_dotProduct l hj _) _

/-- The path of reflections ends at the reflection in the coordinate `j`. -/
theorem reflectionPath_vertex_one {j : Fin l} (hj : j ≠ 0) :
    reflectionPath l hj (ExtSimplex.vertex 1) = coordReflection j := by
  have h : planeVector l j ((ExtSimplex.vertex 1 : ExtSimplex 1).1 1 * (Real.pi / 2)) =
      Pi.single j 1 := by
    show planeVector l j ((Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 * (Real.pi / 2)) = _
    unfold planeVector
    simp
  exact hyperplaneReflection_congr h (planeVector_dotProduct l hj _) _

/-- The choice of the reversed coordinate is harmless: the unit cube with the framing reversed
on any other coordinate is joined to the `−` point by an edge of the space of objects, along
which the framing is reversed in a direction that turns from the first coordinate to the
other. -/
theorem exists_edge_signedPoint_coordReflection {j : Fin l} (hj : j ≠ 0) :
    ∃ e : (NUpleSimplicialSpace.core ((PBordFrGamma l l).obj (1 : ℕ))) _⦋1⦌,
      (NUpleSimplicialSpace.core ((PBordFrGamma l l).obj (1 : ℕ))).δ 1 e =
          PBordFrGamma.signedPoint l (-1) ∧
        (NUpleSimplicialSpace.core ((PBordFrGamma l l).obj (1 : ℕ))).δ 0 e =
          (((PBordFrGamma.glMod l l).obj (1 : ℕ)).obj (op (zeroIndex l))).mod.smul.app
            (op ⦋0⦌) (LinearActionSanity.vertexAt (coordReflection j), PBordFrGamma.point l) := by
  obtain ⟨e, h1, h0⟩ := LinearActionSanity.exists_edge_smul_point l (reflectionPath l hj)
  refine ⟨e, ?_, ?_⟩
  · rw [h1, reflectionPath_vertex_zero]
    rfl
  · rw [h0, reflectionPath_vertex_one]

/-! ### Examples -/

/-- The `−` point of dimension one is the open unit interval with the reversed framing: over
its centre the tangent vector `a` is sent to `-a`. -/
theorem neg_point_one (a : ℝ) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => a)),
        ⟨PUnit.unit, WithLp.toLp 2 (fun _ => -a)⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          1 0) ∈ (PBordFrGamma.signedPoint 1 (-1)).1.2 0 := by
  rw [mem_signedPoint_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (fun _ => -a : Fin 1 → ℝ) =
      fun i => if i = 0 then (((-1 : ℤˣ) : ℤ) : ℝ) * a else a := by
    funext i
    simp [Subsingleton.elim i 0]
  rw [h]

/-- The `−` point of dimension two is the open unit square with the framing reversed on the
first coordinate: over its centre the tangent vector `(a, b)` is sent to `(-a, b)`. -/
theorem neg_point_two (a b : ℝ) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, ![a, b])),
        ⟨PUnit.unit, WithLp.toLp 2 ![-a, b]⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          2 0) ∈ (PBordFrGamma.signedPoint 2 (-1)).1.2 0 := by
  rw [mem_signedPoint_graph]
  refine ⟨rfl, fun _ => by norm_num, rfl, ?_⟩
  have h : (![-a, b] : Fin 2 → ℝ) =
      fun i => if i = 0 then (((-1 : ℤˣ) : ℤ) : ℝ) * (![a, b] : Fin 2 → ℝ) i
        else (![a, b] : Fin 2 → ℝ) i := by
    funext i
    fin_cases i <;> simp
  rw [h]

/-- The `+` point of dimension two has the standard framing: over the centre of the square the
tangent vector `(a, b)` is sent to `(a, b)`, and not to `(-a, b)` unless `a = 0`. -/
theorem pos_point_two (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, ![a, b])), ⟨PUnit.unit, v⟩) :
        GraphInf (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          2 0) ∈ (PBordFrGamma.signedPoint 2 1).1.2 0 ↔ v = WithLp.toLp 2 ![a, b] := by
  rw [mem_signedPoint_graph]
  have h : (fun i => if i = 0 then (((1 : ℤˣ) : ℤ) : ℝ) * (![a, b] : Fin 2 → ℝ) i
      else (![a, b] : Fin 2 → ℝ) i) = ![a, b] := by
    funext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨-, -, -, h4⟩
    have h5 := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) => e.2) h4
    exact h5.trans (congrArg (WithLp.toLp 2) h)
  · rintro rfl
    exact ⟨rfl, fun _ => by norm_num, rfl, by rw [h]⟩

/-! ### The orthogonal group -/

/-- The matrix of a sign is orthogonal. -/
theorem firstSignMatrix_mem_orthogonalGroup (ε : ℤˣ) :
    (firstSignMatrix l ε : Matrix (Fin l) (Fin l) ℝ) ∈ Matrix.orthogonalGroup (Fin l) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show Matrix.diagonal _ * star (Matrix.diagonal _) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial]
  exact diagonal_sign_mul_self l ε

/-- The signed points lie in the orbit of the point under the orthogonal group, which acts on
the framed bordisms by rotating the framings: the point of the sign `ε` is the image of the
point under the matrix of the sign, an orthogonal matrix of determinant `ε`. -/
theorem signedPoint_eq_rotate (ε : ℤˣ) :
    PBordFrGamma.signedPoint l ε =
      (((PBordFrGamma.mod l l).obj (1 : ℕ)).obj (op (zeroIndex l))).mod.smul.app (op ⦋0⦌)
        (ContinuousMap.const (ExtSimplex 0)
          (⟨_, firstSignMatrix_mem_orthogonalGroup l ε⟩ : Matrix.orthogonalGroup (Fin l) ℝ),
          PBordFrGamma.point l) := by
  have h : firstSignMatrix l ε =
      orthogonalToGLHom l ⟨_, firstSignMatrix_mem_orthogonalGroup l ε⟩ := Units.ext rfl
  have h' := congrArg (fun g =>
    StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point l)) h
  exact (signedPoint_eq_reframe l ε).trans h'

/-! ### One more dimension, and the model of framed points -/

/-- The matrix of a sign in dimension `l + 1` is the matrix in dimension `l` on the first `l`
coordinates and the unit on the new, last coordinate.  The bordisms of dimension `l` include
into those of dimension `l + 1` with the new direction, that of the morphisms of the top
dimension, as the last coordinate and with the framing extended by the new coordinate vector;
so the framings of the `+` point and of the `−` point of dimension `l` extend to those of the
`+` point and of the `−` point of dimension `l + 1`, as the source remarks. -/
theorem firstSignMatrix_succ (ε : ℤˣ) :
    (firstSignMatrix (l + 1) ε : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (firstSignMatrix l ε : Matrix (Fin l) (Fin l) ℝ) 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  show Matrix.diagonal _ = Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.diagonal _) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  rw [← Matrix.diagonal_one, Matrix.fromBlocks_diagonal, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rcases x with a | b
  · have h : Fin.castAdd 1 a = 0 ↔ a = 0 := by
      rw [Fin.ext_iff, Fin.ext_iff]
      simp
    simp [h]
  · have h : Fin.natAdd l b ≠ 0 := by
      rw [Ne, Fin.ext_iff]
      simp [NeZero.ne l]
    simp [h]

/-- The `−` point and the `−` point of the model of framed points, in which an object is a
finite set of points with orthonormal frames and the summands are listed in the order of the
source: the `−` point is the point with its framing changed by the frame of that `−` point,
read with the coordinates in the reverse order. -/
theorem signedPoint_neg_one_eq_reflectLastFrame (ℓ : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin (ℓ + 1)) ℝ)
    (hg : (g : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) = Matrix.reindex Fin.revPerm Fin.revPerm
      (Bordism.OrthoFramedPoints.reflectLastFrame ℓ :
        Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ)) :
    PBordFrGamma.signedPoint (ℓ + 1) (-1) =
      (((PBordFrGamma.glMod (ℓ + 1) (ℓ + 1)).obj (1 : ℕ)).obj (op (zeroIndex (ℓ + 1)))).mod.smul.app
        (op ⦋0⦌) (LinearActionSanity.vertexAt g, PBordFrGamma.point (ℓ + 1)) := by
  have h : firstSignMatrix (ℓ + 1) (-1) = g := by
    refine Units.ext ?_
    rw [hg]
    show Matrix.diagonal _ = Matrix.reindex Fin.revPerm Fin.revPerm
      (Bordism.OrthoFramedPoints.reflectLastFrame ℓ : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ)
    show Matrix.diagonal _ = Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.diagonal _)
    rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    have h0 : i.rev = Fin.last ℓ ↔ i = 0 := by
      rw [Fin.rev_eq_iff, Fin.rev_last]
    simp [h0]
  rw [← h]
  rfl

/-- The `+` point and the `+` point of the model of framed points: the `+` point is the point
with its framing changed by the frame of that `+` point, which is the unit matrix. -/
theorem signedPoint_one_eq_standardPos (ℓ : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin (ℓ + 1)) ℝ)
    (hg : (g : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) = Matrix.reindex Fin.revPerm Fin.revPerm
      ((Bordism.OrthoFramedPoints.standardPos ℓ).frame () :
        Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ)) :
    PBordFrGamma.signedPoint (ℓ + 1) 1 =
      (((PBordFrGamma.glMod (ℓ + 1) (ℓ + 1)).obj (1 : ℕ)).obj (op (zeroIndex (ℓ + 1)))).mod.smul.app
        (op ⦋0⦌) (LinearActionSanity.vertexAt g, PBordFrGamma.point (ℓ + 1)) := by
  have h : firstSignMatrix (ℓ + 1) 1 = g := by
    rw [firstSignMatrix_one]
    refine Units.ext ?_
    rw [hg]
    show (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) = Matrix.reindex Fin.revPerm Fin.revPerm
      (1 : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ)
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [← h]
  rfl

end SignedPointSanity

end HigherBord
