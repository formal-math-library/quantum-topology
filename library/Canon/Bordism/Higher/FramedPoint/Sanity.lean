import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.Core
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Orientation

/-!
# Tests for the point of the bordism categories

The point is the open unit cube with the trivialisation of its tangent spaces given by a frame:
its intervals, its underlying manifold and the graph of its structure are computed, for the
point with the structure of an orthonormal frame of a bundle and for the point with its standard
framing, which is the case of the standard frame of `ℝ^n` over a one-point space; the structure
of a frame sends each coordinate vector to the vector of the frame with the same index and to no
other vector, and so does the standard framing for the standard frame; in particular the
structure has the orientation of the frame, and the standard framing is positively oriented.
Different
frames give different objects, in particular the cube with the opposite framing is not the
framed point, and the choice of the intervals is harmless for every structure: the cube over any
other intervals, with the structure of the same frame, is joined to the point by an edge of the
space of objects.  A second bundle is tested as well, the trivial bundle over a two-point base:
a frame, a frame of the opposite orientation over the same point and a frame over the other
point of the base give three different points.
-/

namespace HigherBord

namespace FramedPointSanity

open CategoryTheory Bundle Simplicial Opposite

section Box

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The graph of a structured box: over each point of the family of boxes, placed at the origin
of `ℝ^∞`, every vector of `ℝ^n` is a vertical tangent vector, and the structure sends it to its
image under `g` in the fibre over `x`. -/
theorem mem_graphInf_box {n l : ℕ} {k : Fin n → ℕ} (I : ∀ i : Fin n, IntSimplex (k i) l)
    (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) (z : GraphInf F E n l) :
    z ∈ (StrSimplex.box I x g : StrSimplex F E 0 n n k l).graphInf ↔
      z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.2.1 = 0 ∧ z.2 = ⟨x, g z.1.2.2⟩ :=
  StrSimplex.mem_graphInf_box I x g z

/-- Restricting the parameter of a structured box restricts its intervals. -/
theorem preimage_graphInf_box {n l m : ℕ} {k : Fin n → ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (J : ∀ i : Fin n, IntSimplex (k i) l) (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    GraphInf.map f ⁻¹' (StrSimplex.box J x g : StrSimplex F E 0 n n k l).graphInf =
      (StrSimplex.box (fun i => (J i).spatial f) x g : StrSimplex F E 0 n n k m).graphInf :=
  StrSimplex.preimage_graphInf_box f J x g

end Box

section Intervals

/-- A family of intervals over the extended `1`-simplex, equal to `[0, 1]` at the vertex `0` and,
when `a < b`, to `[a, b]` at the vertex `1`. -/
noncomputable def intervalPath (a b : ℝ) : IntSimplex 0 1 where
  a _ s := s.1 1 * a
  b _ s := s.1 1 * a + Real.exp (s.1 1 * Real.log (b - a))
  smooth_a _ := (ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_const a)
  smooth_b _ := ((ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_const a)).add
    (((ExtSimplex.isSmooth_coord 1).mul
      (ExtSimplex.isSmooth_const (Real.log (b - a)))).comp_contDiff Real.contDiff_exp)
  lt _ _ := lt_add_of_pos_right _ (Real.exp_pos _)
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The unit intervals and any other intervals are the two ends of a path of intervals: a family
of intervals over the extended `1`-simplex that restricts to `[0, 1]` in every direction at the
vertex `0` and to the given intervals at the vertex `1`. -/
theorem exists_spatial_intervalPath {n : ℕ} (I : Fin n → IntSimplex 0 0) :
    ∃ J : Fin n → IntSimplex 0 1,
      (fun i => (J i).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom) =
          (fun _ => IntSimplex.unitFamily 0 0) ∧
        (fun i => (J i).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = I := by
  have hc1 : ∀ s : ExtSimplex 0,
      (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 = 0 := fun s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    show (Pi.single (Fin.succAbove (1 : Fin 2) 0) (1 : ℝ) : Fin 2 → ℝ) 1 = 0
    simp [Fin.succAbove]
  have hc0 : ∀ s : ExtSimplex 0,
      (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 1 = 1 := fun s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    show (Pi.single (Fin.succAbove (0 : Fin 2) 0) (1 : ℝ) : Fin 2 → ℝ) 1 = 1
    simp [Fin.succAbove]
  refine ⟨fun i => intervalPath ((I i).a 0 (ExtSimplex.vertex 0)) ((I i).b 0 (ExtSimplex.vertex 0)),
    funext fun i => ?_, funext fun i => ?_⟩
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · show (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s).1 1 * _ = 0
      rw [hc1, zero_mul]
    · show (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s).1 1 * _ +
        Real.exp ((ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s).1 1 * _) = 1
      rw [hc1, zero_mul, zero_mul, Real.exp_zero, zero_add]
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    · show (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s).1 1 * _ = (I i).a j s
      rw [hc0, one_mul, ExtSimplex.eq_vertex_zero s, Fin.fin_one_eq_zero j]
    · show (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s).1 1 * _ +
        Real.exp ((ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s).1 1 * _) = (I i).b j s
      have hpos : 0 < (I i).b 0 (ExtSimplex.vertex 0) - (I i).a 0 (ExtSimplex.vertex 0) :=
        sub_pos.2 ((I i).lt 0 _)
      rw [hc0, one_mul, one_mul, Real.exp_log hpos, ExtSimplex.eq_vertex_zero s,
        Fin.fin_one_eq_zero j]
      ring

end Intervals

section StructuredPoint

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The intervals of the point with the structure of a frame are `[0, 1]` in every direction. -/
theorem strPoint_intervals (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (i : Fin n)
    (s : ExtSimplex 0) :
    ((PBordStrGamma.point x b).1.1 i).a 0 s = 0 ∧ ((PBordStrGamma.point x b).1.1 i).b 0 s = 1 :=
  ⟨rfl, rfl⟩

/-- The graph of the structure of the point given by a frame `b` over `x`: over each point `t`
of the open unit cube, placed at the origin of `ℝ^∞`, every vector `w` of `ℝ^n`, placed at the
origin of `ℝ^∞`, is a tangent vector, and the structure sends it to the combination of the
vectors of the frame with the coordinates of `w` as coefficients, in the fibre over `x`. -/
theorem mem_strPoint_graph (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) :
    z ∈ (PBordStrGamma.point x b).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩ :=
  PBordStrGamma.mem_point_graph x b z

/-- The frame of the point with the structure of a frame `b` over `x`: at the centre of the cube
the `j`-th coordinate vector of `ℝ^n` is a tangent vector, and the structure sends it to the
`j`-th vector of the frame, in the fibre over `x`, and to no other vector of that fibre. -/
theorem strPoint_frame_single_iff (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (j : Fin n)
    (v : E x) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)), ⟨x, v⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈ (PBordStrGamma.point x b).1.2 0 ↔
      v = b j := by
  have hb : ∑ i, (Pi.single j 1 : Fin n → ℝ) i • b i = b j := by
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [mem_strPoint_graph]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact (TotalSpace.mk_inj.1 h).trans hb
  · rintro rfl
    exact ⟨rfl, fun _ => by norm_num, rfl, congrArg _ hb.symm⟩

/-- The structure of the point given by a frame `b` has the orientation of `b`: the vectors to
which it sends the coordinate vectors of `ℝ^n` at the centre of the cube, written in the frame
`b` as the columns of a matrix, have determinant `1`. -/
theorem strPoint_frame_det (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (v : Fin n → E x)
    (hv : ∀ j, ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)), ⟨x, v j⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈ (PBordStrGamma.point x b).1.2 0) :
    (Matrix.of fun i j => b.repr (v j) i).det = 1 := by
  have h : (Matrix.of fun i j => b.repr (v j) i) = 1 := by
    ext i j
    rw [Matrix.of_apply, (strPoint_frame_single_iff x b j (v j)).1 (hv j), Matrix.one_apply]
    simp [OrthonormalBasis.repr_self]
  rw [h, Matrix.det_one]

/-- The manifold under the point with the structure of a frame is the open unit cube at the
origin of `ℝ^∞`. -/
theorem strPoint_support (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    GraphInf.support (EuclideanSpace ℝ (Fin n)) E ((PBordStrGamma.point x b).1.2 0) =
      {y | y.1 = 0 ∧ ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_strPoint_graph] at hz
    exact ⟨hz.1, hz.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((y, (0, 0)), ⟨x, 0⟩), (mem_strPoint_graph x b _).2 ⟨h1, h2, rfl, ?_⟩, rfl⟩
    simp

/-- The point remembers its frame: orthonormal frames over different points of the base give
different objects. -/
theorem strPoint_proj_injective {x y : X} {b : OrthonormalBasis (Fin n) ℝ (E x)}
    {c : OrthonormalBasis (Fin n) ℝ (E y)}
    (h : PBordStrGamma.point x b = PBordStrGamma.point y c) : x = y := by
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)),
      ⟨x, ∑ i, (0 : Fin n → ℝ) i • b i⟩) : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈
      (PBordStrGamma.point x b).1.2 0 :=
    (mem_strPoint_graph x b _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [h, mem_strPoint_graph] at hz
  exact congrArg TotalSpace.proj hz.2.2.2

/-- The point remembers its frame: different orthonormal frames over one point of the base give
different objects. -/
theorem strPoint_injective (x : X) :
    Function.Injective (PBordStrGamma.point x : OrthonormalBasis (Fin n) ℝ (E x) → _) := by
  intro b c h
  refine DFunLike.coe_injective (funext fun j => ?_)
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)),
      ⟨x, ∑ i, (Pi.single j 1 : Fin n → ℝ) i • b i⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈ (PBordStrGamma.point x b).1.2 0 :=
    (mem_strPoint_graph x b _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [h, mem_strPoint_graph] at hz
  have hj := TotalSpace.mk_inj.1 hz.2.2.2
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using hj

/-- The box spanned by the intervals `I` with the structure of the frame `b` over `x`, as an
object of the category of bordisms with an `(X, E)`-structure. -/
noncomputable def strCube (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (I : Fin n → IntSimplex 0 0) :
    HigherCat.NUpleSimplicialSpace.Obj
      ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)) :=
  ⟨(I, fun _ => (StrSimplex.box I x ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
      b.repr.symm.toLinearEquiv)).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The point with the structure of a frame and the box spanned by any other intervals with the
structure of the same frame are the two end points of an edge of the space of objects: the
choice of the intervals of the point does not change its path component, for every base `X`,
bundle `E` and frame. -/
theorem exists_edge_strPoint_strCube (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (I : Fin n → IntSimplex 0 0) :
    ∃ e : (HigherCat.NUpleSimplicialSpace.core
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))) _⦋1⦌,
      (HigherCat.NUpleSimplicialSpace.core
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))).δ 1 e =
          PBordStrGamma.point x b ∧
        (HigherCat.NUpleSimplicialSpace.core
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))).δ 0 e =
          strCube x b I := by
  obtain ⟨J, h1, h0⟩ := exists_spatial_intervalPath I
  let e : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 0) 1 :=
    ⟨(J, fun _ => (StrSimplex.box J x ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
        b.repr.symm.toLinearEquiv)).graphInf),
      ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  refine ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext h1 (funext fun β => ?_))
    exact (preimage_graphInf_box _ J _ _).trans
      (congrArg (fun K => (StrSimplex.box K _ _).graphInf) h1)
  · refine Subtype.ext (Prod.ext h0 (funext fun β => ?_))
    exact (preimage_graphInf_box _ J _ _).trans
      (congrArg (fun K => (StrSimplex.box K _ _).graphInf) h0)

end StructuredPoint

section TwoPointBase

/-- The standard frame of `ℝ^n` with its `j`-th vector reflected: the image of the standard frame
under the reflection in the hyperplane orthogonal to the `j`-th coordinate vector. -/
noncomputable def reflectedFrame (n : ℕ) (j : Fin n) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).map
    (Submodule.reflection (ℝ ∙ (EuclideanSpace.single j (1 : ℝ)))ᗮ)

/-- The `j`-th vector of the reflected frame is the opposite of the `j`-th coordinate vector. -/
theorem reflectedFrame_apply_self (n : ℕ) (j : Fin n) :
    reflectedFrame n j j = -EuclideanSpace.single j (1 : ℝ) := by
  simp [reflectedFrame, Submodule.reflection_orthogonalComplement_singleton_eq_neg]

/-- The other vectors of the reflected frame are the coordinate vectors. -/
theorem reflectedFrame_apply_of_ne (n : ℕ) {i j : Fin n} (h : i ≠ j) :
    reflectedFrame n j i = EuclideanSpace.single i (1 : ℝ) := by
  simp only [reflectedFrame, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left, h.symm]

/-- The reflected frame and the standard frame of `ℝ^n` have opposite orientations. -/
theorem orientation_reflectedFrame_ne (n : ℕ) (j : Fin n) :
    (reflectedFrame n j).toBasis.orientation ≠
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  have hM : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (reflectedFrame n j) =
      Matrix.diagonal fun k => if k = j then (-1 : ℝ) else 1 := by
    ext i k
    by_cases hk : k = j
    · subst hk
      by_cases hi : i = k
      · subst hi
        simp [Module.Basis.toMatrix_apply, reflectedFrame_apply_self]
      · simp [Module.Basis.toMatrix_apply, reflectedFrame_apply_self, hi]
    · by_cases hi : i = k
      · subst hi
        simp [Module.Basis.toMatrix_apply, reflectedFrame_apply_of_ne n hk, hk]
      · simp [Module.Basis.toMatrix_apply, reflectedFrame_apply_of_ne n hk, hi]
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (reflectedFrame n j) = -1 := by
    rw [Module.Basis.det_apply, hM, Matrix.det_diagonal, Finset.prod_ite_eq']
    simp
  intro h
  have hpos := (Module.Basis.orientation_eq_iff_det_pos _ _).1 h.symm
  rw [OrthonormalBasis.coe_toBasis, hdet] at hpos
  norm_num at hpos

/-- A second bundle, over a base with two points: the trivial bundle with fibre `ℝ^n` over the
two-point space.  The reflected frame has the orientation opposite to the standard frame, and
the standard frame over one point of the base, the reflected frame over the same point, and the
standard frame over the other point of the base give three different points. -/
theorem strPoint_twoPoint_ne (n : ℕ) (j : Fin n) :
    (reflectedFrame n j).toBasis.orientation ≠
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ∧
    PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) true
        (EuclideanSpace.basisFun (Fin n) ℝ) ≠
      PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) true
        (reflectedFrame n j) ∧
    PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) true
        (EuclideanSpace.basisFun (Fin n) ℝ) ≠
      PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) false
        (EuclideanSpace.basisFun (Fin n) ℝ) ∧
    PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) true
        (reflectedFrame n j) ≠
      PBordStrGamma.point (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) false
        (EuclideanSpace.basisFun (Fin n) ℝ) := by
  refine ⟨orientation_reflectedFrame_ne n j, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hb := strPoint_injective (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin n))) true h
    exact orientation_reflectedFrame_ne n j (by rw [hb])
  · exact Bool.noConfusion (strPoint_proj_injective h)
  · exact Bool.noConfusion (strPoint_proj_injective h)

end TwoPointBase

section FramedPoint

/-- The framed point is the point with the structure of the standard frame of `ℝ^n` over a
one-point space. -/
theorem point_eq_strPoint (n : ℕ) :
    PBordFrGamma.point n =
      PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) PUnit.unit
        (EuclideanSpace.basisFun (Fin n) ℝ) :=
  rfl

/-- The intervals of the point are `[0, 1]` in every direction. -/
theorem point_intervals (n : ℕ) (i : Fin n) (s : ExtSimplex 0) :
    ((PBordFrGamma.point n).1.1 i).a 0 s = 0 ∧ ((PBordFrGamma.point n).1.1 i).b 0 s = 1 :=
  ⟨rfl, rfl⟩

/-- The graph of the framing of the point: over each point `t` of the open unit cube, placed at
the origin of `ℝ^∞`, every vector `w` of `ℝ^n`, placed at the origin of `ℝ^∞`, is a tangent vector,
and the framing sends it to `w` itself. -/
theorem mem_point_graph (n : ℕ)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0) :
    z ∈ (PBordFrGamma.point n).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ :=
  PBordFrGamma.mem_point_graph n z

/-- The manifold under the point is the open unit cube at the origin of `ℝ^∞`. -/
theorem point_support (n : ℕ) :
    GraphInf.support (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        ((PBordFrGamma.point n).1.2 0) =
      {y | y.1 = 0 ∧ ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_point_graph] at hz
    exact ⟨hz.1, hz.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((y, (0, 0)), ⟨PUnit.unit, 0⟩), (mem_point_graph n _).2 ⟨h1, h2, rfl, ?_⟩, rfl⟩
    simp

/-- The point is not the empty bordism. -/
theorem point_nonempty (n : ℕ) : ((PBordFrGamma.point n).1.2 0).Nonempty :=
  ⟨(((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, 0⟩),
    (mem_point_graph n _).2 ⟨rfl, fun _ => by norm_num, rfl, by simp⟩⟩

/-- The cube with the opposite framing is not the point, in positive dimension. -/
theorem point_ne_opposite (n : ℕ) (hn : 1 ≤ n) :
    (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (fun _ : Fin n => IntSimplex.unitFamily 0 0) PUnit.unit
      ((LinearEquiv.neg ℝ).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)).graphInf ≠
        (PBordFrGamma.point n).1.2 0 := by
  intro h
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
      ⟨PUnit.unit, WithLp.toLp 2 fun _ => 1⟩) : GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈ (PBordFrGamma.point n).1.2 0 :=
    (mem_point_graph n _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [← h, mem_graphInf_box] at hz
  have h4 := congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => e.2 ⟨0, hn⟩) hz.2.2.2
  simp at h4
  norm_num at h4

/-- The standard framing of the point: at the centre of the cube the `j`-th coordinate vector of
`ℝ^n` is a tangent vector, and the framing sends it to the `j`-th vector of the standard frame of
`ℝ^n` and to no other vector. -/
theorem point_frame_single_iff (n : ℕ) (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)), ⟨PUnit.unit, v⟩) :
        GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          n 0) ∈ (PBordFrGamma.point n).1.2 0 ↔
      v = EuclideanSpace.single j 1 := by
  rw [mem_point_graph]
  constructor
  · rintro ⟨-, -, -, h⟩
    exact congrArg (fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => e.2) h
  · rintro rfl
    exact ⟨rfl, fun _ => by norm_num, rfl, rfl⟩

/-- The standard framing of the point is positively oriented: the vectors to which it sends the
coordinate vectors of `ℝ^n` at the centre of the cube, written as the columns of a matrix, have
determinant `1`. -/
theorem point_frame_det (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin n))
    (hv : ∀ j, ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)),
        ⟨PUnit.unit, v j⟩) : GraphInf (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) ∈ (PBordFrGamma.point n).1.2 0) :
    (Matrix.of fun i j => v j i).det = 1 := by
  have h : (Matrix.of fun i j => v j i) = 1 := by
    ext i j
    rw [Matrix.of_apply, (point_frame_single_iff n j (v j)).1 (hv j), Matrix.one_apply]
    simp
  rw [h, Matrix.det_one]

/-- The box spanned by the intervals `I`, framed by the coordinates, as an object of the
framed bordism category. -/
noncomputable def cube (n : ℕ) (I : Fin n → IntSimplex 0 0) :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)) :=
  ⟨(I, fun _ => (StrSimplex.box I PUnit.unit (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).graphInf),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The unit cube and the box spanned by any other intervals, both framed by the coordinates, are
the two end points of an edge of the space of objects: the choice of the intervals of the point
does not change its path component. -/
theorem exists_edge_point_cube (n : ℕ) (I : Fin n → IntSimplex 0 0) :
    ∃ e : (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))) _⦋1⦌,
      (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 1 e =
          PBordFrGamma.point n ∧
        (HigherCat.NUpleSimplicialSpace.core ((PBordFrGamma n n).obj (1 : ℕ))).δ 0 e =
          cube n I := by
  obtain ⟨J, h1, h0⟩ := exists_spatial_intervalPath I
  let e : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 0) 1 :=
    ⟨(J, fun _ => (StrSimplex.box J PUnit.unit
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).graphInf),
      ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  refine ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext h1 (funext fun β => ?_))
    exact (preimage_graphInf_box _ J _ _).trans
      (congrArg (fun K => (StrSimplex.box K _ _).graphInf) h1)
  · refine Subtype.ext (Prod.ext h0 (funext fun β => ?_))
    exact (preimage_graphInf_box _ J _ _).trans
      (congrArg (fun K => (StrSimplex.box K _ _).graphInf) h0)

end FramedPoint

end FramedPointSanity

end HigherBord
