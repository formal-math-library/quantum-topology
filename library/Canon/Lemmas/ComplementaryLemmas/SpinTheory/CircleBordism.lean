import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.ConnectedSum.ProductHalfModel
import Canon.Lemmas.Manifold.IntervalOverPoint

/-!
# The circle as a bordism, and its double covering of itself

The unit circle, with its counterclockwise orientation, is a bordism from the empty manifold to
itself. The map `z ↦ z ^ 2` wraps it twice around itself: it is smooth, keeps the orientation and
has injective differentials, but is not injective. So it carries positive frames to positive
frames, although it is not the gluing map of any bordism.

The file first orients the unit circle, charted over the model `ℝ⁰ × [0, ∞)` of one-dimensional
bordisms (namespace `Carrier`), and then states the results for the bordism.

## Main definitions

* `ComplementaryLemmas.CircleBordism.circle`: the circle, as a bordism.
* `ComplementaryLemmas.CircleBordism.point`: the unit circle of the complex plane as its carrier.
* `ComplementaryLemmas.CircleBordism.field`: the counterclockwise vector field.
* `ComplementaryLemmas.CircleBordism.square`: the map `z ↦ z ^ 2`.

## Main results

* `ComplementaryLemmas.CircleBordism.continuous_field`, `ComplementaryLemmas.CircleBordism.exists_basis_field`:
  the vector field is continuous, and at every point it is a basis of positive orientation.
* `ComplementaryLemmas.CircleBordism.isPreservedBy_square`,
  `ComplementaryLemmas.CircleBordism.exists_basis_square`,
  `ComplementaryLemmas.CircleBordism.exists_basis_tangentMap_square`: the map `z ↦ z ^ 2` keeps the
  orientation, and carries every positive basis to a positive basis.
-/

open Set Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.CircleBordism

/-- The charts of the unit circle, over `ℝ¹` written as `ℝ⁰⁺¹`. -/
local instance chartedSpaceCircle : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1))) Circle :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)

/-- The smooth structure of the unit circle, over `ℝ¹` written as `ℝ⁰⁺¹`. -/
local instance isManifoldCircle : IsManifold (𝓡 (0 + 1)) ∞ Circle :=
  inferInstanceAs (IsManifold (𝓡 1) ∞ Circle)

/-- The unit circle, charted over the model `ℝ⁰ × [0, ∞)` of one-dimensional bordisms. -/
abbrev Carrier : Type := OverProdHalf 0 Circle

namespace Carrier

/-- The identity of the circle, as a diffeomorphism between the two models. -/
def point : Diffeomorph (𝓡 1) ((𝓡 0).prod (𝓡∂ 1)) Circle Carrier ∞ where
  toEquiv := OverProdHalf.equiv 0 Circle
  contMDiff_toFun := OverProdHalf.contMDiff_equiv 0 Circle
  contMDiff_invFun := OverProdHalf.contMDiff_equiv_symm 0 Circle

/-- The velocity at the point `z` of the curve `t ↦ z * exp (i t)` on the unit circle, read in the
model vector space of the circle. -/
def velocity (z : Circle) : EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0 (1 : ℝ)

/-- At `exp (i s)` this is the velocity of `t ↦ exp (i t)` at time `s`. -/
theorem velocity_exp (s : ℝ) : velocity (Circle.exp s) = circleExpVelocity s := by
  have hf : (fun t : ℝ => Circle.exp s * Circle.exp t) =
      fun t : ℝ => Circle.exp s * Circle.exp (1 * t) := by simp
  exact ((congrArg (fun f : ℝ → Circle => (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 1))) hf).trans (mfderiv_circleExp_mul_circleExp s 1)).trans (one_smul _ _)

/-- The counterclockwise vector field of the circle. -/
def field (w : Carrier) : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w :=
  mfderiv (𝓡 1) ((𝓡 0).prod (𝓡∂ 1)) point (point.symm w) (velocity (point.symm w))

/-- The value of the field at the point `exp (i s)` is the velocity at time `s` of the curve
`t ↦ exp (i t)`. -/
theorem field_exp (s : ℝ) : field (point (Circle.exp s)) =
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) (fun t : ℝ => point (Circle.exp t)) s (1 : ℝ) := by
  have h := mfderiv_comp (I' := 𝓡 1) s
    ((point.contMDiff (Circle.exp s)).mdifferentiableAt (by simp)) (mdifferentiableAt_circleExp s)
  have h1 := congrArg
    (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) => L 1) h
  refine Eq.trans ?_ h1.symm
  change (mfderiv (𝓡 1) ((𝓡 0).prod (𝓡∂ 1)) point (Circle.exp s) (velocity (Circle.exp s)) :
    EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) = _
  rw [velocity_exp]
  rfl

/-- The counterclockwise vector field is continuous. -/
theorem continuous_field : Continuous fun w : Carrier =>
    (⟨w, field w⟩ : TangentBundle ((𝓡 0).prod (𝓡∂ 1)) Carrier) := by
  have h : Continuous fun z : Circle => (⟨z, velocity z⟩ : TangentBundle (𝓡 1) Circle) :=
    continuous_circle_vectorField (c := 1) fun s => by rw [velocity_exp, one_smul]
  exact (point.contMDiff.continuous_tangentMap (by simp)).comp (h.comp point.symm.continuous)

/-- The counterclockwise vector field has no zero. -/
theorem field_ne_zero (w : Carrier) : field w ≠ 0 := by
  have h : velocity (point.symm w) ≠ 0 :=
    circle_vectorField_ne_zero one_ne_zero (fun s => by rw [velocity_exp, one_smul]) _
  intro h0
  refine h ((point.mfderivToContinuousLinearEquiv (by simp) (point.symm w)).injective ?_)
  exact h0.trans (map_zero _).symm

/-- The tangent spaces of the circle are lines. -/
theorem finrank_tangentSpace (w : Carrier) :
    finrank ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w) = 1 := by
  change finrank ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) = 1
  simp

/-- The counterclockwise vector, as a basis of the tangent line. -/
def frame (w : Carrier) : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w) :=
  FiniteDimensional.basisSingleton (Fin 1) (finrank_tangentSpace w) (field w) (field_ne_zero w)

/-- The only vector of the basis is the counterclockwise one. -/
theorem frame_apply (w : Carrier) (i : Fin (0 + 1)) : frame w i = field w :=
  FiniteDimensional.basisSingleton_apply (Fin 1) (finrank_tangentSpace w) (field w)
    (field_ne_zero w) i

/-- Every tangent vector of the circle is a multiple of the counterclockwise one. -/
theorem repr_smul_field (w : Carrier) (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w) :
    (frame w).repr v 0 • field w = v := by
  have h := (frame w).sum_repr v
  rw [Fintype.sum_eq_single (0 : Fin (0 + 1))
    fun i hi => (hi (Subsingleton.elim (α := Fin 1) _ _)).elim, frame_apply] at h
  exact h

/-- The counterclockwise orientation of the circle. -/
def orientation : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) Carrier (0 + 1) where
  toFun w := (frame w).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun _ w => ⟨w, field w⟩,
    fun _ => continuous_field.continuousOn, true, fun w _ =>
      ⟨frame w, fun i => ⟨rfl, frame_apply w i⟩, by simp⟩⟩

/-- Two bases of a line have the same orientation exactly when the coordinate of one in the other
is positive. -/
theorem orientation_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (e b : Basis (Fin 1) ℝ V) :
    b.orientation = e.orientation ↔ 0 < e.repr (b 0) 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique,
    Basis.toMatrix_apply]
  rfl

/-- The map `z ↦ z ^ 2` of the circle to itself. -/
def square (w : Carrier) : Carrier := point (point.symm w ^ 2)

/-- The map `z ↦ z ^ 2` is smooth. -/
theorem contMDiff_square : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ square :=
  point.contMDiff.comp ((contMDiff_pow 2).comp point.symm.contMDiff)

/-- The differential of `z ↦ z ^ 2` doubles the counterclockwise vector. -/
theorem mfderiv_square_field (w : Carrier) :
    mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square w (field w) =
      (2 : ℝ) • field (square w) := by
  obtain ⟨z, rfl⟩ := point.surjective w
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  let e : ℝ → Carrier := fun t => point (Circle.exp t)
  have he : MDifferentiable 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) e :=
    fun t => ((point.contMDiff (Circle.exp t)).mdifferentiableAt (by simp)).comp t
      (mdifferentiableAt_circleExp t)
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * t) s
      (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ)) := by
    have h : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact h.hasFDerivAt.hasMFDerivAt
  have hf : square ∘ e = e ∘ fun t : ℝ => 2 * t := by
    funext t
    change point (Circle.exp t ^ 2) = point (Circle.exp (2 * t))
    rw [two_mul, Circle.exp_add, sq]
  -- the two ways to write the velocity of the curve `t ↦ exp (2 i t)` at time `s`
  have h1 := (((contMDiff_square (e s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    (he s).hasMFDerivAt).mfderiv
  have h2 := ((he (2 * s)).hasMFDerivAt.comp s hlin).mfderiv
  have h3 := congrArg (fun f : ℝ → Carrier => (mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) f s (1 : ℝ) :
    EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))) hf
  have h4 := (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
    L 1) h1).symm.trans (h3.trans (congrArg
      (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) => L 1) h2))
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1)) e (2 * s)
  have h5 : D (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) 1) = (2 : ℝ) • D 1 := by
    rw [← map_smul, ContinuousLinearMap.toSpanSingleton_apply]
    simp
  have h6 : (field (square (e s)) : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) = D 1 :=
    (congrArg (fun w : Carrier => (field w : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
      (congrFun hf s)).trans (field_exp (2 * s))
  have h7 := h4.trans h5
  rw [← h6] at h7
  refine Eq.trans ?_ h7
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
    (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square (e s) v :
      EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))) (field_exp s)

/-- The differential of `z ↦ z ^ 2` doubles the coordinate of a tangent vector. -/
theorem mfderiv_square (w : Carrier) (v : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w) :
    mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square w v =
      ((frame w).repr v 0 * 2) • field (square w) := by
  conv_lhs => rw [← repr_smul_field w v]
  rw [map_smul, mfderiv_square_field, smul_smul]

/-- The map `z ↦ z ^ 2` has injective differentials. -/
theorem injective_mfderiv_square (w : Carrier) : Function.Injective
    (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square w) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [mfderiv_square, smul_eq_zero] at hv
  have h : (frame w).repr v 0 = 0 := by
    rcases hv with h | h
    · linarith
    · exact absurd h (field_ne_zero _)
  rw [← repr_smul_field w v, h, zero_smul]

/-- The map `z ↦ z ^ 2` preserves the orientation of the circle. -/
theorem isPreservedBy_square : orientation.IsPreservedBy orientation square := by
  intro x b b' hb
  refine (orientation_eq_iff (frame x) b).trans
    (Iff.trans ?_ (orientation_eq_iff (frame (square x)) b').symm)
  have h : (frame (square x)).repr (b' 0) 0 = (frame x).repr (b 0) 0 * 2 := by
    rw [hb 0, mfderiv_square, ← frame_apply (square x) 0]
    simp
  rw [h]
  constructor <;> intro h2 <;> linarith

/-- The map `z ↦ z ^ 2` carries every basis of positive orientation to one. -/
theorem exists_basis_square (x : Carrier)
    (b : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x))
    (hb : b.orientation = orientation.toFun x) :
    ∃ b' : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (square x)),
      b'.orientation = orientation.toFun (square x) ∧
        ∀ i, b' i = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square x (b i) := by
  have h0 : mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square x (b 0) ≠ 0 := fun h =>
    b.ne_zero 0 (injective_mfderiv_square x (h.trans (map_zero _).symm))
  have hb' : ∀ i : Fin (0 + 1),
      (FiniteDimensional.basisSingleton (Fin 1) (finrank_tangentSpace (square x)) _ h0 :
        Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (square x))) i =
        mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square x (b i) := fun i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact FiniteDimensional.basisSingleton_apply (Fin 1) (finrank_tangentSpace (square x)) _ h0 0
  exact ⟨_, (isPreservedBy_square x b _ hb').1 hb, hb'⟩

end Carrier

/-! ### The bordism -/

/-- The empty manifold has no points. -/
local instance isEmptyEmpty : IsEmpty (SmoothCob.EmptyBordism.empty.{0} 0) :=
  SmoothCob.EmptyBordism.isEmpty_empty 0

/-- The unit circle with its counterclockwise orientation, as a bordism from the empty manifold to
the empty manifold. -/
def circle :
    Cobordism (SmoothCob.EmptyBordism.empty.{0} 0) (SmoothCob.EmptyBordism.empty.{0} 0) where
  W := Carrier
  orientation := Carrier.orientation
  inclIn := isEmptyElim
  inclOut := isEmptyElim
  isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := by
    rw [range_eq_empty]
    exact empty_disjoint _
  range_union := by
    rw [OverProdHalf.boundary_eq_empty, range_eq_empty, union_empty]
  isBoundaryOrientation_in := isEmptyElim
  isBoundaryOrientation_out := isEmptyElim

/-- The unit circle of the complex plane, as the carrier of the bordism. -/
def point : Diffeomorph (𝓡 1) ((𝓡 0).prod (𝓡∂ 1)) Circle circle.W ∞ :=
  Carrier.point

/-- The counterclockwise vector field of the circle. -/
def field (w : circle.W) : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w :=
  Carrier.field w

/-- The counterclockwise vector field is continuous. -/
theorem continuous_field : Continuous fun w : circle.W =>
    (⟨w, field w⟩ : TangentBundle ((𝓡 0).prod (𝓡∂ 1)) circle.W) :=
  Carrier.continuous_field

/-- At every point the counterclockwise vector is a basis of positive orientation. -/
theorem exists_basis_field (w : circle.W) :
    ∃ b : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) w),
      b.orientation = circle.orientation.toFun w ∧ ∀ i, b i = field w :=
  ⟨Carrier.frame w, rfl, Carrier.frame_apply w⟩

/-- The map `z ↦ z ^ 2` of the circle to itself. -/
def square (w : circle.W) : circle.W :=
  point (point.symm w ^ 2)

/-- The map `z ↦ z ^ 2` on the points of the unit circle. -/
theorem square_point (z : Circle) : square (point z) = point (z ^ 2) :=
  rfl

/-- The map `z ↦ z ^ 2` is smooth. -/
theorem contMDiff_square : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) ∞ square :=
  Carrier.contMDiff_square

/-- The map `z ↦ z ^ 2` has injective differentials. -/
theorem injective_mfderiv_square (w : circle.W) : Function.Injective
    (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square w) :=
  Carrier.injective_mfderiv_square w

/-- The map `z ↦ z ^ 2` preserves the orientation of the circle. -/
theorem isPreservedBy_square : circle.orientation.IsPreservedBy circle.orientation square :=
  Carrier.isPreservedBy_square

/-- The map `z ↦ z ^ 2` carries every basis of positive orientation to one. -/
theorem exists_basis_square (x : circle.W)
    (b : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) x))
    (hb : b.orientation = circle.orientation.toFun x) :
    ∃ b' : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (square x)),
      b'.orientation = circle.orientation.toFun (square x) ∧
        ∀ i, b' i = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square x (b i) :=
  Carrier.exists_basis_square x b hb

/-- The map `z ↦ z ^ 2` acts on positive frames: if the vectors `v i` are a basis of positive
orientation at `x`, then their images are one at the image of `x`. -/
theorem exists_basis_tangentMap_square
    (f : circle.W × (Fin (0 + 1) → TangentBundle ((𝓡 0).prod (𝓡∂ 1)) circle.W))
    (hf : ∃ b : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) f.1),
      b.orientation = circle.orientation.toFun f.1 ∧
        ∀ i, (f.2 i).proj = f.1 ∧ b i = (f.2 i).2) :
    ∃ b : Basis (Fin (0 + 1)) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (square f.1)),
      b.orientation = circle.orientation.toFun (square f.1) ∧ ∀ i,
        (tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square (f.2 i)).proj = square f.1 ∧
          b i = (tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square (f.2 i)).2 := by
  obtain ⟨x, v⟩ := f
  obtain ⟨b, hb, hv⟩ := hf
  obtain ⟨b', hb', hv'⟩ := exists_basis_square x b hb
  refine ⟨b', hb', fun i => ⟨congrArg square (hv i).1, (hv' i).trans ?_⟩⟩
  have h1 := (hv i).1
  have h2 := (hv i).2
  simp only at h1 h2
  change _ = mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) square (v i).proj (v i).2
  generalize v i = u at h1 h2
  obtain ⟨y, w⟩ := u
  simp only at h1
  subst h1
  exact congrArg _ h2

end ComplementaryLemmas.CircleBordism
