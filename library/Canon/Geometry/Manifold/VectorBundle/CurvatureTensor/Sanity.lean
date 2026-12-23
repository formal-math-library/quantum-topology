/-
Tests for the curvature tensor of a connection.
-/
import Canon.Lemmas.Manifold.VectorBundle.CurvatureTensor

/-!
# Tests for the curvature tensor of a connection

General facts, for a connection on a smooth complex vector bundle:

* the defining identity, spelled out on the fields which are smooth on an open subset:
  `K (X, Y) s = ∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s`, and `K (X, Y) s` is smooth there;
* `∇(∇ s)(X, Y)` at a point depends on `s`, `X`, `Y` only through their values at that point
  when a curvature tensor exists;
* a connection has at most one curvature tensor;
* on a Hausdorff finite-dimensional manifold the fields which are smooth on all of the manifold
  are enough to test a curvature tensor;
* the zero two-form is the curvature tensor exactly when the connection is flat.

On product bundles over a normed space:

* a curvature tensor is a smooth map in the coordinates of the product;
* the curvature tensor of `d + A` is `dA + A ∧ A`, and the trivial connection `d` has curvature
  tensor zero;
* over the plane, the connection `d + a dx + (b + x c) dy` has the curvature tensor
  `(c + [a, b + x c]) dx ∧ dy`, and no other; for the line-bundle-like case `d + i x dy` the
  curvature is `i dx ∧ dy`, neither zero nor its negative; for the constant connection
  `d + a dx + b dy` it is `[a, b] dx ∧ dy`, and it vanishes exactly when `a` and `b` commute.
-/

namespace ComplexVectorBundle.Connection

open Bundle Bundle.Trivial
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {cov : ComplexVectorBundle.Connection I F V}
  {K K' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}

/-- **The defining identity, spelled out.**  With `D` the covariant derivative of the connection,
for vector fields `X`, `Y` and a section `s` which are smooth on an open subset `U`,
`K (X, Y) s = D_X D_Y s - D_Y D_X s - D_[X, Y] s` at the points of `U`. -/
theorem IsCurvatureTensor.apply_eq (h : cov.IsCurvatureTensor K) {D : CovariantDerivative I F V}
    (hD : cov.toCovariantDerivative = D) {U : TopologicalSpace.Opens M}
    {X Y : (x : M) → TangentSpace I x} {s : (x : M) → V x}
    (hX : CMDiff[(U : Set M)] ∞ (T% X)) (hY : CMDiff[(U : Set M)] ∞ (T% Y))
    (hs : CMDiff[(U : Set M)] ∞ (T% s)) {x : M} (hx : x ∈ U) :
    K x ![X x, Y x] (s x) =
      D (fun y => D s y (Y y)) x (X x) - D (fun y => D s y (X y)) x (Y x)
        - D s x (VectorField.mlieBracket I X Y x) := by
  subst hD
  exact (h U X Y s hX hY hs).2 x hx

/-- **The curvature tensor is a smooth section.**  It carries vector fields `X`, `Y` and a
section `s` which are smooth on an open subset `U` to a section `K (X, Y) s` smooth on `U`. -/
theorem IsCurvatureTensor.contMDiffOn_apply (h : cov.IsCurvatureTensor K)
    {U : TopologicalSpace.Opens M} {X Y : (x : M) → TangentSpace I x} {s : (x : M) → V x}
    (hX : CMDiff[(U : Set M)] ∞ (T% X)) (hY : CMDiff[(U : Set M)] ∞ (T% Y))
    (hs : CMDiff[(U : Set M)] ∞ (T% s)) :
    CMDiff[(U : Set M)] ∞ (T% (fun x => K x ![X x, Y x] (s x))) :=
  (h U X Y s hX hY hs).1

/-- **`∇(∇ s)` at a point is determined by the values at the point.**  When the connection has a
curvature tensor, `(∇(∇ s))(X, Y)` at a point `x` of an open subset on which the fields are
smooth depends on the section `s` only through `s x`, and on the vector fields `X`, `Y` only
through `X x`, `Y x`; here `D` is the covariant derivative of the connection. -/
theorem IsCurvatureTensor.extDerivOneForm_congr (h : cov.IsCurvatureTensor K)
    {D : CovariantDerivative I F V} (hD : cov.toCovariantDerivative = D)
    {U : TopologicalSpace.Opens M} {X Y X' Y' : (x : M) → TangentSpace I x}
    {s s' : (x : M) → V x} (hX : CMDiff[(U : Set M)] ∞ (T% X))
    (hY : CMDiff[(U : Set M)] ∞ (T% Y)) (hs : CMDiff[(U : Set M)] ∞ (T% s))
    (hX' : CMDiff[(U : Set M)] ∞ (T% X')) (hY' : CMDiff[(U : Set M)] ∞ (T% Y'))
    (hs' : CMDiff[(U : Set M)] ∞ (T% s')) {x : M} (hx : x ∈ U) (hXx : X x = X' x)
    (hYx : Y x = Y' x) (hsx : s x = s' x) :
    D.extDerivOneForm (D s) X Y x = D.extDerivOneForm (D s') X' Y' x := by
  subst hD
  rw [← (h U X Y s hX hY hs).2 x hx, ← (h U X' Y' s' hX' hY' hs').2 x hx, hXx, hYx, hsx]

/-- **Uniqueness.**  A connection has at most one curvature tensor. -/
theorem IsCurvatureTensor.eq (h : cov.IsCurvatureTensor K) (h' : cov.IsCurvatureTensor K') :
    K = K' :=
  h.unique h'

/-- **Global fields suffice on a Hausdorff finite-dimensional manifold.**  There `K` is the
curvature tensor of the connection exactly when, for all vector fields `X`, `Y` and every section
`s` which are smooth on the whole manifold, `K (X, Y) s` is smooth and equal to
`∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s`; here `D` is the covariant derivative of the connection. -/
theorem isCurvatureTensor_iff_of_t2Space [T2Space M] [FiniteDimensional ℝ E]
    {D : CovariantDerivative I F V} (hD : cov.toCovariantDerivative = D) :
    cov.IsCurvatureTensor K ↔
      ∀ (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) →
          CMDiff ∞ (T% (fun x => K x ![X x, Y x] (s x))) ∧
            ∀ x, K x ![X x, Y x] (s x) =
              D (fun y => D s y (Y y)) x (X x) - D (fun y => D s y (X y)) x (Y x)
                - D s x (VectorField.mlieBracket I X Y x) := by
  subst hD
  exact isCurvatureTensor_iff_forall_contMDiff

/-- **Flat connections.**  The zero two-form is the curvature tensor of a connection exactly
when the connection is flat: `∇_X ∇_Y s - ∇_Y ∇_X s = ∇_[X, Y] s` at the points of every open
subset on which the vector fields `X`, `Y` and the section `s` are smooth; here `D` is the
covariant derivative of the connection. -/
theorem isCurvatureTensor_zero_iff {D : CovariantDerivative I F V}
    (hD : cov.toCovariantDerivative = D) :
    cov.IsCurvatureTensor 0 ↔
      ∀ (U : TopologicalSpace.Opens M) (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
        CMDiff[(U : Set M)] ∞ (T% X) → CMDiff[(U : Set M)] ∞ (T% Y) →
          CMDiff[(U : Set M)] ∞ (T% s) → ∀ x ∈ U,
            D (fun y => D s y (Y y)) x (X x) - D (fun y => D s y (X y)) x (Y x) =
              D s x (VectorField.mlieBracket I X Y x) := by
  subst hD
  constructor
  · intro h U X Y s hX hY hs x hx
    have h1 := (h U X Y s hX hY hs).2 x hx
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply] at h1
    exact sub_eq_zero.1 h1.symm
  · intro h U X Y s hX hY hs
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply]
      exact (contMDiff_zeroSection ℝ V).contMDiffOn
    · simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply]
      exact (sub_eq_zero.2 (h U X Y s hX hY hs x hx)).symm

end General

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A curvature tensor is smooth in coordinates.**  For a connection on the product bundle
`E × F` over a normed space with curvature tensor `K`, the map `x ↦ K x (v, w) z` from `E` to `F`
is smooth for all vectors `v`, `w` of `E` and `z` of `F`. -/
theorem IsCurvatureTensor.contDiff_apply {cov : ComplexVectorBundle.Connection 𝓘(ℝ, E) F
    (Trivial E F)}
    {K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (Trivial E F x →L[ℂ] Trivial E F x)}
    (h : cov.IsCurvatureTensor K) (v w : E) (z : F) :
    ContDiff ℝ ∞ (fun x => (K x ![v, w] z : F)) :=
  contMDiff_section_iff.1 (contMDiffOn_univ.1 (h ⊤ (fun _ => v) (fun _ => w) (fun _ => z)
    (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
    (contMDiff_vectorField_iff.2 contDiff_const).contMDiffOn
    (contMDiff_section_iff.2 contDiff_const).contMDiffOn).1)

/-- **The curvature tensor of `d + A` is `dA + A ∧ A`.**  On the product bundle `E × F` over a
normed space, a two-form `K` is the curvature tensor of the connection `∇_v s = D_v s + A v s`
exactly when `K (v, w) z = (D_v A) w z - (D_w A) v z + A v (A w z) - A w (A v z)` at every
point. -/
theorem isCurvatureTensor_productConnection_iff_fderiv {A : E → E →L[ℝ] F →L[ℝ] F}
    (hA : ∀ x v (c : ℂ) z, A x v (c • z) = c • A x v z) (hAs : ContDiff ℝ ∞ A)
    (K : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] (Trivial E F x →L[ℂ] Trivial E F x)) :
    (productConnection A hA hAs).IsCurvatureTensor K ↔
      ∀ (x v w : E) (z : F), K x ![v, w] z =
        fderiv ℝ (fun y => A y w z) x v - fderiv ℝ (fun y => A y v z) x w
          + A x v (A x w z) - A x w (A x v z) :=
  isCurvatureTensor_productConnection_iff hA hAs K

/-- **The trivial connection is flat.**  The connection `d` on a product bundle has the
curvature tensor zero. -/
theorem isCurvatureTensor_zero_productConnection_zero :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsCurvatureTensor 0 := by
  rw [isCurvatureTensor_productConnection_iff]
  intro x v w z
  simp

/-- **The curvature tensor of `d + a dx + (b + x c) dy`.**  Over the plane, with `a`, `b`, `c`
complex endomorphisms of `F`, a two-form `K` is the curvature tensor of this connection exactly
when `K (v, w) = (v₁ w₂ - v₂ w₁) (c + a (b + x c) - (b + x c) a)` at every point `(x, y)`. -/
theorem isCurvatureTensor_planeConnection_iff_apply (a b c : F →L[ℂ] F)
    (K : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ]
      (Trivial (ℝ × ℝ) F p →L[ℂ] Trivial (ℝ × ℝ) F p)) :
    (planeConnection a b c).IsCurvatureTensor K ↔
      ∀ (p v w : ℝ × ℝ) (z : F), K p ![v, w] z =
        (v.1 * w.2 - v.2 * w.1) • (c z + (a (b z + p.1 • c z) - (b (a z) + p.1 • c (a z)))) := by
  rw [isCurvatureTensor_planeConnection_iff]
  simp only [planeCurvature_apply]

/-- **A curvature tensor exists**: the two-form `(c + [a, b + x c]) dx ∧ dy` is the curvature
tensor of `d + a dx + (b + x c) dy`. -/
theorem isCurvatureTensor_planeConnection_planeCurvature (a b c : F →L[ℂ] F) :
    (planeConnection a b c).IsCurvatureTensor (planeCurvature a b c) :=
  isCurvatureTensor_planeCurvature a b c

/-- **Constant curvature `i dx ∧ dy`.**  The curvature tensor of `d + i x dy` takes the value
`i` on the coordinate vectors `(∂_x, ∂_y)`. -/
theorem IsCurvatureTensor.apply_planeConnection_I
    {K : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ]
      (Trivial (ℝ × ℝ) F p →L[ℂ] Trivial (ℝ × ℝ) F p)}
    (h : (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ F)).IsCurvatureTensor K)
    (p : ℝ × ℝ) (z : F) : K p ![(1, 0), (0, 1)] z = Complex.I • z := by
  rw [(isCurvatureTensor_planeConnection_iff_apply _ _ _ K).1 h]
  simp

/-- **Something that is not the curvature tensor**: the connection `d + i x dy` on a nonzero
fibre is not flat, its curvature tensor is not zero. -/
theorem not_isCurvatureTensor_zero_planeConnection_I [Nontrivial F] :
    ¬ (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ F)).IsCurvatureTensor 0 := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : F)
  have h1 := h.apply_planeConnection_I (0, 0) z
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply] at h1
  exact hz (by simpa using h1.symm)

/-- **The sign matters**: the two-form `-i dx ∧ dy` is not the curvature tensor of
`d + i x dy` on a nonzero fibre. -/
theorem not_isCurvatureTensor_neg_planeCurvature_I [Nontrivial F] :
    ¬ (planeConnection 0 0 (Complex.I • ContinuousLinearMap.id ℂ F)).IsCurvatureTensor
      (fun p => -planeCurvature 0 0 (Complex.I • ContinuousLinearMap.id ℂ F) p) := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : F)
  have h1 := h.apply_planeConnection_I (0, 0) z
  have h0 : planeCurvature 0 0 (Complex.I • ContinuousLinearMap.id ℂ F) (0, 0)
      ![(1, 0), (0, 1)] z = Complex.I • z := by
    rw [planeCurvature_apply]
    simp
  change -(planeCurvature 0 0 (Complex.I • ContinuousLinearMap.id ℂ F) (0, 0)
    ![(1, 0), (0, 1)] z) = Complex.I • z at h1
  rw [h0] at h1
  have h2 : (2 : ℂ) • (Complex.I • z) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · rcases smul_eq_zero.1 h3 with h4 | h4
    · exact Complex.I_ne_zero h4
    · exact hz h4

/-- **Constant connections.**  The curvature tensor of `d + a dx + b dy` takes the value
`a b - b a` on the coordinate vectors `(∂_x, ∂_y)`. -/
theorem IsCurvatureTensor.apply_planeConnection_const {a b : F →L[ℂ] F}
    {K : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ]
      (Trivial (ℝ × ℝ) F p →L[ℂ] Trivial (ℝ × ℝ) F p)}
    (h : (planeConnection a b 0).IsCurvatureTensor K) (p : ℝ × ℝ) (z : F) :
    K p ![(1, 0), (0, 1)] z = a (b z) - b (a z) := by
  rw [(isCurvatureTensor_planeConnection_iff_apply _ _ _ K).1 h]
  simp

/-- The constant connection `d + a dx + b dy` has the curvature tensor zero exactly when `a`
and `b` commute. -/
theorem isCurvatureTensor_zero_planeConnection_const_iff (a b : F →L[ℂ] F) :
    (planeConnection a b 0).IsCurvatureTensor 0 ↔ a.comp b = b.comp a := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun z => ?_
    have h1 := h.apply_planeConnection_const (0, 0) z
    simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply] at h1
    exact (sub_eq_zero.1 h1.symm)
  · intro h
    rw [isCurvatureTensor_planeConnection_iff_apply]
    intro p v w z
    have h1 : a (b z) = b (a z) := congrArg (fun T : F →L[ℂ] F => T z) h
    simp [h1]

end Product

end ComplexVectorBundle.Connection
