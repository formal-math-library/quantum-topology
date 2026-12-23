/-
Tests of the curvature of a connection and of its first Pontryagin form.
-/
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ClosedPontryagin
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureExamples
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CurvatureForm
import Canon.Lemmas.ComparisonTheorems.FramingNumber.MetricConnection
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ProjectiveConnection
import Canon.Lemmas.Links2.ProjectionConnection.TangentForm
import Canon.FurtherNotions.FramingNumber.Curvature
import Canon.Riemannian.Curvature

/-!
# Tests of the curvature of a connection and of its first Pontryagin form

* A connection has at most one curvature, and a smooth connection on a four-manifold with boundary
  has exactly one (`isCurvature_unique`, `existsUnique_isCurvature`).  The curvature is smooth
  (`contMDiff_isCurvature`).
* The connection `d` of a normed space is flat, and the curvature of `d + A` is `dA + A ∧ A`
  (`isCurvature_flat`, `isCurvature_space_iff`).  The connection `d + A` has a curvature only if the
  one-form `A` is smooth (`exists_isCurvature_space_iff`).
* The curvature of `d + x dy` on the plane is `dx ∧ dy`, so that this connection is not flat
  (`isCurvature_plane_iff`, `not_isCurvature_zero`).
* The Levi-Civita connection of the round sphere has the curvature
  `R(u, v) w = g(v, w) u - g(u, w) v` (`isCurvature_sphere_iff`).
* The values of `-tr (R ∧ R) / 8π²` on four vectors (`pontryaginForm_four`), also for `R = α J` with
  a two-form `α` and a complex structure `J` (`pontryaginForm_complexStructure`).
* The first Pontryagin form of the complex projective plane is `6 / π²` times the volume form at a
  point, and its integral is three (`pontryaginForm_projectivePlane`,
  `exists_integral_pontryaginForm_projectivePlane`).
* The first Pontryagin form is closed, and the forms of two connections differ by the derivative of
  a form (`extDeriv_pontryaginForm`, `exists_extDeriv_eq_sub`).
* The curvature and its form are those which `Manifold.IsFramingNumber` writes in coordinates
  (`isCurvature_iff_chartCurvature`, `pontryaginForm_eq_coordinates`).
* The curvature of a metric connection is skew, and without torsion it satisfies the first Bianchi
  identity (`inner_isCurvature`, `isCurvature_bianchi`).  For a Levi-Civita connection it is the
  Riemann curvature tensor, and it gives the sectional curvature (`isCurvature_leviCivita_iff`,
  `sectionalCurvature_eq`).
* The curvature agrees with `ComplexVectorBundle.Connection.IsCurvatureTensor`
  (`isCurvature_complex`).  For the projection connection the form is
  `Published2.ProjectionConnection.pontryaginForm` (`pontryaginForm_projectionConnection`).
-/

namespace ComparisonTheorems.FramingNumber.CurvatureTest

open FiberBundle Manifold
open scoped Manifold ContDiff InnerProductSpace

/-- A connection has at most one curvature. -/
theorem isCurvature_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    {R R' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (h : IsCurvature cov R) (h' : IsCurvature cov R') : R = R' :=
  h.unique h'

/-- The curvature is smooth: it turns smooth vector fields into smooth vector fields. -/
theorem contMDiff_isCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (hR : IsCurvature cov R) {X Y Z : (x : M) → TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun x => R x ![X x, Y x] (Z x))) :=
  hR.contMDiff_apply hX hY hZ

/-- Two-forms with values in the endomorphisms are equal if their values on two vectors are. -/
theorem eq_iff_forall_pair {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R R' : X → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)} :
    R = R' ↔ ∀ x u v w, R x ![u, v] w = R' x ![u, v] w := by
  refine ⟨fun h x u v w => by rw [h], fun h => funext fun x =>
    ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun w => ?_⟩
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact h x _ _ w

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature of the connection `d + A` is `dA + A ∧ A`. -/
theorem isCurvature_space_iff {A : E → E →L[ℝ] E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) :
    IsCurvature (spaceConnection A) R ↔ ∀ x u v w, R x ![u, v] w =
      fderiv ℝ A x u v w - fderiv ℝ A x v u w + (A x u (A x v w) - A x v (A x u w)) :=
  (isCurvature_spaceConnection_iff hA).trans <| eq_iff_forall_pair.trans <|
    forall₄_congr fun x u v w => by rw [← spaceCurvature_apply A x u v w]

/-- The connection `d + A` has a curvature if and only if it is smooth. -/
theorem exists_isCurvature_space_iff [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E →L[ℝ] E} :
    (∃ R, IsCurvature (spaceConnection A) R) ↔ ContDiff ℝ ∞ A :=
  ⟨fun ⟨_, hR⟩ => contDiff_of_contMDiffCovariantDerivative hR.1,
    fun hA => ⟨_, (isCurvature_spaceConnection_iff hA).2 rfl⟩⟩

set_option maxSynthPendingDepth 3 in
/-- The curvature of the connection `d + A` for a linear one-form `A`. -/
theorem isCurvature_linear_iff (L : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) :
    IsCurvature (spaceConnection fun x => L x) R ↔ ∀ x u v w, R x ![u, v] w =
      L u v w - L v u w + (L x u (L x v w) - L x v (L x u w)) := by
  refine (isCurvature_space_iff L.contDiff R).trans <| forall₄_congr fun x u v w => ?_
  rw [ContinuousLinearMap.fderiv]

variable (E) in
/-- The connection `d` of a normed space is flat. -/
theorem isCurvature_flat : IsCurvature (FlatFrame.leviCivita E) 0 := by
  have h : FlatFrame.leviCivita E = spaceConnection fun x =>
      (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) x :=
    CovariantDerivative.ext (funext fun Z => funext fun x =>
      ContinuousLinearMap.ext fun v => (add_zero _).symm)
  rw [h]
  exact (isCurvature_linear_iff 0 0).2 fun x u v w => by simp

end Space

/-- The curvature of the connection `d + x dy` on the plane is `dx ∧ dy`. -/
theorem isCurvature_plane_iff (R : ℂ → ℂ [⋀^Fin 2]→L[ℝ] (ℂ →L[ℝ] ℂ)) :
    IsCurvature (spaceConnection fun z => planeForm z) R ↔
      ∀ z u v w, R z ![u, v] w = (u.re * v.im - v.re * u.im) • w := by
  refine (isCurvature_linear_iff planeForm R).trans <| forall₄_congr fun z u v w => ?_
  exact Eq.congr_right ((spaceCurvature_linear planeForm z u v w).symm.trans
    (spaceCurvature_planeForm z u v w))

/-- The connection `d + x dy` on the plane is not flat. -/
theorem not_isCurvature_zero : ¬ IsCurvature (spaceConnection fun z => planeForm z) 0 :=
  fun h => by
    have h1 := (isCurvature_plane_iff 0).1 h 0 1 Complex.I 1
    simp at h1

/-- The Levi-Civita connection of the round sphere, in stereographic coordinates, has the curvature
`R(u, v) w = g(v, w) u - g(u, w) v` for the metric `g = 4 |dx|² / (1 + |x|²)²`. -/
theorem isCurvature_sphere_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) :
    IsCurvature (spaceConnection stereographicForm) R ↔ ∀ x u v w, R x ![u, v] w =
      (2 / (1 + ‖x‖ ^ 2)) ^ 2 • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  refine (isCurvature_space_iff contDiff_stereographicForm R).trans <|
    forall₄_congr fun x u v w => ?_
  exact Eq.congr_right ((spaceCurvature_apply _ x u v w).symm.trans
    (spaceCurvature_stereographicForm x u v w))

open Bundle in
/-- The curvature of a connection that is compatible with a Riemannian metric is skew. -/
theorem inner_isCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M => TangentSpace I x) cov)
    {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (hR : IsCurvature cov R) (x : M) (u v w z : TangentSpace I x) :
    ⟪R x ![u, v] w, z⟫_ℝ = -⟪w, R x ![u, v] z⟫_ℝ :=
  hR.inner_apply hcov x u v w z

/-- The first Bianchi identity for the curvature of a connection without torsion. -/
theorem isCurvature_bianchi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)} (hcov : cov.torsion = 0)
    {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (hR : IsCurvature cov R) (x : M) (u v w : TangentSpace I x) :
    R x ![u, v] w + R x ![v, w] u + R x ![w, u] v = 0 :=
  hR.add_add_eq_zero hcov x u v w

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E →L[ℝ] E}

/-- The curvature of the Levi-Civita connection of a Riemannian metric in coordinates is the Riemann
curvature tensor `Riemannian.curvature`. -/
theorem isCurvature_leviCivita_iff (hA : ContDiff ℝ ∞ A)
    (hg : ∀ y u v, A y u v = Riemannian.christoffel g y u v)
    (R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) :
    IsCurvature (spaceConnection A) R ↔
      ∀ y u v w, R y ![u, v] w = Riemannian.curvature g y u v w :=
  isCurvature_christoffel_iff hA hg R

/-- The sectional curvature of a Riemannian metric in coordinates, through the curvature of its
Levi-Civita connection. -/
theorem sectionalCurvature_eq (hA : ContDiff ℝ ∞ A)
    (hg : ∀ y u v, A y u v = Riemannian.christoffel g y u v)
    {R : E → E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)} (hR : IsCurvature (spaceConnection A) R) (y u v : E) :
    Riemannian.sectionalCurvature g y u v =
      -(g y (R y ![u, v] u) v) / (g y u u * g y v v - g y u v ^ 2) := by
  rw [Riemannian.sectionalCurvature, (isCurvature_leviCivita_iff hA hg R).1 hR]

end Coordinates

/-- On the tangent bundle of a manifold with complex tangent spaces, the curvature is the curvature
tensor of a connection on a complex vector bundle. -/
theorem isCurvature_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [∀ x : M, Module ℂ (TangentSpace I x)] [∀ x : M, IsScalarTower ℝ ℂ (TangentSpace I x)]
    [∀ x : M, ContinuousSMul ℂ (TangentSpace I x)]
    [VectorBundle ℂ E (fun x : M => TangentSpace I x)]
    {cov : ComplexVectorBundle.Connection I E (fun x : M => TangentSpace I x)}
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℂ] TangentSpace I x)}
    (hK : cov.IsCurvatureTensor K)
    {R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (hR : IsCurvature cov.toCovariantDerivative R) (x : M) (u v w : TangentSpace I x) :
    R x ![u, v] w = K x ![u, v] w := by
  obtain ⟨s, hs, hu⟩ := exists_contMDiffOn_extend (k := ∞) I E u
  obtain ⟨t, ht, hv⟩ := exists_contMDiffOn_extend (k := ∞) I E v
  obtain ⟨r, hr, hw⟩ := exists_contMDiffOn_extend (k := ∞) I E w
  obtain ⟨O, hO, hOo, hx⟩ := mem_nhds_iff.1 (Filter.inter_mem hs (Filter.inter_mem ht hr))
  have h1 := (hK ⟨O, hOo⟩ _ _ _ (hu.mono fun y hy => (hO hy).1)
    (hv.mono fun y hy => (hO hy).2.1) (hw.mono fun y hy => (hO hy).2.2)).2 x hx
  have h2 := hR.2 x _ _ _ (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
    (contMDiffAt_extend I E w)
  rw [CovariantDerivative.extDerivOneForm] at h1
  rw [extend_apply_self, extend_apply_self, extend_apply_self] at h1 h2
  exact h2.trans h1.symm

/-- The values of the first Pontryagin form on four vectors. -/
theorem pontryaginForm_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (a b c d : TangentSpace I x) :
    let tr (S T : TangentSpace I x →L[ℝ] TangentSpace I x) : ℝ :=
      LinearMap.trace ℝ (TangentSpace I x) (S ∘L T).toLinearMap
    pontryaginForm R x ![a, b, c, d] = -(1 / (4 * Real.pi ^ 2)) *
      (tr (R x ![a, b]) (R x ![c, d]) - tr (R x ![a, c]) (R x ![b, d]) +
        tr (R x ![a, d]) (R x ![b, c])) := by
  intro tr
  refine (congrArg (-(1 / (8 * Real.pi ^ 2)) * ·)
    (clmTrace_wedgeAt_four (E := E) (R x) a b c d)).trans ?_
  rw [← mul_assoc]
  congr 1
  ring

/-- The first Pontryagin form of the connection `d + A` on a space of any dimension is closed. -/
theorem extDeriv_pontryaginForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E →L[ℝ] E}
    {R : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)}
    (hR : IsCurvature (spaceConnection A) R) : extDeriv 𝓘(ℝ, E) (pontryaginForm R) = 0 :=
  extDeriv_pontryaginForm_eq_zero (exists_isCurvature_space_iff.1 ⟨R, hR⟩) hR

/-- For a two-form `α` and a complex structure `J` on a space of dimension `n`, the curvature `α J`
has the first Pontryagin form `n α ∧ α / 8π²`. -/
theorem pontryaginForm_complexStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ : J * J = -1) (α : E [⋀^Fin 2]→L[ℝ] ℝ)
    (x a b c d : E) :
    (show E [⋀^Fin 4]→L[ℝ] ℝ from pontryaginForm (I := 𝓘(ℝ, E)) (M := E)
      (fun _ => (ContinuousLinearMap.toSpanSingleton ℝ J).compContinuousAlternatingMap α) x)
        ![a, b, c, d] = Module.finrank ℝ E / (4 * Real.pi ^ 2) *
      (α ![a, b] * α ![c, d] - α ![a, c] * α ![b, d] + α ![a, d] * α ![b, c]) := by
  have h (s t : ℝ) : LinearMap.trace ℝ E ((s • J) ∘L (t • J)).toLinearMap =
      -(s * t * Module.finrank ℝ E) := by
    have h1 : ((s • J) ∘L (t • J)).toLinearMap = -((s * t) • LinearMap.id) := by
      ext v
      have := congrArg (fun T : E →L[ℝ] E => T v) hJ
      simp at this
      simp [this, smul_smul, mul_comm]
    rw [h1, map_neg, map_smul, LinearMap.trace_id, smul_eq_mul]
  refine (pontryaginForm_four (I := 𝓘(ℝ, E)) _ x a b c d).trans ?_
  refine (congrArg (-(1 / (4 * Real.pi ^ 2)) * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (h (α ![a, b]) (α ![c, d])) (h (α ![a, c]) (α ![b, d])))
    (h (α ![a, d]) (α ![b, c])))).trans ?_
  ring

/-- **The complex projective plane.**  For the Levi-Civita connection of the Fubini-Study metric in
affine coordinates, the first Pontryagin form at the origin is `6 / π²` times the volume form.  The
volume of the projective plane is `π² / 2`. -/
theorem pontryaginForm_projectivePlane
    {R : (z : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z
      [⋀^Fin 2]→L[ℝ] (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z)}
    (hR : IsCurvature (spaceConnection (projectiveForm complexUnit)) R) :
    pontryaginForm R 0 (EuclideanSpace.basisFun (Fin 4) ℝ) = 6 / Real.pi ^ 2 := by
  have h : R 0 = projectiveCurvature := by
    rw [(isCurvature_spaceConnection_iff (contDiff_projectiveForm complexUnit)).1 hR]
    rfl
  refine (pontryaginForm_space h _).trans ?_
  rw [clmTrace_wedgeAt_projectiveForm]
  ring

section Bounding

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {cov : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
    boundingCorners x)}

/-- **A smooth connection on a four-manifold with boundary has exactly one curvature.** -/
theorem existsUnique_isCurvature
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) : ∃! R, IsCurvature cov R :=
  ⟨curvatureForm cov, isCurvature_curvatureForm hcov, fun _ h => (isCurvature_iff hcov).1 h⟩

/-- The curvature is the one that `Manifold.IsFramingNumber` computes in charts. -/
theorem isCurvature_iff_chartCurvature
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (R : W → BoundingModel [⋀^Fin 2]→L[ℝ] (BoundingModel →L[ℝ] BoundingModel)) :
    IsCurvature cov R ↔ ∀ x u v w, R x ![u, v] w = chartCurvature cov x u v w :=
  (isCurvature_iff hcov).trans <| eq_iff_forall_pair.trans <| forall₄_congr fun x u v w =>
    Eq.congr_right (curvatureForm_eq_chartCurvature hcov x u v w)

/-- The first Pontryagin form is the one that `Manifold.IsFramingNumber` integrates. -/
theorem pontryaginForm_eq_coordinates
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {R : (x : W) → TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
      (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)}
    (hR : IsCurvature cov R) :
    ComparisonTheorems.FramingNumber.pontryaginForm R = Manifold.pontryaginForm cov := by
  rw [(isCurvature_iff hcov).1 hR, pontryaginForm_curvatureForm hcov]

/-- **The class of the first Pontryagin form does not depend on the connection.**  The forms of two
connections on a compact four-manifold which agree on a neighbourhood `U` of the boundary differ by
the exterior derivative of a form which vanishes on `U`. -/
theorem exists_extDeriv_eq_sub [CompactSpace W]
    {cov' : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
      boundingCorners x)} {R R' : (x : W) → TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
      (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)}
    (hR : IsCurvature cov R) (hR' : IsCurvature cov' R') {U : Set W} (hU : IsOpen U)
    (hb : boundingCorners.boundary W ⊆ U)
    (h : ∀ x ∈ U, ∀ Z : (x : W) → TangentSpace boundingCorners x,
      MDifferentiableAt boundingCorners boundingCorners.tangent
        (fun x => (⟨x, Z x⟩ : TangentBundle boundingCorners W)) x → cov' Z x = cov Z x) :
    ∃ η : (x : W) → TangentSpace boundingCorners x [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm boundingCorners η ∧ (∀ x ∈ U, η x = 0) ∧ ∀ x, extDeriv boundingCorners η x =
        ComparisonTheorems.FramingNumber.pontryaginForm R' x -
          ComparisonTheorems.FramingNumber.pontryaginForm R x :=
  hR.exists_extDeriv_eq_sub hR' hU hb h

/-- The first Pontryagin form of the projection connection, when the tangent bundle is a direct
summand of a trivial bundle. -/
theorem pontryaginForm_projectionConnection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Published2.ProjectionConnection.Summand boundingCorners
      BoundingModel (TangentSpace boundingCorners (M := W)) F)
    {R : (x : W) → TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
      (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)}
    (hR : IsCurvature (Published2.ProjectionConnection.connection S) R) :
    ComparisonTheorems.FramingNumber.pontryaginForm R =
      Published2.ProjectionConnection.pontryaginForm S := by
  rw [pontryaginForm_eq_coordinates S.tangentData.contMDiffCovariantDerivative_connection hR,
    Published2.ProjectionConnection.pontryaginForm_eq_form]
  exact funext S.tangentData.pontryaginForm_connection

end Bounding

/-- The complex projective plane, a filling of the manifold without points whose signature is one,
has a smooth connection, and the integral of the first Pontryagin form of its curvature is three. -/
theorem exists_integral_pontryaginForm_projectivePlane [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (W : BordismB.Bounding (𝓡 3) M o)
      (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x)),
      IsSignature 1 W.orientation 1 ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        ∀ R, IsCurvature cov R → Manifold.integral boundingCorners W.orientation
          (ComparisonTheorems.FramingNumber.pontryaginForm R) = 3 := by
  obtain ⟨W, cov, hs, hc, -, hi⟩ := exists_integral_pontryaginForm_eq_three o isEmptyElim
  exact ⟨W, cov, hs, hc, fun R hR => by rw [pontryaginForm_eq_coordinates hc hR, hi]⟩

end ComparisonTheorems.FramingNumber.CurvatureTest
