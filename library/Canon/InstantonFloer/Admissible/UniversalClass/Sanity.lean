/-
Values of the forms μ(surface) and μ(point) at irreducible connections.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.GaugeAnalysis.AdmissibleLinear
import Canon.Lemmas.InstantonFloer.Admissible.TorusLayers
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel
import Canon.Lemmas.Supplements.InstantonFloer.SkewTorus
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FrameForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.UniversalClass

/-!
# Tests for the classes `μ`

On a closed connected manifold the two forms have exactly one value at every irreducible connection
and on all tangent vectors, so it does not matter which horizontal parts, vertical curvatures and
top forms are taken.  Gauge directions add nothing, so they are forms on the quotient by the gauge
group.  The surface with no points has the form zero.

At the connection with the components `so3 1 0 0`, `so3 0 1 0`, `0` on the trivial bundle of the
flat torus the values for the coordinate tori on constant horizontal vectors fix the constants, the
signs and the order of the indices, and a change of the scale of the metric changes nothing.  For a
metric that is not diagonal the mixed entries of its inverse enter too.  There are no values at the
product connection, which is reducible, nor for a one-form that is not closed, and a manifold with
no points has no class of a point.
-/

noncomputable section

namespace InstantonFloer.Admissible

open scoped Manifold ContDiff
open Set Module
open InstantonWeb

namespace UniversalClassSanity

open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official

/-- The components of a smooth one-form in the frames are smooth. -/
theorem isSmooth_formComponents {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (T : MetricFrame I M 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm I η) :
    (MetricBundle.trivial T ℝ).forms.IsSmooth (T.formComponents η) := by
  convert T.isSmooth_components hη using 1
  funext x
  refine congrArg (WithLp.toLp 2) (funext fun i => congrArg (η x) (funext fun j => ?_))
  fin_cases j
  rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  (g : BifoldMetric A) {P : BifoldBundle A} {B : FrameOneForm A}

/-- A top form is determined by its coefficients in the charts. -/
theorem eq_of_hasCoefficient {Ω Ω' : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ}
    {ρ : A.Index → Coord 3 → ℝ} (h : HasCoefficient Ω ρ) (h' : HasCoefficient Ω' ρ) : Ω = Ω' := by
  funext p
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have hf : IsFree (A.axes i) x := by
    by_contra hn
    exact (A.chart_mem_iff i x hx).2 hn
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x).toLinearMap (A.bijective_mfderiv i x hx hf))
  have he : ⇑e = fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single k 1) := by
    funext k
    have hk : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k = EuclideanSpace.single k 1 := by simp
    exact (Basis.map_apply _ _ _).trans (congrArg (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x) hk)
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [(Ω _).toAlternatingMap.eq_smul_basis_det e, (Ω' _).toAlternatingMap.eq_smul_basis_det e]
  congr 1
  exact (congrArg (Ω _) he).trans
    ((h i x hx).trans ((h' i x hx).symm.trans (congrArg (Ω' _) he.symm)))

/-- The horizontal part does not see exact forms. -/
theorem isHorizontalPart_of_exact {b b' c : FrameOneForm A} {θ : FrameZeroForm A}
    (hθ : P.IsZeroForm θ)
    (hb : ∀ i, ∀ x ∈ A.domain i, ∀ μ, b' i x μ = b i x μ + covDeriv B θ i x μ)
    (h : IsHorizontalPart g P B b c) : IsHorizontalPart g P B b' c := by
  obtain ⟨hc, ξ, hξ, h⟩ := h
  refine ⟨hc, ξ + (1 : ℝ) • θ, GaugeAnalysis.isZeroForm_add_smul hξ hθ 1, fun i x hx =>
    ⟨fun μ => ?_, (h i x hx).2⟩⟩
  have hn := (A.isOpen_domain i).mem_nhds hx
  have h1 : pderiv μ ((ξ + (1 : ℝ) • θ) i) x = pderiv μ (ξ i) x + (1 : ℝ) • pderiv μ (θ i) x :=
    GaugeAnalysis.pderiv_add_smul (((hξ.1 i).contDiffAt hn).differentiableAt (by simp))
      (((hθ.1 i).contDiffAt hn).differentiableAt (by simp)) 1 μ
  rw [(h i x hx).1 μ, hb i x hx, covDeriv, covDeriv, covDeriv, h1]
  simp only [Pi.add_apply, one_smul, mul_add, add_mul]
  abel

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation I M}
  {R : FibreSurface I M} {r : ℝ}

omit [CompactSpace M] [T2Space M] in
/-- The volume form of the opposite orientation is the opposite form. -/
theorem volumeCoefficient_neg {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    volumeCoefficient g (-o) i x = -volumeCoefficient g o i x := by
  have hf : IsFree (A.axes i) x := by
    by_contra hn
    exact (A.chart_mem_iff i x hx).2 hn
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x).toLinearMap (A.bijective_mfderiv i x hx hf))
  have he : ⇑(e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) = fun k =>
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) := by
    funext k
    exact (e.reindex_apply _ _).trans ((Basis.map_apply _ _ _).trans
      (congrArg (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x)
        (congrFun (EuclideanSpace.basisFun (Fin 3) ℝ).coe_toBasis _ |>.trans
          (EuclideanSpace.basisFun_apply _ _ _))))
  rw [volumeCoefficient, volumeCoefficient, ← neg_mul, ← he]
  exact congrArg (· * _) (Manifold.frameSign_neg_basis _ _)

omit [T2Space M] in
/-- The metric has exactly one volume form. The manifold has no singular points, so every chart is a
local diffeomorphism. -/
theorem existsUnique_hasCoefficient_volumeCoefficient [I.Boundaryless] (hpos : IsPositiveAtlas o A)
    (ho : A.IsOriented) : ∃! V : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ,
      HasCoefficient V (volumeCoefficient g o) := by
  obtain ⟨V, hV⟩ := exists_hasCoefficient (I := I) g ho (fun i => (hpos i).1) (φ := fun _ => 1)
    fun i x hx => congrArg (· * _) ((hpos i).2 x hx) |>.trans (mul_comm _ _)
  exact ⟨V, hV, fun W hW => eq_of_hasCoefficient hW hV⟩

/-- The surface class has exactly one value at every irreducible connection. -/
theorem existsUnique_isSurfaceClassValue [I.Boundaryless] (hpos : IsPositiveAtlas o A)
    (ho : A.IsOriented) (hB : P.IsIrreducible B) {b : Fin 2 → FrameOneForm A}
    (hb : ∀ l, P.IsOneForm (b l)) : ∃! r, IsSurfaceClassValue g P o R B b r := by
  borelize M
  have hA i := (hpos i).1
  have h := (isIrreducible_toForm_iff (I := I) g ho hA hB.1 hB.1).2 hB
  have hη := CircleLattice.smooth_closed_angularForm R.2.2.1 R.2.2.2.1
  have hs := isParallel_dualForm.isSmooth
    (isSmooth_formComponents (frameCover (I := I) g ho hA).toMetricFrame hη.1)
  exact ⟨_, isDualClassValue g ho hA hpos hB.1 hB.1 hs h hη hb, fun r hr =>
    eq_of_isDualClassValue g ho hA hpos hB.1 hB.1 hs h hr⟩

/-- The surface with no points. -/
def noSurface : FibreSurface I M :=
  .ofMap (θ := fun _ => -1) contMDiff_const (fun _ => by simp) fun _ h => absurd h (by norm_num)

/-- Its class is zero. -/
theorem eq_zero_of_noSurface {b : Fin 2 → FrameOneForm A}
    (h : IsSurfaceClassValue g P o noSurface B b r) : r = 0 := by
  obtain ⟨-, -, -, bh, γ, Ω, -, -, hΩ, rfl⟩ := h
  have h0 : HasCoefficient (I := I) (fun _ : M => 0) fun i x => ∑ k,
      chartComponent (noSurface (I := I) (M := M)).dualForm i x k *
        slantTwoForm B (bh 0) (bh 1) γ i x (k + 1) (k + 2) := fun i x _ => by
    rw [show (noSurface (I := I) (M := M)).dualForm = 0 from CircleLattice.angularForm_const _]
    simp [chartComponent]
  rw [eq_of_hasCoefficient hΩ h0, Manifold.integral]
  split_ifs
  · exact finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.integral_eq_zero_of_ae (.of_forall fun y => smul_eq_zero_of_right _ rfl)
  · rfl

/-- The point class has exactly one value at every irreducible connection. -/
theorem existsUnique_isPointClassValue [I.Boundaryless] [ConnectedSpace M]
    (hpos : IsPositiveAtlas o A) (ho : A.IsOriented) (hB : P.IsIrreducible B)
    {b : Fin 4 → FrameOneForm A} (hb : ∀ l, P.IsOneForm (b l)) :
    ∃! r, IsPointClassValue g P o B b r := by
  borelize M
  have hA i := (hpos i).1
  have h := (isIrreducible_toForm_iff (I := I) g ho hA hB.1 hB.1).2 hB
  exact ⟨_, isPointClassValue g ho hA hpos hB.1 hB.1 h hb, fun r hr =>
    eq_of_isPointClassValue g ho hA hpos hB.1 hB.1 h hr⟩

/-- The forms are defined on the quotient by the gauge group: exact forms add nothing. -/
theorem isSurfaceClassValue_of_exact {b b' : Fin 2 → FrameOneForm A}
    (hb' : ∀ l, P.IsOneForm (b' l)) {θ : Fin 2 → FrameZeroForm A} (hθ : ∀ l, P.IsZeroForm (θ l))
    (hb : ∀ l i, ∀ x ∈ A.domain i, ∀ μ, b' l i x μ = b l i x μ + covDeriv B (θ l) i x μ)
    (h : IsSurfaceClassValue g P o R B b r) : IsSurfaceClassValue g P o R B b' r := by
  obtain ⟨hη, hB, -, c, γ, Ω, hc, h⟩ := h
  exact ⟨hη, hB, hb', c, γ, Ω, fun l => isHorizontalPart_of_exact g (hθ l) (hb l) (hc l), h⟩

/-- The form of a point is defined on the quotient too: exact forms add nothing. -/
theorem isPointClassValue_of_exact {b b' : Fin 4 → FrameOneForm A}
    (hb' : ∀ l, P.IsOneForm (b' l)) {θ : Fin 4 → FrameZeroForm A} (hθ : ∀ l, P.IsZeroForm (θ l))
    (hb : ∀ l i, ∀ x ∈ A.domain i, ∀ μ, b' l i x μ = b l i x μ + covDeriv B (θ l) i x μ)
    (h : IsPointClassValue g P o B b r) : IsPointClassValue g P o B b' r := by
  obtain ⟨hM, hB, -, c, γ, V, Ω, hc, h⟩ := h
  exact ⟨hM, hB, hb', c, γ, V, Ω, fun l => isHorizontalPart_of_exact g (hθ l) (hb l) (hc l), h⟩

open InstantonWeb.EmptyModel in
/-- On the manifold with no points there is no class of a point. -/
theorem not_isPointClassValue_noPoints [CompactSpace NoPoints] (P : BifoldBundle baseAtlas)
    (o : Manifold.Orientation baseModel NoPoints) (B : FrameOneForm baseAtlas)
    (b : Fin 4 → FrameOneForm baseAtlas) (r : ℝ) : ¬ IsPointClassValue baseMetric P o B b r :=
  fun h => h.1.toNonempty.elim no_point

end UniversalClassSanity

namespace TorusModel

/-- The constant connection is irreducible. -/
theorem isIrreducible_connection : bundle.IsIrreducible connection :=
  ⟨isConnection_connection, fun _ => eq_zero_of_parallel⟩

/-- The product connection is reducible. -/
theorem not_isIrreducible_zero : ¬ bundle.IsIrreducible 0 := fun h => by
  have h1 := h.2 _ (isZeroForm_constZero (star_so3 1 0 0)) fun i x hx => funext fun μ => by
    rw [covDeriv_constZero _ _ hx]
    simp
  have h2 := congrFun (congrFun h1 (0 : Coord 3)) 0
  rw [constZero_apply _ (self_mem_domain 0)] at h2
  exact one_ne_zero (so3_injective (h2.trans so3_zero.symm)).1

/-- A coclosed constant form is its own horizontal part. -/
theorem isHorizontalPart_constForm {v : Fin 3 → Fin 3 → ℝ} (hv : IsCoclosed v) :
    IsHorizontalPart metric bundle connection (constForm v) (constForm v) :=
  ⟨isOneForm_constForm v, exists_horizontal_constForm hv⟩

/-- The horizontal part at the connection is unique. -/
theorem isHorizontalPart_unique {b c c' : FrameOneForm atlas}
    (h : IsHorizontalPart metric bundle connection b c)
    (h' : IsHorizontalPart metric bundle connection b c') : c = c' := by
  obtain ⟨hc, θ, hθ, e⟩ := h
  obtain ⟨hc', θ', hθ', e'⟩ := h'
  exact eq_of_exact_difference hc hc' hθ hθ' e e'

/-- The vertical curvature at the connection is unique. -/
theorem isVerticalCurvature_unique {b c : FrameOneForm atlas} {γ γ' : FrameZeroForm atlas}
    (h : IsVerticalCurvature metric bundle connection b c γ)
    (h' : IsVerticalCurvature metric bundle connection b c γ') : γ = γ' :=
  eq_of_laplacian_eq h.1 h'.1 fun i x hx => (h.2 i x hx).trans (h'.2 i x hx).symm

theorem isVerticalCurvature_constForm (v u : Fin 3 → Fin 3 → ℝ) :
    IsVerticalCurvature metric bundle connection (constForm v) (constForm u)
      (verticalValue v u) :=
  ⟨isZeroForm_constZero (star_so3 _ _ _), fun i x hx => by
    rw [covAdjoint_covDeriv_verticalValue v u hx, contractedBracket,
      sum_gram_bracket_constForm v u hx]⟩

/-- The coefficient of the surface class for the dual form `c dx_l`. -/
theorem surface_coefficient (v u : Fin 3 → Fin 3 → ℝ) (l : Fin 3) (c : ℝ) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) :
    ∑ k, chartComponent (coordForm l c) i x k *
      slantTwoForm connection (constForm v) (constForm u) (verticalValue v u) i x (k + 1) (k + 2) =
    c * (-(1 / (8 * Real.pi ^ 2)) *
      ((if l = 2 then -bracketSum v u 2 else 0) -
        (∑ a, v (l + 1) a * u (l + 2) a - ∑ a, v (l + 2) a * u (l + 1) a))) := by
  rw [Finset.sum_eq_single l (fun k _ hk => by
      rw [chartComponent, coordForm_apply, if_neg hk, zero_mul]) (by simp),
    chartComponent, coordForm_apply, if_pos rfl]
  simp only [slantTwoForm, verticalValue, constZero_apply _ hx, constForm_apply _ hx,
    curvature_connection hx]
  fin_cases l <;> simp [components, bracket_so3, innerEnd_so3, Fin.sum_univ_three]

/-- The surface class at the connection on two coclosed constant forms, for the tori on which
`k x_l` is an integer: exactly one value. -/
theorem isSurfaceClassValue_layers_iff {v u : Fin 3 → Fin 3 → ℝ} (hv : IsCoclosed v)
    (hu : IsCoclosed u) (l : Fin 3) {k : ℤ} (hk : k ≠ 0) (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers l k hk) connection
        ![constForm v, constForm u] r ↔
      r = k * (-(1 / (8 * Real.pi ^ 2)) * ((if l = 2 then -bracketSum v u 2 else 0) -
        (∑ a, v (l + 1) a * u (l + 2) a - ∑ a, v (l + 2) a * u (l + 1) a))) := by
  rw [IsSurfaceClassValue, dualForm_layers]
  constructor
  · rintro ⟨-, -, -, bh, γ, Ω, hh, hγ, hΩ, rfl⟩
    have e₀ : bh 0 = constForm v :=
      isHorizontalPart_unique (hh 0) (isHorizontalPart_constForm hv)
    have e₁ : bh 1 = constForm u :=
      isHorizontalPart_unique (hh 1) (isHorizontalPart_constForm hu)
    rw [e₀, e₁] at hγ hΩ
    rw [isVerticalCurvature_unique hγ (isVerticalCurvature_constForm v u)] at hΩ
    exact integral_of_apply_chart fun i x hx => (hΩ i x hx).trans (surface_coefficient v u l k hx)
  · rintro rfl
    obtain ⟨Ω, hΩ⟩ := exists_apply_chart (k * (-(1 / (8 * Real.pi ^ 2)) *
      ((if l = 2 then -bracketSum v u 2 else 0) -
        (∑ a, v (l + 1) a * u (l + 2) a - ∑ a, v (l + 2) a * u (l + 1) a))))
    exact ⟨isClosed_coordForm l k, isIrreducible_connection,
      Fin.forall_fin_two.2 ⟨isOneForm_constForm v, isOneForm_constForm u⟩,
      ![constForm v, constForm u], verticalValue v u, Ω,
      Fin.forall_fin_two.2 ⟨isHorizontalPart_constForm hv, isHorizontalPart_constForm hu⟩,
      isVerticalCurvature_constForm v u,
      fun i x hx => (hΩ i x hx).trans (surface_coefficient v u l k hx).symm,
      (integral_of_apply_chart hΩ).symm⟩

/-- The class of the torus `x₂ = 0` on two vectors tangent to it: the curvature and the wedge both
contribute. -/
theorem surfaceValue_tangent (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 2 1 one_ne_zero) connection
        ![constForm (direction 2), constForm (direction 3)] r ↔ r = 1 / (4 * Real.pi ^ 2) := by
  rw [isSurfaceClassValue_layers_iff (isCoclosed_direction _) (isCoclosed_direction _)]
  simp [direction, bracketSum, Fin.sum_univ_three]
  ring_nf

/-- On two vectors normal to the surface only the curvature contributes. -/
theorem surfaceValue_normal (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 2 1 one_ne_zero) connection
        ![constForm (direction 0), constForm (direction 1)] r ↔ r = 1 / (8 * Real.pi ^ 2) := by
  rw [isSurfaceClassValue_layers_iff (isCoclosed_direction _) (isCoclosed_direction _)]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- The form is antisymmetric: the other order gives the opposite value. -/
theorem surfaceValue_swap (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 2 1 one_ne_zero) connection
        ![constForm (direction 1), constForm (direction 0)] r ↔ r = -(1 / (8 * Real.pi ^ 2)) := by
  rw [isSurfaceClassValue_layers_iff (isCoclosed_direction _) (isCoclosed_direction _)]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- For the torus `x₀ = 0` only the wedge of `(0, e₁, 0)` and `(0, 0, e₁)` contributes: the first
coordinate comes first. -/
theorem surfaceValue_first (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 0 1 one_ne_zero) connection
        ![constForm ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]], constForm (direction 1)] r ↔
      r = 1 / (8 * Real.pi ^ 2) := by
  rw [isSurfaceClassValue_layers_iff (by simp [IsCoclosed]) (isCoclosed_direction _)]
  simp [direction, Fin.sum_univ_three]

/-- Parallel tori multiply the value by their number, and the other orientation by `-1`. -/
theorem surfaceValue_scaled {k : ℤ} (hk : k ≠ 0) (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 2 k hk) connection
        ![constForm (direction 2), constForm (direction 3)] r ↔ r = k / (4 * Real.pi ^ 2) := by
  rw [isSurfaceClassValue_layers_iff (isCoclosed_direction _) (isCoclosed_direction _)]
  simp [direction, bracketSum, Fin.sum_univ_three]
  ring_nf

/-- The torus with its charts is one of the manifolds for which values exist and are unique. -/
theorem isPositiveAtlas_atlas : IsPositiveAtlas standard atlas ∧ atlas.IsOriented :=
  ⟨fun i => ⟨convex_ball _ _, fun x _ => frameSign_chart i x⟩, fun i j V ψ h r hr => by
    rw [jacobian_lift h hr, Matrix.det_one]
    exact one_pos⟩

/-- The form descends to the quotient by the gauge group: a gauge direction gives zero. -/
theorem surfaceValue_gaugeDirection (r : ℝ) :
    IsSurfaceClassValue metric bundle standard (layers 2 1 one_ne_zero) connection
        ![gaugeDirection 1 0 0, constForm (direction 1)] r ↔ r = 0 := by
  have hz : IsCoclosed fun _ _ => (0 : ℝ) := ⟨rfl, rfl, rfl⟩
  have hb : ∀ l, bundle.IsOneForm
      ((![gaugeDirection 1 0 0, constForm (direction 1)] : Fin 2 → FrameOneForm atlas) l) :=
    Fin.forall_fin_two.2 ⟨isOneForm_gaugeDirection 1 0 0, isOneForm_constForm _⟩
  have h0 := UniversalClassSanity.isSurfaceClassValue_of_exact metric hb
    (θ := ![constZero (so3 1 0 0), constZero (so3 0 0 0)])
    (Fin.forall_fin_two.2 ⟨isZeroForm_constZero (star_so3 _ _ _),
      isZeroForm_constZero (star_so3 _ _ _)⟩)
    (Fin.forall_fin_two.2 ⟨fun i x hx μ => by
      simp [gaugeDirection_apply _ _ _ hx, constForm_apply _ hx, so3_zero], fun i x hx μ => by
      simp [covDeriv_constZero _ _ hx, so3_zero]⟩)
    ((isSurfaceClassValue_layers_iff hz (isCoclosed_direction 1) 2 one_ne_zero 0).2
      (by simp [bracketSum]))
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  exact (UniversalClassSanity.existsUnique_isSurfaceClassValue metric isPositiveAtlas_atlas.1
    isPositiveAtlas_atlas.2 isIrreducible_connection hb).unique h h0

open Supplements.SkewTorus in
/-- The mixed entries of the inverse metric enter: for a metric in which the first two coordinate
vectors are not orthogonal, the class of the torus `x₂ = 0` on a vector along the first and one along
the second has a part from their bracket. -/
theorem surfaceValue_skewMetric (r : ℝ) :
    IsSurfaceClassValue skewMetric bundle standard (layers 2 1 one_ne_zero) connection
        ![constForm ![![2, -1, 0], 0, 0], constForm ![0, ![-1, 2, 0], 0]] r ↔
      r = -(11 / (16 * Real.pi ^ 2)) :=
  ⟨fun h => (UniversalClassSanity.existsUnique_isSurfaceClassValue skewMetric isPositiveAtlas_atlas.1
      isPositiveAtlas_atlas.2 isIrreducible_connection h.2.2.1).unique h isSurfaceClassValue_skew,
    fun h => h ▸ isSurfaceClassValue_skew⟩

/-- The product connection is reducible, so there is no value at it. -/
theorem not_isSurfaceClassValue_zero (b : Fin 2 → FrameOneForm atlas) (r : ℝ) :
    ¬ IsSurfaceClassValue metric bundle standard (layers 2 1 one_ne_zero) 0 b r :=
  fun h => not_isIrreducible_zero h.2.1

/-- The form `cos (2π x₀) dx₁` is not closed, so it has no value. -/
theorem not_isDualClassValue_waveForm (b : Fin 2 → FrameOneForm atlas) (r : ℝ) :
    ¬ IsDualClassValue metric bundle standard waveForm connection b r :=
  fun h => extDeriv_waveForm_ne_zero h.1.2

/-- The volume form grows with the third power of the lengths. -/
theorem volumeCoefficient_wideMetric (i : atlas.Index) (x : Coord 3) :
    volumeCoefficient wideMetric standard i x = 8 * volumeCoefficient metric standard i x :=
  Supplements.SkewTorus.volumeCoefficient_wideMetric i x

/-- The coefficient of the point class on four constant forms. -/
theorem slantFunction_verticalValue (v : Fin 4 → Fin 3 → Fin 3 → ℝ)
    (hv : ∀ l m, bracketSum (v l) (v m) 0 = 0 ∧ bracketSum (v l) (v m) 1 = 0) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) :
    slantFunction (fun l m => verticalValue (v l) (v m)) i x =
    -(1 / (8 * Real.pi ^ 2)) * (bracketSum (v 0) (v 1) 2 * bracketSum (v 2) (v 3) 2 -
      bracketSum (v 0) (v 2) 2 * bracketSum (v 1) (v 3) 2 +
      bracketSum (v 0) (v 3) 2 * bracketSum (v 1) (v 2) 2) := by
  simp [slantFunction, verticalValue, constZero_apply _ hx, innerEnd_so3, hv]

theorem quarter_smul_inj {a b : End3} : (4 : ℝ)⁻¹ • a = (4 : ℝ)⁻¹ • b ↔ a = b := by
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by rw [h]⟩
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (by norm_num : (4 : ℝ)⁻¹ ≠ 0)
    (congrArg (fun f : End3 => f v) h)

/-- The horizontal part does not see the scale of the metric. -/
theorem isHorizontalPart_wideMetric (b c : FrameOneForm atlas) :
    IsHorizontalPart wideMetric bundle connection b c ↔
      IsHorizontalPart metric bundle connection b c := by
  refine and_congr_right fun _ => exists_congr fun θ => and_congr_right fun _ =>
    forall_congr' fun i => forall₂_congr fun x _ => and_congr_right fun _ => ?_
  rw [covAdjoint_wideMetric]
  exact Iff.trans (by rw [InstantonWeb.FlatModel.smul_zero_end]) quarter_smul_inj

/-- The vertical curvature does not see the scale of the metric. -/
theorem isVerticalCurvature_wideMetric (b c : FrameOneForm atlas) (γ : FrameZeroForm atlas) :
    IsVerticalCurvature wideMetric bundle connection b c γ ↔
      IsVerticalCurvature metric bundle connection b c γ := by
  have hb : ∀ i x, contractedBracket wideMetric b c i x =
      (4 : ℝ)⁻¹ • contractedBracket metric b c i x := by
    intro i x
    simp [contractedBracket, inv_gram_wideMetric, gram_metric, Matrix.one_apply,
      Fin.sum_univ_three, InstantonWeb.FlatModel.zero_smul_end]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, sub_apply, smul_apply]
    module
  refine and_congr_right fun _ => forall_congr' fun i => forall₂_congr fun x _ => ?_
  rw [covAdjoint_wideMetric, hb, smul_comm (-2 : ℝ)]
  exact quarter_smul_inj

/-- The point class at the connection on four coclosed constant forms whose brackets lie along
the curvature: exactly one value, for the flat metric and for that of twice the lengths. -/
theorem isPointClassValue_constForm_iff {g : BifoldMetric atlas} (hg : g = metric ∨ g = wideMetric)
    (v : Fin 4 → Fin 3 → Fin 3 → ℝ) (hc : ∀ l, IsCoclosed (v l))
    (hv : ∀ l m, bracketSum (v l) (v m) 0 = 0 ∧ bracketSum (v l) (v m) 1 = 0) (r : ℝ) :
    IsPointClassValue g bundle standard connection (fun l => constForm (v l)) r ↔
      r = -(1 / (8 * Real.pi ^ 2)) * (bracketSum (v 0) (v 1) 2 * bracketSum (v 2) (v 3) 2 -
        bracketSum (v 0) (v 2) 2 * bracketSum (v 1) (v 3) 2 +
        bracketSum (v 0) (v 3) 2 * bracketSum (v 1) (v 2) 2) := by
  obtain ⟨s, hs, hvol⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ i x, volumeCoefficient g standard i x = s := by
    rcases hg with rfl | rfl
    · exact ⟨1, one_ne_zero, fun i x => by
        rw [volumeCoefficient, frameSign_chart]
        simp [gram_metric]⟩
    · exact ⟨8, by norm_num, fun i x => by
        rw [volumeCoefficient, frameSign_chart, sqrt_det_wideMetric, one_mul]⟩
  have hh (b c : FrameOneForm atlas) : IsHorizontalPart g bundle connection b c ↔
      IsHorizontalPart metric bundle connection b c := by
    rcases hg with rfl | rfl
    exacts [Iff.rfl, isHorizontalPart_wideMetric b c]
  have hγ (b c : FrameOneForm atlas) (γ : FrameZeroForm atlas) :
      IsVerticalCurvature g bundle connection b c γ ↔
        IsVerticalCurvature metric bundle connection b c γ := by
    rcases hg with rfl | rfl
    exacts [Iff.rfl, isVerticalCurvature_wideMetric b c γ]
  set t := -(1 / (8 * Real.pi ^ 2)) * (bracketSum (v 0) (v 1) 2 * bracketSum (v 2) (v 3) 2 -
    bracketSum (v 0) (v 2) 2 * bracketSum (v 1) (v 3) 2 +
    bracketSum (v 0) (v 3) 2 * bracketSum (v 1) (v 2) 2)
  have hd : ∀ i, ∀ x ∈ atlas.domain i, volumeCoefficient g standard i x *
      slantFunction (fun l m => verticalValue (v l) (v m)) i x = s * t := fun i x hx => by
    rw [hvol, slantFunction_verticalValue v hv hx]
  constructor
  · rintro ⟨-, -, -, bh, γ, V, Ω, h1, h2, hV, hΩ, rfl⟩
    have eb : bh = fun l => constForm (v l) := funext fun l =>
      isHorizontalPart_unique ((hh _ _).1 (h1 l)) (isHorizontalPart_constForm (hc l))
    subst eb
    have eγ : γ = fun l m => verticalValue (v l) (v m) := funext fun l => funext fun m =>
      isVerticalCurvature_unique ((hγ _ _ _).1 (h2 l m)) (isVerticalCurvature_constForm _ _)
    subst eγ
    rw [integral_of_apply_chart fun i x hx => (hV i x hx).trans (hvol i x),
      integral_of_apply_chart fun i x hx => (hΩ i x hx).trans (hd i x hx),
      mul_div_cancel_left₀ _ hs]
  · rintro rfl
    obtain ⟨V, hV⟩ := exists_apply_chart s
    obtain ⟨Ω, hΩ⟩ := exists_apply_chart (s * t)
    refine ⟨InstantonFloer.TorusAxis.connectedSpace, isIrreducible_connection,
      fun l => isOneForm_constForm _, fun l => constForm (v l),
      fun l m => verticalValue (v l) (v m), V, Ω,
      fun l => (hh _ _).2 (isHorizontalPart_constForm (hc l)),
      fun l m => (hγ _ _ _).2 (isVerticalCurvature_constForm _ _),
      fun i x hx => (hV i x hx).trans (hvol i x).symm,
      fun i x hx => (hΩ i x hx).trans (hd i x hx).symm, ?_⟩
    rw [integral_of_apply_chart hV, integral_of_apply_chart hΩ, mul_div_cancel_left₀ _ hs]

theorem bracketSum_direction (l m : Fin 4) :
    bracketSum (direction l) (direction m) 0 = 0 ∧
      bracketSum (direction l) (direction m) 1 = 0 := by
  fin_cases l <;> fin_cases m <;> simp [direction, bracketSum, Fin.sum_univ_three]

/-- The point class on the four directions. -/
theorem pointValue_directions (r : ℝ) :
    IsPointClassValue metric bundle standard connection (fun l => constForm (direction l)) r ↔
      r = -(1 / (8 * Real.pi ^ 2)) := by
  rw [isPointClassValue_constForm_iff (Or.inl rfl) _ isCoclosed_direction bracketSum_direction]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- The point class is normalised by the volume: twice the lengths give the same value. -/
theorem pointValue_wideMetric (r : ℝ) :
    IsPointClassValue wideMetric bundle standard connection (fun l => constForm (direction l)) r ↔
      r = -(1 / (8 * Real.pi ^ 2)) := by
  rw [isPointClassValue_constForm_iff (Or.inr rfl) _ isCoclosed_direction bracketSum_direction]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- An odd order of the same directions gives the opposite value. -/
theorem pointValue_odd (r : ℝ) :
    IsPointClassValue metric bundle standard connection
        (fun l => constForm (direction ((![0, 2, 1, 3] : Fin 4 → Fin 4) l))) r ↔
      r = 1 / (8 * Real.pi ^ 2) := by
  rw [isPointClassValue_constForm_iff (Or.inl rfl) _ (fun l => isCoclosed_direction _)
    (fun l m => bracketSum_direction _ _)]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- An even order gives the same value. -/
theorem pointValue_even (r : ℝ) :
    IsPointClassValue metric bundle standard connection
        (fun l => constForm (direction ((![0, 2, 3, 1] : Fin 4 → Fin 4) l))) r ↔
      r = -(1 / (8 * Real.pi ^ 2)) := by
  rw [isPointClassValue_constForm_iff (Or.inl rfl) _ (fun l => isCoclosed_direction _)
    (fun l m => bracketSum_direction _ _)]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- A repeated direction gives zero. -/
theorem pointValue_repeated (r : ℝ) :
    IsPointClassValue metric bundle standard connection
        (fun l => constForm (direction ((![0, 0, 2, 3] : Fin 4 → Fin 4) l))) r ↔ r = 0 := by
  rw [isPointClassValue_constForm_iff (Or.inl rfl) _ (fun l => isCoclosed_direction _)
    (fun l m => bracketSum_direction _ _)]
  simp [direction, bracketSum, Fin.sum_univ_three]

/-- A gauge direction gives zero, also together with vectors whose brackets with it are not
zero. -/
theorem pointValue_gaugeDirection (r : ℝ) :
    IsPointClassValue metric bundle standard connection
        ![gaugeDirection 0 0 1, constForm (direction 2), constForm (direction 0),
          constForm (direction 1)] r ↔ r = 0 := by
  have := InstantonFloer.TorusAxis.connectedSpace
  have hb : ∀ l, bundle.IsOneForm ((![gaugeDirection 0 0 1, constForm (direction 2),
      constForm (direction 0), constForm (direction 1)] : Fin 4 → FrameOneForm atlas) l) := by
    intro l
    fin_cases l
    exacts [isOneForm_gaugeDirection 0 0 1, isOneForm_constForm _, isOneForm_constForm _,
      isOneForm_constForm _]
  let v : Fin 4 → Fin 3 → Fin 3 → ℝ := ![fun _ _ => 0, direction 2, direction 0, direction 1]
  have h0 := UniversalClassSanity.isPointClassValue_of_exact metric hb
    (b := fun l => constForm (v l))
    (θ := fun l => constZero (so3 0 0 (if l = 0 then 1 else 0)))
    (fun l => isZeroForm_constZero (star_so3 _ _ _))
    (fun l i x hx μ => by
      fin_cases l <;>
        simp [v, gaugeDirection_apply _ _ _ hx, constForm_apply _ hx, covDeriv_constZero _ _ hx,
          so3_zero])
    ((isPointClassValue_constForm_iff (Or.inl rfl) v (fun l => by
        fin_cases l
        exacts [⟨rfl, rfl, rfl⟩, isCoclosed_direction 2, isCoclosed_direction 0,
          isCoclosed_direction 1])
      (fun l m => by
        fin_cases l <;> fin_cases m <;> simp [v, direction, bracketSum, Fin.sum_univ_three]) 0).2
      (by simp [v, bracketSum]))
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  exact (UniversalClassSanity.existsUnique_isPointClassValue metric isPositiveAtlas_atlas.1
    isPositiveAtlas_atlas.2 isIrreducible_connection hb).unique h h0

/-- There is no value at the product connection. -/
theorem not_isPointClassValue_zero (b : Fin 4 → FrameOneForm atlas) (r : ℝ) :
    ¬ IsPointClassValue metric bundle standard 0 b r :=
  fun h => not_isIrreducible_zero h.2.1

end TorusModel

end InstantonFloer.Admissible

end
