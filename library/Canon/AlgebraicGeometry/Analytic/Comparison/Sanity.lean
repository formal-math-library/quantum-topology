import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Topology.MetricSpace.Geodesic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Basic

open CategoryTheory AlgebraicGeometry Set
open scoped Manifold ContDiff Topology

namespace AnalyticComparison.Sanity

/-- A function complex-differentiable on an open disc is given near each point of the disc
by a convergent power series. Catches reading ⸢holomorphic⸣ as real differentiability.
Catalogue: nt-def-holomorphic-function-of-several-complex-variables. -/
theorem analyticAt_of_differentiableOn_ball {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) {z : ℂ} (hz : z ∈ Metric.ball c r) :
    AnalyticAt ℂ f z :=
  hf.analyticOnNhd Metric.isOpen_ball z hz

/-- Degenerate case `n = 0`: every function on `ℂ⁰ = Fin 0 → ℂ` is holomorphic on every subset.
Catches a definition that fails on the one-point space or demands a nonempty set of variables.
Catalogue: nt-def-holomorphic-function-of-several-complex-variables. -/
theorem differentiableOn_fin_zero (f : (Fin 0 → ℂ) → ℂ) (U : Set (Fin 0 → ℂ)) :
    DifferentiableOn ℂ f U := by
  rw [show f = fun _ ↦ f 0 from funext fun x ↦ congrArg f (Subsingleton.elim x 0)]
  exact (differentiable_const _).differentiableOn

/-- `ℂ` with the identity chart is a Riemann surface. Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_complex : RiemannSurface ℂ :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- Every open subset of `ℂ` (in particular a connected one) is a Riemann surface.
Catches a definition demanding compactness or simple connectivity.
Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_opens (U : TopologicalSpace.Opens ℂ) : RiemannSurface U :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- The upper half-plane `ℍ` is a Riemann surface. Catalogue: nt-def-riemann-surface. -/
theorem riemannSurface_upperHalfPlane : RiemannSurface UpperHalfPlane :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

section AlmostComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The standard structure on `E`: multiplication by `i`, as a real endomorphism. -/
noncomputable def stdJ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun _ ↦ (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- `stdJ` is multiplication by `i`. -/
theorem stdJ_apply (x v : E) : @Eq E (stdJ E x v) (Complex.I • v) := rfl

/-- Degenerate case: multiplication by `i` on `E` (e.g. `ℂⁿ`) is an integrable almost-complex
structure, the identity chart putting it in standard form. Catches a smoothness or `J² = -1` law
stated with the wrong sign, or a chart condition no structure can meet.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem isIntegrable_stdJ : IsIntegrableAlmostComplexStructure (stdJ E) where
  comp_self x := by
    ext v
    have hI : Complex.I • Complex.I • (show E from v) = -(show E from v) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    exact hI
  contMDiff x₀ := by
    rw [Bundle.contMDiffAt_section, contMDiffAt_iff_contDiffAt]
    refine (contDiffAt_const
      (c := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    ext v
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
    rfl
  exists_chart x := by
    refine ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x, ?_⟩
    intro y _ v
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y = ContinuousLinearMap.id ℝ E := by
      simp only [chartAt_self_eq]
      exact mfderiv_id
    simp only [hd]
    rfl

/-- Non-instance: the zero field is not an almost-complex structure on a nonzero space (it fails
`J² = -1`). Catches a definition dropping the law `J² = -1`.
Catalogue: nt-def-integrable-almost-complex-structure. -/
theorem not_isAlmostComplexStructure_zero [Nontrivial E] :
    ¬ IsAlmostComplexStructure (E := E) (M := E) (fun _ ↦ 0) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h0 := congrArg (fun L ↦ L v) (h.comp_self 0)
  change @Eq E 0 (-v) at h0
  exact hv (neg_eq_zero.mp h0.symm)

end AlmostComplex

/-- Test (standard apartment `ℝ`): `t ↦ a + t` is a geodesic segment from `a` to `b ≥ a`.
Catalogue: nt-def-geodesic. -/
theorem isGeodesicSegment_real {a b : ℝ} (hab : a ≤ b) :
    Metric.IsGeodesicSegment (fun t : ℝ ↦ a + t) a b := by
  have hd : dist a b = b - a := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  refine ⟨by simp only [add_zero], by rw [hd]; ring, fun s _ t _ ↦ ?_⟩
  rw [Real.dist_eq]
  congr 1
  ring

/-- Test (standard apartment `ℝ`): every geodesic segment from `a` to `b` runs inside the
closed interval between them. Catches a geodesic notion that is not a shortest path (e.g. any
continuous path, or a local isometry). Catalogue: nt-def-geodesic. -/
theorem image_subset_uIcc {a b : ℝ} {γ : ℝ → ℝ} (h : Metric.IsGeodesicSegment γ a b) :
    γ '' Icc 0 (dist a b) ⊆ uIcc a b := by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨h0, hd, hiso⟩ := h
  have h1 := hiso t ht 0 ⟨le_rfl, dist_nonneg⟩
  have h2 := hiso t ht _ ⟨dist_nonneg, le_rfl⟩
  rw [h0, Real.dist_eq, sub_zero] at h1
  rw [hd, Real.dist_eq] at h2
  rw [Real.dist_eq] at ht h2
  obtain ⟨ht0, ht1⟩ := ht
  rw [abs_of_nonneg ht0] at h1
  rw [abs_sub_comm t, abs_of_nonneg (by linarith : (0 : ℝ) ≤ |a - b| - t)] at h2
  rw [mem_uIcc]
  rcases abs_cases (γ t - a) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (γ t - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (a - b) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  first
  | (left; constructor <;> linarith)
  | (right; constructor <;> linarith)

/-- Non-instance: the two-point set `{0, 1} ⊆ ℝ` is not convex (the geodesic from `0` to `1`
passes through `1/2`). Catches a convexity notion that only asks for the endpoints.
Catalogue: nt-def-geodesic. -/
theorem not_isGeodesicallyConvex_pair : ¬ Metric.IsGeodesicallyConvex ({0, 1} : Set ℝ) := by
  intro h
  have h01 : dist (0 : ℝ) 1 = 1 := by rw [Real.dist_eq]; norm_num
  have := h 0 (by simp only [mem_insert_iff, mem_singleton_iff, true_or]) 1
    (by simp only [mem_insert_iff, mem_singleton_iff, one_ne_zero, or_true]) _
    (isGeodesicSegment_real zero_le_one)
    ⟨1 / 2, ⟨by norm_num, by rw [h01]; norm_num⟩, rfl⟩
  norm_num at this

section Coverings

variable (B : TopCat.{0})

/-- The identity of `B` is a covering map. -/
theorem isCoveringMap_id : IsCoveringMap (id : B → B) := fun x ↦
  have : Subsingleton (id ⁻¹' {x} : Set B) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ,
    { toFun e := (⟨e.1, trivial⟩, ⟨x, rfl⟩)
      invFun p := ⟨p.1.1, trivial⟩
      left_inv _ := rfl
      right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop },
    fun _ ↦ rfl⟩

/-- The identity covering of a connected space, as an object of `Cov(B)`. -/
def idCover [ConnectedSpace B] : TopCat.FiniteComponentCovering B :=
  ⟨Over.mk (𝟙 B), isCoveringMap_id B, (inferInstance : Finite (ConnectedComponents B))⟩

/-- Degenerate case: the fibre functor sends the identity covering of a connected space to a
one-point set. Catches a fibre taken as the whole total space, or an empty fibre functor.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem fibre_idCover [ConnectedSpace B] (b : B) :
    Nonempty ((TopCat.FiniteComponentCovering.fibre b).obj (idCover B)) ∧
      Subsingleton ((TopCat.FiniteComponentCovering.fibre b).obj (idCover B)) :=
  ⟨⟨⟨b, rfl⟩⟩, ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩⟩

/-- Degenerate case: the identity is a finite covering (one sheet).
Catalogue: nt-con-category-of-finite-tale-covers-of-the-analytic-space-x-an. -/
theorem exists_finiteCovering_id : ∃ Y : TopCat.FiniteCovering B, Y.obj = Over.mk (𝟙 B) :=
  ⟨⟨Over.mk (𝟙 B), isCoveringMap_id B, fun b ↦
    ((Set.finite_singleton b).subset fun _ he ↦ he).to_subtype⟩, rfl⟩

/-- `ℕ → *`, with `ℕ` discrete. -/
def natToPoint : TopCat.of ℕ ⟶ TopCat.of PUnit.{1} := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, by fun_prop⟩

/-- Non-instance: the infinitely-sheeted trivial covering `ℕ → *` is a covering map, but it is not
an object of `TopCat.FiniteCovering *`. Catches dropping finiteness of the fibres.
Catalogue: nt-con-category-of-finite-tale-covers-of-the-analytic-space-x-an. -/
theorem natToPoint_not_finite :
    ¬ ∃ Y : TopCat.FiniteCovering (TopCat.of PUnit.{1}), Y.obj = Over.mk natToPoint := by
  rintro ⟨⟨_, _, hfin⟩, rfl⟩
  have := (hfin PUnit.unit).of_injective (fun n ↦ (⟨n, rfl⟩ : natToPoint ⁻¹' {PUnit.unit}))
    fun _ _ hn ↦ congrArg Subtype.val hn
  exact not_finite ℕ

/-- Non-instance: `ℕ → *` is a covering map, but `ℕ` (discrete) has infinitely many connected
components, so it is not an object of `Cov(*)`. Catches dropping Milne's finiteness of the set of
components. Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem not_exists_finiteComponentCovering_natToPoint :
    ¬ ∃ Y : TopCat.FiniteComponentCovering (TopCat.of PUnit.{1}), Y.obj = Over.mk natToPoint := by
  rintro ⟨⟨_, _, hfin⟩, rfl⟩
  have : Finite (ConnectedComponents ℕ) := hfin
  have hinj : Function.Injective (ConnectedComponents.mk : ℕ → ConnectedComponents ℕ) :=
    fun m n h ↦ by
      rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
        connectedComponent_eq_singleton, singleton_eq_singleton_iff] at h
      exact h
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The fibre functor on morphisms: a map `f : Y ⟶ Y'` over `B` acts on `ψ⁻¹(b)` as `f` restricted
to the fibre. Catches a fibre functor constant or trivial on morphisms.
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
theorem fibre_map_apply {b : B} {Y Y' : TopCat.FiniteComponentCovering B} (f : Y ⟶ Y')
    (e : (TopCat.FiniteComponentCovering.fibre b).obj Y) :
    ((TopCat.FiniteComponentCovering.fibre b).map f e).1 = f.hom.left e.1 := rfl

end Coverings

/-- Degenerate case: `Spec ℂ` has at most one complex point over `ℂ`. Catches dropping the
condition that points lie over `Spec ℂ` (without it, every field automorphism of `ℂ` would give
a point). Catalogue: nt-con-analytification. -/
theorem subsingleton_complexPoints_spec :
    Subsingleton (Scheme.ComplexPoints (R := ℂ) (Spec (.of ℂ)) (𝟙 _)) := by
  constructor
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  apply Subtype.ext
  simp only [Category.comp_id] at hp hq
  exact hp.trans hq.symm

/-- Degenerate case: `Spec ℂ` has a complex point (the identity), so `(Spec ℂ)(ℂ)` is a single
point. Catches an empty notion of point. Catalogue: nt-con-analytification. -/
theorem nonempty_complexPoints_spec :
    Nonempty (Scheme.ComplexPoints (R := ℂ) (Spec (.of ℂ)) (𝟙 _)) :=
  ⟨⟨𝟙 _, by
    simp only [Category.comp_id, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]⟩⟩

/-- Smoke test, not a test of the topology: the one-point space `(Spec ℂ)(ℂ)` is discrete. It
follows from `subsingleton_complexPoints_spec` alone and holds for every topology on that type.
Catalogue: nt-con-analytification. -/
theorem discreteTopology_complexPoints_spec :
    DiscreteTopology (Scheme.ComplexPoints (R := ℂ) (Spec (.of ℂ)) (𝟙 _)) :=
  have := subsingleton_complexPoints_spec
  inferInstance

section Analytic

variable {R : Type} [CommRing R] [Algebra R ℂ] {X : Scheme.{0}} {s : X ⟶ Spec (.of R)}

/-- Every complex point lies in `⊤(ℂ)`. -/
theorem top_le_preimage_top (p : Scheme.ComplexPoints X s) : ⊤ ≤ p.1 ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial

/-- Every global regular function is continuous on `X(ℂ)` for the analytic topology. Catches a
topology too coarse to make regular functions continuous (e.g. the indiscrete or Zariski one).
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem continuous_eval (f : Γ(X, ⊤)) :
    Continuous fun p : Scheme.ComplexPoints X s ↦
      Scheme.ComplexPoints.eval f p (top_le_preimage_top p) := by
  refine continuous_def.2 fun V hV ↦ TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊤, f, V, hV, ?_⟩
  ext p
  exact ⟨fun h ↦ ⟨top_le_preimage_top p, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- For reduced `X`, every global regular function is a global section of `analyticSheaf`.
Catches a structure sheaf missing the algebraic functions (e.g. the empty or constant sheaf).
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem exists_analyticSheaf_eval [AlgebraicGeometry.IsReduced X] (f : Γ(X, ⊤)) :
    ∃ g : (Scheme.ComplexPoints.analyticSheaf (s := s)).obj.obj (Opposite.op ⊤),
      ∀ p, g.1 p = Scheme.ComplexPoints.eval f p.1 (top_le_preimage_top p.1) :=
  ⟨⟨fun p ↦ Scheme.ComplexPoints.eval f p.1 (top_le_preimage_top p.1),
    TopCat.PrelocalPredicate.sheafifyOf ⟨⊤, 1, fun _ ↦ f, fun v ↦ v 0, fun p ↦
      ⟨top_le_preimage_top p.1,
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt _, rfl⟩⟩⟩,
    fun _ ↦ rfl⟩

/-- For every open `U ⊆ X`, `U(ℂ)` is open in `X(ℂ)`. Catches a topology that forgets the opens
of `X` (e.g. one generated by the global regular functions only, or the indiscrete one).
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem isOpen_setOf_top_le_preimage (U : X.Opens) :
    IsOpen {p : Scheme.ComplexPoints X s | ⊤ ≤ p.1 ⁻¹ᵁ U} := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, 0, univ, isOpen_univ, ?_⟩
  ext p
  exact ⟨fun h ↦ ⟨h, trivial⟩, fun ⟨h, _⟩ ↦ h⟩

/-- A regular function on `U` is continuous on `U(ℂ)`. -/
theorem continuous_eval_subtype {U : X.Opens} (f : Γ(X, U)) :
    Continuous fun p : {p : Scheme.ComplexPoints X s // ⊤ ≤ p.1 ⁻¹ᵁ U} ↦
      Scheme.ComplexPoints.eval f p.1 p.2 := by
  refine continuous_def.2 fun V hV ↦ ?_
  have hO : IsOpen {p : Scheme.ComplexPoints X s | ∃ h : ⊤ ≤ p.1 ⁻¹ᵁ U,
      Scheme.ComplexPoints.eval f p h ∈ V} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, f, V, hV, rfl⟩
  convert hO.preimage (continuous_subtype_val (p := fun p : Scheme.ComplexPoints X s ↦
    ⊤ ≤ p.1 ⁻¹ᵁ U)) using 1
  ext p
  exact ⟨fun h ↦ ⟨p.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Upper bound: every section of `analyticSheaf` over an open `W ⊆ X(ℂ)` is continuous on `W`.
Catches a structure sheaf that is too large (e.g. the sheaf of all `ℂ`-valued functions, which
`exists_analyticSheaf_eval` also accepts).
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem continuous_analyticSheaf_obj [AlgebraicGeometry.IsReduced X]
    (W : TopologicalSpace.Opens (TopCat.of (Scheme.ComplexPoints X s)))
    (g : (Scheme.ComplexPoints.analyticSheaf (s := s)).obj.obj (Opposite.op W)) :
    Continuous g.1 := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨V, m, i, U, n, f, φ, H⟩ := g.2 x
  let e : V → {p : Scheme.ComplexPoints X s // ⊤ ≤ p.1 ⁻¹ᵁ U} := fun v ↦ ⟨v.1, (H v).1⟩
  have he : Continuous e :=
    Continuous.subtype_mk
      (continuous_subtype_val : Continuous fun v : V ↦ (v.1 : Scheme.ComplexPoints X s))
      fun v ↦ (H v).1
  have hv : Continuous fun v : V ↦ fun j ↦ Scheme.ComplexPoints.eval (f j) v.1 (H v).1 :=
    continuous_pi fun j ↦ Continuous.comp (f := e)
      (g := fun p : {p : Scheme.ComplexPoints X s // ⊤ ≤ p.1 ⁻¹ᵁ U} ↦
        Scheme.ComplexPoints.eval (f j) p.1 p.2) (continuous_eval_subtype (f j)) he
  have hg : (g.1 ∘ Set.inclusion (SetLike.coe_subset_coe.2 i.le)) =
      fun v : V ↦ φ fun j ↦ Scheme.ComplexPoints.eval (f j) v.1 (H v).1 :=
    funext fun v ↦ (H v).2.2
  have := (TopologicalSpace.Opens.isOpenEmbedding_of_le i.le).continuousAt_iff (g := g.1)
    (x := (⟨x.1, m⟩ : V))
  rw [hg] at this
  exact this.1 (ContinuousAt.comp (H ⟨x.1, m⟩).2.1.continuousAt hv.continuousAt)

end Analytic

/-- The affine line `𝔸¹_ℂ = Spec ℂ[x]` with its structure map to `Spec ℂ`. -/
noncomputable abbrev affineLine : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

/-- The coordinate `x`, a global regular function on `𝔸¹_ℂ`. -/
noncomputable abbrev affineLineCoord : Γ(Spec (.of (Polynomial ℂ)), ⊤) :=
  (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X

/-- The complex point `x = a` of `𝔸¹_ℂ`: `Spec` of evaluation at `a`. -/
noncomputable def affineLinePoint (a : ℂ) :
    Scheme.ComplexPoints (Spec (.of (Polynomial ℂ))) affineLine :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.algebraMap_apply, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩

/-- `eval` returns the value of the function: the coordinate of `𝔸¹_ℂ` takes the value `a` at the
point `x = a`. Catches an `eval` that does not evaluate (e.g. the constant `0`, which
`continuous_eval` and `exists_analyticSheaf_eval` both accept).
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem eval_affineLineCoord_affineLinePoint (a : ℂ) :
    Scheme.ComplexPoints.eval affineLineCoord (affineLinePoint a) (fun _ _ ↦ trivial) = a := by
  have h := congrArg (fun φ ↦ φ.hom affineLineCoord)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) a).toRingHom))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
  change ((affineLinePoint a).1.appLE ⊤ ((affineLinePoint a).1 ⁻¹ᵁ ⊤) le_rfl ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom).hom affineLineCoord = a
  rw [Scheme.Hom.appLE_eq_app]
  refine h.trans ?_
  rw [CommRingCat.hom_inv_apply]
  exact Polynomial.aeval_X a

/-- The coordinate of `𝔸¹_ℂ` is non-constant on `𝔸¹(ℂ)`. Catches a constant `eval`.
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
theorem exists_eval_affineLineCoord_ne :
    ∃ p q : Scheme.ComplexPoints (Spec (.of (Polynomial ℂ))) affineLine,
      Scheme.ComplexPoints.eval affineLineCoord p (fun _ _ ↦ trivial) ≠
        Scheme.ComplexPoints.eval affineLineCoord q (fun _ _ ↦ trivial) :=
  ⟨affineLinePoint 0, affineLinePoint 1, by
    rw [eval_affineLineCoord_affineLinePoint, eval_affineLineCoord_affineLinePoint]
    exact zero_ne_one⟩

/-- Constant maps `ℂ → X(ℂ)` are holomorphic. Catches a holomorphy notion so strong that no map
qualifies (which would make every variety Brody hyperbolic). Catalogue: nt-def-brody-hyperbolic. -/
theorem isHolomorphicMap_const {R : Type} [CommRing R] [Algebra R ℂ] {X : Scheme.{0}}
    {s : X ⟶ Spec (.of R)} (p : Scheme.ComplexPoints X s) :
    Scheme.ComplexPoints.IsHolomorphicMap (fun _ : ℂ ↦ p) :=
  ⟨continuous_const, fun _ f _ h ↦ ⟨fun _ ↦ Scheme.ComplexPoints.eval f p h, analyticAt_const,
    Filter.Eventually.of_forall fun _ ↦ ⟨h, rfl⟩⟩⟩

/-- Complex conjugation is not complex-differentiable at `0`. -/
theorem not_differentiableAt_conj_zero : ¬ DifferentiableAt ℂ (starRingEnd ℂ) 0 := by
  intro h
  have hd : HasDerivAt (starRingEnd ℂ) (deriv (starRingEnd ℂ) 0) 0 := h.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (y : ℂ)) (deriv (starRingEnd ℂ) 0) 0 :=
    HasDerivAt.comp_ofReal (by rwa [Complex.ofReal_zero])
  have h2 : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (y : ℂ)) 1 0 := by
    simp only [Complex.conj_ofReal]
    exact HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))
  have h3 : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ (Complex.I * w))
      (deriv (starRingEnd ℂ) 0 * (Complex.I * 1)) 0 :=
    HasDerivAt.comp (x := 0) (h₂ := starRingEnd ℂ) (hh₂ := by rwa [mul_zero])
      (hh := HasDerivAt.const_mul Complex.I (hasDerivAt_id (0 : ℂ)))
  have h4 : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ (Complex.I * w))
      (-Complex.I * deriv (starRingEnd ℂ) 0) 0 := by
    simp only [map_mul, Complex.conj_I]
    exact HasDerivAt.const_mul _ hd
  have e := h3.unique h4
  rw [h1.unique h2] at e
  have := congrArg Complex.im e
  norm_num at this

/-- Upper bound: the map `z ↦ (x = conj z)` from `ℂ` to `𝔸¹(ℂ)`, whose coordinate is complex
conjugation, is not holomorphic. Catches a holomorphy notion that is bare continuity, or that does
not test the pulled-back regular functions. Catalogue: nt-def-brody-hyperbolic. -/
theorem not_isHolomorphicMap_conj :
    ¬ Scheme.ComplexPoints.IsHolomorphicMap fun z ↦ affineLinePoint (starRingEnd ℂ z) := by
  rintro ⟨_, H⟩
  obtain ⟨ψ, hψ, hev⟩ := H ⊤ affineLineCoord 0 fun _ _ ↦ trivial
  have : starRingEnd ℂ =ᶠ[𝓝 0] ψ := hev.mono fun w ⟨_, hw⟩ ↦
    (eval_affineLineCoord_affineLinePoint _).symm.trans hw
  exact not_differentiableAt_conj_zero
    (DifferentiableAt.congr_of_eventuallyEq (AnalyticAt.differentiableAt hψ) this)

/-- Degenerate case: a point, `Spec ℂ`, is Brody hyperbolic. Catalogue: nt-def-brody-hyperbolic. -/
theorem isBrodyHyperbolic_spec : Scheme.IsBrodyHyperbolic (R := ℂ) (𝟙 (Spec (.of ℂ))) := by
  have := subsingleton_complexPoints_spec
  intro φ _
  exact ⟨φ 0, funext fun _ ↦ Subsingleton.elim _ _⟩

end AnalyticComparison.Sanity
