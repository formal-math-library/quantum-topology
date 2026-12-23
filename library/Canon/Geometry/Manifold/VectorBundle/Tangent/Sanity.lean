import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.ExampleCircleFigureEight
import Canon.Lemmas.Manifold.CircleCharts
import Canon.Lemmas.Manifold.LieGroupTangentTrivialization
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.NormalBundleTrivialization
import Canon.Lemmas.Manifold.NormalBundleWhitneySum
import Canon.Lemmas.Manifold.Parallelizable
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.CheckNormalSpaceRange
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.ExampleParallelizableHalfSpace
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.ExampleSphereNormalLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for `Canon.Geometry.Manifold.VectorBundle.Tangent`

Parallelizable manifolds: open subsets of a normed space, the half-space, the closed interval and
the empty manifold are parallelizable, so is every Lie group, by left translation, and with it
the circle, none of whose charts is global, and the torus, and so is the sphere `S³`; a manifold
is parallelizable exactly when its tangent bundle is isomorphic to the product bundle, and
parallelizability is invariant under diffeomorphism; a parallelization gives a continuous global
frame, and the open Möbius strip is not parallelizable.

Normal bundles: the normal space of a map is the orthogonal complement of the image of the
differential, a complement of it in finite dimension, of dimension the codimension for an
immersion, everything where the map is not differentiable; the topology of the total space; the
normal bundle of an immersion into a Euclidean space is locally trivial, with fibre `ℝᵏ` for the
codimension `k`, and a vector bundle in the sense of Mathlib, whose Whitney sum with the tangent
bundle is the trivial bundle `M × V`; the same for an immersion into any manifold `N` whose
Riemannian metric is continuous, with the Whitney sum `TM ⊕ ν_f ≅ f*TN`; the normal bundle of
the sphere in Euclidean space is a trivial line bundle; the normal lines of a figure-eight curve
at its crossing; the figure eight as an immersion of the circle, with a normal line bundle; the
identity, constant maps and `t ↦ t²`, where the rank jumps.

Normal bundles in `ℝⁿ`: the fibres in coordinates, for the standard inner product; the total
space as a subspace of `M × ℝⁿ`; local triviality and the vector bundle structure for an
immersion; linear subspaces, an axis of the plane, the identity and the unit sphere.
-/

namespace Manifold.IsParallelizableTests

open Bundle Set Module
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A parallelization gives a global frame: from a basis of the model fibre, a basis of every
tangent space whose vector fields are continuous sections of the tangent bundle. -/
theorem exists_frame_of_isParallelizable {n : ℕ} (b₀ : Basis (Fin n) ℝ E)
    (h : IsParallelizable I M) :
    ∃ b : ∀ x : M, Basis (Fin n) ℝ (TangentSpace I x),
      ∀ i, Continuous fun x : M => (⟨x, b x i⟩ : TangentBundle I M) := by
  obtain ⟨e, he, hl⟩ := h
  have hx : ∀ x : M, x ∈ e.baseSet := fun x => he ▸ mem_univ x
  refine ⟨fun x => b₀.map (e.continuousLinearEquivAt ℝ x (hx x)).symm.toLinearEquiv, fun i => ?_⟩
  have h1 : (fun x : M => (⟨x, b₀.map (e.continuousLinearEquivAt ℝ x (hx x)).symm.toLinearEquiv i⟩ :
      TangentBundle I M)) =
      (fun z : M × E => TotalSpace.mk' E z.1 (e.symm z.1 z.2)) ∘ fun x => (x, b₀ i) := by
    funext x
    simp only [Basis.map_apply, Function.comp_apply]
    rfl
  rw [h1]
  exact e.continuousOn_symm.comp_continuous (continuous_id.prodMk continuous_const)
    fun x => ⟨hx x, mem_univ _⟩

/-- The empty manifold is parallelizable. -/
theorem isParallelizable_of_isEmpty [IsEmpty M] : IsParallelizable I M :=
  ⟨{  toFun := fun z => isEmptyElim z.proj
      invFun := fun p => isEmptyElim p.1
      source := univ
      target := univ
      map_source' := fun z _ => isEmptyElim z.proj
      map_target' := fun p _ => isEmptyElim p.1
      left_inv' := fun z _ => isEmptyElim z.proj
      right_inv' := fun p _ => isEmptyElim p.1
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := fun z _ => isEmptyElim z.proj
      continuousOn_invFun := fun p _ => isEmptyElim p.1
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := preimage_univ.symm
      target_eq := univ_prod_univ.symm
      proj_toFun := fun z _ => isEmptyElim z.proj }, rfl, ⟨fun x _ => isEmptyElim x⟩⟩

end General

/-- Example: every open subset `U` of a real normed space `E`, for instance of `ℝⁿ`, is
parallelizable; so is `E` itself. -/
theorem isParallelizable_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) : IsParallelizable 𝓘(ℝ, E) U := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x⟩⟩
  · exact isParallelizable_of_isEmpty
  · refine ⟨trivializationAt E (TangentSpace 𝓘(ℝ, E)) x, ?_, inferInstance⟩
    rw [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq, OpenPartialHomeomorph.refl_source,
      preimage_univ]

/-- Example: the closed half-space `Hⁿ`, a manifold with boundary, is parallelizable. -/
theorem isParallelizable_euclideanHalfSpace (n : ℕ) [NeZero n] :
    IsParallelizable (𝓡∂ n) (EuclideanHalfSpace n) :=
  ParallelizableExamples.isParallelizable_euclideanHalfSpace n

/-- Example: the closed interval `[0, 1]`, a compact manifold with boundary whose atlas has two
charts, neither of them global, is parallelizable. -/
theorem isParallelizable_unitInterval : IsParallelizable (𝓡∂ 1) (Icc (0 : ℝ) 1) :=
  ParallelizableExamples.isParallelizable_unitInterval.1

/-- Example: every Lie group `G` is parallelizable. No chart is used: the trivialization is
`(g, w) ↦ (g, d(L_{g⁻¹})_g w)`, which carries a tangent vector `w` at `g` back to the tangent
space at the identity by the derivative of left translation by `g⁻¹`. -/
theorem isParallelizable_lieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I 1 G] : IsParallelizable I G :=
  (LieGroup.exists_trivialization_tangentBundle (I := I) (G := G)).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Example: the circle `S¹`, a compact manifold that is not contractible, is parallelizable by
its group structure. -/
theorem isParallelizable_circle : IsParallelizable (𝓡 1) Circle :=
  isParallelizable_lieGroup

/-- A parallelization need not come from a chart: the circle is parallelizable, yet no chart of
its atlas is defined on the whole circle and no chart trivialization of its tangent bundle over
the whole circle. -/
theorem isParallelizable_circle_and_forall_chart_source_ne_univ :
    IsParallelizable (𝓡 1) Circle ∧
      (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 1)) Circle, c.source ≠ univ) ∧
      ∀ z : Circle, (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡 1) : Circle → Type _) z).baseSet ≠ univ :=
  ⟨isParallelizable_circle, circle_chart_source_ne_univ, circle_trivializationAt_baseSet_ne_univ⟩

/-- Example: the torus `S¹ × S¹` is parallelizable, a Lie group again. -/
theorem isParallelizable_torus : IsParallelizable ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  isParallelizable_lieGroup

/-- Example: the sphere `S³`, the unit sphere of `ℝ⁴`, is parallelizable: it is diffeomorphic to
the Lie group of the unit quaternions. -/
theorem isParallelizable_sphere_three :
    IsParallelizable (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  _root_.Manifold.isParallelizable_sphere_three

/-- Parallelizability is invariant under diffeomorphism: a manifold diffeomorphic to a
parallelizable manifold is parallelizable. -/
theorem isParallelizable_of_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] (φ : M ≃ₘ^1⟮I, I⟯ N) (hN : IsParallelizable I N) :
    IsParallelizable I M :=
  hN.of_diffeomorph φ

/-- The source's wording: a manifold `M` is parallelizable if and only if its tangent bundle is
isomorphic to the product bundle `M × E`, `E` the model fibre. That is, the total space of the
tangent bundle is homeomorphic to `M × E` by a homeomorphism which commutes with the projections
to `M` and is linear on every tangent space. -/
theorem isParallelizable_iff_exists_homeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    IsParallelizable I M ↔ ∃ h : TangentBundle I M ≃ₜ M × E,
      (∀ p, (h p).1 = p.1) ∧
        ∀ x : M, IsLinearMap ℝ fun v : TangentSpace I x => (h ⟨x, v⟩).2 :=
  _root_.Manifold.isParallelizable_iff_exists_homeomorph I

/-- Non-instance: the open Möbius strip is not parallelizable. A parallelization would give a
continuous frame, and with it a coherent choice of orientations of the tangent planes, which
comes back reversed after one turn around the core circle. -/
theorem not_isParallelizable_moebiusStrip : ¬ IsParallelizable 𝓘(ℝ, ℝ × ℝ) MoebiusStrip := by
  intro h
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨b, hb⟩ := exists_frame_of_isParallelizable (Basis.finTwoProd ℝ) h
  exact MoebiusStrip.not_exists_coherent_orientation
    ⟨fun x => ((b x).reindex (finCongr hn.symm)).orientation,
      fun x₀ => Orientation.eventually_map_frame_orientation hn b hb x₀⟩

/-- What the strip of the last test is. `MoebiusStrip` is the quotient of the plane by the glide
reflection `(x, y) ↦ (x + 1, -y)`: there is a quotient map `p` of the plane onto it whose fibres
are the orbits, and read in the chart at `p q₀` the map `p` is near `q₀` a power of the glide
reflection. This manifold is not parallelizable. -/
theorem exists_isQuotientMap_moebiusStrip_and_not_isParallelizable :
    ∃ p : ℝ × ℝ → MoebiusStrip, Topology.IsQuotientMap p ∧
      (∀ q q', p q = p q' ↔ ∃ n : ℤ, q' = (q.1 + n, (-1 : ℝ) ^ n * q.2)) ∧
      (∀ q₀, ∃ n : ℤ, ∀ᶠ q in 𝓝 q₀,
        chartAt (ℝ × ℝ) (p q₀) (p q) = (q.1 - n, (-1 : ℝ) ^ n * q.2)) ∧
      ¬ IsParallelizable 𝓘(ℝ, ℝ × ℝ) MoebiusStrip := by
  refine ⟨MoebiusStrip.proj, MoebiusStrip.isQuotientMap_proj,
    fun q q' => MoebiusStrip.proj_eq_proj_iff, fun q₀ => ?_, not_isParallelizable_moebiusStrip⟩
  obtain ⟨n, hn⟩ := MoebiusStrip.eventuallyEq_chart_proj
    (chart_mem_atlas (ℝ × ℝ) (MoebiusStrip.proj q₀)) (mem_chart_source (ℝ × ℝ) _)
  exact ⟨n, hn⟩

end Manifold.IsParallelizableTests

namespace Manifold.NormalBundleTests

open Bundle Set Module Metric
open scoped Manifold ContDiff Topology InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

/-- A tangent vector of `N` at `f x` lies in the normal space exactly when it is orthogonal to
`Df_x u` for every tangent vector `u` of `M` at `x`. -/
theorem mem_normalSpace_iff (f : M → N) (x : M) (v : TangentSpace J (f x)) :
    v ∈ normalSpace I J f x ↔ ∀ u : TangentSpace I x, inner ℝ (mfderiv I J f x u) v = 0 := by
  unfold normalSpace Bundle.orthogonalComplement
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u
    exact h _ ⟨u, rfl⟩
  · rintro h _ ⟨u, rfl⟩
    exact h u

/-- The default value: at a point where `f` is not differentiable the normal space is the whole
tangent space of `N`. -/
theorem normalSpace_eq_top_of_not_mdifferentiableAt (f : M → N) (x : M)
    (h : ¬ MDifferentiableAt I J f x) : normalSpace I J f x = ⊤ := by
  refine eq_top_iff.2 fun v _ => (mem_normalSpace_iff f x v).2 fun u => ?_
  rw [mfderiv_zero_of_not_mdifferentiableAt h]
  exact inner_zero_left _

/-- No non-zero vector is both tangent and normal: if `Df_x u` lies in the normal space, it is
zero. -/
theorem eq_zero_of_mfderiv_mem_normalSpace (f : M → N) (x : M) (u : TangentSpace I x)
    (h : mfderiv I J f x u ∈ normalSpace I J f x) : mfderiv I J f x u = 0 :=
  inner_self_eq_zero.1 ((mem_normalSpace_iff f x _).1 h u)

/-- In finite dimension the tangent space of `N` at `f x` is the direct sum of the image
`Df_x(T_xM)` of the differential and the normal space. -/
theorem isCompl_range_mfderiv_normalSpace [FiniteDimensional ℝ F] (f : M → N) (x : M) :
    IsCompl (LinearMap.range (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)))
      (normalSpace I J f x) :=
  TangentNormalChecks.isCompl_range_mfderiv_normalSpace f x

/-- The rank of the normal space at a point where the differential is injective, as it is for an
immersion, is the codimension: together with the dimension of `M` it gives the dimension of
`N`. -/
theorem finrank_normalSpace_add_finrank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : M → N) (x : M) (hf : Function.Injective (mfderiv I J f x)) :
    finrank ℝ (normalSpace I J f x) + finrank ℝ E = finrank ℝ F := by
  have : FiniteDimensional ℝ (TangentSpace J (f x)) := inferInstanceAs (FiniteDimensional ℝ F)
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have h := Submodule.finrank_add_eq_of_isCompl
    (isCompl_range_mfderiv_normalSpace (I := I) (J := J) f x)
  have h2 : finrank ℝ (LinearMap.range
      (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x))) = finrank ℝ E :=
    LinearMap.finrank_range_of_inj hf
  have h3 : finrank ℝ (TangentSpace J (f x)) = finrank ℝ F := rfl
  omega

/-- At a point where the differential is injective, `(u, n) ↦ Df_x u + n` is a linear isomorphism
of `T_xM × ν_x` onto `T_{f x}N`: fibre by fibre, `f*TN` is the sum of `TM` and the normal
bundle. -/
theorem exists_linearEquiv_prod_normalSpace [FiniteDimensional ℝ F] (f : M → N) (x : M)
    (hf : Function.Injective (mfderiv I J f x)) :
    ∃ e : (TangentSpace I x × normalSpace I J f x) ≃ₗ[ℝ] TangentSpace J (f x),
      ∀ (u : TangentSpace I x) (n : normalSpace I J f x), e (u, n) = mfderiv I J f x u + n := by
  let e₁ : TangentSpace I x ≃ₗ[ℝ] LinearMap.range
      (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) :=
    LinearEquiv.ofInjective _ hf
  let e₂ := Submodule.prodEquivOfIsCompl _ _
    (isCompl_range_mfderiv_normalSpace (I := I) (J := J) f x)
  refine ⟨(e₁.prodCongr (LinearEquiv.refl ℝ _)).trans e₂, fun u n => ?_⟩
  simp [e₁, e₂]

/-- The fibre of the normal bundle over `x` is the normal space at `x`. -/
theorem normalBundle_eq_normalSpace (f : M → N) (x : M) :
    NormalBundle I J f x = ↥(normalSpace I J f x) :=
  rfl

/-- A constant map is not an immersion (unless `M` has dimension zero), and its normal space is
the whole tangent space. -/
theorem normalSpace_const (c : N) (x : M) : normalSpace I J (fun _ : M => c) x = ⊤ := by
  refine eq_top_iff.2 fun v _ => (mem_normalSpace_iff _ x v).2 fun u => ?_
  rw [mfderiv_const]
  exact inner_zero_left _

end General

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun y : M => TangentSpace I y)]

/-- Codimension zero: the identity map has zero normal spaces. -/
theorem normalSpace_id (x : M) : normalSpace I I (id : M → M) x = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  have h := (mem_normalSpace_iff (I := I) (J := I) (id : M → M) x v).1 hv v
  rw [mfderiv_id] at h
  exact (Submodule.mem_bot ℝ).2 (inner_self_eq_zero.1 h)

/-- Codimension zero: every fibre of the normal bundle of the identity map is a point. -/
theorem subsingleton_normalBundle_id (x : M) : Subsingleton (NormalBundle I I (id : M → M) x) := by
  rw [normalBundle_eq_normalSpace, normalSpace_id]
  infer_instance

end Identity

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : Type*}

/-- The topology of the total space. For a continuous map `f` of `M` into a Euclidean space `V`,
the map `(x, v) ↦ (x, v)` embeds the total space of the normal bundle in `M × V`, onto the set of
the pairs `(x, v)` with `v` normal to `f` at `x`. -/
theorem isEmbedding_normalBundle_prod (f : M → V) (hf : Continuous f) :
    Topology.IsEmbedding (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) ∧
    range (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
      ((p.proj, (OrthogonalComplement.inclusion p).2) : M × V)) =
      {q : M × V | q.2 ∈ (normalSpace I 𝓘(ℝ, V) f q.1 : Submodule ℝ V)} :=
  Manifold.isEmbedding_normalBundle_prod f hf

/-- The normal bundle of an immersion into a Euclidean space is a vector bundle: it is locally
trivial. Around every point `x₀` of `M` there is a trivialization of the normal bundle of an
immersion `f : M → V` with fibre `ℝᵏ`, `k` the codimension, that is linear on the fibres: the
total space over a neighbourhood `U` of `x₀` is homeomorphic to `U × ℝᵏ` over `U`. Over `U`
the orthogonal projection onto the normal space at `x₀` maps every normal space isomorphically
onto it. -/
theorem exists_trivialization_normalBundle [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] {f : M → V} (hf : IsSmoothImmersion I 𝓘(ℝ, V) f) (x₀ : M) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (π (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f)),
      x₀ ∈ e.baseSet ∧ e.IsLinear ℝ := by
  obtain ⟨e, he, hl⟩ := Manifold.exists_trivialization_normalBundle_euclideanSpace
    (F' := EuclideanSpace ℝ (Fin k)) (hf.1.of_le (by simp)) (hf.2 x₀) hk
  exact ⟨e, he, ⟨hl⟩⟩

/-- The normal bundle of an immersion into a Euclidean space is a vector bundle in the sense of
Mathlib: the normal spaces, with their topologies and that of the total space, carry the
structure of a fibre bundle with fibre `ℝᵏ` whose trivializations are linear on the fibres and
whose coordinate changes are continuous. -/
theorem exists_vectorBundle_normalBundle [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] {f : M → V} (hf : IsSmoothImmersion I 𝓘(ℝ, V) f) {k : ℕ}
    (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ _ : FiberBundle (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f),
      VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (NormalBundle I 𝓘(ℝ, V) f) :=
  Manifold.exists_vectorBundle_normalBundle (hf.1.of_le (by simp)) hf.2 hk

/-- The Whitney sum. For an immersion `f` into a Euclidean space `V` the pullback `f*TV`, the
trivial bundle `M × V`, is the Whitney sum of the tangent bundle and the normal bundle: the map
`(x, (u, n)) ↦ (x, Df_x u + n)` is a homeomorphism of the total space of `TM ⊕ ν_f` onto
`M × V`, and on each fibre it is the linear isomorphism of `T_xM × ν_x` onto `V`. -/
theorem exists_homeomorph_tangentSpace_prod_normalBundle [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {f : M → V}
    (hf : IsSmoothImmersion I 𝓘(ℝ, V) f) {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ V) :
    ∃ e : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I 𝓘(ℝ, V) f x) ≃ₜ M × V,
      ∀ (x : M) (u : TangentSpace I x) (n : normalSpace I 𝓘(ℝ, V) f x),
        e ⟨x, (u, n)⟩ = (x, mfderiv I 𝓘(ℝ, V) f x u + n) :=
  Manifold.exists_homeomorph_tangentSpace_prod_normalBundle (hf.1.of_le (by simp)) hf.2 hk

end Euclidean

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N => TangentSpace J y)]

/-- Riemannian targets. Let the inner products on the tangent spaces of `N` depend continuously
on the point (`IsContinuousRiemannianBundle`), as the metric of a Riemannian manifold does. Then
the normal bundle of an immersion `f : M → N` is locally trivial: around every point `x₀` of
`M` there is a trivialization with fibre `ℝᵏ`, `k` the codimension, that is linear on the
fibres. -/
theorem exists_trivialization_normalBundle_of_isContinuousRiemannianBundle {f : M → N}
    (hf : IsSmoothImmersion I J f) (x₀ : M) {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (π (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f)),
      x₀ ∈ e.baseSet ∧ e.IsLinear ℝ := by
  obtain ⟨e, he, hl⟩ :=
    Manifold.exists_trivialization_normalBundle_of_isContinuousRiemannianBundle
      (F' := EuclideanSpace ℝ (Fin k)) (hf.1.of_le (by simp)) (hf.2 x₀) hk
  exact ⟨e, he, ⟨hl⟩⟩

/-- The normal bundle of an immersion into a manifold with a continuous Riemannian metric is a
vector bundle in the sense of Mathlib, of rank the codimension: a fibre bundle with fibre `ℝᵏ`
whose trivializations are linear on the fibres and whose coordinate changes are continuous. -/
theorem exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle {f : M → N}
    (hf : IsSmoothImmersion I J f) {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ _ : FiberBundle (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f),
      VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (NormalBundle I J f) :=
  Manifold.exists_vectorBundle_normalBundle_of_isContinuousRiemannianBundle
    (hf.1.of_le (by simp)) hf.2 hk

/-- The Whitney sum `TM ⊕ ν_f ≅ f*TN`. For an immersion `f` into a manifold `N` with a
continuous Riemannian metric, the map `(x, (u, n)) ↦ (x, Df_x u + n)` is a homeomorphism of the
total space of the sum of the tangent bundle of `M` and the normal bundle onto the total space
of the pullback of the tangent bundle of `N`, linear on each fibre. -/
theorem exists_homeomorph_tangentSpace_prod_normalBundle_of_isContinuousRiemannianBundle
    {f : M → N} (hf : IsSmoothImmersion I J f) {k : ℕ} (hk : k + finrank ℝ E = finrank ℝ F) :
    ∃ e : TotalSpace (E × EuclideanSpace ℝ (Fin k))
        (fun x : M ↦ TangentSpace I x × NormalBundle I J f x) ≃ₜ
        TotalSpace F (f *ᵖ (TangentSpace J : N → Type _)),
      ∀ (x : M) (u : TangentSpace I x) (n : normalSpace I J f x),
        e ⟨x, (u, n)⟩ = ⟨x, (mfderiv I J f x u + n : TangentSpace J (f x))⟩ :=
  Manifold.exists_homeomorph_tangentSpace_prod_normalBundle_of_isContinuousRiemannianBundle
    (hf.1.of_le (by simp)) hf.2 hk

/-- Euclidean spaces are among these targets: the metric of an inner product space `V`, the same
inner product on every tangent space, depends continuously on the point. So the statements of
the section on Euclidean targets are cases of the three above. -/
theorem isContinuousRiemannianBundle_tangentSpace_euclidean {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    IsContinuousRiemannianBundle V (fun y : V => TangentSpace 𝓘(ℝ, V) y) :=
  ⟨⟨(riemannianMetricVectorSpace V).inner, (riemannianMetricVectorSpace V).contMDiff.continuous,
    fun _ _ _ => rfl⟩⟩

end Riemannian

section Sphere

/-- The inclusion of `Sⁿ` in `ℝⁿ⁺¹`, an embedding, is an immersion. -/
theorem isSmoothImmersion_coe_sphere (n : ℕ) :
    IsSmoothImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) :=
  SphereNormalLine.isSmoothImmersion_coe n

/-- The normal space of the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` at `v` is the line through `v`. -/
theorem normalSpace_coe_sphere (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v =
      ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))) :=
  SphereNormalLine.normalSpace_eq_span n v

/-- The position vector of a point of the sphere is a non-zero normal vector there. -/
theorem coe_mem_normalSpace_sphere (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v : EuclideanSpace ℝ (Fin (n + 1))) ∈
        normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          v ∧
      (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
  SphereNormalLine.coe_mem_normalSpace n v

/-- The normal bundle of the sphere `Sⁿ ⊂ ℝⁿ⁺¹` has rank one; for `n = 1` this is the circle in
the plane. -/
theorem finrank_normalBundle_sphere (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    finrank ℝ (NormalBundle (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      v) = 1 :=
  SphereNormalLine.finrank_euclideanNormalBundle n v

/-- The normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` is a trivial line bundle: its total space is homeomorphic to
`Sⁿ × ℝ` over `Sⁿ`, the normal vector over `x` with coordinate `t` being `t x`. -/
theorem exists_homeomorph_normalBundle_sphere (n : ℕ) :
    ∃ e : TotalSpace ℝ (NormalBundle (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ,
      ∀ p, (e p).1 = p.proj ∧
        ((OrthogonalComplement.inclusion p).2 : EuclideanSpace ℝ (Fin (n + 1))) =
          (e p).2 • (p.proj : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hg := (isEmbedding_normalBundle_prod (I := 𝓡 n) (F' := ℝ)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
    continuous_subtype_val).1
  have hmem : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ),
      t • (x : EuclideanSpace ℝ (Fin (n + 1))) ∈
        (normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          x : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := fun x t =>
    (SphereNormalLine.mem_normalSpace_iff n x _).2 ⟨t, rfl⟩
  have hxx : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin (n + 1))) = 1 :=
    fun x => by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
      norm_num
  have hval : ∀ p : TotalSpace ℝ (NormalBundle (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))),
      ((OrthogonalComplement.inclusion p).2 : EuclideanSpace ℝ (Fin (n + 1))) =
        inner ℝ (p.proj : EuclideanSpace ℝ (Fin (n + 1)))
          ((OrthogonalComplement.inclusion p).2 : EuclideanSpace ℝ (Fin (n + 1))) •
          (p.proj : EuclideanSpace ℝ (Fin (n + 1))) := by
    intro p
    have hp : ((OrthogonalComplement.inclusion p).2 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        (normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          p.proj : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
      (p.2 : normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        p.proj).2
    obtain ⟨a, ha⟩ := (SphereNormalLine.mem_normalSpace_iff n p.proj _).1 hp
    rw [← ha, real_inner_smul_right, hxx, mul_one]
  refine ⟨{
    toFun := fun p => (p.proj, inner ℝ (p.proj : EuclideanSpace ℝ (Fin (n + 1)))
      ((OrthogonalComplement.inclusion p).2 : EuclideanSpace ℝ (Fin (n + 1))))
    invFun := fun q => ⟨q.1, (⟨q.2 • (q.1 : EuclideanSpace ℝ (Fin (n + 1))), hmem q.1 q.2⟩ :
      normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        q.1)⟩
    left_inv := fun p => hg.injective (Prod.ext rfl (hval p).symm)
    right_inv := fun q => Prod.ext rfl (by
      change inner ℝ (q.1 : EuclideanSpace ℝ (Fin (n + 1)))
        (q.2 • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) = q.2
      rw [real_inner_smul_right, hxx, mul_one])
    continuous_toFun := by
      have h1 := hg.continuous
      exact (continuous_fst.comp h1).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp h1)).inner (continuous_snd.comp h1))
    continuous_invFun := by
      rw [hg.isInducing.continuous_iff]
      exact continuous_fst.prodMk
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)) },
    fun p => ⟨rfl, hval p⟩⟩

end Sphere

section Plane

open Complex

/-- In the plane `ℂ` the orthogonal complement of the line through `z ≠ 0` is the line through
`i z`. -/
theorem orthogonal_span_singleton_complex {z : ℂ} (hz : z ≠ 0) : (ℝ ∙ z)ᗮ = ℝ ∙ (I * z) := by
  have hle : ℝ ∙ (I * z) ≤ (ℝ ∙ z)ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Complex.inner]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, conj_re, mul_im, zero_add,
      conj_im]
    ring
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 : finrank ℝ (ℝ ∙ z) + finrank ℝ (ℝ ∙ z)ᗮ = finrank ℝ ℂ :=
    Submodule.finrank_add_finrank_orthogonal _
  rw [finrank_span_singleton hz, Complex.finrank_real_complex] at h1
  rw [finrank_span_singleton (mul_ne_zero I_ne_zero hz)]
  omega

/-- The normal line of a plane curve `g` at a point where its velocity `g'(t)` is not zero is
spanned by the velocity turned by a right angle. -/
theorem normalSpace_curve (g : ℝ → ℂ) (t : ℝ) (h0 : deriv g t ≠ 0) :
    normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t = (ℝ ∙ (I * deriv g t) : Submodule ℝ ℂ) := by
  have h1 : LinearMap.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t :
      TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (g t)) =
      (ℝ ∙ deriv g t : Submodule ℝ ℂ) := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
    exact LinearMap.range_toSpanSingleton (deriv g t)
  unfold normalSpace Bundle.orthogonalComplement
  beta_reduce
  exact (congrArg (Submodule.orthogonal (𝕜 := ℝ)) h1).trans (orthogonal_span_singleton_complex h0)

/-- The figure-eight curve `t ↦ (sin t, sin t cos t)` in the plane `ℂ`, which passes through the
origin at `t = 0` and again at `t = π`. -/
noncomputable def figureEight (t : ℝ) : ℂ :=
  Real.sin t + (Real.sin t * Real.cos t : ℝ) * I

/-- The velocity of the figure-eight curve is `(cos t, cos² t - sin² t)`. -/
theorem hasDerivAt_figureEight (t : ℝ) :
    HasDerivAt figureEight
      (Real.cos t + (Real.cos t * Real.cos t - Real.sin t * Real.sin t : ℝ) * I) t := by
  have h1 : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
    (Real.hasDerivAt_sin t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => ((Real.sin s * Real.cos s : ℝ) : ℂ))
      ((Real.cos t * Real.cos t + Real.sin t * -Real.sin t : ℝ) : ℂ) t :=
    ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).ofReal_comp
  have h3 := h1.add (h2.mul_const I)
  rwa [mul_neg, ← sub_eq_add_neg] at h3

/-- The velocity of the figure-eight curve never vanishes. -/
theorem deriv_figureEight_ne_zero (t : ℝ) : deriv figureEight t ≠ 0 := by
  rw [(hasDerivAt_figureEight t).deriv]
  intro h
  have hre : Real.cos t = 0 := by
    simpa [Complex.cos_ofReal_re] using congrArg Complex.re h
  have him : Real.cos t * Real.cos t - Real.sin t * Real.sin t = 0 := by
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using congrArg Complex.im h
  have := Real.sin_sq_add_cos_sq t
  rw [hre] at this him
  nlinarith

/-- The figure-eight curve is an immersion of the line in the plane, and it is not injective: an
immersion whose image crosses itself. -/
theorem isSmoothImmersion_figureEight :
    IsSmoothImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight ∧ figureEight 0 = figureEight Real.pi := by
  have hc : ContDiff ℝ ∞ figureEight :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.mul Real.contDiff_cos)).mul
        contDiff_const)
  refine ⟨⟨hc.contMDiff, fun t => ?_⟩, by simp [figureEight]⟩
  rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
  intro a b hab
  exact smul_left_injective ℝ (deriv_figureEight_ne_zero t) hab

/-- The normal line of the figure-eight curve at its first passage through the crossing. -/
theorem normalSpace_figureEight_zero :
    normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight 0 = (ℝ ∙ (-1 + I) : Submodule ℝ ℂ) := by
  rw [normalSpace_curve _ _ (deriv_figureEight_ne_zero 0), (hasDerivAt_figureEight 0).deriv]
  congr 2
  apply Complex.ext <;> simp

/-- The normal line of the figure-eight curve at its second passage through the crossing. -/
theorem normalSpace_figureEight_pi :
    normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight Real.pi = (ℝ ∙ (-1 - I) : Submodule ℝ ℂ) := by
  rw [normalSpace_curve _ _ (deriv_figureEight_ne_zero Real.pi),
    (hasDerivAt_figureEight Real.pi).deriv]
  congr 2
  apply Complex.ext <;> simp

/-- The normal bundle belongs to the map, not to its image: at the crossing of the figure-eight
curve the two passages have different normal lines in the same tangent plane. -/
theorem normalSpace_figureEight_zero_ne_pi :
    (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight 0 : Submodule ℝ ℂ) ≠
      (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight Real.pi : Submodule ℝ ℂ) := by
  rw [normalSpace_figureEight_zero, normalSpace_figureEight_pi]
  intro h
  have h1 : (-1 + I : ℂ) ∈ (ℝ ∙ (-1 - I) : Submodule ℝ ℂ) :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have hre := congrArg Complex.re ha
  have him := congrArg Complex.im ha
  simp at hre him
  linarith

/-- The normal bundle of the figure-eight immersion is a line bundle: around every parameter
`t`, also the two of the crossing, it has a trivialization with fibre `ℝ` that is linear on the
fibres. -/
theorem exists_trivialization_normalBundle_figureEight (t : ℝ) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin 1))
        (π (EuclideanSpace ℝ (Fin 1)) (NormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) figureEight)),
      t ∈ e.baseSet ∧ e.IsLinear ℝ :=
  exists_trivialization_normalBundle isSmoothImmersion_figureEight.1 t
    (by rw [Complex.finrank_real_complex, finrank_self])

end Plane

section Circle

/-- An immersion of the circle `S¹` in the plane that is not an embedding: the figure eight, the
restriction to the unit circle of `(x, y) ↦ (x, x y)`, is an immersion, and it sends both `(0, 1)`
and `(0, -1)` to the origin. -/
theorem isSmoothImmersion_circleFigureEight :
    IsSmoothImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight ∧
      circleFigureEight ⟨EuclideanSpace.single 1 1, by simp⟩ = 0 ∧
      circleFigureEight ⟨EuclideanSpace.single 1 (-1), by simp⟩ = 0 :=
  ⟨Manifold.isSmoothImmersion_circleFigureEight, circleFigureEight_north, circleFigureEight_south⟩

/-- The normal bundle of the figure eight on the circle has rank one. -/
theorem finrank_normalBundle_circleFigureEight (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    finrank ℝ (NormalBundle (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight v) = 1 := by
  have h := finrank_normalSpace_add_finrank (I := 𝓡 1) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    circleFigureEight v (Manifold.isSmoothImmersion_circleFigureEight.2 v)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact Nat.add_right_cancel h

/-- The normal bundle of the figure eight on the circle is a line bundle: around every point of
the circle it has a trivialization with fibre `ℝ` that is linear on the fibres. -/
theorem exists_trivialization_normalBundle_circleFigureEight
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin 1))
        (π (EuclideanSpace ℝ (Fin 1))
          (NormalBundle (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight)),
      v ∈ e.baseSet ∧ e.IsLinear ℝ :=
  exists_trivialization_normalBundle Manifold.isSmoothImmersion_circleFigureEight v
    (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])

/-- Over the crossing of the figure eight the two points of the circle have different normal
lines: the vector `(1, -1)` is normal at `(0, 1)` and not at `(0, -1)`. -/
theorem normalSpace_circleFigureEight_crossing :
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
        (normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight
          ⟨EuclideanSpace.single 1 1, by simp⟩ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∉
        (normalSpace (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleFigureEight
          ⟨EuclideanSpace.single 1 (-1), by simp⟩ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨single_sub_single_mem_normalSpace_circleFigureEight_north,
    single_sub_single_not_mem_normalSpace_circleFigureEight_south⟩

end Circle

section Line

/-- The map `t ↦ t²` of the line to itself is not an immersion: its differential vanishes at `0`,
and there the normal space is everything, while at `1` it is zero. The rank of the fibres
jumps, so for such a map the normal spaces do not form a vector bundle. -/
theorem normalSpace_sq :
    (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 0 : Submodule ℝ ℝ) = ⊤ ∧
      (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 1 : Submodule ℝ ℝ) = ⊥ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have key : ∀ t v : ℝ,
      v ∈ (normalSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) t : Submodule ℝ ℝ) ↔ t * v = 0 := by
    intro t v
    refine (mem_normalSpace_iff (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (fun t : ℝ => t ^ 2) t v).trans ?_
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, (hd t).deriv]
    have e : ∀ u : ℝ, inner ℝ ((ContinuousLinearMap.toSpanSingleton ℝ (2 * t)) u) v =
        2 * u * (t * v) := fun u => by
      simp only [ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left]
      change u * (v * (2 * t)) = _
      ring
    constructor
    · intro h
      have h1 : 2 * 1 * (t * v) = 0 := (e 1).symm.trans (h (1 : ℝ))
      linarith
    · intro h u
      exact (e u).trans (by rw [h, mul_zero])
  constructor
  · exact Submodule.eq_top_iff'.2 fun v : ℝ => (key 0 v).2 (zero_mul v)
  · exact (Submodule.eq_bot_iff _).2 fun (v : ℝ) hv => (one_mul v).symm.trans ((key 1 v).1 hv)

end Line

end Manifold.NormalBundleTests

namespace Manifold.EuclideanNormalBundleTests

open Bundle Set Module Metric
open scoped Manifold ContDiff Topology InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The fibre over `x` is the normal space at `x` of `ι` as a map into `ℝⁿ` with its standard
metric. -/
theorem euclideanNormalBundle_eq_normalSpace (n : ℕ) (ι : M → EuclideanSpace ℝ (Fin n))
    (x : M) :
    EuclideanNormalBundle I n ι x = ↥(normalSpace I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x) :=
  rfl

/-- The standard inner product of `ℝⁿ` in coordinates. -/
theorem inner_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ a b = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The vectors of the fibre over `x`: the `v` of `ℝⁿ` with `∑ᵢ (Dι_x u)ᵢ vᵢ = 0` for every
tangent vector `u` of `M` at `x`, that is, orthogonal to `DM_x = Dι_x(T_xM)` for the standard
inner product of `ℝⁿ`. -/
theorem range_val_euclideanNormalBundle (n : ℕ) (ι : M → EuclideanSpace ℝ (Fin n)) (x : M) :
    range (Subtype.val : EuclideanNormalBundle I n ι x → EuclideanSpace ℝ (Fin n)) =
      {v : EuclideanSpace ℝ (Fin n) | ∀ u : TangentSpace I x,
        ∑ i, WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x u) i * v i = 0} := by
  ext v
  have key : v ∈ (normalSpace I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) ↔
      ∀ u : TangentSpace I x,
        ∑ i, WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x u) i * WithLp.ofLp v i =
          0 := by
    rw [NormalBundleTests.mem_normalSpace_iff]
    refine forall_congr' fun u => ?_
    have e := inner_eq_sum (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x u) v
    exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
  constructor
  · rintro ⟨w, rfl⟩
    exact key.1 w.2
  · intro hv
    exact ⟨⟨v, key.2 hv⟩, rfl⟩

/-- The default value: over a point where `ι` is not differentiable the fibre is all of `ℝⁿ`. -/
theorem range_val_euclideanNormalBundle_of_not_mdifferentiableAt (n : ℕ)
    (ι : M → EuclideanSpace ℝ (Fin n)) (x : M)
    (h : ¬ MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x) :
    range (Subtype.val : EuclideanNormalBundle I n ι x → EuclideanSpace ℝ (Fin n)) = univ := by
  rw [range_val_euclideanNormalBundle]
  refine eq_univ_of_forall fun v u => ?_
  rw [mfderiv_zero_of_not_mdifferentiableAt h]
  change ∑ i, (0 : EuclideanSpace ℝ (Fin n)) i * v i = 0
  simp

/-- A constant map is not an immersion, and every vector of `ℝⁿ⁺¹` is normal to it: the fibres
are all of `ℝⁿ⁺¹` and have more than one point. -/
theorem nontrivial_euclideanNormalBundle_const (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1)))
    (x : M) : Nontrivial (EuclideanNormalBundle I (n + 1) (fun _ : M => c) x) := by
  have hmem : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      v ∈ (normalSpace I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun _ : M => c) x :
        Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := fun v => by
    rw [NormalBundleTests.normalSpace_const]
    trivial
  refine ⟨⟨⟨0, hmem 0⟩, ⟨EuclideanSpace.single 0 1, hmem _⟩, fun h => ?_⟩⟩
  have h2 : (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) (congrArg Subtype.val h)
  simp at h2

/-- The ranks of the tangent space and of the normal fibre add up to `n` where the differential
of `ι` is injective, as it is for the inclusion of a submanifold. -/
theorem finrank_euclideanNormalBundle_add_finrank [FiniteDimensional ℝ E] (n : ℕ)
    (ι : M → EuclideanSpace ℝ (Fin n)) (x : M)
    (hι : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x)) :
    finrank ℝ (EuclideanNormalBundle I n ι x) + finrank ℝ E = n := by
  have h := NormalBundleTests.finrank_normalSpace_add_finrank (I := I)
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ι x hι
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- `ν` is a vector bundle: it is locally trivial. For an immersion `ι` of a smooth manifold of
dimension `m` in `ℝⁿ`, for instance the inclusion of a smooth submanifold, every point `x₀` has a
neighbourhood `U` over which the total space `{(x, v) | v ⊥ DM_x}` is homeomorphic to `U × ℝᵏ`,
`k = n - m`, by a map over `U` that is linear on the fibres. -/
theorem exists_trivialization_euclideanNormalBundle [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (n k : ℕ) (hk : k + finrank ℝ E = n) (ι : M → EuclideanSpace ℝ (Fin n))
    (hι : IsSmoothImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι) (x₀ : M) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin k))
        (π (EuclideanSpace ℝ (Fin k)) (EuclideanNormalBundle I n ι)),
      x₀ ∈ e.baseSet ∧ e.IsLinear ℝ :=
  NormalBundleTests.exists_trivialization_normalBundle hι x₀
    (hk.trans finrank_euclideanSpace_fin.symm)

/-- With these data `ν` is a vector bundle in the sense of Mathlib, for an immersion `ι` of a
smooth manifold of dimension `m` in `ℝⁿ`: a fibre bundle with fibre `ℝᵏ`, `k = n - m`, whose
trivializations are linear on the fibres and whose coordinate changes are continuous. -/
theorem exists_vectorBundle_euclideanNormalBundle [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (n k : ℕ) (hk : k + finrank ℝ E = n) (ι : M → EuclideanSpace ℝ (Fin n))
    (hι : IsSmoothImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι) :
    ∃ _ : FiberBundle (EuclideanSpace ℝ (Fin k)) (EuclideanNormalBundle I n ι),
      VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanNormalBundle I n ι) :=
  NormalBundleTests.exists_vectorBundle_normalBundle hι
    (hk.trans finrank_euclideanSpace_fin.symm)

/-- The total space is the set of the pairs `(x, v)` of `M × ℝⁿ` with `v ⊥ DM_x`, with the
topology of a subspace of `M × ℝⁿ`, and the projection is `(x, v) ↦ x`. -/
theorem isEmbedding_euclideanNormalBundle_prod (n : ℕ) (ι : M → EuclideanSpace ℝ (Fin n))
    (hι : Continuous ι) :
    Topology.IsEmbedding (fun p : TotalSpace (EuclideanSpace ℝ (Fin n))
        (EuclideanNormalBundle I n ι) =>
      ((p.proj, Subtype.val p.2) : M × EuclideanSpace ℝ (Fin n))) ∧
    range (fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (EuclideanNormalBundle I n ι) =>
      ((p.proj, Subtype.val p.2) : M × EuclideanSpace ℝ (Fin n))) =
      {q : M × EuclideanSpace ℝ (Fin n) | ∀ u : TangentSpace I q.1,
        ∑ i, WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι q.1 u) i * q.2 i = 0} := by
  obtain ⟨h1, h2⟩ := NormalBundleTests.isEmbedding_normalBundle_prod (I := I)
    (F' := EuclideanSpace ℝ (Fin n)) ι hι
  refine ⟨h1, h2.trans ?_⟩
  ext q
  constructor
  · intro hq
    have h3 : q.2 ∈ range (Subtype.val : EuclideanNormalBundle I n ι q.1 →
        EuclideanSpace ℝ (Fin n)) := ⟨⟨q.2, hq⟩, rfl⟩
    rw [range_val_euclideanNormalBundle] at h3
    exact h3
  · intro hq
    have h3 : q.2 ∈ range (Subtype.val : EuclideanNormalBundle I n ι q.1 →
        EuclideanSpace ℝ (Fin n)) := by
      rw [range_val_euclideanNormalBundle]
      exact hq
    obtain ⟨w, hw⟩ := h3
    change q.2 ∈ (normalSpace I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι q.1 :
      Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    rw [← hw]
    exact w.2

end General

section Linear

/-- A linear subspace. For a continuous linear map `L` into `ℝⁿ`, for instance the inclusion of
a linear subspace, every fibre is the set of the vectors orthogonal to the image of `L`. -/
theorem range_val_euclideanNormalBundle_continuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (L : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (x : E) :
    range (Subtype.val : EuclideanNormalBundle 𝓘(ℝ, E) n L x → EuclideanSpace ℝ (Fin n)) =
      {v : EuclideanSpace ℝ (Fin n) | ∀ u : E, ∑ i, L u i * v i = 0} := by
  rw [range_val_euclideanNormalBundle]
  have hL : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) L x = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  rw [hL]
  rfl

/-- The identity map of `ℝⁿ`: the only normal vector is zero. -/
theorem range_val_euclideanNormalBundle_id (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    range (Subtype.val : EuclideanNormalBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) n id x →
      EuclideanSpace ℝ (Fin n)) = {0} := by
  have h := range_val_euclideanNormalBundle_continuousLinearMap n
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x
  refine h.trans ?_
  ext v
  constructor
  · intro hv
    have h2 := hv v
    rw [← inner_eq_sum] at h2
    exact inner_self_eq_zero.1 h2
  · rintro rfl u
    change ∑ i, u i * (0 : EuclideanSpace ℝ (Fin n)) i = 0
    simp

/-- The identity map of `ℝⁿ`: the fibres of the normal bundle are points. -/
theorem subsingleton_euclideanNormalBundle_id (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Subsingleton (EuclideanNormalBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) n id x) :=
  NormalBundleTests.subsingleton_normalBundle_id x

/-- The first axis of the plane, `t ↦ (t, 0)`: the normal fibre at every point is the second
axis, the vectors `v` with `v₀ = 0`. -/
theorem range_val_euclideanNormalBundle_axis (t : ℝ) :
    range (Subtype.val : EuclideanNormalBundle 𝓘(ℝ, ℝ) 2
        (fun s : ℝ => (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 2))) t →
      EuclideanSpace ℝ (Fin 2)) = {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  have h := range_val_euclideanNormalBundle_continuousLinearMap 2
    ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))) t
  have hfun : (fun s : ℝ => (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 2))) =
      ⇑(ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) := by
    funext s
    ext i
    fin_cases i <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [hfun]
  refine h.trans ?_
  ext v
  constructor
  · intro hv
    have h2 := hv 1
    simpa [Fin.sum_univ_two, ContinuousLinearMap.toSpanSingleton_apply] using h2
  · intro hv u
    have hv' : v 0 = 0 := hv
    simp [ContinuousLinearMap.toSpanSingleton_apply, hv']

end Linear

section Sphere

/-- The unit sphere `Sⁿ ⊂ ℝⁿ⁺¹`: the normal fibre at `v` is the line through `v`. -/
theorem range_val_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    range (Subtype.val : EuclideanNormalBundle (𝓡 n) (n + 1)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v →
      EuclideanSpace ℝ (Fin (n + 1))) =
      {w | ∃ a : ℝ, a • (v : EuclideanSpace ℝ (Fin (n + 1))) = w} := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact (SphereNormalLine.mem_normalSpace_iff n v _).1 u.2
  · intro hw
    exact ⟨⟨w, (SphereNormalLine.mem_normalSpace_iff n v w).2 hw⟩, rfl⟩

/-- The normal fibres of the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` are not zero: over `v` the fibre contains
`0` and `v`. -/
theorem nontrivial_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nontrivial (EuclideanNormalBundle (𝓡 n) (n + 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      v) := by
  obtain ⟨hv, hv0⟩ := NormalBundleTests.coe_mem_normalSpace_sphere n v
  refine ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨(v : EuclideanSpace ℝ (Fin (n + 1))), hv⟩, fun h => ?_⟩⟩
  exact hv0 (congrArg Subtype.val h).symm

/-- The normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` has rank one. -/
theorem finrank_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    finrank ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      v) = 1 :=
  SphereNormalLine.finrank_euclideanNormalBundle n v

/-- The normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` is a line bundle: around every point it has a
trivialization with fibre `ℝ` that is linear on the fibres. -/
theorem exists_trivialization_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin 1))
        (π (EuclideanSpace ℝ (Fin 1)) (EuclideanNormalBundle (𝓡 n) (n + 1)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))))),
      v ∈ e.baseSet ∧ e.IsLinear ℝ :=
  exists_trivialization_euclideanNormalBundle (n + 1) 1
    (by rw [finrank_euclideanSpace_fin, add_comm]) _
    (NormalBundleTests.isSmoothImmersion_coe_sphere n) v

/-- The normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` is a trivial line bundle: its total space is homeomorphic
to `Sⁿ × ℝ` over `Sⁿ`, the normal vector over `x` with coordinate `t` being `t x`. -/
theorem exists_homeomorph_euclideanNormalBundle_sphere (n : ℕ) :
    ∃ e : TotalSpace ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ,
      ∀ p, (e p).1 = p.proj ∧
        (Subtype.val p.2 : EuclideanSpace ℝ (Fin (n + 1))) =
          (e p).2 • (p.proj : EuclideanSpace ℝ (Fin (n + 1))) :=
  NormalBundleTests.exists_homeomorph_normalBundle_sphere n

end Sphere

end Manifold.EuclideanNormalBundleTests
