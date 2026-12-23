/-
Tests for smooth fibre metrics, the L² product and formal adjoints.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.DifferentialOperator.SobolevBasic
import Canon.Lemmas.Manifold.DifferentialOperator.Torus
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Canon.Lemmas.Manifold.EllipticPatch.Gram
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Manifold.TorusTranslation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Tests for fibre inner products and formal adjoints

The product bundle has smooth inner products, so has every smooth Riemannian bundle, and a metric
with a jump or a kink is not smooth. The `L²` product is conjugate symmetric and definite, formal adjoints
are unique, a real function is its own adjoint, a scalar has its conjugate as adjoint, so that
multiplication by `i` is not its own, and on the torus a translation has the opposite one. On
the flat torus `⟪c, d⟫ = c̄ d` for constants and a derivative has its negative as adjoint. On a smooth
bundle a smooth metric has smooth matrices in local frames.
-/

noncomputable section

namespace Manifold.FormalAdjointSanity

open Bundle MeasureTheory Filter Topology
open scoped Manifold ContDiff

/-- A product bundle with an inner product on its fibre has smooth inner products. -/
theorem isSmooth_trivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] :
    IsSmoothHermitianBundle I 𝕜 F (Trivial M F) :=
  isSmoothHermitianBundle_trivial

/-- A smooth Riemannian bundle in Mathlib's sense has smoothly varying inner products. -/
theorem isSmooth_of_isContMDiffRiemannianBundle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] :
    IsSmoothHermitianBundle I ℝ F V := ⟨fun s t => s.2.inner_bundle t.2⟩

/-! ### Metrics with a jump and with a kink -/

/-- A weight function on the line, bounded below by one. -/
def Weight : Type := {w : ℝ → ℝ // ∀ x, 1 ≤ w x}

/-- The product line bundle over the line, to be weighted by `w`. -/
def Weighted (_w : Weight) : ℝ → Type := Trivial ℝ ℝ

section Weighted

variable (w : Weight)

instance (x : ℝ) : AddCommGroup (Weighted w x) := inferInstanceAs (AddCommGroup ℝ)
instance (x : ℝ) : Module ℝ (Weighted w x) := inferInstanceAs (Module ℝ ℝ)
instance (x : ℝ) : TopologicalSpace (Weighted w x) := inferInstanceAs (TopologicalSpace ℝ)
instance (x : ℝ) : IsTopologicalAddGroup (Weighted w x) :=
  inferInstanceAs (IsTopologicalAddGroup ℝ)
instance (x : ℝ) : ContinuousConstSMul ℝ (Weighted w x) :=
  inferInstanceAs (ContinuousConstSMul ℝ ℝ)
instance : TopologicalSpace (TotalSpace ℝ (Weighted w)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace ℝ (Trivial ℝ ℝ)))
instance : FiberBundle ℝ (Weighted w) := inferInstanceAs (FiberBundle ℝ (Trivial ℝ ℝ))
instance : VectorBundle ℝ ℝ (Weighted w) := inferInstanceAs (VectorBundle ℝ ℝ (Trivial ℝ ℝ))

/-- The metric `w x · v u`. -/
def weightedMetric : RiemannianMetric (Weighted w) where
  inner x := (w.1 x • (ContinuousLinearMap.mul ℝ ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  symm x v u := congrArg (w.1 x * ·) (mul_comm (show ℝ from v) u)
  pos x v hv :=
    mul_pos (one_pos.trans_le (w.2 x)) (mul_self_pos (a := (show ℝ from v)).2 hv)
  continuousAt x := (show Continuous fun v : ℝ =>
    (w.1 x • ContinuousLinearMap.mul ℝ ℝ) v v by fun_prop).continuousAt
  isVonNBounded x := by
    refine (NormedSpace.isVonNBounded_closedBall ℝ ℝ 1).subset fun (v : ℝ) hv => ?_
    replace hv : w.1 x * (v * v) < 1 := hv
    refine mem_closedBall_zero_iff.2 ?_
    rw [Real.norm_eq_abs, ← sq_le_one_iff₀ (abs_nonneg _), sq_abs, sq]
    nlinarith [mul_self_nonneg v, w.2 x]

instance : RiemannianBundle (Weighted w) := ⟨weightedMetric w⟩

/-- The weight `2` at `0` and `1` elsewhere. -/
def jumpWeight : Weight :=
  ⟨fun x => if x = 0 then 2 else 1, fun x => by simp only; split_ifs <;> norm_num⟩

/-- The weight `1 + |x|`. -/
def kinkWeight : Weight := ⟨fun x => 1 + |x|, fun x => le_add_of_nonneg_right (abs_nonneg x)⟩

variable {w}

/-- The square of the length of the section `1` is smooth if the inner products are. -/
theorem contDiff_weight (h : IsSmoothHermitianBundle 𝓘(ℝ, ℝ) ℝ ℝ (Weighted w)) :
    ContDiff ℝ ∞ w.1 := by
  have hone : (fun _ => (1 : ℝ) : ∀ x, Weighted w x) ∈ contMDiffSections 𝓘(ℝ, ℝ) ℝ ℝ (Weighted w) :=
    fun x => (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (E := Weighted w)
      (s := fun _ => (1 : ℝ)) x).2 contMDiffAt_const
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => w.1 x * ((1 : ℝ) * 1) :=
    h.contMDiff_inner ⟨_, hone⟩ ⟨_, hone⟩
  simpa using h1.contDiff

end Weighted

/-- A fibre metric with a jump is not smooth. -/
theorem not_isSmooth_jump : ¬ IsSmoothHermitianBundle 𝓘(ℝ, ℝ) ℝ ℝ (Weighted jumpWeight) := by
  intro h
  have h2 := ((contDiff_weight h).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h3 : Tendsto jumpWeight.1 (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => by
      simp [jumpWeight, show x ≠ 0 from hx])
  exact absurd (tendsto_nhds_unique h2 h3) (by simp [jumpWeight])

/-- A continuous fibre metric with a kink is not smooth. -/
theorem not_isSmooth_kink : ¬ IsSmoothHermitianBundle 𝓘(ℝ, ℝ) ℝ ℝ (Weighted kinkWeight) := by
  intro h
  have h1 := ((contDiff_weight h).differentiable (by simp)).differentiableAt (x := (0 : ℝ))
  refine not_differentiableAt_abs_zero ?_
  simpa [kinkWeight] using h1.sub_const (1 : ℝ)

/-! ### The `L²` product and adjoints -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 G W]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The product is conjugate symmetric. -/
theorem conj_sectionInner (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    (starRingEnd 𝕜) (sectionInner g s t) = sectionInner g t s := by
  rw [sectionInner, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x => inner_conj_symm _ _)

/-- The pointwise products of smooth sections are integrable. -/
theorem integrable_inner (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    Integrable (fun x => (inner 𝕜 (s.1 x) (t.1 x) : 𝕜)) (Riemannian.volumeMeasure g) :=
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  (IsSmoothHermitianBundle.contMDiff_inner s t).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The product is linear in the second section. -/
theorem sectionInner_add_right (s t u : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g s (t + u) = sectionInner g s t + sectionInner g s u :=
  (integral_congr_ae (.of_forall fun _ => inner_add_right _ _ _)).trans
    (integral_add (integrable_inner g s t) (integrable_inner g s u))

/-- A non-zero constant function on a non-empty manifold has a non-zero square in `L²`. -/
theorem sectionInner_const_ne_zero [IsSmoothHermitianBundle (𝓡 n) 𝕜 𝕜 (Trivial M 𝕜)] [Nonempty M]
    {c : 𝕜} (hc : c ≠ 0) :
    sectionInner g
      (⟨fun _ => c, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ :
        contMDiffSections (𝓡 n) 𝕜 𝕜 (Trivial M 𝕜))
      ⟨fun _ => c, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ ≠ 0 := fun h =>
  hc (congrFun (congrArg Subtype.val (Manifold.eq_zero_of_sectionInner_self g _ h)) (Classical.arbitrary M))

/-- An operator has at most one formal adjoint. -/
theorem isFormalAdjoint_unique
    {P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 G W}
    {P' P'' : contMDiffSections (𝓡 n) 𝕜 G W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}
    (h' : IsFormalAdjoint g P P') (h'' : IsFormalAdjoint g P P'') : P' = P'' := by
  refine LinearMap.ext fun t => sub_eq_zero.1 (Manifold.eq_zero_of_sectionInner_self g _ ?_)
  set r := P' t - P'' t
  have e : sectionInner g r (P' t) = sectionInner g r (P'' t) := (h' r t).symm.trans (h'' r t)
  have h := sectionInner_add_right g r r (P'' t)
  rw [show r + P'' t = P' t from sub_add_cancel _ _, e] at h
  exact right_eq_add.1 h

/-- Multiplication by `conj c` is the formal adjoint of multiplication by `c`. -/
theorem isFormalAdjoint_smul (c : 𝕜) :
    IsFormalAdjoint g (c • (LinearMap.id : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] _))
      ((starRingEnd 𝕜) c • LinearMap.id) := fun s t => by
  refine integral_congr_ae (.of_forall fun x => ?_)
  show inner 𝕜 (c • s.1 x) (t.1 x) = inner 𝕜 (s.1 x) ((starRingEnd 𝕜) c • t.1 x)
  rw [inner_smul_left, inner_smul_right]

/-- Multiplication by a real function is its own formal adjoint. -/
theorem isFormalAdjoint_smulFun (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsFormalAdjoint g (contMDiffSections.smulFun f : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] _)
      (contMDiffSections.smulFun f) := fun s t => by
  refine integral_congr_ae (.of_forall fun x => ?_)
  show inner 𝕜 ((f x : 𝕜) • s.1 x) (t.1 x) = inner 𝕜 (s.1 x) ((f x : 𝕜) • t.1 x)
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

/-- Multiplication by `i` is not its own adjoint if there is a non-zero section. -/
theorem not_isFormalAdjoint_I {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
    [IsSmoothHermitianBundle (𝓡 n) ℂ F V]
    {s : contMDiffSections (𝓡 n) ℂ F V} (hs : s ≠ 0) :
    ¬ IsFormalAdjoint g (Complex.I • (LinearMap.id : contMDiffSections (𝓡 n) ℂ F V →ₗ[ℂ] _))
      (Complex.I • LinearMap.id) := by
  intro h
  have h2 := DFunLike.congr_fun
    (isFormalAdjoint_unique g h (isFormalAdjoint_smul g Complex.I)) s
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Complex.conj_I] at h2
  refine hs (Subtype.ext (funext fun x => ?_))
  have h3 : (Complex.I - -Complex.I) • s.1 x = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 (congrArg (fun u : contMDiffSections (𝓡 n) ℂ F V => u.1 x) h2)
  rcases smul_eq_zero.1 h3 with h4 | h4
  · simp [Complex.ext_iff] at h4
  · exact h4

/-- On a point, for every metric, the identity of the line bundle is its own formal adjoint. -/
theorem isFormalAdjoint_id_point
    [IsSmoothHermitianBundle (𝓡 0) ℂ ℂ (Trivial (EuclideanSpace ℝ (Fin 0)) ℂ)]
    (h : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : EuclideanSpace ℝ (Fin 0) => TangentSpace (𝓡 0) x)) :
    IsFormalAdjoint h
      (LinearMap.id : contMDiffSections (𝓡 0) ℂ ℂ (Trivial (EuclideanSpace ℝ (Fin 0)) ℂ) →ₗ[ℂ] _)
      LinearMap.id := fun _ _ => rfl

/-- The constant section `1` of a point has a non-zero square in `L²`, for every metric. -/
theorem sectionInner_point_ne_zero
    (h : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : EuclideanSpace ℝ (Fin 0) => TangentSpace (𝓡 0) x)) :
    haveI : IsSmoothHermitianBundle (𝓡 0) ℂ ℂ (Trivial (EuclideanSpace ℝ (Fin 0)) ℂ) :=
      isSmooth_trivial
    sectionInner h
      (⟨fun _ => 1, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ :
        contMDiffSections (𝓡 0) ℂ ℂ (Trivial (EuclideanSpace ℝ (Fin 0)) ℂ))
      ⟨fun _ => 1, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ ≠ 0 :=
  haveI : IsSmoothHermitianBundle (𝓡 0) ℂ ℂ (Trivial (EuclideanSpace ℝ (Fin 0)) ℂ) :=
    isSmooth_trivial
  sectionInner_const_ne_zero h one_ne_zero

/-! ### Translations of the torus -/

/-- The translation `s ↦ s (a + ·)` of functions on the flat torus. -/
def translation {d : ℕ} (a : FlatTorus d) :
    contMDiffSections (𝓡 d) ℂ ℂ (Trivial (FlatTorus d) ℂ) →ₗ[ℂ]
      contMDiffSections (𝓡 d) ℂ ℂ (Trivial (FlatTorus d) ℂ) where
  toFun s := ⟨fun q => s.1 (a + q), mem_contMDiffSections_trivial_iff.2
    (FlatTorus.contMDiff_comp_add (mem_contMDiffSections_trivial_iff.1 s.2) a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On the flat torus the formal adjoint of a translation is the opposite translation: the
relation is one of integrals and not of values at each point. -/
theorem isFormalAdjoint_translation {d : ℕ} (a : FlatTorus d) :
    haveI : IsSmoothHermitianBundle (𝓡 d) ℂ ℂ (Trivial (FlatTorus d) ℂ) := isSmooth_trivial
    IsFormalAdjoint (FlatTorus.metric d) (translation a) (translation (-a)) := by
  intro s t
  show ∫ q, (inner ℂ (s.1 (a + q) : ℂ) (t.1 q : ℂ) : ℂ)
      ∂Riemannian.volumeMeasure (FlatTorus.metric d) =
    ∫ q, (inner ℂ (s.1 q : ℂ) (t.1 (-a + q) : ℂ) : ℂ)
      ∂Riemannian.volumeMeasure (FlatTorus.metric d)
  have hmp := FlatTorus.measurePreserving_add_left_haar a
  rw [FlatTorus.volumeMeasure_metric, ← hmp.integral_comp
    (Homeomorph.addLeft a).measurableEmbedding
    (fun q => (inner ℂ (s.1 q : ℂ) (t.1 (-a + q) : ℂ) : ℂ))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [neg_add_cancel_left]

/-! ### Values on the flat torus -/

/-- The product of two constant functions on the flat torus, which has volume one, is `c̄ d`: it
is conjugate linear in the first argument. -/
theorem sectionInner_const_torus {d : ℕ} (b c : ℂ) :
    sectionInner (FlatTorus.metric d)
      (⟨fun _ => b, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ :
        contMDiffSections (𝓡 d) ℂ ℂ (Trivial (FlatTorus d) ℂ))
      ⟨fun _ => c, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩ =
      (starRingEnd ℂ) b * c := by
  rw [sectionInner, FlatTorus.volumeMeasure_metric]
  simp [mul_comm]

/-- The formal adjoint of a coordinate derivative on the flat torus is its negative. -/
theorem isFormalAdjoint_partialDeriv {d : ℕ} (i : Fin d) :
    IsFormalAdjoint (FlatTorus.metric d) (FlatTorus.partialDeriv i)
      (-FlatTorus.partialDeriv i) := fun s t => by
  rw [FlatTorus.sectionInner_partialDeriv]
  simp [sectionInner, integral_neg]

/-! ### The matrices of a smooth metric -/

/-- In the frame of a trivialisation over a chart the matrix of a smooth metric is smooth. -/
theorem contDiffOn_frame_inner {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
    (P : EllipticPatch.Patch n M) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (he : P.chart.source ⊆ e.baseSet) (j i : Fin (Module.finrank 𝕜 F)) :
    ContDiffOn ℝ ∞ (fun y => inner 𝕜 (P.frame 𝕜 e j y) (P.frame 𝕜 e i y)) P.chart.target := by
  have h : ContDiffOn ℝ ∞ (fun y => EuclideanSpace.proj j
      (P.gram 𝕜 e y (EuclideanSpace.single i (1 : 𝕜)))) P.chart.target :=
    ((EuclideanSpace.proj j : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)) →L[𝕜] 𝕜).restrictScalars
      ℝ).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)))
        (EuclideanSpace.single i (1 : 𝕜))).restrictScalars ℝ).contDiff.comp_contDiffOn
        (P.contDiffOn_gram (𝕜 := 𝕜) he))
  refine h.congr fun y _ => ?_
  simp [EllipticPatch.Patch.gram_apply, PiLp.single_apply]

/-! ### Existence and symbol of the formal adjoint -/

/-- An operator of order at most `m` between two bundles has a formal adjoint of order at most
`m` in the other direction, of symbol `(-1)ᵐ σ*` if the operator has the symbol `σ`. -/
theorem exists_isFormalAdjoint {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] [T2Space M] {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] [∀ x, FiniteDimensional 𝕜 (V x)]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [FiberBundle F' W]
    [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
    [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W] [∀ x, FiniteDimensional 𝕜 (W x)]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) :
    ∃ D', IsDifferentialOperator m D' ∧ IsFormalAdjoint g D D' ∧
      ∀ σ, IsPrincipalSymbol m D σ →
        IsPrincipalSymbol m D' fun x ξ => (-1 : 𝕜) ^ m • LinearMap.adjoint (σ x ξ) := by
  obtain ⟨D', hD', h⟩ := hD.exists_isFormalAdjoint (g := g)
  exact ⟨D', hD', h, fun σ hσ => h.isPrincipalSymbol_adjoint hD hσ⟩

/-- For an operator of order at most `m` on functions the formal adjoint has order at most `m`,
and its symbol is `(-1)ᵐ σ*`. -/
theorem isPrincipalSymbol_adjoint_functions {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] [T2Space M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    [IsSmoothHermitianBundle (𝓡 n) ℂ ℂ (Trivial M ℂ)] {m : ℕ}
    {D D' : contMDiffSections (𝓡 n) ℂ ℂ (Trivial M ℂ) →ₗ[ℂ]
      contMDiffSections (𝓡 n) ℂ ℂ (Trivial M ℂ)}
    (hD : IsDifferentialOperator m D) (h : IsFormalAdjoint g D D')
    [∀ x : M, FiniteDimensional ℂ (Trivial M ℂ x)] :
    IsDifferentialOperator m D' ∧ ∀ σ, IsPrincipalSymbol m D σ →
      IsPrincipalSymbol m D' fun x ξ => (-1 : ℂ) ^ m • LinearMap.adjoint (σ x ξ) :=
  ⟨h.isDifferentialOperator hD, fun _ hσ => h.isPrincipalSymbol_adjoint hD hσ⟩

end Manifold.FormalAdjointSanity

end
