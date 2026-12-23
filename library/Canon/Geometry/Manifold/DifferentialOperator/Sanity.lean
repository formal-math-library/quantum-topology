/-
Tests for smooth sections and differential operators.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.Manifold.DifferentialOperator.FunctionModule
import Canon.Lemmas.Manifold.DifferentialOperator.LineDeriv
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.SobolevSection.Extension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for differential operators

The smooth sections of a trivial bundle are the smooth functions, so the exponential is one and
the absolute value is none. On the line the derivative has order one and not zero, the second
derivative order two and not one, and multiplication by a function order zero; orders increase
and add under composition; operators are local, so the reflection `s ↦ s ∘ (-·)` is a linear map
of no finite order. On every manifold an operator of order at most `m` has in charts and frames
the classical form `∑ a α ∂ᵅ`, `|α| ≤ m`, and on the line every such expression is one. The
operators of order at most `m` are Grothendieck's for the modules of smooth sections over the smooth
functions. On a closed Riemannian manifold an operator of order at most `m` has exactly one formal
adjoint, of the same order, and extends to continuous maps `Hᵏ⁺ᵐ → Hᵏ`.
-/

noncomputable section

namespace Manifold.DifferentialOperatorSanity

open Bundle
open scoped Manifold ContDiff

/-- A smooth function is a smooth section of the trivial line bundle. -/
theorem exp_mem : Real.exp ∈ contMDiffSections 𝓘(ℝ, ℝ) ℝ ℝ (Bundle.Trivial ℝ ℝ) :=
  mem_contMDiffSections_trivial_iff.2 Real.contDiff_exp.contMDiff

/-- The absolute value is not a smooth section. -/
theorem abs_notMem : (fun x : ℝ => |x|) ∉ contMDiffSections 𝓘(ℝ, ℝ) ℝ ℝ (Bundle.Trivial ℝ ℝ) :=
  fun h => not_differentiableAt_abs_zero
    ((contMDiff_iff_contDiff.1 (mem_contMDiffSections_trivial_iff.1 h)).differentiable (by simp) 0)

/-- A non-zero complex constant is a smooth section: sections of complex bundles need only be
smooth over the reals. -/
theorem const_mem : (fun _ : ℝ => Complex.I) ∈
    contMDiffSections 𝓘(ℝ, ℝ) ℂ ℂ (Bundle.Trivial ℝ ℂ) :=
  mem_contMDiffSections_trivial_iff.2 contMDiff_const

/-- The smooth sections over the reals are the sections of Mathlib's `Cₛ^∞⟮I; F, V⟯`. -/
theorem mem_iff_exists_contMDiffSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] (s : ∀ x, V x) :
    s ∈ contMDiffSections I 𝕜 F V ↔ ∃ t : Cₛ^∞⟮I; F, V⟯, ⇑t = s :=
  ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.contMDiff⟩

/-- The coordinate, the function `x ↦ x` on the line. -/
def idFun : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨id, contMDiff_id⟩

/-- The constant section `1`. -/
def oneSec : LineFun ℝ := ⟨fun _ => 1, mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩

/-- The derivative has order one. -/
theorem lineDeriv_order_one : IsDifferentialOperator 1 (lineDeriv ℝ) :=
  isDifferentialOperator_lineDeriv

/-- The derivative does not have order zero. -/
theorem lineDeriv_not_order_zero : ¬ IsDifferentialOperator 0 (lineDeriv ℝ) := by
  intro h
  have h' := isDifferentialOperator_zero_iff.1 h idFun oneSec 0
  rw [lineDeriv_smulFun] at h'
  simp [idFun, oneSec] at h'

/-- The second derivative has order two, and every larger one. -/
theorem lineDeriv_comp_order_two :
    IsDifferentialOperator 2 (lineDeriv ℝ ∘ₗ lineDeriv ℝ) ∧
      IsDifferentialOperator 5 (lineDeriv ℝ ∘ₗ lineDeriv ℝ) :=
  ⟨lineDeriv_order_one.comp lineDeriv_order_one,
    (lineDeriv_order_one.comp lineDeriv_order_one).mono (by norm_num)⟩

/-- The second derivative does not have order one. -/
theorem lineDeriv_comp_not_order_one :
    ¬ IsDifferentialOperator 1 (lineDeriv ℝ ∘ₗ lineDeriv ℝ) := by
  intro h
  have h' := isDifferentialOperator_zero_iff.1 (h idFun) idFun oneSec 0
  change deriv (deriv fun x : ℝ => x * (x * 1)) 0 - (0 : ℝ) * _ = (0 : ℝ) * _ at h'
  simp [← pow_two] at h'
  rw [show (deriv fun x : ℝ => x ^ 2) = fun x => 2 * x from funext fun x => by simp] at h'
  simp at h'

/-- Multiplication by a function has order zero, for every function. -/
theorem smulFun_order_zero (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsDifferentialOperator 0 (contMDiffSections.smulFun (𝕜 := ℝ) (F := ℝ)
      (V := Bundle.Trivial ℝ ℝ) f) :=
  isDifferentialOperator_smulFun f

/-- Composition with the reflection of the line, a linear map of smooth functions. -/
def reflect : LineFun ℝ →ₗ[ℝ] LineFun ℝ where
  toFun s := ⟨fun x => s.1 (-x), mem_contMDiffSections_trivial_iff.2
    ((contDiff_lineFun s).comp contDiff_neg).contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The reflection is not a differential operator of any order: it is not local. -/
theorem reflect_not_order (m : ℕ) : ¬ IsDifferentialOperator m reflect := by
  intro h
  let b' : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let s : LineFun ℝ := ⟨b', mem_contMDiffSections_trivial_iff.2 b'.contDiff.contMDiff⟩
  have hs : ∀ᶠ y in nhds (-1 : ℝ), s.1 y = 0 := by
    filter_upwards [Metric.ball_mem_nhds (-1 : ℝ) (show (0 : ℝ) < 1 by norm_num)] with y hy
    refine b'.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [abs_of_nonpos (by linarith)]
    show (1 / 2 : ℝ) ≤ _
    linarith
  have h' := h.apply_eq_zero_of_eventuallyEq hs
  have h1 : (s.1 (1 : ℝ) : ℝ) = 1 := b'.one_of_mem_closedBall (by simp [b'])
  change s.1 (- -1) = (0 : ℝ) at h'
  rw [neg_neg, h1] at h'
  exact one_ne_zero h'

/-- In every chart and local frames an operator of order at most `m` is `∑ a α ∂ᵅ`, `|α| ≤ m`,
with smooth matrices `a α`. -/
theorem exists_coordinate_form {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    [IsScalarTower ℝ 𝕜 F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
    [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
    {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (P : EllipticPatch.Patch n M)
    (eV : Trivialization F (π F V)) [MemTrivializationAtlas eV]
    (eW : Trivialization F' (π F' W)) [MemTrivializationAtlas eW]
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet) :
    ∃ a : (Fin n → ℕ) → (Fin n → ℝ) → F →L[𝕜] F',
      (∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        ContDiffOn ℝ ∞ (a α) P.chart.target) ∧
      ∀ (s : contMDiffSections (𝓡 n) 𝕜 F V) (y : Fin n → ℝ), y ∈ P.chart.target →
        P.read eW (D s).1 y = ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
          a α y (EllipticTorus.multiPartial α (P.read eV s.1) y) :=
  (hD.exists_localForm P eV eW heV heW).imp fun _ h => ⟨h.1, h.2.1⟩

/-- On the line every expression `∑ a j (d/dx)ʲ`, `j ≤ m`, with smooth coefficients is an operator
of order at most `m`. -/
theorem isDifferentialOperator_of_coordinate_form (m : ℕ)
    (a : ℕ → C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (D : LineFun ℝ →ₗ[ℝ] LineFun ℝ)
    (hD : ∀ s x, (D s).1 x =
      ∑ j ∈ Finset.range (m + 1), a j x * deriv^[j] (s.1 : ℝ → ℝ) x) :
    IsDifferentialOperator m D := by
  have hpow : ∀ j, IsDifferentialOperator j (lineDeriv ℝ ^ j) := by
    intro j
    induction j with
    | zero => exact isDifferentialOperator_id
    | succ j ih =>
      rw [pow_succ, Module.End.mul_eq_comp]
      exact ih.comp isDifferentialOperator_lineDeriv
  have hval : ∀ j (s : LineFun ℝ), ((lineDeriv ℝ ^ j) s).1 = deriv^[j] (s.1 : ℝ → ℝ) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro s
      rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply]
      rfl
  have e : D = ∑ j ∈ Finset.range (m + 1),
      contMDiffSections.smulFun (a j) ∘ₗ (lineDeriv ℝ ^ j) :=
    LinearMap.ext fun s => Subtype.ext (funext fun x => by
      rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hD]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hval]
      rfl)
  rw [e]
  refine IsDifferentialOperator.sum _ fun j hj => IsDifferentialOperator.mono ?_
    ((isDifferentialOperator_smulFun (a j)).comp (hpow j))
  simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)

/-! ### Operators of modules over the smooth functions -/

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}

/-- The commutators of an operator with two functions can be taken in either order. -/
theorem commutatorFun_comm (f h : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    commutatorFun (commutatorFun D f) h = commutatorFun (commutatorFun D h) f :=
  commutatorFun_commutatorFun_comm D f h

attribute [local instance] contMDiffSections.functionModule contMDiffSections.isScalarTower_function

/-- The operators of order at most `m` are Grothendieck's differential operators of order at most
`m` between the modules of smooth sections over the algebra of smooth functions. -/
theorem order_iff_isDifferentialOperatorLE [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
    [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)] {m : ℕ} :
    IsDifferentialOperator m D ↔
      DerivedGeometry.IsDifferentialOperatorLE C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ m (D.restrictScalars ℝ) :=
  isDifferentialOperator_iff_isDifferentialOperatorLE

end Algebraic

/-! ### Adjoints and boundedness on a closed Riemannian manifold -/

section Closed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V} {m : ℕ}

/-- An operator of order at most `m` has a formal adjoint of order at most `m`. -/
theorem exists_formalAdjoint (hD : IsDifferentialOperator m D) :
    ∃ D', IsDifferentialOperator m D' ∧ IsFormalAdjoint g D D' :=
  hD.exists_isFormalAdjoint

/-- The formal adjoint is unique, so it has the order of the operator. -/
theorem existsUnique_formalAdjoint (hD : IsDifferentialOperator m D) :
    (∃! D', IsFormalAdjoint g D D') ∧ ∀ D', IsFormalAdjoint g D D' → IsDifferentialOperator m D' := by
  obtain ⟨D', hD', h'⟩ := hD.exists_isFormalAdjoint (g := g)
  have h : ∀ D'', IsFormalAdjoint g D D'' → D'' = D' := fun D'' h'' => by
    refine LinearMap.ext fun t => sub_eq_zero.1 (eq_zero_of_sectionInner_self g _ ?_)
    set r := D'' t - D' t with hr
    rw [← sobolevPairing_toSobolevSections g 0 r r]
    nth_rw 2 [hr]
    rw [map_sub, map_sub, sobolevPairing_toSobolevSections, sobolevPairing_toSobolevSections,
      ← h'', ← h', sub_self]
  exact ⟨⟨D', h', h⟩, fun D'' h'' => h D'' h'' ▸ hD'⟩

/-- An operator of order at most `m` is bounded from `Hᵏ⁺ᵐ` to `Hᵏ`. -/
theorem exists_sobolev_extension (hD : IsDifferentialOperator m D) (k : ℕ) :
    ∃ Dk : sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F V k,
      ∀ s, Dk (toSobolevSections g (k + m) s) = toSobolevSections g k (D s) :=
  ⟨sobolevExtension g k hD, sobolevExtension_toSobolevSections g k hD⟩

end Closed

end Manifold.DifferentialOperatorSanity

end
