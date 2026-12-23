/-
The Sobolev spaces of sections of a vector bundle over a closed Riemannian manifold.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Sobolev spaces of sections

The Sobolev space `Hᵏ` of sections of a bundle `V` over a closed Riemannian manifold is the
completion of the smooth sections in the seminorms `s ↦ ‖P s‖_{L²}`, where `P` runs over the
differential operators of order at most `k` from `V` to functions. It is realised as the closure,
in the product of one `L²` space for each `P`, of the image of the smooth sections. No chart,
partition of unity or connection is chosen.

* `Manifold.sobolevSections g 𝕜 F V k`: the space `Hᵏ`.
* `Manifold.toSobolevSections g k s`: a smooth section as an element of `Hᵏ`.
* `Manifold.sobolevPairing g k t`: the `L²` product with a smooth section `t`, extended to `Hᵏ`.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (𝕜 : Type*) [RCLike 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {I 𝕜 F V} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- The zero map is a differential operator of every order. -/
theorem isDifferentialOperator_zero (k : ℕ) :
    IsDifferentialOperator k (0 : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) := by
  have h : ∀ f, commutatorFun (0 : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) f = 0 := by
    intro f
    refine LinearMap.ext fun s => ?_
    simp [commutatorFun]
  induction k with
  | zero => exact h
  | succ k ih =>
    intro f
    rw [h f]
    exact ih

/-- An operator of order zero is a differential operator of every order. -/
theorem IsDifferentialOperator.of_zero
    {D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}
    (h : IsDifferentialOperator 0 D) : ∀ k, IsDifferentialOperator k D
  | 0 => h
  | k + 1 => fun f => (h f).symm ▸ isDifferentialOperator_zero k

/-- A section of the trivial line bundle that is smooth is a continuous function. -/
theorem continuous_contMDiffSections_trivial
    (u : contMDiffSections I 𝕜 𝕜 (Bundle.Trivial M 𝕜)) : Continuous u.1 :=
  (Bundle.Trivial.homeomorphProd M 𝕜).continuous.comp u.2.continuous |>.snd

end Operators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]

/-- A smooth `𝕜`-valued function as an element of `L²` of the volume measure. -/
def smoothFunToL2 :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      Lp 𝕜 2 (Riemannian.volumeMeasure g) :=
  haveI := Riemannian.volumeMeasure_isFiniteMeasure g
  (ContinuousMap.toLp 2 (Riemannian.volumeMeasure g) 𝕜).toLinearMap ∘ₗ
    { toFun := fun u => ⟨u.1, continuous_contMDiffSections_trivial u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

section Space

variable (𝕜) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The values of a smooth section under all test operators of order at most `k`, in `L²`. -/
def sobolevJet (k : ℕ) : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜]
    {P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
      IsDifferentialOperator k P} →
      Lp 𝕜 2 (Riemannian.volumeMeasure g) :=
  LinearMap.pi fun P => smoothFunToL2 g ∘ₗ P.1

/-- The Sobolev space `Hᵏ = L²ₖ` of sections of the smooth vector bundle `V` of finite rank over the
closed Riemannian manifold `(M, g)`: the completion of the smooth sections in the topology of the
seminorms `s ↦ ‖P s‖_{L²}`, for `P` a differential operator of order at most `k` from `V` to
functions, realised as the closure of the smooth sections in the product of the corresponding `L²`
spaces. For `k = 0` these seminorms are dominated by the `L²` norm of sections.

See more: bohn-intro-sw-3-manifolds p.117
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §10.2.4, Definition 10.2.33 and Theorem
10.2.36 (a), (b); Lin, A Morse-Bott approach to monopole Floer homology and the Triangulation
conjecture, arXiv:1404.4561, Section 3; Behzadan and Holst, Sobolev-Slobodeckij spaces on compact
manifolds, revisited, arXiv:1704.07930
Convention: the exponent is 2, as in Hᵏ; the topology is that of all these seminorms, with no norm singled out, and it is the one of any Sobolev norm given by charts or connections; k is a natural number. -/
@[nolint unusedArguments]
def sobolevSections [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)] (k : ℕ) : Submodule 𝕜
    ({P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
      IsDifferentialOperator k P} →
      Lp 𝕜 2 (Riemannian.volumeMeasure g)) :=
  (LinearMap.range (sobolevJet g 𝕜 F V k)).topologicalClosure

variable {𝕜 F V}
variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A smooth section as an element of the Sobolev space `Hᵏ`: the canonical map with dense
image.

See more: bohn-intro-sw-3-manifolds p.117 -/
def toSobolevSections (k : ℕ) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] sobolevSections g 𝕜 F V k :=
  (sobolevJet g 𝕜 F V k).codRestrict _ fun s =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ s)

end Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]

/-- The pointwise inner product with a smooth section `t`, as an operator from sections to
functions. -/
def innerWith (t : contMDiffSections (𝓡 n) 𝕜 F V) :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun s := ⟨fun x => ⟪t.1 x, s.1 x⟫_𝕜, fun x₀ => (contMDiffAt_section x₀).2
    (by simpa using (IsSmoothHermitianBundle.contMDiff_inner t s x₀))⟩
  map_add' _ _ := Subtype.ext (funext fun _ => inner_add_right _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => inner_smul_right _ _ _)

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The pointwise inner product with a smooth section has order zero. -/
theorem isDifferentialOperator_innerWith (t : contMDiffSections (𝓡 n) 𝕜 F V) :
    IsDifferentialOperator 0 (innerWith t) := fun f => by
  refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
  change ⟪t.1 x, (f x : 𝕜) • s.1 x⟫_𝕜 - (f x : 𝕜) • ⟪t.1 x, s.1 x⟫_𝕜 = (0 : 𝕜)
  rw [inner_smul_right, smul_eq_mul, sub_self]

/-- The `L²` product with the smooth section `t`, extended from smooth sections to a continuous
linear form on `Hᵏ`; it is conjugate linear in `t`.

See more: bohn-intro-sw-3-manifolds p.124 -/
def sobolevPairing [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 n)] (k : ℕ) (t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevSections g 𝕜 F V k →L[𝕜] 𝕜 :=
  haveI := Riemannian.volumeMeasure_isFiniteMeasure g
  (innerSL 𝕜 (Lp.const 2 (Riemannian.volumeMeasure g) (1 : 𝕜))).comp
    ((ContinuousLinearMap.proj (R := 𝕜)
      (φ := fun _ : {P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
      IsDifferentialOperator k P} =>
        Lp 𝕜 2 (Riemannian.volumeMeasure g))
      ⟨innerWith t, (isDifferentialOperator_innerWith t).of_zero k⟩).comp
      (sobolevSections g 𝕜 F V k).subtypeL)

end Manifold
