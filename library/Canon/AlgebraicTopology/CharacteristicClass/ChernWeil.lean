import Canon.Geometry.Manifold.VectorBundle.Connection
import Canon.Geometry.Manifold.VectorBundle.CurvatureTensor
import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Trunc


open Bundle
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace Matrix
variable {ι K : Type*} [Fintype ι] [CommRing K]
def IsInvariantPolynomial (P : MvPolynomial (ι × ι) K) : Prop :=
  ∀ X Y : Matrix ι ι K, MvPolynomial.eval (fun ij => (X * Y) ij.1 ij.2) P =
    MvPolynomial.eval (fun ij => (Y * X) ij.1 ij.2) P

def IsInvariantPowerSeries (P : MvPowerSeries (ι × ι) K) : Prop :=
  ∀ r : ℕ, IsInvariantPolynomial
    (MvPolynomial.homogeneousComponent r (MvPowerSeries.truncTotal (r + 1) P))

def pfaffianTwoMul {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _ => 1
  | n + 1, A =>
    let A' := A.submatrix (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1)))
      (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1)))
    ∑ j : Fin (2 * n + 1), (-1) ^ (j : ℕ) * A' 0 j.succ *
      pfaffianTwoMul n
        (A'.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CovariantDerivative
section LinearOver

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

def IsLinearOver (K : Type*) [Field K] [Algebra ℝ K] [∀ x, Module K (V x)]
    [∀ x, IsScalarTower ℝ K (V x)] (cov : CovariantDerivative I F V) : Prop :=
  ∀ (c : K) (σ : Π x : M, V x) (x : M), MDiffAt (T% σ) x →
    ∀ v : TangentSpace I x, cov (fun y => c • σ y) x v = c • cov σ x v

theorem isLinearOver_real [∀ x, IsScalarTower ℝ ℝ (V x)] (cov : CovariantDerivative I F V) :
    cov.IsLinearOver ℝ := by
  intro c σ x hσ v
  exact congrArg (fun L => L v) (cov.isCovariantDerivativeOn.smul_const (s := Set.univ) c hσ)

theorem _root_.ComplexCovariantDerivative.isLinearOver [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    (cov : ComplexCovariantDerivative I F V) : cov.toCovariantDerivative.IsLinearOver ℂ := by
  intro c σ x hσ v
  have h := cov.leibniz_complex (f := fun _ => c) hσ mdifferentiableAt_const
  have h0 : mvfderiv I (fun _ : M => c) x = 0 := by
    simp [mvfderiv]
  rw [h0] at h
  have h1 : cov.toCovariantDerivative (fun y => c • σ y) x =
      c • cov.toCovariantDerivative σ x := by
    rw [show (fun y => c • σ y) = (fun _ : M => c) • σ from rfl, h]
    ext w
    simp
  exact congrArg (fun L => L v) h1
end LinearOver

section Form

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [IsManifold I 1 M] [FiniteDimensional ℝ E] (cov : CovariantDerivative I F V)
  {ι K : Type*} [Fintype ι] [Field K] [Algebra ℝ K] [∀ x, Module K (V x)]
def curvatureForm [∀ x, IsScalarTower ℝ K (V x)] (b : ∀ x, Module.Basis ι K (V x)) (x : M) :
    Matrix ι ι (ExteriorAlgebra K (E →ₗ[ℝ] K)) :=
  let e := Module.finBasis ℝ E
  let θ : Fin (Module.finrank ℝ E) → E →ₗ[ℝ] K := fun a => (Algebra.linearMap ℝ K).comp (e.coord a)
  Matrix.of fun i j => ∑ p ∈ Finset.univ.filter (fun p : Fin _ × Fin _ => p.1 < p.2),
    (b x).repr (cov.extDerivOneForm (cov (FiberBundle.extend F (b x i)))
      (FiberBundle.extend E (x := x) (e p.1 : TangentSpace I x))
      (FiberBundle.extend E (x := x) (e p.2 : TangentSpace I x)) x) j •
    (ExteriorAlgebra.ι K (θ p.1) * ExteriorAlgebra.ι K (θ p.2))

abbrev curvatureAlgebra [∀ x, IsScalarTower ℝ K (V x)] (b : ∀ x, Module.Basis ι K (V x)) (x : M) :
    Subalgebra K (ExteriorAlgebra K (E →ₗ[ℝ] K)) :=
  Algebra.adjoin K (Set.range fun ij : ι × ι => cov.curvatureForm b x ij.1 ij.2)

instance instIsMulCommutativeCurvatureAlgebra [∀ x, IsScalarTower ℝ K (V x)]
    (b : ∀ x, Module.Basis ι K (V x)) (x : M) :
    IsMulCommutative (cov.curvatureAlgebra b x) := by
  refine Algebra.isMulCommutative_adjoin K ?_
  have h2 (u v : E →ₗ[ℝ] K) : ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v =
      -(ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K u) := eq_neg_of_add_eq_zero_left
        (by simp only [ExteriorAlgebra.ι_add_mul_swap])
  have h3 (u v w : E →ₗ[ℝ] K) :
      Commute (ExteriorAlgebra.ι K u * ExteriorAlgebra.ι K v) (ExteriorAlgebra.ι K w) := by
    change _ * _ * _ = _ * (_ * _)
    rw [mul_assoc, h2 v w, mul_neg, ← mul_assoc, h2 u w, neg_mul, neg_neg, mul_assoc]
  rintro _ ⟨ij, rfl⟩ _ ⟨kl, rfl⟩
  exact (Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
    (((h3 _ _ _).mul_right (h3 _ _ _)).smul_left _).smul_right _).eq

end Form

section Pfaffian
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I 1 F V]
  [ContMDiffVectorBundle 1 F V I] (cov : CovariantDerivative I F V)
def pfaffianForm (hcov : cov.IsMetricCompatible) {n : ℕ}
    (o : ∀ x, Orientation ℝ (V x) (Fin (2 * n)))
    (b : ∀ x, {b : OrthonormalBasis (Fin (2 * n)) ℝ (V x) // b.toBasis.orientation = o x})
    (x : M) : ExteriorAlgebra ℝ (E →ₗ[ℝ] ℝ) :=
  ((Matrix.of fun i j => (⟨cov.curvatureForm (fun y => (b y).1.toBasis) x i j,
    Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩ : cov.curvatureAlgebra (fun y => (b y).1.toBasis) x)
    ).pfaffianTwoMul n : cov.curvatureAlgebra (fun y => (b y).1.toBasis) x)
end Pfaffian

end CovariantDerivative

namespace Bundle
variable {B : Type*} {V : B → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Fact (Module.finrank ℝ (V x) = 2)]
def rightAngleRotation (o : ∀ x, Orientation ℝ (V x) (Fin 2)) (x : B) : V x ≃ₗᵢ[ℝ] V x :=
  (o x).rightAngleRotation

@[instance_reducible]
def complexStructure (o : ∀ x, Orientation ℝ (V x) (Fin 2)) (x : B) : Module ℂ (V x) :=
  letI : SMul ℂ (V x) := ⟨fun z v => z.re • v + z.im • (o x).rightAngleRotation v⟩
  have hs (z : ℂ) (v : V x) : z • v = z.re • v + z.im • (o x).rightAngleRotation v := rfl
  { one_smul := fun v => by
      rw [hs]; simp only [Complex.one_re, one_smul, Complex.one_im, zero_smul, add_zero]
    zero_smul := fun v => by
      rw [hs]; simp only [Complex.zero_re, zero_smul, Complex.zero_im, add_zero]
    smul_zero := fun z => by rw [hs]; simp only [smul_zero, map_zero, add_zero]
    mul_smul := fun z w v => by
      simp only [hs, Complex.mul_re, Complex.mul_im, map_add, map_smul,
        Orientation.rightAngleRotation_rightAngleRotation, smul_add, smul_neg, smul_smul]
      module
    smul_add := fun z v w => by simp only [hs, map_add, smul_add]; abel
    add_smul := fun z w v => by simp only [hs, Complex.add_re, Complex.add_im, add_smul]; abel }
end Bundle
