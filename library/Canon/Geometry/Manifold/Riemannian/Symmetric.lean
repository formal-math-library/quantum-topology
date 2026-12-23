import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

open Set Bundle Filter
open scoped Manifold Topology NNReal ENNReal ContDiff

def IsLocallyEuclideanAt {X : Type*} [TopologicalSpace X] (p : X) : Prop :=
  ∃ n : ℕ, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Nonempty (U ≃ₜ V)

def IsLocallyEuclidean (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ p : X, IsLocallyEuclideanAt p

noncomputable def Manifold.riemannCurvature {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  let X := FiberBundle.extend E u
  let Y := FiberBundle.extend E v
  let Z := FiberBundle.extend E w
  cov (fun y ↦ cov Z y (Y y)) x (X x) - cov (fun y ↦ cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket I X Y x)

noncomputable def InnerProductSpace.sectionalCurvature {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : V → V → V → V) (P : Submodule ℝ V) : ℝ :=
  if h : Module.finrank ℝ P = 2 then
    haveI : Module.Finite ℝ P := Module.finite_of_finrank_eq_succ h
    let b := Module.finBasisOfFinrankEq ℝ P h
    inner ℝ (R (b 0) (b 1) (b 1)) (b 0 : V) /
      (‖(b 0 : V)‖ ^ 2 * ‖(b 1 : V)‖ ^ 2 - inner ℝ (b 0 : V) (b 1 : V) ^ 2)
  else 0

namespace Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def secondFundamentalForm (f N : M → V) (p : M) (v w : E) : ℝ :=
  let dN : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) N p
  let df : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f p
  (-inner ℝ (dN v) (df w))

noncomputable def gaussCurvature (f N : M → V) (p : M) : ℝ :=
  let df : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f p
  (Matrix.of fun i j ↦ secondFundamentalForm I f N p (Module.finBasis ℝ E i)
      (Module.finBasis ℝ E j)).det / (Matrix.gram ℝ fun i ↦ df (Module.finBasis ℝ E i)).det

noncomputable def normalCurvature (f N : M → V) (p : M) (v : E) : ℝ :=
  let df : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f p
  secondFundamentalForm I f N p v v / inner ℝ (df v) (df v)

noncomputable def maxPrincipalCurvature (f N : M → V) (p : M) : ℝ :=
  ⨆ v : {v : E // v ≠ 0}, normalCurvature I f N p v

noncomputable def minPrincipalCurvature (f N : M → V) (p : M) : ℝ :=
  ⨅ v : {v : E // v ≠ 0}, normalCurvature I f N p v

def IsUnitNormalField (f N : M → V) (p : M) : Prop :=
  (∀ q, ‖N q‖ = 1) ∧ (∀ q (v : E), inner ℝ (N q) ((mfderiv I 𝓘(ℝ, V) f q : E →L[ℝ] V) v) = 0) ∧
    MDifferentiableAt I 𝓘(ℝ, V) N p

noncomputable def secondFundamentalFormOfUnitNormal (f N : M → V) (p : M)
    (_hN : IsUnitNormalField I f N p) (v w : E) : ℝ :=
  secondFundamentalForm I f N p v w

noncomputable def gaussCurvatureOfUnitNormal (f N : M → V) (p : M)
    (_hN : IsUnitNormalField I f N p) : ℝ :=
  gaussCurvature I f N p

noncomputable def normalCurvatureOfUnitNormal (f N : M → V) (p : M)
    (_hN : IsUnitNormalField I f N p) (v : E) : ℝ :=
  normalCurvature I f N p v

noncomputable def maxPrincipalCurvatureOfUnitNormal (f N : M → V) (p : M)
    (_hN : IsUnitNormalField I f N p) : ℝ :=
  maxPrincipalCurvature I f N p

noncomputable def minPrincipalCurvatureOfUnitNormal (f N : M → V) (p : M)
    (_hN : IsUnitNormalField I f N p) : ℝ :=
  minPrincipalCurvature I f N p

end Surface

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

def IsGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∃ c : ℝ≥0, ∀ t ∈ s, ∃ δ > 0, ∀ t₁ ∈ s, ∀ t₂ ∈ s, dist t₁ t < δ → dist t₂ t < δ →
    riemannianEDist I (γ t₁) (γ t₂) = c * edist t₁ t₂

variable (M) in
def IsGeodesicallyComplete : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), IsGeodesicOn I γ (Ioo a b) →
    ∃ γ' : ℝ → M, IsGeodesicOn I γ' univ ∧ EqOn γ' γ (Ioo a b)

def expDomain (p : M) : Set (TangentSpace I p) :=
  {v | ∃ γ : ℝ → M, ∃ a b : ℝ, a < 0 ∧ 1 < b ∧ IsGeodesicOn I γ (Ioo a b) ∧ γ 0 = p ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)}

noncomputable def expMap (p : M) (v : TangentSpace I p) : M :=
  open Classical in if h : v ∈ expDomain I p then Classical.choose h 1 else p

def IsGeodesicSymmetryOn (p : M) (U : Set M) (s : M → M) : Prop :=
  IsOpen U ∧ p ∈ U ∧ (∃ e : PartialDiffeomorph I I M M ∞, e.source = U ∧ EqOn s e U) ∧
    ∀ (γ : ℝ → M) (a : ℝ), IsGeodesicOn I γ (Ioo (-a) a) → γ 0 = p → MapsTo γ (Ioo (-a) a) U →
      ∀ t ∈ Ioo (-a) a, s (γ t) = γ (-t)

def IsLocallySymmetricAt (p : M) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ s : M → M, IsGeodesicSymmetryOn I p U s ∧
    ∀ x ∈ U, ∀ y ∈ U, riemannianEDist I (s x) (s y) = riemannianEDist I x y

variable (M) in
def riemannianIsometryGroup : Subgroup (Equiv.Perm M) where
  carrier := {φ | ∀ x y, riemannianEDist I (φ x) (φ y) = riemannianEDist I x y}
  one_mem' _ _ := rfl
  mul_mem' hφ hψ x y := (hφ _ _).trans (hψ x y)
  inv_mem' {φ} hφ x y := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hφ (φ⁻¹ x) (φ⁻¹ y)).symm

def IsSymmetryAt (p : M) (s : Equiv.Perm M) : Prop :=
  s ∈ riemannianIsometryGroup I M ∧ s * s = 1 ∧ s p = p ∧ ∀ᶠ x in 𝓝 p, s x = x → x = p

variable (M) in
def IsSymmetricManifold : Prop :=
  (∀ x y : M, ∃ φ ∈ riemannianIsometryGroup I M, φ x = y) ∧ ∃ p : M, ∃ s, IsSymmetryAt I p s

variable (M) in
def IsRiemannianSymmetricSpace : Prop :=
  ConnectedSpace M ∧ IsSymmetricManifold I M

def IsCanonicalTensor {k : ℕ} (T : ∀ x : M, MultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    Prop :=
  ∀ φ ∈ riemannianIsometryGroup I M, ∀ (x : M) (v : Fin k → TangentSpace I x),
    T (φ x) (fun i ↦ mfderiv I I φ x (v i)) = T x v

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

noncomputable def sectionalCurvature
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (_hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (_htor : cov.torsion = 0) (x : M) (P : Submodule ℝ (TangentSpace I x)) : ℝ :=
  InnerProductSpace.sectionalCurvature (riemannCurvature cov x) P

def HasCurvatureSign (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htor : cov.torsion = 0) (σ : SignType) : Prop :=
  ∀ (x : M) (P : Submodule ℝ (TangentSpace I x)), Module.finrank ℝ P = 2 →
    SignType.sign (sectionalCurvature I cov hmet htor x P) = σ

end Riemannian

end Manifold
