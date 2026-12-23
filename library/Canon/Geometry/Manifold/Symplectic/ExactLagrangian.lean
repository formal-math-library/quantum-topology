import Canon.Geometry.Manifold.CotangentBundle
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Canon.Topology.Sheaves.LocalSystem
import Canon.Topology.VectorBundle.StringStructure
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Orientation

open Set CategoryTheory TopologicalSpace Opposite CliffordAlgebra
open scoped Manifold ContDiff
noncomputable section
universe u
namespace Manifold

section Lagrangian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

def IsExactOneForm (φ : (x : L) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ f : L → ℝ, MDifferentiable I 𝓘(ℝ, ℝ) f ∧ ∀ x, mfderiv I 𝓘(ℝ, ℝ) f x = φ x

def IsSmoothPrimitive [IsManifold J ∞ W] (σ : SymplecticForm J W)
    (θ : (w : W) → TangentSpace J w →L[ℝ] ℝ) :
    Prop :=
  ∀ w, let θw : E' → E' [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
      ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ 0 ((θ ((extChartAt J w).symm y)).comp
        (mfderivWithin 𝓘(ℝ, E') J (extChartAt J w).symm (range J) y))
    ContDiffWithinAt ℝ ∞ θw (range J) (extChartAt J w w) ∧
      extDerivWithin θw (range J) (extChartAt J w w) =
        localTwoForm J W σ.toFun w (extChartAt J w w)

def IsExactLagrangian [FiniteDimensional ℝ E'] [IsManifold J ∞ W] (σ : SymplecticForm J W)
    (θ : (w : W) → TangentSpace J w →L[ℝ] ℝ) (i : L → W) : Prop :=
  IsSmoothEmbedding I J ∞ i ∧ Module.finrank ℝ E' = 2 * Module.finrank ℝ E ∧
    IsExactOneForm I (fun x => (θ (i x)).comp (mfderiv I J i x)) ∧ IsSmoothPrimitive J σ θ

def conormalBundle {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (j : W → M) :
    Set (CotangentBundle I M) :=
  {p | ∃ a, j a = p.proj ∧ ∀ v : TangentSpace J a, p.2 (mfderiv J I j a v) = 0}

/-- The conormal bundle of the graph of a differentiable map `f : M → W`: the pairs of a covector
`α` of `M` at a point `x` and a covector `β` of `W` at `f x` that vanish on every tangent vector
`(v, df v)` of the graph, so that `α v + β (df v) = 0` for all `v`.

The pair `(α, β)` stands for the covector `(v, w) ↦ α v + β w` of `M × W`, without a sign. A source
that puts the factor `-1` on the covectors of `W` when it identifies `T*(M × W)` with `T*M × T*W`
writes the same bundle as the set of pairs with `α = f*β`. -/
def graphConormal {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (f : M → W) :
    Set (CotangentBundle I M × CotangentBundle J W) :=
  {p | p.2.proj = f p.1.proj ∧
    ∀ v : TangentSpace I p.1.proj, p.1.2 v + p.2.2 (mfderiv I J f p.1.proj v) = 0}

structure QuadraticVolumeForm (W : Type*) [TopologicalSpace W] [ChartedSpace H' W] (n : ℕ) where
  toFun : (w : W) → (Fin n → TangentSpace J w) → ℂ
  complexStructure : (w : W) → TangentSpace J w →L[ℝ] TangentSpace J w
  complexStructure_sq : ∀ w v, complexStructure w (complexStructure w v) = -v
  finrank_eq : Module.finrank ℝ E' = 2 * n
  exists_sq : ∀ w, ∃ Ω : TangentSpace J w [⋀^Fin n]→ₗ[ℝ] ℂ, Ω ≠ 0 ∧
    (∀ v j, Ω (Function.update v j (complexStructure w (v j))) = Complex.I * Ω v) ∧
    ∀ v, toFun w v = Ω v ^ 2
  contDiffWithinAt : ∀ x (v : Fin n → E'), ContDiffWithinAt ℝ ∞ (fun y => toFun
    ((extChartAt J x).symm y) fun j => mfderivWithin 𝓘(ℝ, E') J (extChartAt J x).symm (range J) y
      (v j)) (range J) (extChartAt J x x)

def squaredPhase {n : ℕ} (η : QuadraticVolumeForm J W n) (w : W) (v : Fin n → TangentSpace J w) :
    Circle :=
  Circle.exp (Complex.arg (η.toFun w v))

variable {n : ℕ} (IE : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)

def squaredPhaseFunction (η : QuadraticVolumeForm J W n) (i : L → W) (x : L) : Circle :=
  squaredPhase J η (i x) fun j => mfderiv IE J i x (EuclideanSpace.single j 1)

def angularPullback (α : L → Circle) (x : L) : TangentSpace I x →L[ℝ] ℝ :=
  let D : TangentSpace I x →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (fun y => (α y : ℂ)) x
  (2 * Real.pi)⁻¹ • ((α x : ℂ).re • Complex.imCLM.comp D - (α x : ℂ).im • Complex.reCLM.comp D)

def maslovClass (η : QuadraticVolumeForm J W n) (i : L → W) :
    Quot fun φ ψ : (x : L) → TangentSpace IE x →L[ℝ] ℝ => IsExactOneForm IE (φ - ψ) :=
  Quot.mk _ (angularPullback IE (squaredPhaseFunction J IE η i))

structure Grading (η : QuadraticVolumeForm J W n) (i : L → W) where
  toFun : L → ℝ
  continuous_toFun : Continuous toFun
  exp_eq : ∀ x, Circle.exp (2 * Real.pi * toFun x) = squaredPhaseFunction J IE η i x

end Lagrangian
structure CechTwoCocycle (M : Type*) [TopologicalSpace M] where
  V : M → Set M
  isOpen_V : ∀ p, IsOpen (V p)
  mem_V : ∀ p, p ∈ V p
  toFun : M → M → M → M → ℤˣ
  continuousOn : ∀ p q r, ContinuousOn (toFun p q r) (V p ∩ V q ∩ V r)
  cocycle : ∀ p q r s y, y ∈ V p → y ∈ V q → y ∈ V r → y ∈ V s →
    toFun q r s y * toFun p q s y = toFun p r s y * toFun p q r y

local instance (n : ℕ) : TopologicalSpace
    (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))) :=
  moduleTopology ℝ _

/-- The orthogonal matrix that an element `x` of `Pin⁺(n)` covers: the twisted adjoint action
`v ↦ α(x) v x⁻¹` on the vectors, in which the grade involution `α` applies to the factor `x`
alone. -/
def pinPlusTwistedAd (n : ℕ) (x : Lorentz.pinPlusGroup n) : Matrix (Fin n) (Fin n) ℝ :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)
  Matrix.of fun r s => ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q
    ((involute (x : (CliffordAlgebra Q)ˣ).val) * ι Q (Pi.single s 1) *
      (x⁻¹ : (CliffordAlgebra Q)ˣ).val)) r

section Pin
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I 1 L] {M : Type*} [TopologicalSpace M]

structure RelativePinStructure (w : CechTwoCocycle M) (i : L → M) where
  U : L → Set L
  isOpen_U : ∀ a, IsOpen (U a)
  mem_U : ∀ a, a ∈ U a
  chart : L → atlas H L
  U_subset : ∀ a, U a ⊆ i ⁻¹' w.V (i a) ∩ (chart a).1.source
  frame : L → L → (Matrix (Fin n) (Fin n) ℝ)ˣ
  continuousOn_frame : ∀ a, ContinuousOn (frame a) (U a)
  transition : L → L → L → Lorentz.pinPlusGroup n
  continuousOn_transition : ∀ a b, ContinuousOn (transition a b) (U a ∩ U b)
  twistedAd : ∀ a b y, y ∈ U a → y ∈ U b → pinPlusTwistedAd n (transition a b y) =
    (frame b y)⁻¹.val * tangentCoordMatrix I L (chart a) (chart b) y * (frame a y).val
  twisted_cocycle : ∀ a b c y, y ∈ U a → y ∈ U b → y ∈ U c →
    (transition b c y * transition a b y).val.val =
      ((w.toFun (i a) (i b) (i c) (i y) : ℤ) : CliffordAlgebra _) * (transition a c y).val.val

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

structure BraneStructure (η : QuadraticVolumeForm J W n) (w : CechTwoCocycle W) (i : L → W) where
  grading : Grading J I η i
  pin : RelativePinStructure I w i

end Pin
variable {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type*} [TopologicalSpace HT]
  (IT : ModelWithCorners ℝ ET HT) {T : Type u} [TopologicalSpace T] [ChartedSpace HT T]
  [IsManifold IT 1 T] {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*}
  [TopologicalSpace HY] (IY : ModelWithCorners ℝ EY HY) {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y]

structure RelativeOrientationLocalSystem (k : Type u) [Field k] (π : T → Y) extends
    TopCat.LocalSystem k (TopCat.of T) where
  gen : ∀ t : T, Orientation ℝ (LinearMap.ker (mfderiv IT IY π t).toLinearMap)
    (Fin (Module.finrank ℝ ET - Module.finrank ℝ EY)) → sheaf.presheaf.stalk t
  gen_neg : ∀ t o, gen t (-o) = -gen t o
  gen_ne_zero : ∀ t o, gen t o ≠ 0
  exists_smul_gen : ∀ t o v, ∃ a : k, v = a • gen t o
  locally_gen : ∀ t₀ : T, ∃ (U : Opens (TopCat.of T)) (_ : t₀ ∈ U) (s : sheaf.presheaf.obj (op U))
    (e : T → Fin (Module.finrank ℝ ET - Module.finrank ℝ EY) → ET), ContinuousOn e U ∧
    ∀ (t : T) (ht : t ∈ U), ∃ b : Module.Basis _ ℝ (LinearMap.ker (mfderiv IT IY π t).toLinearMap),
      (∀ j, (b j : TangentSpace IT t) = (trivializationAt ET (TangentSpace IT) t₀).symm t (e t j)) ∧
      (sheaf.presheaf.germ U t ht).hom s = gen t b.orientation

end Manifold
