import Canon.Topology.Covering.Galois
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.VectorBundle.Constructions


open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

variable (I F V) in
structure ComplexCovariantDerivative [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
    [∀ x, ContinuousSMul ℂ (V x)] extends CovariantDerivative I F V where
  leibniz_complex {σ : Π x : M, V x} {f : M → ℂ} {x : M} (hσ : MDiffAt (T% σ) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    toFun (f • σ) x = f x • toFun σ x + (mvfderiv I f x).smulRight (σ x)

variable (I F V) in
structure SmoothComplexCovariantDerivative [IsManifold I 1 M] [VectorBundle ℝ F V]
    [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    extends ComplexCovariantDerivative I F V where
  contMDiff : CovariantDerivative.ContMDiffCovariantDerivative toCovariantDerivative ∞

namespace Bundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

def pullbackSection (g : M' → M) (σ : Π x : M, V x) : Π x' : M', (g *ᵖ V) x' :=
  fun x' => σ (g x')

variable (I I') in
def pullbackOneForm (g : M' → M) (θ : Π x : M, TangentSpace I x →L[ℝ] V x) :
    Π x' : M', TangentSpace I' x' →L[ℝ] (g *ᵖ V) x' :=
  fun x' => (θ (g x')).comp (mfderiv I' I g x')

end Bundle

namespace UniversalCover

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ}

def FlatBundle.Rel (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ)
    (a b : UniversalCover X x₀ × (Fin n → ℝ)) : Prop :=
  ∃ g, b = (loopTrans g a.1, Matrix.SpecialLinearGroup.toLin' (ρ g) a.2)

def FlatBundle (ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ) :
    Type _ :=
  Quot (FlatBundle.Rel ρ)

namespace FlatBundle

variable {ρ : FundamentalGroup.Concat X x₀ →* Matrix.SpecialLinearGroup (Fin n) ℝ}

instance : TopologicalSpace (FlatBundle ρ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable (ρ) in
def mk (a : UniversalCover X x₀ × (Fin n → ℝ)) : FlatBundle ρ := Quot.mk _ a

def proj : FlatBundle ρ → X :=
  Quot.lift (fun a => a.1.proj) (by rintro _ _ ⟨_, rfl⟩; rfl)

@[simp] lemma proj_mk (a : UniversalCover X x₀ × (Fin n → ℝ)) : proj (mk ρ a) = a.1.proj := rfl

variable (ρ) in
def fiberSubmodule (x : X) : Submodule ℝ (Path.Homotopic.Quotient x₀ x → Fin n → ℝ) where
  carrier := {f | ∀ (g : FundamentalGroup.Concat X x₀) (c : Path.Homotopic.Quotient x₀ x),
    f ((FundamentalGroup.toPath g.unop).trans c) = Matrix.SpecialLinearGroup.toLin' (ρ g) (f c)}
  add_mem' {f f'} hf hf' g c := by
    simp only [Set.mem_ofPred_eq] at hf hf'
    simp only [Pi.add_apply, hf g c, hf' g c, map_add]
  zero_mem' g c := by simp only [Pi.zero_apply, map_zero]
  smul_mem' r f hf g c := by
    simp only [Set.mem_ofPred_eq] at hf
    simp only [Pi.smul_apply, hf g c, map_smul]

variable (ρ) in
def Fiber (x : X) : Type _ :=
  fiberSubmodule ρ x

namespace Fiber

instance (x : X) : AddCommGroup (Fiber ρ x) :=
  inferInstanceAs (AddCommGroup (fiberSubmodule ρ x))

instance (x : X) : Module ℝ (Fiber ρ x) :=
  inferInstanceAs (Module ℝ (fiberSubmodule ρ x))

instance (x : X) : TopologicalSpace (Fiber ρ x) :=
  inferInstanceAs (TopologicalSpace (fiberSubmodule ρ x))

instance (x : X) : IsTopologicalAddGroup (Fiber ρ x) :=
  inferInstanceAs (IsTopologicalAddGroup (fiberSubmodule ρ x))

instance (x : X) : ContinuousSMul ℝ (Fiber ρ x) :=
  inferInstanceAs (ContinuousSMul ℝ (fiberSubmodule ρ x))

variable (ρ) in
def mk (z : UniversalCover X x₀) (v : Fin n → ℝ) : Fiber ρ z.proj :=
  ⟨fun c => Matrix.SpecialLinearGroup.toLin'
      (ρ (MulOpposite.op (FundamentalGroup.fromPath (c.trans z.2.symm)))) v, by
    intro g c
    have h : MulOpposite.op (FundamentalGroup.fromPath
        (((FundamentalGroup.toPath g.unop).trans c).trans z.2.symm)) =
        g * MulOpposite.op (FundamentalGroup.fromPath (c.trans z.2.symm)) := by
      exact (congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
        (Path.Homotopic.Quotient.trans_assoc _ _ _)).trans rfl
    simp only [h, map_mul, LinearEquiv.mul_apply]⟩

variable [PathConnectedSpace X]

def toFlatBundle (b : TotalSpace (Fin n → ℝ) (Fiber ρ)) : FlatBundle ρ :=
  FlatBundle.mk ρ (⟨b.proj, .mk (PathConnectedSpace.somePath x₀ b.proj)⟩,
    (b.snd : fiberSubmodule ρ b.proj).1 (.mk (PathConnectedSpace.somePath x₀ b.proj)))

instance : TopologicalSpace (TotalSpace (Fin n → ℝ) (Fiber ρ)) :=
  TopologicalSpace.induced toFlatBundle inferInstance

end Fiber

end FlatBundle

end UniversalCover
