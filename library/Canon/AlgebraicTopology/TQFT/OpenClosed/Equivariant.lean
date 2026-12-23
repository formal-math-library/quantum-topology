import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RepresentationTheory.Basic


open scoped TensorProduct

noncomputable section

universe u v w v'

structure EquivariantOpenClosedAlgebra (K : Type w) [Field K] (G : Type v') [Group G]
    (B₀ : Type v) extends OpenSectorAlgebra.{u} K B₀ where
  hasPerfectPairing : toOpenSectorAlgebra.HasPerfectPairing
  ρ : ∀ a b : B₀, Representation K G (O a b)
  ρ_mul : ∀ (a b c : B₀) (g : G) (x : O a b) (y : O b c),
    ρ a c g (mul a b c x y) = mul a b c (ρ a b g x) (ρ b c g y)
  trace_ρ : ∀ (a : B₀) (g : G) (x : O a a), trace a (ρ a a g x) = trace a x
  C : G → Type u
  [closedAddCommGroup : ∀ g, AddCommGroup (C g)]
  [closedModule : ∀ g, Module K (C g)]
  closedPairing : ∀ g : G, C g⁻¹ →ₗ[K] C g →ₗ[K] K
  closedPairing_isPerfPair : ∀ g : G, (closedPairing g).IsPerfPair
  ι : ∀ (g : G) (a : B₀), C g →ₗ[K] O a a

attribute [instance] EquivariantOpenClosedAlgebra.closedAddCommGroup
  EquivariantOpenClosedAlgebra.closedModule

namespace EquivariantOpenClosedAlgebra

variable {K : Type w} [Field K] {G : Type v'} [Group G] {B₀ : Type v}
  (X : EquivariantOpenClosedAlgebra.{u} K G B₀)

instance moduleFinite (a b : B₀) : Module.Finite K (X.O a b) :=
  haveI := X.hasPerfectPairing.isPerfPair a b
  haveI := Module.IsReflexive.of_isPerfPair (X.pairing a b)
  Module.instFiniteDimensionalOfIsReflexive K _

def dualVec (b d : B₀) (i : Fin (Module.finrank K (X.O b d))) : X.O d b :=
  haveI : (X.pairing b d).IsPerfPair := X.hasPerfectPairing.isPerfPair b d
  (X.pairing b d).flip.toPerfPair.symm ((Module.finBasis K (X.O b d)).coord i)

def boundaryToBulk (g : G) (a : B₀) : X.O a a →ₗ[K] X.C g :=
  haveI := X.closedPairing_isPerfPair g
  (X.closedPairing g).flip.toPerfPair.symm.toLinearMap ∘ₗ
    ((X.pairing a a).flip.compl₂ (X.ι g⁻¹ a))

def bulkToBoundaryAction (g h : G) (a b : B₀) : X.C g ⊗[K] X.O a b →ₗ[K] X.O a b :=
  TensorProduct.lift (((X.mul a a b) ∘ₗ X.ι g a).compr₂ (X.ρ a b h))

def openReorganization (ga gb gc : G) (a b c d : B₀) :
    X.O a b ⊗[K] X.O c d →ₗ[K] X.O a d ⊗[K] X.O c b :=
  ∑ i, TensorProduct.map ((X.mul a b d).flip (Module.finBasis K (X.O b d) i) ∘ₗ X.ρ a b ga)
    ((X.mul c d b).flip (X.ρ d b (gb * ga⁻¹) (X.dualVec b d i)) ∘ₗ X.ρ c d gc)

def openSplitting (g₁ g₂ : G) (a b c : B₀) : X.O a c →ₗ[K] X.O a b ⊗[K] X.O b c :=
  ∑ i, (TensorProduct.mk K (X.O a b) (X.O b c)).flip (X.ρ b c g₂ (Module.finBasis K (X.O b c) i))
    ∘ₗ X.ρ a b g₁ ∘ₗ (X.mul a c b).flip (X.dualVec b c i)

end EquivariantOpenClosedAlgebra
