import Canon.Algebra.Vertex.Rational
import Mathlib.RepresentationTheory.Invariants

open VertexOperator
open scoped TensorProduct DirectSum UpperHalfPlane

universe w w'

noncomputable section

namespace CFT

variable {ι : Type*}

def fusionProduct [Finite ι] (N : ι → ι → ι → ℕ) :
    (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun i => Finsupp.linearCombination ℤ fun j =>
    Finsupp.equivFunOnFinite.symm fun k => (N i j k : ℤ)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def character (L₀ : Module.End ℂ M) (c : ℂ) (τ : ℍ) : ℂ :=
  ∑' μ : ℂ, (Module.finrank ℂ (Module.End.eigenspace L₀ μ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * τ * (μ - c / 24))

end CFT

namespace CFT.RadialQuantization

variable {Φ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def threePointVertex (Q : RadialQuantization Φ H) (α β γ : Φ) : ℂ :=
  inner ℂ (Q.state α) (Q.op β 1 (Q.state γ))

end CFT.RadialQuantization

namespace ChiralAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def IsMultiplicityFree {ι : Type*} {S : ι → Type*} [∀ i, AddCommGroup (S i)]
    [∀ i, Module ℂ (S i)] (YS : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (S i)) : Prop :=
  ∀ i j, (∃ f : S i ≃ₗ[ℂ] S j, ∀ (a : V) (n : ℤ),
    f.toLinearMap ∘ₗ ncoeff (YS i a) n = ncoeff (YS j a) n ∘ₗ f.toLinearMap) → i = j

def IsInvariantPairing (YM : V →ₗ[ℂ] VertexOperator ℂ M) (YN : V →ₗ[ℂ] VertexOperator ℂ N)
    (β : M →ₗ[ℂ] N →ₗ[ℂ] ℂ) : Prop :=
  ∀ (a : V) (h : ℕ), ncoeff (A.field A.conformalVector) 1 a = (h : ℂ) • a →
    ncoeff (A.field A.conformalVector) 2 a = 0 → ∀ (n : ℤ) (u : M) (v : N),
      β (ncoeff (YM a) (n + h - 1) u) v = (-1) ^ h * β u (ncoeff (YN a) (-n + h - 1) v)

def IsConjugate (YM : V →ₗ[ℂ] VertexOperator ℂ M) (YN : V →ₗ[ℂ] VertexOperator ℂ N) : Prop :=
  ∃ β : M →ₗ[ℂ] N →ₗ[ℂ] ℂ, A.IsInvariantPairing YM YN β ∧ β.Nondegenerate

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

set_option linter.checkUnivs false in
structure HilbertSpaceDecomposition (Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H) where
  Label : Type w
  [decEq : DecidableEq Label]
  Sector : Label → Type w'
  [addCommGroup : ∀ i, AddCommGroup (Sector i)]
  [module : ∀ i, Module ℂ (Sector i)]
  action : ∀ i, V →ₗ[ℂ] VertexOperator ℂ (Sector i)
  pairing : Label ≃ Label
  equiv : (⨁ i, Sector i ⊗[ℂ] Sector (pairing i)) ≃ₗ[ℂ] H
  vacuumLabel : Label
  vacuumSectorEquiv : Sector vacuumLabel ≃ₗ[ℂ] V
  vacuumSectorEquiv_ncoeff : ∀ (a : V) (n : ℤ), vacuumSectorEquiv.toLinearMap ∘ₗ
    ncoeff (action vacuumLabel a) n = ncoeff (A.field a) n ∘ₗ vacuumSectorEquiv.toLinearMap
  pairing_vacuumLabel : pairing vacuumLabel = vacuumLabel
  isRepresentation : ∀ i, A.IsRepresentation (action i)
  isIrreducible : ∀ i, IsIrreducible (action i)
  exists_isHighestWeightVector :
    ∀ i, ∃ (v : Sector i) (h : ℂ), A.IsHighestWeightVector (action i) v h
  finiteDimensional_eigenspace : ∀ i (μ : ℂ),
    FiniteDimensional ℂ (Module.End.eigenspace (ncoeff (action i A.conformalVector) 1) μ)
  exists_isConjugate : ∀ i, ∃ j, A.IsConjugate (action i) (action j)
  isMultiplicityFree : IsMultiplicityFree action
  ncoeff_left : ∀ (a : V) (n : ℤ) (i : Label) (x : Sector i) (y : Sector (pairing i)),
    ncoeff (Y a) n (equiv (DirectSum.lof ℂ Label _ i (x ⊗ₜ y))) =
      equiv (DirectSum.lof ℂ Label _ i (ncoeff (action i a) n x ⊗ₜ y))
  ncoeff_right : ∀ (a : V) (n : ℤ) (i : Label) (x : Sector i) (y : Sector (pairing i)),
    ncoeff (Ybar a) n (equiv (DirectSum.lof ℂ Label _ i (x ⊗ₜ y))) =
      equiv (DirectSum.lof ℂ Label _ i (x ⊗ₜ ncoeff (action (pairing i) a) n y))

attribute [instance] HilbertSpaceDecomposition.decEq HilbertSpaceDecomposition.addCommGroup
  HilbertSpaceDecomposition.module

def IsInvariantVertex (Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H) (T : H →ₗ⋆[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] ℂ) :
    Prop :=
  ∃ θ : V →ₗ⋆[ℂ] V, (∀ a, θ (θ a) = a) ∧ θ A.vacuum = A.vacuum ∧
    θ A.conformalVector = A.conformalVector ∧
    (∀ (a b : V) (n : ℤ), θ (ncoeff (A.field a) n b) = ncoeff (A.field (θ a)) n (θ b)) ∧
    ∀ Z ∈ ({Y, Ybar} : Set (V →ₗ[ℂ] VertexOperator ℂ H)), ∀ (a : V) (h : ℕ),
      ncoeff (A.field A.conformalVector) 1 a = (h : ℂ) • a →
      ncoeff (A.field A.conformalVector) 2 a = 0 → ∀ (m : ℤ) (x y w : H),
        T x y (ncoeff (Z a) m w) + ∑ᶠ i : ℕ, Ring.choose (m : ℂ) i * T x (ncoeff (Z a) i y) w =
          (-1) ^ h * T (ncoeff (Z (θ a)) (2 * h - 2 - m) x) y w

namespace HilbertSpaceDecomposition

variable {A} {Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H} (D : A.HilbertSpaceDecomposition Y Ybar)

open Classical in
def chargeConjugation (i : D.Label) : D.Label :=
  if h : ∃ j, A.IsConjugate (D.action i) (D.action j) then h.choose else i

def chiralVertices (T : H →ₗ⋆[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (i j k : D.Label) :
    Submodule ℂ (D.Sector i → D.Sector j → D.Sector k → ℂ) :=
  Submodule.span ℂ (Set.range fun p : D.Sector (D.pairing i) × D.Sector (D.pairing j) ×
      D.Sector (D.pairing k) => fun x y w =>
    T (D.equiv (DirectSum.lof ℂ _ _ i (x ⊗ₜ p.1))) (D.equiv (DirectSum.lof ℂ _ _ j (y ⊗ₜ p.2.1)))
      (D.equiv (DirectSum.lof ℂ _ _ k (w ⊗ₜ p.2.2))))

def fusionCoeff (T : H →ₗ⋆[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (i j k : D.Label) : ℕ :=
  Module.finrank ℂ (D.chiralVertices T k i j)

def fusionProduct [Finite D.Label] (T : H →ₗ⋆[ℂ] H →ₗ[ℂ] H →ₗ[ℂ] ℂ) :
    (D.Label →₀ ℤ) →ₗ[ℤ] (D.Label →₀ ℤ) →ₗ[ℤ] (D.Label →₀ ℤ) :=
  CFT.fusionProduct (D.fusionCoeff T)

end HilbertSpaceDecomposition

def character (YM : V →ₗ[ℂ] VertexOperator ℂ M) (τ : ℍ) : ℂ :=
  CFT.character (ncoeff (YM A.conformalVector) 1) A.centralCharge τ

end ChiralAlgebra

namespace Representation

variable {k G : Type*} [Field k] [Group G]

def tensorMultiplicity {U W X : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W]
    [Module k W] [AddCommGroup X] [Module k X] (ρ : Representation k G U)
    (σ : Representation k G W) (τ : Representation k G X) : ℕ :=
  Module.finrank k (linHom τ (tprod ρ σ)).invariants

def fusionProduct {ι : Type*} [Finite ι] {S : ι → Type*} [∀ a, AddCommGroup (S a)]
    [∀ a, Module k (S a)] (R : ∀ a, Representation k G (S a)) :
    (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) :=
  CFT.fusionProduct fun a b c => tensorMultiplicity (R a) (R b) (R c)

end Representation
