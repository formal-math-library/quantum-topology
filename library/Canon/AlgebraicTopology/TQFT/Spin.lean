import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.Topology.Covering.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Covering.Basic


open CategoryTheory MonoidalCategory Functor.LaxMonoidal ClosedOrientedManifold Bundle
open scoped Manifold TensorProduct

noncomputable section

universe u v w










section Covers

variable {B P : Type*} [TopologicalSpace B] [TopologicalSpace P]

def IsRamond (p : P → B) : Prop :=
  IsDoubleCover p ∧ ∃ σ : B → P, Continuous σ ∧ ∀ b, p (σ b) = b

def IsNeveuSchwarz (p : P → B) : Prop :=
  IsDoubleCover p ∧ ConnectedSpace P

end Covers

section Tangent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

def positiveTangents (I : ModelWithCorners ℝ E H) (X : ∀ x : M, TangentSpace I x) :
    Set (TangentBundle I M) :=
  {v | ∃ c : ℝ, 0 < c ∧ v.2 = c • X v.proj}

structure IsSpinStructure (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E]
    [IsManifold I 1 M] {P : Type*} [TopologicalSpace P]
    (p : P → {v : TangentBundle I M // v.2 ≠ 0}) : Prop
    extends IsDoubleCover p where
  finrank_eq_two : Module.finrank ℝ E = 2
  isConnected_fiber : ∀ x : M, IsConnected {q : P | (p q).1.proj = x}

structure IsSpinStructureOfOrientation (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : ∀ x : M, TangentSpace I x) {P : Type*} [TopologicalSpace P]
    (p : P → positiveTangents I X) : Prop
    extends IsDoubleCover p where
  finrank_eq_one : Module.finrank ℝ E = 1
  ne_zero : ∀ x, X x ≠ 0
  continuous : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle I M)

end Tangent

section RiemannCorners

variable {H M : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ ℂ H) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

structure SpinCStructureOn (L₁ L₂ : M → Type*) [∀ x, AddCommGroup (L₁ x)]
    [∀ x, Module ℂ (L₁ x)] [∀ x, AddCommGroup (L₂ x)] [∀ x, Module ℂ (L₂ x)]
    [∀ x, TopologicalSpace (L₁ x)] [∀ x, TopologicalSpace (L₂ x)]
    [TopologicalSpace (TotalSpace ℂ L₁)] [TopologicalSpace (TotalSpace ℂ L₂)] [FiberBundle ℂ L₁]
    [FiberBundle ℂ L₂] [VectorBundle ℂ ℂ L₁] [VectorBundle ℂ ℂ L₂]
    [ContMDiffVectorBundle 1 ℂ L₁ I] [ContMDiffVectorBundle 1 ℂ L₂ I] where
  pairing : ∀ x : M, L₁ x →ₗ[ℂ] L₂ x →ₗ[ℂ] TangentSpace I x
  bijective : ∀ x, Function.Bijective (TensorProduct.lift (pairing x))
  holomorphic : ∀ (U : Set M) (σ₁ : ∀ x, L₁ x) (σ₂ : ∀ x, L₂ x),
    ContMDiffOn I (I.prod 𝓘(ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (σ₁ x)) U →
    ContMDiffOn I (I.prod 𝓘(ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (σ₂ x)) U →
    ContMDiffOn I I.tangent 1 (fun x ↦ (⟨x, pairing x (σ₁ x) (σ₂ x)⟩ : TangentBundle I M)) U

end RiemannCorners

section Riemann

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

structure SpinCStructure (L₁ L₂ : M → Type*) [∀ x, AddCommGroup (L₁ x)] [∀ x, Module ℂ (L₁ x)]
    [∀ x, AddCommGroup (L₂ x)] [∀ x, Module ℂ (L₂ x)] [∀ x, TopologicalSpace (L₁ x)]
    [∀ x, TopologicalSpace (L₂ x)] [TopologicalSpace (TotalSpace ℂ L₁)]
    [TopologicalSpace (TotalSpace ℂ L₂)] [FiberBundle ℂ L₁] [FiberBundle ℂ L₂]
    [VectorBundle ℂ ℂ L₁] [VectorBundle ℂ ℂ L₂] [ContMDiffVectorBundle 1 ℂ L₁ 𝓘(ℂ)]
    [ContMDiffVectorBundle 1 ℂ L₂ 𝓘(ℂ)] where
  pairing : ∀ x : M, L₁ x →ₗ[ℂ] L₂ x →ₗ[ℂ] TangentSpace 𝓘(ℂ) x
  bijective : ∀ x, Function.Bijective (TensorProduct.lift (pairing x))
  holomorphic : ∀ (U : Set M) (σ₁ : ∀ x, L₁ x) (σ₂ : ∀ x, L₂ x),
    ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (σ₁ x)) U →
    ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (σ₂ x)) U →
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ).tangent 1
      (fun x ↦ (⟨x, pairing x (σ₁ x) (σ₂ x)⟩ : TangentBundle 𝓘(ℂ) M)) U

structure SpinBundle (L : M → Type*) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle 1 ℂ L 𝓘(ℂ)] extends SpinCStructure L L where
  symm : ∀ x (l l' : L x), pairing x l l' = pairing x l' l

end Riemann

def LinearMap.eulerElement {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup A] [Module K A] (m : V →ₗ[K] V →ₗ[K] A) (θ : A →ₗ[K] K)
    (g : V →ₗ[K] V) (h : (m.compr₂ θ).Nondegenerate) : A :=
  ∑ i, m (g (LinearMap.BilinForm.dualBasis (m.compr₂ θ) h (Module.finBasis K V) i))
    (Module.finBasis K V i)

/-- The category `O` of boundary conditions of a two-dimensional topological-spin theory over a
field `K` in which `2 ≠ 0` (the source takes `K = ℂ`).  An interval has one spin structure, and the
automorphism that exchanges its two sheets makes each space `O_ab` of open states mod 2 graded:
`grading` is the involution `f ↦ (-1) ^ deg f`.  Composition keeps the grading.  Each `O_aa` has a
trace, the value of a disc; it is even, because a theory takes its values in super vector spaces
and even maps, so it vanishes on the odd states.  The traces are non-degenerate and commute with
composition without signs.

See more: moore-segal-dbranes-ktheory-2d-tft p.32 -/
structure SpinBoundaryCategory (K : Type*) [Field K] [NeZero (2 : K)] (O : Type*) [Category O]
    [Preadditive O] [Linear K O] where
  /-- The involution `f ↦ (-1) ^ deg f` of the open states. -/
  grading : ∀ a b : O, (a ⟶ b) →ₗ[K] (a ⟶ b)
  /-- The trace `θ_a`. -/
  traceMap : ∀ a : O, (a ⟶ a) →ₗ[K] K
  finite : ∀ a b : O, Module.Finite K (a ⟶ b)
  grading_grading : ∀ {a b : O} (f : a ⟶ b), grading a b (grading a b f) = f
  grading_comp : ∀ {a b c : O} (f : a ⟶ b) (g : b ⟶ c),
    grading a c (f ≫ g) = grading a b f ≫ grading b c g
  /-- The trace is even. -/
  traceMap_grading : ∀ {a : O} (f : a ⟶ a), traceMap a (grading a a f) = traceMap a f
  traceMap_comm : ∀ {a b : O} (f : a ⟶ b) (g : b ⟶ a), traceMap a (f ≫ g) = traceMap b (g ≫ f)
  nondegenerate : ∀ {a b : O} (f : a ⟶ b), (∀ g : b ⟶ a, traceMap a (f ≫ g) = 0) → f = 0

/-- The closed states of a two-dimensional topological-spin theory over a field `K` in which
`2 ≠ 0` (the source takes `K = ℂ`): the states `Cns` of the circle with the Neveu–Schwarz (Möbius)
spin structure and the states `Cr` of the circle with the Ramond (trivial) one.  Together they form
a commutative Frobenius algebra `Cns ⊕ Cr`, graded by `ℤ/2` with `Cns` in degree zero:

* `Cns` is a commutative Frobenius algebra with trace `traceMap`, and `Cr` is a module over it;
* `pairing` is the product of two Ramond states, which lies in `Cns`; it is commutative without
  signs, associative, and non-degenerate when composed with the trace;
* exchanging the sheets of the spin structure acts on `Cr` by the involution `grading`, so `Cr` may
  have even and odd states, and on `Cns` trivially, so `Cns` is even;
* the Euler elements `∑ φₖ φᵏ` of `Cns` and `∑ βₖ βᵏ` of `Cr` are equal: they are the values of the
  torus with a hole for two even spin structures, and these are equivalent.

See more: moore-segal-dbranes-ktheory-2d-tft p.16
See more: moore-segal-dbranes-ktheory-2d-tft p.17 -/
structure SpinClosedAlgebra (K : Type*) [Field K] [NeZero (2 : K)] (Cns Cr : Type*) [CommRing Cns]
    [Algebra K Cns] [AddCommGroup Cr] [Module K Cr] [Module Cns Cr] [IsScalarTower K Cns Cr] where
  /-- The trace `θ` of the Frobenius algebra; it vanishes on `Cr`. -/
  traceMap : Cns →ₗ[K] K
  /-- The involution `x ↦ (-1) ^ deg x` of the Ramond states. -/
  grading : Cr →ₗ[Cns] Cr
  /-- The product of two Ramond states. -/
  pairing : Cr →ₗ[K] Cr →ₗ[K] Cns
  finite_ns : Module.Finite K Cns
  finite_r : Module.Finite K Cr
  nondegenerate_ns : ((LinearMap.mul K Cns).compr₂ traceMap).Nondegenerate
  grading_grading : ∀ x, grading (grading x) = x
  pairing_grading : ∀ x y, pairing (grading x) (grading y) = pairing x y
  pairing_smul : ∀ (a : Cns) x y, pairing (a • x) y = a * pairing x y
  pairing_smul_right : ∀ (a : Cns) x y, pairing x (a • y) = a * pairing x y
  pairing_assoc : ∀ x y z, pairing x y • z = pairing y z • x
  pairing_comm : ∀ x y, pairing x y = pairing y x
  nondegenerate_r : (pairing.compr₂ traceMap).Nondegenerate
  /-- The Euler elements of `Cns` and of `Cr` are equal. -/
  euler_eq : (LinearMap.mul K Cns).eulerElement traceMap LinearMap.id nondegenerate_ns =
    pairing.eulerElement traceMap LinearMap.id nondegenerate_r

namespace SpinClosedAlgebra

variable {K Cns Cr : Type*} [Field K] [NeZero (2 : K)] [CommRing Cns] [Algebra K Cns]
  [AddCommGroup Cr] [Module K Cr] [Module Cns Cr] [IsScalarTower K Cns Cr]
  (A : SpinClosedAlgebra K Cns Cr)

def ramondForm : LinearMap.BilinForm K Cr := A.pairing.compr₂ A.traceMap

def eulerNS : Cns :=
  haveI := A.finite_ns
  (LinearMap.mul K Cns).eulerElement A.traceMap LinearMap.id A.nondegenerate_ns

def eulerR : Cns :=
  haveI := A.finite_r
  A.pairing.eulerElement A.traceMap LinearMap.id A.nondegenerate_r

def eulerOdd : Cns :=
  haveI := A.finite_r
  A.pairing.eulerElement A.traceMap (A.grading.restrictScalars K) A.nondegenerate_r

/-- The maps between the closed states and the open states of a topological-spin theory.  A closed
state acts on the strings at the boundary condition `a` through `toNS a` or `toR a`, and `fromNS a`
and `fromR a` are the adjoint maps.  All of them keep the grading, and the first two form a
homomorphism of algebras.  A closed state acts on a string `ψ : a ⟶ b` in the same way from either
end, up to the sign `(-1) ^ (deg β * deg ψ + deg ψ)` if it is a Ramond state `β`. -/
structure BoundaryMaps {O : Type*} [Category O] [Preadditive O]
    [Linear K O] (T : SpinBoundaryCategory K O) where
  toNS : ∀ a : O, Cns →ₗ[K] (a ⟶ a)
  fromNS : ∀ a : O, (a ⟶ a) →ₗ[K] Cns
  toR : ∀ a : O, Cr →ₗ[K] (a ⟶ a)
  fromR : ∀ a : O, (a ⟶ a) →ₗ[K] Cr
  toNS_one : ∀ a, toNS a 1 = 𝟙 a
  toNS_mul : ∀ a φ φ', toNS a (φ * φ') = toNS a φ ≫ toNS a φ'
  toR_comp_toR : ∀ a β β', toR a β ≫ toR a β' = toNS a (A.pairing β β')
  toNS_comp_toR : ∀ a (φ : Cns) β, toNS a φ ≫ toR a β = toR a (φ • β)
  grading_toNS : ∀ a φ, T.grading a a (toNS a φ) = toNS a φ
  grading_toR : ∀ a β, T.grading a a (toR a β) = toR a (A.grading β)
  fromNS_grading : ∀ a ψ, fromNS a (T.grading a a ψ) = fromNS a ψ
  fromR_grading : ∀ a ψ, fromR a (T.grading a a ψ) = A.grading (fromR a ψ)
  adjoint_ns : ∀ a φ ψ, T.traceMap a (toNS a φ ≫ ψ) = A.traceMap (φ * fromNS a ψ)
  adjoint_r : ∀ a β ψ, T.traceMap a (toR a β ≫ ψ) = A.ramondForm β (fromR a ψ)
  central_ns : ∀ {a b : O} (φ : Cns) (ψ : a ⟶ b), toNS a φ ≫ ψ = ψ ≫ toNS b φ
  central_r_even : ∀ {a b : O} (β : Cr) (ψ : a ⟶ b), A.grading β = β →
    toR a β ≫ ψ = T.grading a b ψ ≫ toR b β
  central_r_odd : ∀ {a b : O} (β : Cr) (ψ : a ⟶ b), A.grading β = -β →
    toR a β ≫ ψ = ψ ≫ toR b β

def BoundaryMaps.IsCardy {O : Type*} [Category O] [Preadditive O]
    [Linear K O] {T : SpinBoundaryCategory K O} (ι : A.BoundaryMaps T) : Prop :=
  ∀ (a b : O) (n : ℕ) (u : Module.Basis (Fin n) K (a ⟶ b)) (w : Fin n → (b ⟶ a)),
    (∀ i j, T.traceMap a (u i ≫ w j) = if i = j then 1 else 0) → ∀ ψ : b ⟶ b,
      (T.grading b b ψ = ψ → ι.toNS a (ι.fromNS b ψ) = ∑ i, u i ≫ ψ ≫ w i ∧
        ι.toR a (ι.fromR b ψ) = ∑ i, T.grading a b (u i) ≫ ψ ≫ w i) ∧
      (T.grading b b ψ = -ψ → ι.toNS a (ι.fromNS b ψ) = ∑ i, T.grading a b (u i) ≫ ψ ≫ w i ∧
        ι.toR a (ι.fromR b ψ) = ∑ i, u i ≫ ψ ≫ w i)

end SpinClosedAlgebra
