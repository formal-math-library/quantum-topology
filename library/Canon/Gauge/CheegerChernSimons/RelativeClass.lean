/-
The Cheeger–Chern–Simons class on the homology of SL(n, ℂ) relative to its unipotent subgroup.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Canon.Lemmas.GroupHomology.Conjugation
import Canon.Ptolemy.BoundaryUnipotent
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Cheeger–Chern–Simons class in relative group homology

The relative homology `H_k(G, H; ℤ)` of a discrete group `G` and a subgroup `H`, the homology of
the pair `(BG, BH)` of classifying spaces, is the homology of the inhomogeneous chains of `G`
modulo those of `H`. For `G = SL(n, ℂ)` and the group `N` of upper unitriangular matrices the
Cheeger–Chern–Simons class is a homomorphism `H₃(G, N; ℤ) → ℂ / 4π²ℤ`. As the Lie group `G` is
connected and has no homology in degrees one and two, the bar resolution of `G` maps to the smooth
singular chains of `G` up to degree three, equivariantly and so that tuples in `N` go to chains
in `N`. The class of a relative cycle is the integral of the invariant form
`σ(P) = -(1/6) P(ω ∧ [ω, ω])`, with `P = (1/2) Tr` and `ω` the Maurer–Cartan form, over its image.

## Main definitions

* `Gauge.relativeGroupHomology H k`: the group `H_k(G, H; ℤ)`.
* `Gauge.relativeGroupHomology.ofChain H k z`: the class of a relative cycle.
* `Gauge.IsBarFilling S`: the maps from the bar resolution to smooth chains.
* `Gauge.IsCheegerChernSimonsClass c`: the homomorphism `c` is the Cheeger–Chern–Simons class.
-/

open CategoryTheory Limits AlgebraicTopology
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge

section Group

variable {G : Type} [Group G] (H : Subgroup G)

/-- The chains of the group `G` modulo those of the subgroup `H`: the quotient of Mathlib's
complex of inhomogeneous chains of `G`, with coefficients in `ℤ` with the trivial action, by the
complex of `H`. -/
def relativeGroupChains : ChainComplex (ModuleCat ℤ) ℕ :=
  cokernel (groupHomology.chainsMap H.subtype (groupHomology.trivialResHom H.subtype))

/-- An integral combination of `k`-tuples of elements of `G` as a chain modulo `H`. -/
def relativeGroupChains.mk (k : ℕ) (z : (Fin k → G) →₀ ℤ) : (relativeGroupChains H).X k :=
  ((cokernel.π (groupHomology.chainsMap H.subtype
    (groupHomology.trivialResHom H.subtype))).f k).hom z

/-- The relative homology `H_k(G, H; ℤ)` of the group `G` and its subgroup `H`: the homology of
the chains of `G` modulo those of `H`. It is the homology of the pair `(BG, BH)` of classifying
spaces. -/
def relativeGroupHomology (k : ℕ) : ModuleCat ℤ :=
  (relativeGroupChains H).homology k

/-- The class in `H_k(G, H; ℤ)` of an integral combination of `k`-tuples of elements of `G` which
is a cycle modulo `H`; for a combination that is not, the value is `0`. -/
def relativeGroupHomology.ofChain (k : ℕ) (z : (Fin k → G) →₀ ℤ) : relativeGroupHomology H k :=
  cycleClass ℤ (relativeGroupChains H) k (relativeGroupChains.mk H k z)

end Group

variable {n : ℕ}

/-- The smooth singular `k`-chains of the space of complex `n × n` matrices. -/
abbrev MatrixChain (n k : ℕ) : Type :=
  Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) k →₀ ℤ

/-- The chains multiplied from the left by a matrix. -/
def MatrixChain.mulLeft (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    MatrixChain n k →ₗ[ℤ] MatrixChain n k :=
  Manifold.pushChain (f := fun X => A * X) (contDiff_const.mul contDiff_id).contMDiff k

/-- The value at the matrix `X` on the tangent vectors `A₀`, `A₁`, `A₂` of the left invariant form
`σ(P) = -(1/6) P(ω ∧ [ω, ω])` for `P = (1/2) Tr`: it is `-(1/2) Tr (a₀ [a₁, a₂])` with
`aᵢ = X⁻¹ Aᵢ`. -/
def sigmaForm (X : Matrix (Fin n) (Fin n) ℂ) (A : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  -(1 / 2) * (X⁻¹ * A 0 * ⁅X⁻¹ * A 1, X⁻¹ * A 2⁆).trace

/-- The integral of `σ(P)` over a smooth chain of matrices, each simplex being read in the
coordinates `(t₁, t₂, t₃)` of the standard simplex. -/
def MatrixChain.integral (d : MatrixChain n 3) : ℂ :=
  d.sum fun σ m => m * ∫ x in Manifold.affineSimplex 3,
    sigmaForm (σ.affine 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) x) fun j =>
      fderivWithin ℝ (σ.affine 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (Manifold.affineSimplex 3) x
        (Pi.single j 1)

/-- The smooth chains `S k g` fill the tuples `g = (g₁, …, g_k)` of elements of `SL(n, ℂ)`: up to
degree three they are an equivariant chain map from the bar resolution of the discrete group
`SL(n, ℂ)` to the smooth singular chains of the Lie group, which maps the tuples of elements of the
group `N` of upper unitriangular matrices to chains of `N`. In full: the empty tuple goes to the
unit matrix; the boundary of `S (g₁, …, g_{k+1})` is
`g₁ S (g₂, …, g_{k+1}) - S (g₁ g₂, …, g_{k+1}) + … ± S (g₁, …, g_k g_{k+1}) ∓ S (g₁, …, g_k)` for
`k < 3`; and the simplices of `S k g` lie in `SL(n, ℂ)`, and in `N` if `g₁, …, g_k` do. -/
def IsBarFilling
    (S : ∀ k, (Fin k → Matrix.SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k) : Prop :=
  (∃ σ, S 0 ![] = Finsupp.single σ 1 ∧ ∀ t, σ.1 t = 1) ∧
  (∀ k < 3, ∀ g : Fin (k + 1) → Matrix.SpecialLinearGroup (Fin n) ℂ,
    Manifold.chainBoundary k (S (k + 1) g) = MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g)) ∧
  ∀ k g, ∀ σ ∈ (S k g).support, ∀ t, ∃ u : Matrix.SpecialLinearGroup (Fin n) ℂ, σ.1 t = u ∧
    ((∀ i, g i ∈ Ptolemy.unipotentSubgroup n) → u ∈ Ptolemy.unipotentSubgroup n)

/-- The homomorphism `c` on `H₃(SL(n, ℂ), N; ℤ)`, for the group `N` of upper unitriangular
matrices, is the Cheeger–Chern–Simons class `ĉ`: for a filling `S` of the tuples of elements of
`SL(n, ℂ)` by smooth chains of the Lie group, its value on the class of a relative cycle
`∑ mᵢ gᵢ` is the class of `∑ mᵢ ∫_{S gᵢ} σ(P)` modulo `4π²`. -/
def IsCheegerChernSimonsClass
    (c : relativeGroupHomology (Ptolemy.unipotentSubgroup n) 3 →+
      ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) : Prop :=
  ∃ S, IsBarFilling S ∧ ∀ z : (Fin 3 → Matrix.SpecialLinearGroup (Fin n) ℂ) →₀ ℤ,
    (relativeGroupChains (Ptolemy.unipotentSubgroup n)).d 3 2 (relativeGroupChains.mk _ 3 z) = 0 →
      c (relativeGroupHomology.ofChain _ 3 z) =
        QuotientAddGroup.mk (z.sum fun g m => m * (S 3 g).integral)

end Gauge

end
