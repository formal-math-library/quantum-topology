import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Chain
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


open Complex

noncomputable section

namespace Matrix

variable {G Λ : Type*} [AddCommGroup G]

def IsTranslationInvariant {R : Type*} (A : Matrix (G × Λ) (G × Λ) R) : Prop :=
  ∀ s t a b, A (s, a) (t, b) = A (0, a) (t - s, b)

/-- The Bloch matrix of a translation-invariant real coefficient matrix at a character of the
group of cell translations: the sum over the cells `t` of `χ t` times the block from cell `0` to
cell `t`.

See more: kitaev-anyons p.17
Convention: the momentum is a character of the group of cells, which may be infinite; for an infinite group an entry whose series is not summable is `0`. -/
def blochTransform (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ) : Matrix Λ Λ ℂ :=
  of fun a b => ∑' t, χ t * A (0, a) (t, b)

variable [Fintype Λ] [DecidableEq Λ]

/-- The Fourier component of the spectral projector at a momentum: half of `1 - sgn(i Ã)` for
the Bloch matrix `Ã` at that momentum.

See more: kitaev-anyons p.26
Convention: `sgn 0 = 0`; where `i Ã` is not Hermitian, outside the source's domain, the functional calculus gives `0` and so the value is half the identity. -/
def fourierSpectralProjector (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ) :
    Matrix Λ Λ ℂ :=
  (1 / 2 : ℂ) • (1 - cfc Real.sign (I • blochTransform A χ))

def blochVector (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) : ℝ :=
  (trace (P * ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] k)).re

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral Chern number of a family `P` of projectors over the momentum torus `[0, 2π]²`:
the integral `(2πi)⁻¹ ∫∫ Tr(P (∂₁P ∂₂P - ∂₂P ∂₁P))`. For a periodic family of projectors that is
continuously differentiable it is the first Chern number of the bundle of their images, in the
sign convention of this formula.

See more: kitaev-anyons p.26
Convention: the formula is taken as definition for any matrix family; a missing derivative counts as `0` and an integral that does not exist as `0`. -/
def spectralChernNumber {m : Type*} [Fintype m] (P : ℝ × ℝ → Matrix m m ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
    let P₁ : Matrix m m ℂ := of fun i j => deriv (fun x' => P (x', y) i j) x
    let P₂ : Matrix m m ℂ := of fun i j => deriv (fun y' => P (x, y') i j) y
    trace (P (x, y) * (P₁ * P₂ - P₂ * P₁))

def occupiedSubspace (H : Matrix n n ℂ) : Submodule ℂ (n → ℂ) :=
  ⨆ (ε : ℝ) (_ : ε < 0), Module.End.eigenspace (toLin' H) (ε : ℂ)

/-- The spectral projector of a matrix `H` on its negative eigenvalues: for a Hermitian Bloch
Hamiltonian at one momentum, the orthogonal projector onto the occupied states `L(q)`, the fibre
of the occupied bundle.

See more: kitaev-anyons p.26
Convention: a zero eigenvalue counts as unoccupied, and the value is `0` when `H` is not Hermitian. -/
def occupiedProjector (H : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (Set.indicator (Set.Iio 0) 1 : ℝ → ℝ) H

def bogoliubovNambuMatrix (h Δ : ℝ × ℝ → Matrix n n ℂ) (θ : ℝ × ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (h θ) (Δ θ) (Δ θ)ᴴ (-(h (-θ))ᵀ)

/-- The Chern number `ν` of a Bogolyubov–Nambu Hamiltonian with Bloch matrix
`H(q) = [[h(q), Δ(q)], [Δ(q)ᴴ, -h(-q)ᵀ]]`: the integral
`(2πi)⁻¹ ∫∫ Tr(P̃ (∂₁P̃ ∂₂P̃ - ∂₂P̃ ∂₁P̃)) dq₁ dq₂` over the Brillouin torus `[0, 2π]²`, where
`P̃(q)` is the projection onto the modes of negative energy of `H(q)`.

The Hamiltonians of the source are translation invariant and gapped: `h(q)` is Hermitian, the
pairing is antisymmetric, `Δ(-q)ᵀ = -Δ(q)`, both are `2π`-periodic in each momentum, `H(q)` has
no zero eigenvalue, and `P̃` is continuously differentiable. For these `ν` is the first Chern
number, in the sign convention of this formula, of the bundle of negative-energy modes over the
torus. The definition is stated for every pair of matrix-valued functions of the momentum.
Outside the hypotheses above it is the same integral, with these defaults: `P̃(q) = 0` where
`H(q)` is not Hermitian (the default of `cfc`), zero modes count as unoccupied, a derivative is
`0` where an entry of `P̃` is not differentiable, and an integral is `0` where its integrand is
not integrable. Such a value need not be an integer. -/
def bogoliubovNambuChernNumber (h Δ : ℝ × ℝ → Matrix n n ℂ) : ℂ :=
  spectralChernNumber fun θ => occupiedProjector (bogoliubovNambuMatrix h Δ θ)

/-- The TKNN invariant of a family `H` of Bloch Hamiltonians over the momentum torus `[0, 2π]²`:
the integral `(2πi)⁻¹ ∫∫ Tr(P [∂₁P, ∂₂P])` for the projection `P(q)` onto the eigenvectors of
`H(q)` with negative eigenvalue.  For a `2π`-periodic Hermitian family without zero eigenvalue
that is continuously differentiable, as the Bloch matrices of hoppings of finite range are, it is
the first Chern number of the bundle of occupied states, in the sign convention of this formula.

See more: kitaev-anyons p.26
See more: kitaev-anyons p.9
See more: kitaev-anyons p.26
Convention: the sign is that of formula (54), so the invariant is the negative of the Chern number taken with `c₁ = (i/2π) tr F`. The Bloch family is taken continuously differentiable, as the curvature formula (54) needs; off that domain the same integral is returned, a missing derivative or integral counting as `0`. -/
def tknnInvariant (H : ℝ × ℝ → Matrix n n ℂ) : ℂ :=
  spectralChernNumber fun θ => occupiedProjector (H θ)

end Matrix

def momentumMode {G Λ A : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
    (c : G × Λ → A) (χ : AddChar G ℂ) (a : Λ) : A :=
  ((√(2 * Fintype.card G) : ℝ) : ℂ)⁻¹ • ∑ s, χ (-s) • c (s, a)

namespace HoneycombLattice

def edgeCouplingMatrix (J κ hz qx : ℝ) : Matrix ℕ ℕ ℂ :=
  let σ : ℕ → ℂ := fun k => if k % 2 = 1 then 1 else -1
  let t : ℕ → ℂ := fun k => if k % 2 = 1 then ((-4 * J * Real.cos (qx / 2) : ℝ) : ℂ)
    else ((2 * J : ℝ) : ℂ)
  let α : ℂ := ((4 * κ * Real.sin qx : ℝ) : ℂ)
  let β : ℂ := ((4 * κ * Real.sin (qx / 2) : ℝ) : ℂ)
  let γ : ℂ := ((-2 * hz : ℝ) : ℂ)
  Matrix.of fun k l =>
    if k = 0 ∨ l = 0 then (if k = 0 ∧ l = 1 then I * γ else if k = 1 ∧ l = 0 then -I * γ else 0)
    else if l = k then σ k * α
    else if l = k + 1 then I * t k
    else if k = l + 1 then -I * t l
    else if l = k + 2 ∨ k = l + 2 then -σ k * β
    else 0

def diracPoint : ℝ × ℝ := (2 * Real.pi / 3, 4 * Real.pi / 3)

def gapFunction (κ : ℝ) (θ : ℝ × ℝ) : ℝ :=
  4 * κ * (Real.sin θ.1 + Real.sin (-θ.2) + Real.sin (θ.2 - θ.1))

def gapParameter (κ : ℝ) : ℝ := gapFunction κ diracPoint

variable {L M : ℕ} [NeZero L] [NeZero M]

def magneticPerturbationPoly (h : Fin 3 → ℝ) : FreeAlgebra ℂ (Vertex L M × Fin 3) :=
  -∑ j : Vertex L M, ∑ α : Fin 3, ((h α : ℝ) : ℂ) • FreeAlgebra.ι ℂ (j, α)

def magneticPerturbation (h : Fin 3 → ℝ) :
    Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ :=
  pauliEval (magneticPerturbationPoly h)

end HoneycombLattice

end
