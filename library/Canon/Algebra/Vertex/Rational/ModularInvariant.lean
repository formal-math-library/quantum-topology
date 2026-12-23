import Canon.Algebra.Vertex.Rational.Fusion

open VertexOperator ComplexConjugate
open scoped TensorProduct DirectSum UpperHalfPlane MatrixGroups Matrix

universe w w'

noncomputable section

namespace CFT

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The joint trace `Tr_H q^{L₀ - c/24} q̄^{L̄₀ - c̄/24}`, `q = e^{2πiτ}`, `q̄ = e^{-2πiτ̄}`: the
sum over pairs `(μ, ν)` of `dim (ker (L₀ - μ) ∩ ker (L̄₀ - ν)) · q^{μ - c/24} q̄^{ν - c̄/24}`
(junk `0` if the series does not converge absolutely). It is not the product of the two one-sided
traces.
See more: Dijkgraaf thesis, Eq. (4.21), p. 43.
Catalogue: qt-def-torus-partition-function. -/
def torusTrace (L₀ L₀bar : Module.End ℂ H) (c cbar : ℂ) (τ : ℍ) : ℂ :=
  ∑' p : ℂ × ℂ, (Module.finrank ℂ ↥(Module.End.eigenspace L₀ p.1 ⊓
      Module.End.eigenspace L₀bar p.2) : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I * τ * (p.1 - c / 24)) *
      Complex.exp (-(2 * Real.pi * Complex.I * conj (τ : ℂ) * (p.2 - cbar / 24))))

variable {ι : Type*} [Fintype ι]

/-- The sesquilinear combination `Z_Π(τ) = ∑_{i,j} χᵢ(τ) Π_ij χ̄ⱼ(τ̄)` of the characters `χ`
paired by `P = Π`, with `χ̄ⱼ(τ̄) = conj (χⱼ(τ))` (the right algebra `Ā` is a copy of `A`,
`q̄ = conj q`).
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
Catalogue: qt-def-modular-invariant. -/
def pairingPartitionFunction (χ : ι → ℍ → ℂ) (P : Matrix ι ι ℕ) (τ : ℍ) : ℂ :=
  ∑ i, ∑ j, χ i τ * (P i j : ℂ) * conj (χ j τ)

/-- `P = Π` is a modular invariant for the characters `χ`: a matrix of non-negative integers (the
multiplicity of `[φᵢ] ⊗ [φ̄ⱼ]` in the spectrum) whose partition function `∑ χᵢ Π_ij χ̄ⱼ` is
invariant under `SL(2, ℤ)` (`UpperHalfPlane.IsModularInvariant`).
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
Catalogue: qt-def-modular-invariant. -/
def IsModularInvariantPairing (χ : ι → ℍ → ℂ) (P : Matrix ι ι ℕ) : Prop :=
  UpperHalfPlane.IsModularInvariant (pairingPartitionFunction χ P)

/-- The maximal chiral algebra condition (4.50) `Π_i0 = Π_0i = δ_i0` on a pairing `P = Π` with
vacuum label `i₀`: the identity representation is paired only with itself, once (no chiral operator
lies outside `[φ₀] = [1]`).
See more: Dijkgraaf thesis, §4.6, Eq. (4.50), p. 54.
Catalogue: qt-def-maximal-chiral-symmetry-algebra-condition. -/
def IsMaximalChiral {κ : Type*} [DecidableEq κ] (P : Matrix κ κ ℕ) (i₀ : κ) : Prop :=
  ∀ i, P i i₀ = (1 : Matrix κ κ ℕ) i i₀ ∧ P i₀ i = (1 : Matrix κ κ ℕ) i₀ i

end CFT

namespace ChiralAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The torus partition function `Z(τ) = Tr_H q^{L₀ - c/24} q̄^{L̄₀ - c/24}` of `H` with `A` acting
by `Y` and `Ā` (a copy of `A`, same `c`) by `Ybar`, `L₀ = Y(ω)_(1)`, `L̄₀ = Ybar(ω)_(1)`.
See more: Dijkgraaf thesis, Eq. (4.21), p. 43.
Catalogue: qt-def-torus-partition-function. -/
def torusPartitionFunction (Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H) (τ : ℍ) : ℂ :=
  CFT.torusTrace (ncoeff (Y A.conformalVector) 1) (ncoeff (Ybar A.conformalVector) 1)
    A.centralCharge A.centralCharge τ

namespace HilbertSpaceDecomposition

variable {A} {Y Ybar : V →ₗ[ℂ] VertexOperator ℂ H} (D : A.HilbertSpaceDecomposition Y Ybar)

/-- The pairing matrix `Π_ij` of the theory: `Π_ij = 1` if `[φᵢ] ⊗ [φ̄ⱼ]` occurs in (4.20), i.e.
`j = ī` is the right partner of `i`, and `0` otherwise (the decomposition is multiplicity-free).
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
Catalogue: qt-def-modular-invariant. -/
def pairingMatrix : Matrix D.Label D.Label ℕ := fun i j => if D.pairing i = j then 1 else 0

/-- The model is diagonal: every left representation `[φᵢ]` is paired with the identical right
representation, `ī = i` for every label.
See more: Dijkgraaf thesis, §4.2.1, prose, p. 43.
Catalogue: qt-def-diagonal-modular-invariant-diagonal-model. -/
def IsDiagonal : Prop := ∀ i, D.pairing i = i

/-- The anti-chiral vertices of type `(c; a, b)`: the `Ā`-invariant couplings of the right
representations `[φ̄_c]` (at `∞`), `[φ̄_a]` (at `1`) and `[φ̄_b]` (at `0`), the sectors with the
modes of `D.action`. A coupling is a form `t(x, y, w)`, conjugate-linear at `∞` (Hermitian bra) and
linear at `1` and `0`, satisfying the genus-0 Ward identities (4.31) as in `IsInvariantVertex`:
for `v` quasi-primary of weight `h` (`L₀ v = h v`, `L₁ v = 0`), every `m` and every `N` with
`v_(n) y = 0` for `n ≥ N`, `t(x, y, v_(m) w) + ∑_{n < N} C(m, n) t(x, v_(n) y, w) =
(-1)ʰ t((θv)_(2h-2-m) x, y, w)`, `θ` any conjugate-linear map (an explicit argument). `θ` is the
library's device: these are the printed couplings only for
`θ` a real structure of `A`, under the conditions declared at `rightFusionCoeff`. Built from the
right representations alone: no vertex of the theory and no left-right pairing `σ` enters.
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
See more: Dijkgraaf thesis, Eq. (4.31), p. 46 (the Ward identities of a chiral vertex).
Catalogue: qt-def-left-and-right-fusion-algebras-of-a-cft. -/
def antichiralVertices (θ : V →ₗ⋆[ℂ] V) (c a b : D.Label) :
    Submodule ℂ (D.Sector c →ₗ⋆[ℂ] D.Sector a →ₗ[ℂ] D.Sector b →ₗ[ℂ] ℂ) where
  carrier := {t | ∀ (v : V) (h : ℕ), ncoeff (A.field A.conformalVector) 1 v = (h : ℂ) • v →
    ncoeff (A.field A.conformalVector) 2 v = 0 → ∀ (m : ℤ) (x : D.Sector c) (y : D.Sector a)
      (w : D.Sector b) (N : ℕ), (∀ n : ℕ, N ≤ n → ncoeff (D.action a v) n y = 0) →
      t x y (ncoeff (D.action b v) m w) +
          ∑ n ∈ Finset.range N, Ring.choose (m : ℂ) n * t x (ncoeff (D.action a v) n y) w =
        (-1) ^ h * t (ncoeff (D.action c (θ v)) (2 * h - 2 - m) x) y w}
  add_mem' {s t} hs ht v h hL0 hL1 m x y w N hN := by
    simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
    linear_combination hs v h hL0 hL1 m x y w N hN + ht v h hL0 hL1 m x y w N hN
  zero_mem' _ _ _ _ _ _ _ _ _ _ := by
    simp only [LinearMap.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  smul_mem' r t ht v h hL0 hL1 m x y w N hN := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun n _ => mul_left_comm _ r _, ← Finset.mul_sum]
    linear_combination r * ht v h hL0 hL1 m x y w N hN

/-- The right fusion coefficient `N'_ab^c` of the right representations `[φ̄_a], [φ̄_b], [φ̄_c]`:
the number of anti-chiral vertices of type `(c; a, b)`, the output label `c` at `∞` (its index
raised by the Hermitian bra), `a` at `1`, `b` at `0`, as for `fusionCoeff`. It depends on
`a, b, c` and `θ` only, not on a vertex of the theory nor on `σ`. The page (§4.6, p. 53) only
names `N'` beside `N`, as data of the right chiral blocks, and prints no `θ`: `θ` is the library's
device and is typed as any conjugate-linear map (`θ = 0` is admitted, and then every
`N'_ab^c = 0`). The relation (4.53) between `N` and `N'` is not claimed
here. Junk `0` if infinite-dimensional.
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
Catalogue: qt-def-left-and-right-fusion-algebras-of-a-cft. -/
def rightFusionCoeff (θ : V →ₗ⋆[ℂ] V) (a b c : D.Label) : ℕ :=
  Module.finrank ℂ (D.antichiralVertices θ c a b)

/-- The right fusion algebra `φ̄_a × φ̄_b = ∑_c N'_ab^c φ̄_c` of the right representations; the
left fusion algebra of a vertex `T` is `fusionProduct T`. A non-chiral primary `φ_{i,ī}` feels
both. `θ` is any conjugate-linear map, as for `rightFusionCoeff`: wider than the page, which prints
no `θ`; this is the printed right fusion algebra only for `θ` a real structure of `A`, under the
conditions declared at `rightFusionCoeff`, and at `θ = 0` the product is zero.
See more: Dijkgraaf thesis, §4.6, p. 53, prose.
Catalogue: qt-def-left-and-right-fusion-algebras-of-a-cft. -/
def rightFusionProduct [Finite D.Label] (θ : V →ₗ⋆[ℂ] V) :
    (D.Label →₀ ℤ) →ₗ[ℤ] (D.Label →₀ ℤ) →ₗ[ℤ] (D.Label →₀ ℤ) :=
  CFT.fusionProduct (D.rightFusionCoeff θ)

end HilbertSpaceDecomposition

end ChiralAlgebra
