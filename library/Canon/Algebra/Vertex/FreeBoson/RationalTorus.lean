import Canon.Algebra.Vertex.FreeBoson.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.RingTheory.MvPolynomial.Basic
/-!
# The free boson on a circle of rational radius

The radius `R` of the gaussian model is rational when `R² / 2` is a positive rational number. The
file has the chiral Fock space of one boson with its modes and its grading, and in it the chiral
algebra `A_N` and the `N` representations `[φ_k]` with their primary states. It also defines the
generalized theta function `J[α;β](τ)`.
-/

open Complex

namespace FreeBoson

/-- The radius `R = √(2p/p')` of the gaussian model at `½R² = p/p'`. Under `R ↦ 2/R` it is
`rationalRadius p' p`; `rationalRadius 1 1 = √2` is the self-dual (`SU(2)` level 1) point.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
noncomputable def rationalRadius (p p' : ℕ) : ℝ := Real.sqrt (2 * p / p')

/-- The gaussian model of radius `R` is a rational torus (rational gaussian model) when
`½R² = p/p'` for relatively prime positive integers `p, p'`. The model itself is the compactified
boson of `Basic` at this radius; `p, p'` are determined by `R`.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
def IsRationalTorus (R : ℝ) : Prop :=
  ∃ p p' : ℕ, 0 < p ∧ 0 < p' ∧ p.Coprime p' ∧ R = rationalRadius p p'

/-- The chiral momenta of the gaussian model of radius `R`: the momenta `p` of the sectors with
`p̄ = 0`, i.e. of the holomorphic vertex operators `e^{ipφ}` in the spectrum. It is `Q ℤ`,
`Q = √(2pp')`, at `½R² = p/p'`, and `0` for irrational `R²`.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-rational-torus-c-1-compactified-free-boson-at-rational-radiu. -/
noncomputable def chiralMomentum (R : ℝ) : AddSubgroup ℝ :=
  (momentumLattice R).comap (AddMonoidHom.inl ℝ ℝ)

/-- The chiral Fock space of one holomorphic boson: `Finsupp.single q f` is the state
`f(a_{-1}, a_{-2}, …) e^{iqφ}(0)|0⟩` of `U(1)` momentum `q`.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
abbrev ChiralStateSpace : Type := ℝ →₀ MvPolynomial ℕ ℂ

/-- The chiral Heisenberg modes `a_n` of `J(z) = i∂φ(z) = ∑ a_n z^{-n-1}` on the chiral Fock space,
the chiral analogue of `Basic`'s `oscillatorMode`: for `n < 0` multiplication by the variable
`-n-1` (`a_n` itself); for `n > 0` `n ∂/∂(n-1)`; `a_0` multiplies the sector of momentum `q` by `q`.
So `[a_m, a_n] = m δ_{m+n,0}`.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
noncomputable def chiralMode (n : ℤ) : Module.End ℂ ChiralStateSpace :=
  if n < 0 then
    Finsupp.mapRange.linearMap (LinearMap.mulLeft ℂ (MvPolynomial.X ((-n).toNat - 1)))
  else if n = 0 then Finsupp.lsum ℂ fun q => (q : ℂ) • Finsupp.lsingle q
  else Finsupp.mapRange.linearMap ((n : ℂ) • (MvPolynomial.pderiv (n.toNat - 1)).toLinearMap)

/-- The grading operator `L_0` on the chiral Fock space: the state `f e^{iqφ}(0)|0⟩` with `f` the
monomial `∏ a_{-(k+1)}^{s_k}` has weight `q²/2 + ∑ (k+1) s_k` (momentum part plus oscillator
level, the level being Mathlib's `Finsupp.weight` with weights `k + 1`).
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
noncomputable def chiralL0 : Module.End ℂ ChiralStateSpace :=
  Finsupp.lsum ℂ fun q => Finsupp.lsingle q ∘ₗ
    (MvPolynomial.basisMonomials ℕ ℂ).constr ℂ fun s =>
      ((q ^ 2 / 2 + Finsupp.weight (fun k : ℕ => k + 1) s : ℝ) : ℂ) • MvPolynomial.monomial s 1

/-- The chiral algebra `A_N` (the level `N` `U(1)` chiral algebra): the closure of the `U(1)`
current algebra under the vertex operators `e^{ijQφ}`, `Q = √N`, `j ∈ ℤ`; as a space of states,
the oscillator Fock spaces over the momenta `√N ℤ`. For `N = 2pp'` it is the chiral algebra of the
rational torus at `½R² = p/p'`. Odd `N` gives the fermionic models (`N = 1`: the Dirac fermion,
`V_± = ψ, ψ*`); `N = 0` gives the `U(1)` vacuum module, the chiral algebra at generic radius.
See more: Dijkgraaf thesis, §6.3, unnumbered, prose, p. 103.
Catalogue: qt-def-chiral-algebra-a-n-of-the-rational-torus. -/
noncomputable def chiralAlgebra (N : ℕ) : Submodule ℂ ChiralStateSpace :=
  Finsupp.supported (MvPolynomial ℕ ℂ) ℂ (Set.range fun j : ℤ => (j : ℝ) * Real.sqrt N)

/-- The representation `[φ_k]` of `A_N`, `k ∈ ℤ_N`: the oscillator Fock spaces over the momenta
`q = j/√N` with `j ≡ k (mod N)`, i.e. over `k/√N + √N ℤ` (locality with `V_±` forces `q√N ∈ ℤ`,
and `V_±` identifies `q ∼ q + √N`). `N = 0` is excluded: at generic radius the `U(1)`
representations form a continuum, not a set indexed by `ℤ_0 = ℤ`.
See more: Dijkgraaf thesis, §6.3, eq. (6.49), p. 103.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
noncomputable def representation (N : ℕ) [NeZero N] (k : ZMod N) :
    Submodule ℂ ChiralStateSpace :=
  Finsupp.supported (MvPolynomial ℕ ℂ) ℂ {q | ∃ j : ℤ, (j : ZMod N) = k ∧ q = j / Real.sqrt N}

/-- The primary state of `[φ_k]`, its state of lowest weight: the chiral vertex operator
`φ_k = e^{ikφ/√N}` applied to the vacuum, with `k` represented by the integer `k.valMinAbs` of least
absolute value in its class, `-N/2 < k.valMinAbs ≤ N/2`; its weight is `k.valMinAbs² / (2N)`. For
`N` even and `k = N/2` the lowest weight `N/8` is taken at both momenta `±√N/2`; the state of
momentum `+√N/2` is chosen there.
See more: Dijkgraaf thesis, §6.3, eq. (6.49), p. 103.
Catalogue: qt-def-representations-k-of-the-chiral-algebra-a-n. -/
noncomputable def primaryState (N : ℕ) [NeZero N] (k : ZMod N) : ChiralStateSpace :=
  Finsupp.single ((k.valMinAbs : ℝ) / Real.sqrt N) 1

/-- The generalized theta function
`J[α;β](τ) = η(τ)⁻¹ ∑_{m ∈ ℤ} q^{(m+α)²} e^{2πimβ}`, `q = e^{2πiτ}`, written with Mathlib's
`jacobiTheta₂ z τ = ∑ₙ exp(2πinz + πin²τ)` as `e^{2πiα²τ} θ(2ατ + β, 2τ) / η(τ)`. It is
`e^{-2πiαβ} ϑ[α;β](0|2τ)/η(τ)` in the thesis's `ϑ[α;β](z|τ) = ∑_{n ∈ ℤ+α} e^{iπn²τ + 2πin(z+β)}`;
this normalisation is the one for which the `S`-transformation (6.59) holds as printed.
Defined for all real `α, β`; (6.57) sums over `α ∈ ½ℤ_{2N}`, `β ∈ ½ℤ_N`.
See more: Dijkgraaf thesis, §6.4, eq. (6.58), p. 105.
Catalogue: qt-def-generalized-theta-function-j. -/
noncomputable def generalizedTheta (α β : ℝ) (τ : ℂ) : ℂ :=
  cexp (2 * Real.pi * I * α ^ 2 * τ) * jacobiTheta₂ (2 * α * τ + β) (2 * τ) / ModularForm.eta τ

end FreeBoson
