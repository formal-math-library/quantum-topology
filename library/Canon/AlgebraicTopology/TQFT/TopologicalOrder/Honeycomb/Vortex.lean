import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Ising
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.LinearAlgebra.UnitaryGroup


open Complex

noncomputable section

def vortexReferencePathOperator {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A] (c : ι → A)
    (x : ι → ℝ) (o : ι) : A :=
  majoranaMode c x * c o

def vortexPathOperator {V A : Type*} {G : SimpleGraph V} [Monoid A]
    (step : ∀ p q : V, G.Adj p q → A) : ∀ {p q : V}, G.Walk p q → A
  | _, _, .nil => 1
  | _, _, .cons h l => vortexPathOperator step l * step _ _ h

def RayCrosses (v x y : ℝ × ℝ) : Prop :=
  (segment ℝ x y ∩ {z | ∃ t : ℝ, 0 ≤ t ∧ t • v = z}).Nonempty

open Classical in
def Matrix.vortexInsertion {Λ : Type*} (pos : Λ → ℝ × ℝ) (v : ℝ × ℝ) (B : Matrix Λ Λ ℝ) :
    Matrix Λ Λ ℝ :=
  Matrix.of fun j k => if RayCrosses v (pos j) (pos k) then -B j k else B j k

section Doubled

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

/-- The doubled Hamiltonian `𝓗 = (i/4) Σ_{j,k} A_jk (c'_j c'_k + c''_j c''_k)` of two layers
`c' = c 0` and `c'' = c 1` of operators, for a real skew-symmetric matrix `M = A`: the sum over the
two layers of the quadratic Hamiltonian `H(A)`. The operators are any elements of a complex
algebra; the Majorana relations are hypotheses of the results that need them, such as the
electron form `𝓗 = Σ_{j,k} i A_jk a_j† a_k`, which uses that the `c 0 j` and `c 1 k` are Hermitian
and anticommute. The number of modes need not be even.

See more: standard textbooks
See more: kitaev-anyons p.31 -/
def doubledMajoranaHamiltonian (c : Fin 2 → ι → A) (M : LieAlgebra.Orthogonal.so ι ℝ) : A :=
  ∑ l, quadraticMajoranaHamiltonian (c l) M

/-- The electron annihilation operator `a_j = (c'_j + i c''_j)/2` of two layers `c' = c 0` and
`c'' = c 1`.

See more: standard textbooks
See more: kitaev-anyons p.31 -/
def electronMode (c : Fin 2 → ι → A) (j : ι) : A := (1 / 2 : ℂ) • (c 0 j + I • c 1 j)

/-- The action of a real orthogonal `2 × 2` matrix `g` with rows `(α, β)` and `(γ, δ)` on two
layers of operators: `c'_j ↦ α c'_j + β c''_j` and `c''_j ↦ γ c'_j + δ c''_j` for all `j` at once,
where `c' = c 0` and `c'' = c 1`.

See more: standard textbooks
See more: kitaev-anyons p.31 -/
def layerRotation (g : Matrix.orthogonalGroup (Fin 2) ℝ) (c : Fin 2 → ι → A) : Fin 2 → ι → A :=
  fun l j => ∑ m, (((g : Matrix (Fin 2) (Fin 2) ℝ) l m : ℝ) : ℂ) • c m j

end Doubled

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def reducedResolvent (H₀ : Matrix n n ℂ) (E₀ E : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = E₀ then 0 else (E - x)⁻¹) H₀

def greenFunction (H : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E : ℝ) : Matrix m m ℂ :=
  Υᴴ * ((E : ℂ) • 1 - H)⁻¹ * Υ

def selfEnergy (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ E : ℝ) : Matrix m m ℂ :=
  Υᴴ * (∑' k : ℕ, V * (reducedResolvent H₀ E₀ E * V) ^ k) * Υ

def effectiveHamiltonian (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ) : Matrix m m ℂ :=
  (E₀ : ℂ) • 1 + selfEnergy H₀ V Υ E₀ E₀

structure IsGroundEmbedding {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (H₀ : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ) : Prop where
  isHermitian : H₀.IsHermitian
  isLeast_spectrum : IsLeast (spectrum ℝ H₀) E₀
  isometry : Υᴴ * Υ = 1
  mul_eq_smul : H₀ * Υ = (E₀ : ℂ) • Υ
  exists_mulVec_eq : ∀ v : n → ℂ, H₀ *ᵥ v = (E₀ : ℂ) • v → ∃ w, Υ *ᵥ w = v

def groundReducedResolvent (H₀ : Matrix n n ℂ) (E₀ : ℝ) (_hH : H₀.IsHermitian)
    (_hE₀ : IsLeast (spectrum ℝ H₀) E₀) (E : ℝ) : Matrix n n ℂ :=
  reducedResolvent H₀ E₀ E

def groundGreenFunction (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (_h : IsGroundEmbedding H₀ Υ E₀) (E : ℝ) : Matrix m m ℂ :=
  greenFunction (H₀ + V) Υ E

def groundSelfEnergy (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (_h : IsGroundEmbedding H₀ Υ E₀) (E : ℝ) : Matrix m m ℂ :=
  selfEnergy H₀ V Υ E₀ E

def groundEffectiveHamiltonian (H₀ V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ)
    (_h : IsGroundEmbedding H₀ Υ E₀) : Matrix m m ℂ :=
  effectiveHamiltonian H₀ V Υ E₀

end Matrix

namespace HoneycombLattice

variable {L M : ℕ}

abbrev EffectiveSpin (L M : ℕ) : Type := ZMod L × ZMod M

def effectiveSublattice (L M : ℕ) : AddSubgroup (ZMod L × ZMod M) :=
  AddSubgroup.closure {(1, -1), (1, 1)}

/-- The two single-spin rotations of Eq. (38), unitary `2 × 2` matrices in the basis `↑`, `↓` of
one effective spin: `toricRotation 0` is `X = diag(1, -i)` and `toricRotation 1` is
`Y`, the matrix with the rows `(1 - i)/2 · (1, -i)` and `(1 - i)/2 · (1, i)`. Conjugation by
`X` is a quarter turn about the `z`-axis:
`X σ^y X† = σ^x`, `X σ^z X† = σ^z` and `X σ^x X† = -σ^y`. Conjugation by `Y` permutes the three
axes cyclically: `Y σ^x Y† = σ^y`, `Y σ^y Y† = σ^z` and `Y σ^z Y† = σ^x`.

The source asks only for suitably chosen rotations. Eq. (39) needs `X` to carry `σ^y` to `σ^x`
and to fix `σ^z`, and `Y` to carry `σ^y` to `σ^z` and `σ^z` to `σ^x`; any two unitaries that do
so lead to the same `U H_eff U†`.

Convention: `X = diag(1, -i)` and `Y` with the rows `(1 - i)/2 · (1, -i)` and `(1 - i)/2 · (1, i)`; the source fixes neither, and every pair of unitaries acting in the same way on `σ^y` and `σ^z` gives the same `U H_eff U†`. -/
def toricRotation : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -I], (1 / 2 : ℂ) • !![1 - I, -1 - I; 1 - I, 1 + I]]

/-- The region `Ω_z` of Eq. (28) on the `L × M` honeycomb torus: the vertices `(r, 0)` with `r ∉ Λ′`
and the vertices `(r, 1)` with `r ∈ Λ′`, where `Λ′ = effectiveSublattice L M`. For `L` and `M` even
it is made of every other zigzag chain of `x`- and `y`-links, so it contains exactly one end of
every `z`-link and, of every other link, both ends or neither. If `L` or `M` is odd, `Λ′` is the
whole lattice and `Ω_z` consists of the vertices `(r, 1)`. -/
def signFlipRegion (L M : ℕ) : Set (Vertex L M) := {v | v.1 ∈ effectiveSublattice L M ↔ v.2 = 1}

variable [NeZero L] [NeZero M]

/-- The doubling embedding `Υ : L_eff → L` of the effective spins, one for each `z`-link, into
the physical spins at the two ends of the `z`-links of the `L × M` honeycomb torus. In the
bases of spin configurations (`0` is `↑` and `1` is `↓`) it is the matrix with entry `1` at
`(σ, m)` when `σ` is the doubling of `m`, and `0` otherwise. For `Jz ≥ 0` the doubling of `m`
has the value `m r` at both ends of the `z`-link `r`, so `Υ` sends `|m⟩` to `|mm⟩` on each
link. For `Jz < 0` it has the value `m r` at the end in the first sublattice and the other value
at the end in the second one, the ground states of `H₀` then being those with opposite spins
on each `z`-link.

Convention: the source takes `Jz > 0`; here `Jz = 0`, where `H₀ = 0`, is counted with it (`|m⟩ ↦ |mm⟩`), and for `Jz < 0`, which the source says is treated in the same way, the spin at the second end of each `z`-link is flipped. -/
def effectiveSpinEmbedding (Jz : ℝ) :
    Matrix (Vertex L M → Fin 2) (EffectiveSpin L M → Fin 2) ℂ :=
  Matrix.of fun σ m => if σ = (fun v => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1) then 1 else 0

open Classical in
/-- The unitary `U = (∏_{horizontal links j} X_j) (∏_{vertical links k} Y_k)` of Eq. (38) on the
periodic `L × M` effective spin lattice, as a matrix in the basis of spin configurations: the
tensor product over the effective spins `r` of `X = toricRotation 0` for `r ∈ Λ′` and of
`Y = toricRotation 1` for `r ∉ Λ′`, where `Λ′ = effectiveSublattice L M` is spanned by
`m₁ = n₁ - n₂` and `m₂ = n₁ + n₂`.

The plaquette `p` of the effective spin lattice has the spins `p` and `p + (1, -1)` to its left
and right and the spins `p + (1, 0)` and `p - (0, 1)` above and below it. The spins in `Λ′` then
lie on the links of direction `m₁` of the new lattice, the horizontal ones, and the other spins
on the links of direction `m₂`.

The source works on the infinite lattice; on a torus the construction needs `L` and `M` even.
Then `Λ′` has index 2, `U Q_p U†` is the product of `σ^x` over the four spins around `p` for
`p ∈ Λ′` and the product of `σ^z` over them for `p ∉ Λ′`, and `U H_eff U†` is the toric code
Hamiltonian. If `L` or `M` is odd, `Λ′` is the whole lattice, `U` rotates every spin by `X`, and
`U Q_p U† = σ^x σ^x σ^z σ^z` is not a term of the toric code.

Convention: on the `L × M` torus; for `L` or `M` odd, where `Λ′` is everything and not of index 2, `U` is the product of `X` alone; for `L`, `M` even the spins in `Λ′` are the horizontal links and the plaquettes `p ∈ Λ′` the new vertices (the source's figure; the other choice exchanges `X` and `Y`). -/
def toricCodeRotation : Matrix (EffectiveSpin L M → Fin 2) (EffectiveSpin L M → Fin 2) ℂ :=
  Matrix.of fun σ τ => ∏ r, toricRotation (if r ∈ effectiveSublattice L M then 0 else 1) (σ r) (τ r)

open Classical in
/-- The unitary `R_z = ∏_{j ∈ Ω_z} σ^x_j` on the spins of the `L × M` honeycomb torus, which changes
the sign of the exchange constant `J_z`: for `L` and `M` even,
`R_z H(J_x, J_y, J_z) R_z† = H(J_x, J_y, -J_z)`, and in the Majorana representation `R_z` keeps
every link variable `u_jk` and takes `c_j` to `-c_j` for `j ∈ Ω_z`. It is the tensor product over
the vertices `j` of `σ^x` for `j ∈ Ω_z = signFlipRegion L M` and of the identity for the others.

Eq. (28) of the source prints `σ^z_j` for `σ^x_j`. The product of the `σ^z_j` over `Ω_z` does not
change the sign of `J_z`: it commutes with the `z`-link terms on every torus, and with the whole
Hamiltonian for `L` and `M` even. (It changes the signs of the same `c_j`, but those of the `u_jk`
on the `z`-links as well.)

The source works on the infinite lattice. If `L` or `M` is odd, conjugation by `R_z` changes the
signs of both `J_y` and `J_z`.

Convention: `σ^x_j` in place of the `σ^z_j` printed in Eq. (28), which leaves `J_z` as it is; `σ^y_j` would do as well. On the `L × M` torus; the sign of `J_z` alone is changed for `L` and `M` even. -/
def signFlipUnitary : Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ :=
  Matrix.of fun σ τ => ∏ j,
    (if j ∈ signFlipRegion L M then !![0, 1; 1, 0] else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (σ j) (τ j)

end HoneycombLattice

end
