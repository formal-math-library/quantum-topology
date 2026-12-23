/-
The standing hypothesis on a reductive group and a root of unity for quantum character varieties.
-/
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.LusztigRepBraiding
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The root of unity hypothesis of quantum character varieties

For a connected reductive group `G` and a root of unity `q` of order `ℓ`, the conditions on
`(G, q)` under which the small quantum group is factorisable, and the weights of the transparent
objects for the data `D` of a braiding of `Rep_q(G)`.

* `ChainFactorization.SatisfiesRootOfUnityAssumption G q`: the conditions on the group and on `q`.
* `ChainFactorization.mugerLattice D`: the weights of the transparent objects for the data `D`.
-/

open QuantumGroup

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- On the summand `P` of the weights, with the simple roots indexed by `S`, the datum is that of
a general linear group `GL_n`: in a basis `ε` of `P` the roots are `ε_p - ε_(p+1)` and the coroots
take the differences of adjacent coordinates. -/
def IsGLFactor (G : ReductiveDatum I Λ) (P : Submodule ℤ Λ) (S : Set I) : Prop :=
  ∃ (n : ℕ) (ε : Module.Basis (Fin n) ℤ P) (e : Fin (n - 1) ≃ S), ∀ p : Fin (n - 1),
    let p₀ : Fin n := ⟨p, by omega⟩
    let p₁ : Fin n := ⟨p + 1, by omega⟩
    G.root (e p) = (ε p₀ : Λ) - ε p₁ ∧
      ∀ a, G.coroot (e p) (ε a) = (if a = p₀ then 1 else 0) - if a = p₁ then 1 else 0

/-- On the summand `P` of the weights, with the simple roots indexed by `S`, the datum is that of
a simple group whose Cartan determinant is prime to `ℓ`: `S` is nonempty and connected in the
Dynkin diagram, and only `0` in `P` pairs to zero with all its coroots. -/
def IsSimpleFactor (G : ReductiveDatum I Λ) (ℓ : ℕ) (P : Submodule ℤ Λ) (S : Set I) : Prop :=
  S.Nonempty ∧
    (∀ A : Set I, A ⊆ S → A.Nonempty → A ≠ S → ∃ i ∈ A, ∃ j ∈ S \ A, G.cartan.cartan i j ≠ 0) ∧
    (∀ x ∈ P, (∀ i ∈ S, G.coroot i x = 0) → x = 0) ∧
    ∀ (T : Finset I) [DecidableEq I], ↑T = S →
      ℓ.Coprime ((G.cartan.cartan.submatrix ((↑) : T → I) ((↑) : T → I)).det).natAbs

/-- The datum is a product of factors of two kinds, general linear groups and simple groups whose
Cartan determinant is prime to `ℓ`: the weights are an internal direct sum of summands that carry
the roots and coroots of the factors. -/
def IsAllowedProduct (G : ReductiveDatum I Λ) (ℓ : ℕ) : Prop :=
  ∃ (m : ℕ) (c : I → Fin m) (P : Fin m → Submodule ℤ Λ), DirectSum.IsInternal P ∧
    (∀ i, G.root i ∈ P (c i)) ∧ (∀ i t, t ≠ c i → ∀ x ∈ P t, G.coroot i x = 0) ∧
    ∀ t, IsGLFactor G (P t) {i | c i = t} ∨ IsSimpleFactor G ℓ (P t) {i | c i = t}

/-- The pair `(G, q)` **satisfies the standing assumption at a root of unity**: the order `ℓ` of
`q` is odd, above `1` and prime to every symmetrizer `d_i`, hence not divisible by `3` if there is
a factor `G₂`, and `G` is a product of general linear groups and simple groups whose Cartan
determinant is prime to `ℓ`.

See more: ganev-jordan-safronov p.18
See more: ganev-jordan-safronov p.19
See more: ganev-jordan-safronov p.22
Convention: `G` is as in Assumption 3.1 as printed, since factorisability alone need not give the embedding (`ℓ` can meet the torsion of `π₁` of the derived group); the order is `ℓ > 1`, the range in which the source works at roots of unity (§3.3.2, p.22: `q^ℓ = 1` with `ℓ > 1` odd), so that the classical value `q = 1` is left out; for odd `ℓ` being prime to the normalised symmetrizers is the condition on `G₂`. -/
structure SatisfiesRootOfUnityAssumption (G : ReductiveDatum I Λ) (q : ℂˣ) : Prop where
  /-- The order of `q` is odd, above `1` and prime to the symmetrizers. -/
  isFrobeniusOrder : G.IsFrobeniusOrder q
  /-- The group is a product of factors of the two allowed kinds. -/
  isAllowedProduct : IsAllowedProduct G (orderOf q)

/-- The sublattice `X^M` of the weights of the transparent objects of `Rep_q(G)` for the data `D`:
the weights `x` with `2 d B(x, y)` divisible by the order of the root `v = q^(1/d)` for every weight
`y`.

See more: ganev-jordan-safronov p.18
Convention: the page takes a root `v` of `q` with `v ^ ℓ = 1`, whose order is the order `ℓ` of `q`; for other roots the order of `v` is the modulus. -/
def mugerLattice (D : RibbonDatum G ℂ q) : AddSubgroup Λ where
  carrier := {x | ∀ y, (orderOf D.qRoot : ℤ) ∣ 2 * D.form x y}
  add_mem' {x x'} hx hx' y := by
    rw [map_add, AddMonoidHom.add_apply, mul_add]
    exact dvd_add (hx y) (hx' y)
  zero_mem' y := by simp
  neg_mem' {x} hx y := by simpa using hx y

end ChainFactorization
