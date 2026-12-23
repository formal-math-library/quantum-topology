/-
Weight lattices of a Cartan datum.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Canon.QuantumGroup.CartanDatum

/-!
# Weight lattices of a Cartan datum

The lattice data over which crystals and the weights of the modules of a quantum group are
taken: a weight lattice with its simple roots, fundamental weights, simple coroots and bilinear
form.

## Main definitions

* `QuantumGroup.WeightLattice C P`: a weight lattice for the Cartan datum `C` on the free abelian
  group `P`.
* `QuantumGroup.WeightLattice.IsDominant`: dominant weights.
-/

namespace QuantumGroup

/-- A weight lattice for the Cartan datum `C`, on the abelian group `P`, which is free as a
`ℤ`-module: simple roots `root i` and fundamental weights `fundamental i` in `P`, simple coroots
`h_i` in `Hom (P, ℤ)`, written `coroot i`, and a bilinear form `form` on `P`, such that
`(α_i, α_i) = 2 d i`, a positive even integer, `⟨h_i, λ⟩ = 2 (α_i, λ) / (α_i, α_i)` for all
weights `λ`, and `⟨h_j, Λ_i⟩ = δ_ij`.  The matrix `⟨h_i, α_j⟩` is the Cartan matrix of `C`; it
follows that `(α_i, α_j) ≤ 0` for `i ≠ j`.

See more: cautis-lauda-implicit-structure p.5
See more: lauda-vazirani-crystals p.6
Convention: the form has rational values, as it must on the weight lattice `ℤ` of `𝔰𝔩₂` with `(α, α) = 2`; the Cartan matrix `⟨h_i, α_j⟩` and the numbers `(α_i, α_i) / 2` are prescribed by the Cartan datum `C`. -/
structure WeightLattice {I : Type*} (C : CartanDatum I) (P : Type*) [AddCommGroup P] where
  /-- The weight lattice `P` is a free `ℤ`-module. -/
  free : Module.Free ℤ P
  /-- The simple roots `α_i`. -/
  root : I → P
  /-- The fundamental weights `Λ_i`. -/
  fundamental : I → P
  /-- The simple coroots `h_i`, as the pairings `⟨h_i, ·⟩`. -/
  coroot : I → P →+ ℤ
  /-- The bilinear form `(·, ·)`. -/
  form : P →+ P →+ ℚ
  /-- `(α_i, α_i) = 2 d i`. -/
  form_root_self : ∀ i, form (root i) (root i) = 2 * (C.d i : ℚ)
  /-- `⟨h_i, λ⟩ = 2 (α_i, λ) / (α_i, α_i)`. -/
  coroot_eq : ∀ i lam, (coroot i lam : ℚ) = 2 * form (root i) lam / form (root i) (root i)
  /-- `⟨h_i, α_j⟩ = a i j`. -/
  coroot_root : ∀ i j, coroot i (root j) = C.cartan i j
  /-- `⟨h_i, Λ_i⟩ = 1`. -/
  coroot_fundamental_self : ∀ i, coroot i (fundamental i) = 1
  /-- `⟨h_j, Λ_i⟩ = 0` for `j ≠ i`. -/
  coroot_fundamental_of_ne : ∀ i j, j ≠ i → coroot j (fundamental i) = 0

namespace WeightLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]

/-- A weight `lam` is dominant when its pairings `⟨h_i, lam⟩` with all simple coroots are
nonnegative.

See more: berenstein-zelevinsky-quantum-cluster p.32
See more: kashiwara-saito-geometric-crystal p.3
Convention: `P_+ = {lam : ⟨h_i, lam⟩ ≥ 0 for all i}`, for every weight lattice. For finite `I` these are the combinations of the fundamental weights with coefficients in `ℕ` plus the weights killed by all simple coroots: combinations alone exactly when the simple coroots separate the points of `P`. -/
def IsDominant (W : WeightLattice C P) (lam : P) : Prop :=
  ∀ i, 0 ≤ W.coroot i lam

end WeightLattice

end QuantumGroup
