/-
The parameters of a quantum symmetric pair with the parity condition on a row of the Cartan matrix.
-/
import Canon.QuantumGroup.SymmetricPair

/-!
# Kolb's parameter sets of a quantum symmetric pair

The subalgebra of a quantum symmetric pair depends on parameters `c` and `s`. Kolb restricts them to
two sets `C` and `S`, and prints the parity condition in `S` on a row of the Cartan matrix. Balagović
and Kolb print it on the column, which is `QuantumGroup.CartanDatum.IsAdmissibleParameters`.

## Main definition

* `FurtherTheorems.SymmetricPair.IsRowAdmissible`: the parameters lie in `C` and `S` as Kolb prints them.
-/

namespace FurtherTheorems.SymmetricPair

open QuantumGroup

/-- The parameters `c` and `s` of a quantum symmetric pair, families indexed by the indices outside
`X`, lie in Kolb's sets `C` and `S`: every `c_i` is nonzero, `c_i = c_(τ i)` whenever `τ i ≠ i` and
`(α_i, Θ α_i) = 0`, and `s_i ≠ 0` only if `i` lies in
`I_ns = {i ∉ X : τ i = i and a i l = 0 for all l in X}` and `a i j` is even for every `j` in `I_ns`
other than `i`. This says exactly that `c` lies in the set `C` and `s` in the set `S` which the page
prints (`FurtherTheorems.SymmetricPair.isRowAdmissible_iff_mem`).

See more: kolb-quantum-symmetric-kac p.22
Convention: `c` lies in `C` if it is admissible with `s = 0`; as `a i j ≤ 0` for `i ≠ j`, `a i j ∈ -2 ℕ` says that it is even; the parity condition is on the row of `i`, as this page prints it; `IsAdmissibleParameters` has the column, with Balagović and Kolb; the coefficients lie in any field. -/
def IsRowAdmissible {I k : Type*} [Field k] (C : CartanDatum I) (X : Set I) (τ : Equiv.Perm I)
    (c s : {i // i ∉ X} → k) : Prop :=
  C.IsAdmissibleParameters X τ c 0 ∧
    ∀ i : {i // i ∉ X}, s i ≠ 0 → (τ i = i ∧ ∀ l ∈ X, C.cartan i l = 0) ∧
      ∀ j : {i // i ∉ X}, τ j = j → (∀ l ∈ X, C.cartan j l = 0) → j ≠ i → Even (C.cartan i j)

end FurtherTheorems.SymmetricPair
