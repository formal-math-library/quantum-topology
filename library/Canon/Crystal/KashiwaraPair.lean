/-
The Kashiwara operators of a quantum group: on a module and on the negative part.
-/
import Canon.Crystal.KashiwaraModule
import Canon.Crystal.KashiwaraOperator

/-!
# The Kashiwara operators `ẽ_i`, `f̃_i`

Fix a Cartan datum and an index `i`.  The Kashiwara operators are defined in two places, by the
same rule: split an element along its `i`-strings, then move every term one step down its string
(`f̃_i`) or one step up (`ẽ_i`).

* On an integrable module `M` of the quantum group `U_q(𝔤)`, every weight vector is in exactly
  one way a finite sum `∑ n, F_i^(n) u_n` of weight vectors `u_n` killed by `E_i`, the weight
  `μ_n` of `u_n` satisfying `n ≤ ⟨h_i, μ_n⟩`.
* On the negative part `U⁻`, every element is in exactly one way a finite sum `∑ n, F_i^(n) u_n`
  with `e'_i (u_n) = 0`, for the twisted derivation `e'_i` of `U⁻`.

In both places `F_i^(n) = F_i ^ n / [n]_(q_i)!`, and

`f̃_i (∑ n, F_i^(n) u_n) = ∑ n, F_i^(n+1) u_n`,  `ẽ_i (∑ n, F_i^(n) u_n) = ∑ n ≥ 1, F_i^(n-1) u_n`.

## Main definition

* `QuantumGroup.kashiwaraOperators q R M i`: the operators `(ẽ_i, f̃_i)` of the module `M`
  together with the operators `(ẽ_i, f̃_i)` of the negative part.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (M : Type*) [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- The Kashiwara operators `ẽ_i`, `f̃_i` of a quantum group, in the two places where they act:
the first component is the pair `(ẽ_i, f̃_i)` of linear endomorphisms of a module `M` of
`U_q(𝔤)`, the second is the pair `(ẽ_i, f̃_i)` of linear endomorphisms of the negative part `U⁻`.
On an integrable module, a weight vector is the finite sum `∑ n, F_i^(n) u_n` along the
`i`-strings, with `E_i u_n = 0`; on `U⁻`, an element is the finite sum `∑ n, F_i^(n) u_n` with
`e'_i (u_n) = 0`.  In both cases `F_i^(n) = F_i ^ n / [n]_(q_i)!`, the operator `f̃_i` sends the
sum to `∑ n, F_i^(n+1) u_n`, and `ẽ_i` sends it to `∑ n, F_i^(n-1) u_n`, the term with `n = 0`
being left out.

See more: kamnitzer-tingley-crystal-commutor-r-matrix p.8
Convention: `.1` is the pair on a module, for any field `k` and unit `q` (source: `ℚ(q)`), both operators `0` if the string decomposition fails or if a quantum factorial of `q_i` vanishes, neither of which happens on an integrable module when `q` is not a root of unity; `.2` is the pair on `U⁻` over `ℚ(q)`, in Lusztig's form `f`, with `θ_i` for `F_i` and `e'_i = LusztigAlgebraB.der C i`. -/
noncomputable def kashiwaraOperators (i : I) :
    (Module.End k M × Module.End k M) ×
      (Module.End (RatFunc ℚ) (LusztigAlgebraB C) × Module.End (RatFunc ℚ) (LusztigAlgebraB C)) :=
  ((Uq.kashiwaraE q R M i, Uq.kashiwaraF q R M i),
    (LusztigAlgebraB.kashiwaraE C i, LusztigAlgebraB.kashiwaraF C i))

end QuantumGroup
