/-
Jordan's action of the elliptic braid group on the invariants of a quantum D-module.
-/
import Canon.QuantumGroup.QuantumDModule.AdjointAction
import Canon.QuantumGroup.QuantumDModule.Operators
import Canon.Topology.EllipticBraid.Presentation

/-!
# Jordan's action of the elliptic braid group

For a ribbon Hopf algebra `U`, a finite-dimensional module `V` and a module `M` over the algebra
`D_U` of quantum differential operators, Jordan's operators `X_i`, `Y_i`, `T_i` make the elliptic
braid group act on the invariants `(V^{⊗n} ⊗ M)^{inv}`.

## Main definitions

* `FurtherTheory.IsJordanAction`: an action of the elliptic braid group on these invariants is
  Jordan's.
-/

universe u v w

open TensorProduct Hopf Hopf.RibbonCompletion EllipticBraid

namespace FurtherTheory

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- **Jordan's representation of the elliptic braid group.** Let `M` be a module over `D_U`, on
which the locally finite part `U'` of `U` acts by the adjoint action. An action of the elliptic
braid group on the invariants `(V^{⊗n} ⊗ M)^{inv}` is Jordan's if its generators act by his
operators. Number the factors `V` from the side of `M`, starting at `1`. Then

* `T_i` is the braiding `σ_{V,V}` of the factors `i + 1` and `i`;
* `X_1` is the action of the canonical element `A_V` on the factor `1` and `M`;
* `Y_1` is the action of `R₂₁ R` on the factor `1` and `M`, where `U` acts on `M` as a part of
  `D_U`: the double braiding of `V` and `M`.

The relations of the group give the others, `X_{i+1} = T_i X_i T_i` and `Y_{i+1} = T_i Y_i T_i`.

See more: jordan-quantum-d-modules p.12
See more: jordan-quantum-d-modules p.11
Convention: the number of strands is `n + 1 ≥ 1` and the indices of the generators start at 0; the library numbers the factors of `V^{⊗(n+1)}` from the left, so the factor next to `M` is its last one. -/
structure IsJordanAction (𝓡 : RibbonCompletion k U) [𝓡.LOperators] {V : Hopf.FDRep k U}
    (hV : 𝓡.category V) {M : Type w} [AddCommGroup M] [Module k M]
    (α : 𝓡.DiffOp →ₐ[k] Module.End k M) {n : ℕ}
    (ρ : TorusBraidGroup (n + 1) →*
      (momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1)) ≃ₗ[k]
        momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1)))) : Prop where
  /-- `T_{i+1}` braids the factors `i + 2` and `i + 1`. -/
  T_apply : ∀ (i : Fin (n + 1 - 1)) z,
    (ρ (TorusBraidGroup.T i) z : (tensorPower V (n + 1)).V ⊗[k] M) =
      𝓡.braidOperator M V hV (n + 1) (n - 1 - i) z
  /-- `X_1` acts by `A_V`. -/
  X_apply : ∀ z, (ρ (TorusBraidGroup.X 0) z : (tensorPower V (n + 1)).V ⊗[k] M) =
    lastFactorOperator α V n (DiffOp.matA 𝓡 V hV) z
  /-- `Y_1` acts by `R₂₁ R`. -/
  Y_apply : ∀ z, (ρ (TorusBraidGroup.Y 0) z : (tensorPower V (n + 1)).V ⊗[k] M) =
    lastFactorOperator α V n (DiffOp.matB 𝓡 V hV) z

end FurtherTheory
