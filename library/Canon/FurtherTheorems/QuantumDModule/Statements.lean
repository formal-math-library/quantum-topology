/-
Jordan's representations of the elliptic braid groups form functors on quantum D-modules.
-/
import Canon.FurtherTheory.QuantumDModule.JordanAction
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Functoriality of Jordan's representations of elliptic braid groups

For a ribbon Hopf algebra `U`, a finite-dimensional module `V` and a number of strands, the
invariants `(V^{⊗n} ⊗ M)^{inv}` of a module `M` over Jordan's algebra `D_U` carry an action of the
elliptic braid group.  The statement is that this is a functor of `M`.
-/

universe u v w

open TensorProduct CategoryTheory Hopf Hopf.RibbonCompletion EllipticBraid FurtherTheory
open scoped ModuleCat

namespace FurtherTheorems.QuantumDModule

/-- **Functoriality of the representations of the elliptic braid group.** Let `U` be a ribbon Hopf
algebra over a field `k` with L-operators, `V` a module of its class and `n + 1` a number of
strands. There is a functor `F` from the category of modules over Jordan's algebra `D_U` to the
category of representations of the elliptic braid group on `n + 1` strands such that:

* for a module `M` the space of `F M` is `W(M) = (V^{⊗(n+1)} ⊗ M)^{inv}`, the invariants of the
  locally finite part `U'` of `U`, which acts on `M` by the adjoint action. The group acts on it by
  Jordan's action: `T_i` braids two neighbouring factors `V`, and the generators `X`, `Y` of the
  factor next to `M` act on this factor and `M` by the canonical elements `A_V` and `B_V` of `D_U`;
* for a map `f : M → M'` of `D_U`-modules, `F f` is the restriction of `id ⊗ f` to the invariants:
  `id ⊗ f` takes `W(M)` to `W(M')`, and it commutes with the two actions since `F f` is a map of
  representations.

Catalogue: qt-thm-w-part-jordan-quantum-d-modules-daha-1
Convention: the factors `V` are numbered from the side of `M`, as in the source (p. 12), so the factor next to `M` has the generators `X_1`, `Y_1`. The space of `F M` is identified with `W(M)` by `e M`. -/
theorem exists_functor_invariants {k : Type u} [Field k] {U : Type v} [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (n : ℕ) (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    let P := tensorPower V (n + 1)
    let W := fun M : ModuleCat.{w} 𝓡.DiffOp =>
      momentInvariants ((Algebra.lsmul k k M).comp (DiffOp.adjoint 𝓡)) P
    ∃ (F : ModuleCat.{w} 𝓡.DiffOp ⥤ Rep.{max u w} k (TorusBraidGroup (n + 1)))
      (e : ∀ M, F.obj M ≃ₗ[k] W M),
      (∀ M, ∃ ρ : TorusBraidGroup (n + 1) →* (W M ≃ₗ[k] W M),
        IsJordanAction 𝓡 hV (Algebra.lsmul k k M) ρ ∧
          ∀ g z, e M ((F.obj M).ρ g z) = ρ g (e M z)) ∧
      ∀ {M M' : ModuleCat.{w} 𝓡.DiffOp} (f : M ⟶ M') (z : F.obj M),
        (e M' (F.map f z) : P.V ⊗[k] M') =
          (f.hom.restrictScalars k).lTensor P.V (e M z : P.V ⊗[k] M) :=
  sorry

end FurtherTheorems.QuantumDModule
