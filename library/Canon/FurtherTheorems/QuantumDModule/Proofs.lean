/-
Jordan's representations of the elliptic braid groups form functors on quantum D-modules: proof.
-/
import Canon.Lemmas.FurtherTheorems.QuantumDModule.Functor
import Canon.FurtherTheorems.QuantumDModule.Statements

/-!
# Functoriality of Jordan's representations of elliptic braid groups: proof

The functor is `FurtherTheorems.QuantumDModule.functor`, whose spaces are the invariants themselves.
-/

universe u v w

open TensorProduct CategoryTheory Hopf Hopf.RibbonCompletion EllipticBraid FurtherTheory
open scoped ModuleCat

namespace FurtherTheorems.QuantumDModule

/-- **Functoriality of the representations of the elliptic braid group.**

Route: as in the source, the group acts on the invariants by braidings of neighbouring factors and
by the canonical elements `A_V`, `B_V` of `D_U`. These commute with the adjoint action
(`DiffOp.commute_adjoint`), so they keep the invariants. The adjoint action takes `R₂₁ R` to
`ν² B A⁻¹ B⁻¹ A` (`DiffOp.adjoint_monodromy`), which gives the relation of the closed torus on the
invariants (`exists_closedTorus_action`). A map `f` of modules over `D_U` commutes with the elements
of `D_U`, so `id ⊗ f` carries invariants to invariants and commutes with the generators `T_i`,
`X_1`, `Y_1` (`FurtherTheorems.QuantumDModule.lTensor_apply`), which generate the group. -/
theorem exists_functor_invariants_proved {k : Type u} [Field k] {U : Type v} [Ring U]
    [HopfAlgebra k U] (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (n : ℕ) (V : Hopf.FDRep k U)
    (hV : 𝓡.category V) :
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
  ⟨functor hV n, fun _ => LinearEquiv.refl k _,
    fun M => ⟨_, (exists_isJordanAction hV (Algebra.lsmul k k M) n).choose_spec, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

end FurtherTheorems.QuantumDModule
