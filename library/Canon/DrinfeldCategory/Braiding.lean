import Canon.DrinfeldCategory.Tensor
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.PowerSeries.Extend

/-!
# The braiding of an invariant tensor on topologically free modules

Series in `ℏ` with coefficients in the tensor square of `U(g)` act on tensor products of two
topologically free modules of a Lie algebra `g`.  A `g`-invariant tensor `t` in `g ⊗ g` then
gives a morphism `V ⊗ W → W ⊗ V`: the action of `exp(ℏ t / 2)` followed by the exchange of the
two factors.

## Main definitions

* `TopologicallyFreeLieModule.actSeries₂`: the action of `U(g)^{⊗ 2}[[ℏ]]` on `(V ⊗ W)[[ℏ]]`.
* `TopologicallyFreeLieModule.braidHom`: the exchange of factors composed with the action of
  `exp(ℏ t / 2)`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action of `U(g)^{⊗ 2}[[ℏ]]` on `(V ⊗ W)[[ℏ]]`. -/
noncomputable def actSeries₂ (X Y : TopologicallyFreeLieModule k g) :
    PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (Module.End k (X.V ⊗[k] Y.V)) :=
  PowerSeries.extend (act₂ X Y).toRingHom

/-- A series with invariant coefficients acts on a tensor product of two modules by a series
commuting with the action of `g`. -/
theorem actSeries₂_commute (X Y : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΨ : ∀ n, PowerSeries.coeff n Ψ ∈ UniversalEnvelopingAlgebra.invariants k g 2) (x : g) :
    Commute (actSeries₂ X Y Ψ) ((tensorObj X Y).ρ x) := by
  rw [LieHom.congr_fun (tensorObj_ρ X Y) x]
  refine PowerSeries.extend_commute (act₂ X Y).toRingHom
    (d := UniversalEnvelopingAlgebra.diag k g 2 x) fun n => ?_
  have h := hΨ n
  rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff] at h
  exact h _ ⟨x, rfl⟩

open Classical in
/-- The tensor used for the braiding of `t`: the tensor `t` itself when it is `g`-invariant,
and `0` otherwise. -/
noncomputable def braidTensor (t : g ⊗[k] g) : g ⊗[k] g :=
  if ∀ x : g, ⁅x, t⁆ = 0 then t else 0

theorem lie_braidTensor (t : g ⊗[k] g) (x : g) : ⁅x, braidTensor t⁆ = 0 := by
  unfold braidTensor
  split_ifs with h
  · exact h x
  · exact lie_zero x

theorem isEquivariant_braid [Algebra ℚ k] (t : g ⊗[k] g) (X Y : TopologicallyFreeLieModule k g) :
    IsEquivariant (tensorObj X Y) (tensorObj Y X)
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries
          (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t))))) := fun x => by
  have h₁ : FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries ((tensorObj X Y).ρ x)) =
      FormalHom.comp (FormalHom.ofSeries ((tensorObj Y X).ρ x))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) := by
    rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
    exact FormalHom.comm_intertwines (X.ρ x) (Y.ρ x)
  exact FormalHom.comp_ofSeries_intertwines h₁ (actSeries₂_commute X Y
    (UniversalEnvelopingAlgebra.coeff_expHalf_mem_invariants k g (lie_braidTensor t)) x).eq

variable (k g) in
/-- The braiding morphism `V ⊗ W → W ⊗ V` attached to a tensor `t` in `g ⊗ g`: the action of
`exp(ℏ t / 2)` on `(V ⊗ W)[[ℏ]]`, the two tensor factors of `U(g)^{⊗ 2}` acting on `V` and `W`,
followed by the exchange of the two factors.

Convention: the braiding of the source is read as the exchange of the two factors composed with the action of exp(ℏ t / 2) on V ⊗ W, the first factor of t acting on V and the second on W; when t is not g-invariant it is replaced by 0, so that the morphism is then the exchange of the two factors.

See more: egno-tensor-categories p.285 -/
noncomputable def braidHom [Algebra ℚ k] (t : g ⊗[k] g) (X Y : TopologicallyFreeLieModule k g) :
    tensorObj X Y ⟶ tensorObj Y X :=
  ⟨FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries
        (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)))),
    isEquivariant_braid t X Y⟩

end TopologicallyFreeLieModule
