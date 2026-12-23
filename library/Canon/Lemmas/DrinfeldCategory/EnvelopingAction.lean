import Mathlib.Algebra.Lie.UniversalEnveloping
import Canon.Lemmas.DrinfeldCategory.FormalAction

/-!
# The action of `U(g)[[ℏ]]` on a topologically free module of `g`

A module of a Lie algebra `g` that is topologically free over `k[[ℏ]]` is in exactly one way a
module over the algebra `U(g)[[ℏ]]` in which the power series of scalars act as they do on the
`k[[ℏ]]`-module and the elements of `g` by their action.

## Main results

* `TopologicallyFreeLieModule.actionHom`: the action of `U(g)[[ℏ]]`.
* `TopologicallyFreeLieModule.actionHom_map`, `TopologicallyFreeLieModule.actionHom_C`: its
  values on series of scalars and on constant series.
* `TopologicallyFreeLieModule.existsUnique_actionHom`: it is the only such action.
-/

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action of the ring `U(g)[[ℏ]]` on `V[[ℏ]]`: a series `∑ uₙ ℏⁿ` acts as the sum of the
`ℏⁿ ρ(uₙ)`, where `ρ` is extended to the enveloping algebra. -/
noncomputable def actionHom (X : TopologicallyFreeLieModule k g) :
    PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Module.End (PowerSeries k) (FormalHom.Series X.V) :=
  (FormalHom.Series.endEquiv (k := k) (V := X.V)).toRingHom.comp
    (PowerSeries.extend (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom)

/-- A power series of scalars acts on `V[[ℏ]]` as it does in the `k[[ℏ]]`-module `V[[ℏ]]`. -/
theorem actionHom_map (X : TopologicallyFreeLieModule k g) (c : PowerSeries k) :
    X.actionHom (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series X.V)) c := by
  change FormalHom.Series.endEquiv (PowerSeries.extend
    (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom (PowerSeries.map _ c)) = _
  rw [PowerSeries.extend_map_algebraMap, FormalHom.Series.endEquiv_map_algebraMap]

/-- The constant series of an element `u` of the enveloping algebra acts on `V[[ℏ]]` by the
power series of endomorphisms of `V` that `ρ`, extended to the enveloping algebra, gives `u`. -/
theorem actionHom_C (X : TopologicallyFreeLieModule k g) (u : UniversalEnvelopingAlgebra k g) :
    X.actionHom (PowerSeries.C u) =
      FormalHom.Series.endEquiv (UniversalEnvelopingAlgebra.lift k X.ρ u) := by
  change FormalHom.Series.endEquiv (PowerSeries.extend
    (UniversalEnvelopingAlgebra.lift k X.ρ).toRingHom (PowerSeries.C u)) = _
  rw [PowerSeries.extend_C]
  rfl

/-- The constant series of `x` in `g` acts by the action of `x`. -/
theorem actionHom_C_ι_eq_toEnd (X : TopologicallyFreeLieModule k g) (x : g) :
    X.actionHom (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)) = X.toEnd x := by
  rw [actionHom_C, UniversalEnvelopingAlgebra.lift_ι_apply, ρ_apply,
    RingEquiv.apply_symm_apply]

/-- For a Lie algebra homomorphism `ρ` from `g` to the power series of endomorphisms of a free
module `V`, there is exactly one action of the ring `U(g)[[ℏ]]` on `V[[ℏ]]` in which power
series of scalars act as they do in `V[[ℏ]]` and every `x` in `g` acts by the series `ρ x`. -/
theorem existsUnique_actionHom (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V)) :
    ∃! A : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
        Module.End (PowerSeries k) (FormalHom.Series V),
      (∀ c : PowerSeries k,
        A (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
          algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series V)) c) ∧
        ∀ x : g, FormalHom.Series.endEquiv.symm
          (A (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))) = ρ x := by
  refine ⟨(ofFormalAction V ρ).actionHom, ⟨actionHom_map _, fun x => ?_⟩, fun A' h' => ?_⟩
  · exact ((congrArg FormalHom.Series.endEquiv.symm
      (actionHom_C_ι_eq_toEnd (ofFormalAction V ρ) x)).trans
        (RingEquiv.symm_apply_apply _ _) :)
  let θ : UniversalEnvelopingAlgebra k g →ₐ[k] PowerSeries (Module.End k V) :=
    { toRingHom := (FormalHom.Series.endEquiv (k := k) (V := V)).symm.toRingHom.comp
        (A'.comp PowerSeries.C)
      commutes' := fun c => by
        have e2 : algebraMap k (PowerSeries (Module.End k V)) c =
            PowerSeries.map (algebraMap k (Module.End k V)) (PowerSeries.C c) := by
          rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
        change FormalHom.Series.endEquiv.symm (A' (PowerSeries.C
          (algebraMap k (UniversalEnvelopingAlgebra k g) c))) = _
        rw [← PowerSeries.map_C, h'.1, RingEquiv.symm_apply_eq, e2,
          FormalHom.Series.endEquiv_map_algebraMap] }
  have hθ : θ = UniversalEnvelopingAlgebra.lift k ρ :=
    (UniversalEnvelopingAlgebra.lift_unique k ρ θ).1 (funext h'.2)
  have hX : ∀ B : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Module.End (PowerSeries k) (FormalHom.Series V),
      (∀ c : PowerSeries k,
        B (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
          algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series V)) c) →
      B PowerSeries.X = algebraMap (PowerSeries k)
        (Module.End (PowerSeries k) (FormalHom.Series V)) PowerSeries.X := fun B hB => by
    have h := hB PowerSeries.X
    rwa [PowerSeries.map_X] at h
  refine FormalHom.Series.ringHom_ext_of_C A' (ofFormalAction V ρ).actionHom (hX A' h'.1)
    (hX _ (actionHom_map (ofFormalAction V ρ))) fun u => ?_
  refine ((RingEquiv.apply_symm_apply FormalHom.Series.endEquiv _).symm.trans ?_).trans
    (actionHom_C (ofFormalAction V ρ) u).symm
  change FormalHom.Series.endEquiv (θ u) = _
  rw [hθ]
  exact (congrArg (fun r : g →ₗ⁅k⁆ PowerSeries (Module.End k V) =>
    FormalHom.Series.endEquiv (UniversalEnvelopingAlgebra.lift k r u))
      (ρ_ofFormalAction V ρ)).symm

/-- The module of `g` of an action of the ring `U(g)[[ℏ]]` on `V[[ℏ]]` in which power series of
scalars act as they do in `V[[ℏ]]`: an element `x` of `g` acts as its constant series does. -/
noncomputable def ofActionHom (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (A : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Module.End (PowerSeries k) (FormalHom.Series V))
    (hA : ∀ c : PowerSeries k,
      A (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
        algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series V)) c) :
    TopologicallyFreeLieModule k g where
  V := V
  toEnd := A.toAddMonoidHom.comp
    ((PowerSeries.C (R := UniversalEnvelopingAlgebra k g)).toAddMonoidHom.comp
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ _).toLinearMap.toAddMonoidHom)
  toEnd_smul c x := by
    change A (PowerSeries.C (UniversalEnvelopingAlgebra.ι k (c • x))) =
      (PowerSeries.C c : PowerSeries k) • A (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x))
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, ← PowerSeries.map_C, hA,
      Algebra.smul_def]
  toEnd_lie x y := by
    change A (PowerSeries.C (UniversalEnvelopingAlgebra.ι k ⁅x, y⁆)) = _
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_sub,
      map_mul, map_mul]
    rfl

/-- The action of `U(g)[[ℏ]]` of the module of an action of this ring is that action. -/
theorem actionHom_ofActionHom (V : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    (A : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Module.End (PowerSeries k) (FormalHom.Series V))
    (hA : ∀ c : PowerSeries k,
      A (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c) =
        algebraMap (PowerSeries k) (Module.End (PowerSeries k) (FormalHom.Series V)) c) :
    (ofActionHom V A hA).actionHom = A :=
  (existsUnique_actionHom (ofActionHom V A hA).V (ofActionHom V A hA).ρ).unique
    ⟨actionHom_map (ofActionHom V A hA), fun x =>
      congrArg FormalHom.Series.endEquiv.symm
        (actionHom_C_ι_eq_toEnd (ofActionHom V A hA) x)⟩
    ⟨hA, fun _ => rfl⟩

/-- A module of `g` is the module of its action of `U(g)[[ℏ]]`. -/
theorem ofActionHom_actionHom (X : TopologicallyFreeLieModule k g) :
    ofActionHom X.V X.actionHom X.actionHom_map = X := by
  have key : ∀ (f : g →+ Module.End (PowerSeries k) (FormalHom.Series X.V)) hf hf',
      f = X.toEnd →
        (TopologicallyFreeLieModule.mk X.V f hf hf' : TopologicallyFreeLieModule k g) = X := by
    rintro f hf hf' rfl
    rfl
  exact key _ _ _ (AddMonoidHom.ext X.actionHom_C_ι_eq_toEnd)

end TopologicallyFreeLieModule
