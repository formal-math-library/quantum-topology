/-
The operators `t_ij` on the tensor powers of a representation of a Lie algebra.
-/
import Canon.KZ.Monodromy
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Factors
import Canon.Lie.LegPair

/-!
# The operators `t_ij` on the tensor powers of a representation

For a representation `V` of a Lie algebra `g` the tensor power `U(g)^{⊗ n}` of the enveloping
algebra acts on `V^{⊗ n}` factor by factor.  Leg notation in `U(g)^{⊗ n}` gives the operators of
the Knizhnik–Zamolodchikov equations: `t_ij` acts by `t` in the copies `i` and `j` of `V`.  The
diagonal copy of `g` acts by the tensor product of representations, and the invariants of
`U(g)^{⊗ n}` act by homomorphisms of representations.

## Main definitions

* `Checks.TensorPowerAction.act`: the action of `U(g)^{⊗ n}` on `V^{⊗ n}`.

## Main results

* `Checks.TensorPowerAction.act_tprod`: pure tensors act factor by factor.
* `Checks.TensorPowerAction.act_legPair_tprod`: `(a ⊗ b)_ij` on a pure tensor.
* `Checks.TensorPowerAction.act_legPair`: the operators of the equations.
* `Checks.TensorPowerAction.act_diag_tprod`: the tensor product of representations.
* `Checks.TensorPowerAction.commute_act_of_mem_invariants`: invariants act by homomorphisms.
-/

open Function FurtherNotions.AbelianQKZ UniversalEnvelopingAlgebra
open scoped TensorProduct

noncomputable section

namespace Checks.TensorPowerAction

attribute [local instance] LieRing.ofAssociativeRing

universe u v w

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]
  (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V] (n : ℕ)

/-- The action of `U(g)^{⊗ n}` on `V^{⊗ n}`, the factor `i` acting on the copy `i` of `V`. -/
def act : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] Module.End k (⨂[k]^n V) :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.mapMultilinear k (fun _ : Fin n => V) fun _ => V).compLinearMap
      fun _ => (lift k (LieModule.toEnd k g V)).toLinearMap)
    ((congrArg PiTensorProduct.map (funext fun _ => map_one (lift k (LieModule.toEnd k g V)))).trans
      PiTensorProduct.map_one)
    fun x y =>
      (congrArg PiTensorProduct.map
        (funext fun a => map_mul (lift k (LieModule.toEnd k g V)) (x a) (y a))).trans
      (PiTensorProduct.map_mul _ _)

variable {k g n}

/-- A pure tensor of `U(g)^{⊗ n}` acts on a pure tensor of `V^{⊗ n}` factor by factor. -/
theorem act_tprod (u : Fin n → UniversalEnvelopingAlgebra k g) (v : Fin n → V) :
    act k g V n (PiTensorProduct.tprod k u) (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k fun i => lift k (LieModule.toEnd k g V) (u i) (v i) := by
  simp [act, PiTensorProduct.mapMultilinear]

/-- An element `x` of the Lie algebra in the factor `i` acts by `x` on the copy `i` of `V`. -/
theorem act_legι (i : Fin n) (x : g) :
    act k g V n (legι k g n i x) = slot (V := fun _ => V) i (LieModule.toEnd k g V x) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change act k g V n (legι k g n i x) (PiTensorProduct.tprod k v) =
    slot (V := fun _ => V) i (LieModule.toEnd k g V x) (PiTensorProduct.tprod k v)
  rw [legι_apply, PiTensorProduct.singleAlgHom_apply, act_tprod, slot_tprod]
  refine congrArg _ (funext fun b => ?_)
  obtain rfl | h := eq_or_ne b i <;> simp [*]

/-- For `i ≠ j` the element `(a ⊗ b)_ij` acts by `a` in the copy `i` and by `b` in the copy `j`. -/
theorem act_legPair_tprod {i j : Fin n} (hij : i ≠ j) (a b : g) (v : Fin n → V) :
    act k g V n (legPair k g n i j (a ⊗ₜ b)) (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (update (update v i ⁅a, v i⁆) j ⁅b, v j⁆) := by
  change act k g V n (legι k g n i a * legι k g n j b) _ = _
  rw [map_mul, act_legι, act_legι, Module.End.mul_apply, slot_tprod, slot_tprod,
    update_of_ne hij, update_comm hij]
  rfl

/-- **Leg notation is that of the Knizhnik–Zamolodchikov equations.** -/
theorem act_legPair {g : Type v} [LieRing g] [LieAlgebra ℂ g] (V : Type w) [AddCommGroup V]
    [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] (i j : Fin n) (t : g ⊗[ℂ] g) :
    act ℂ g V n (legPair ℂ g n i j t) = KZ.leg V t i j := by
  induction t with
  | zero => simp [KZ.leg]
  | add s t hs ht => rw [map_add, map_add, hs, ht, KZ.leg, KZ.leg, KZ.leg, map_add]
  | tmul a b =>
    change act ℂ g V n (legι ℂ g n i a * legι ℂ g n j b) = _
    rw [map_mul, act_legι, act_legι]
    rfl

/-- The diagonal copy of `g` acts by the tensor product of representations. -/
theorem act_diag_tprod (x : g) (v : Fin n → V) :
    act k g V n (diag k g n x) (PiTensorProduct.tprod k v) =
      ∑ i, PiTensorProduct.tprod k (update v i ⁅x, v i⁆) := by
  rw [diag, legSum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_legι, slot_tprod]
  rfl

/-- The invariants of `U(g)^{⊗ n}` act by homomorphisms of representations. -/
theorem commute_act_of_mem_invariants {a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g}
    (ha : a ∈ invariants k g n) (x : g) :
    Commute (act k g V n (diag k g n x)) (act k g V n a) :=
  (show Commute _ _ from (Subalgebra.mem_centralizer_iff _).1 ha _ ⟨x, rfl⟩).map (act k g V n)

end Checks.TensorPowerAction

end
