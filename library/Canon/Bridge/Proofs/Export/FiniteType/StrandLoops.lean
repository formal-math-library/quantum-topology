import Canon.Braid.Stabilisation
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairCable

/-!
# An added strand and its loops in the two presentations

The isomorphism of the two braid groups carries a straight strand added on the right, the Artin
generators and the loops `A i (last)` of that strand to the older ones.

## Main results

* `Export.groupEquiv_inclSucc`, `Export.groupEquiv_A_last`, `Export.groupEquiv_lift_A_last`
-/

namespace Export

open Braid Canon.BraidGroup

variable {n : ℕ}

/-- The isomorphism commutes with adding a straight strand on the right. -/
theorem groupEquiv_inclSucc (β : Braid.BraidGroup n) :
    Bridge.Braid.groupEquiv (n + 1) (Braid.BraidGroup.inclSucc n β) =
      inclusion n.le_succ (Bridge.Braid.groupEquiv n β) :=
  DFunLike.congr_fun (Braid.BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp (Braid.BraidGroup.inclSucc n))
    (ψ := (inclusion n.le_succ).comp (Bridge.Braid.groupEquiv n).toMonoidHom) fun i => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Braid.BraidGroup.inclSucc,
        Braid.BraidGroup.lift_σ, Bridge.Braid.groupEquiv_σ, inclusion_σ]) β

/-- The generators numbered by natural numbers correspond. -/
theorem groupEquiv_gen (i : ℕ) :
    Bridge.Braid.groupEquiv n (Combing.gen n i) = natGen n i := by
  by_cases h : i < n - 1
  · rw [Combing.gen_of_lt h, Bridge.Braid.groupEquiv_σ, natGen_of_lt h]
  · rw [Combing.gen_of_not_lt h, map_one, natGen, dif_neg h]

/-- A descending product ending at the last generator is the braid that carries a position to
the last one. -/
theorem groupEquiv_descProd {j d : ℕ} (h : j + d = n) :
    Bridge.Braid.groupEquiv (n + 1) (Combing.descProd (Combing.gen (n + 1)) j d) =
      toLast n j := by
  induction d generalizing j with
  | zero => rw [Combing.descProd_zero, map_one, toLast_of_le n (by omega)]
  | succ d ih =>
    rw [Combing.descProd_succ', map_mul, ih (by omega), groupEquiv_gen,
      ← toLast_succ n (show j < n by omega)]

/-- The loops of the last strand correspond. -/
theorem groupEquiv_A_last (k : Fin n) :
    Bridge.Braid.groupEquiv (n + 1) (Braid.PureBraidGroup.A k.castSucc (Fin.last n)) =
      lastLoop n k := by
  have hk := k.isLt
  rw [Combing.A_eq_pureGen (s := k.castSucc) (t := Fin.last n) k.val (n - k.val - 1) rfl (by simp only [Fin.val_last]; omega),
    Combing.pureGen_eq, map_mul, map_mul, map_inv, map_mul, groupEquiv_descProd (by omega),
    groupEquiv_gen, lastLoop, pow_two]

/-- Products of loops of the last strand correspond. -/
theorem groupEquiv_lift_A_last (u : FreeGroup (Fin n)) :
    Bridge.Braid.groupEquiv (n + 1)
        (FreeGroup.lift (fun i : Fin n => Braid.PureBraidGroup.A i.castSucc (Fin.last n)) u) =
      FreeGroup.lift (lastLoop n) u :=
  DFunLike.congr_fun (g := FreeGroup.lift (lastLoop n))
    (f := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp (FreeGroup.lift
      fun i : Fin n => Braid.PureBraidGroup.A i.castSucc (Fin.last n)))
    (FreeGroup.ext_hom _ _ fun i => by simp [groupEquiv_A_last]) u

/-- The last generator of a braid group corresponds. -/
theorem groupEquiv_σ_natGen (i : Fin (n - 1)) :
    Bridge.Braid.groupEquiv n (Braid.BraidGroup.σ i) = natGen n i := by
  rw [Bridge.Braid.groupEquiv_σ, natGen_val]

end Export
