/-
Proof: manifolds that are Y_n-equivalent are not separated by finite type invariants of degree
less than n.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthYSurgery
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.StarSubset
import Canon.Bridge.Proofs.Clasper.YSplitInvariant
import Canon.Clasper.YFiltration.Statements

/-!
# `Y_n`-equivalence and finite type invariants

`Clasper.yEquivalent_invariant_eq_proved` proves `Clasper.yEquivalent_invariant_eq`.
-/

universe u

/-- `Y_n`-equivalent closed oriented 3-manifolds are `Y_1`-equivalent and have the same invariants
of degree less than `n`.

Route: the published text calls the claim clear from the definition: one connected clasper with `n`
nodes gives a generator of the `n`-th term of the filtration, and the terms decrease. Departures:
the descent of the terms is not used; a connected clasper with `n` nodes is split into `n` disjoint
simple `Y`-claspers (`Clasper.exists_nodeSplit`) all of whose proper subfamilies give back the
manifold, so that the difference is in the term of every index `m ≤ n` at once
(`Clasper.sub_mem_yFiltration_of_nodeSplit`). The split is carried out for claspers in box charts;
surgeries move between these and star charts by `Clasper.ForthModel.isYSurgery` and
`Clasper.StarModel.exists_starClasper_subset`, while the published text has one picture only. -/
theorem Clasper.yEquivalent_invariant_eq_proved {A : Type u} [AddCommGroup A] (n : ℕ) (hn : 1 ≤ n)
    (M M' : BordismB.ClosedOrientedManifold 3) (h : Clasper.YEquivalent n M M') :
    ∃ h₁ : Clasper.YEquivalent 1 M M',
      ∀ (d : ℕ) (v : FreeAbelianGroup (Clasper.YClass M) →+ A), d < n →
        Clasper.IsYInvariantOfDegree M d v →
        v (FreeAbelianGroup.of (Clasper.YClass.mk M M (Relation.EqvGen.refl M))) =
          v (FreeAbelianGroup.of (Clasper.YClass.mk M M' h₁)) :=
  let ⟨_, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  Clasper.yEquivalent_invariant_eq_of_models
    (fun _ _ _ hs => Clasper.ModelBridge.forthModel.isYSurgery hs)
    (Clasper.StarModel.exists_starClasper_subset hψ) n hn M M' h
