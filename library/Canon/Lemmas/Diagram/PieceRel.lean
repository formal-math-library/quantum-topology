/-
The pieces of a diagram code as the pieces of its map.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Perm.SwapCycles

/-!
# The pieces of a diagram code

Two darts of a diagram code lie in one piece of the map of its arcs and turns exactly when their
crossings are joined by a chain of arcs.

## Main result

* `Diagram.PD.rel_sup_iff`.
-/

namespace Diagram.PD

open Equiv

/-- Two darts lie in one piece of the map exactly when their crossings are joined by a chain of
arcs. -/
theorem rel_sup_iff (D : PD) (d d' : D.Dart) :
    (Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm) d d' ↔
      Relation.ReflTransGen D.Adj d.1 d'.1 := by
  set r := Perm.SameCycle.setoid D.rotPerm ⊔ Perm.SameCycle.setoid D.edgePerm
  have hσ : ∀ c i j, r (c, i) (c, j) := fun c i j =>
    (le_sup_left : Perm.SameCycle.setoid D.rotPerm ≤ r)
      ((D.sameCycle_rotPerm c i).symm.trans (D.sameCycle_rotPerm c j))
  constructor
  · refine fun h => (sup_le (c := D.pieceSetoid.comap Prod.fst) (fun x y hxy => ?_)
      fun x y hxy => ?_) h
    · exact Perm.SameCycle.rel_of_forall_rel_apply (D.pieceSetoid.comap Prod.fst).iseqv
        (fun x => D.pieceSetoid.refl _) hxy
    · exact Perm.SameCycle.rel_of_forall_rel_apply (D.pieceSetoid.comap Prod.fst).iseqv
        (fun x => Relation.ReflTransGen.single ⟨x.2, rfl⟩) hxy
  · intro h
    suffices ∀ c, Relation.ReflTransGen D.Adj d.1 c → ∀ i, r d (c, i) from this _ h d'.2
    intro c hc
    induction hc with
    | refl => exact hσ d.1 d.2
    | @tail b c _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      have he : r (b, i) (D.edge (b, i)) :=
        (le_sup_right : Perm.SameCycle.setoid D.edgePerm ≤ r) ⟨1, by rw [zpow_one]; rfl⟩
      exact fun j => r.trans (ih i) (r.trans he (hσ _ _ j))

end Diagram.PD
