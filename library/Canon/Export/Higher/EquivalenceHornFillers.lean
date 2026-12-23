import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Fillers of outer horns with an invertible end edge

The horn-filling condition of Joyal on outer horns whose extreme edge is an equivalence, an
edge being an equivalence when its class is an isomorphism of the homotopy category.
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- A simplicial set `S` *fills special left horns* if for every `n ≥ 2` each map
`Λ[n, 0] ⟶ S` taking the edge `0 → 1` to an equivalence, that is to an edge whose class is an
isomorphism of the homotopy category, extends to `Δ[n]`.

See more: lurie-htt p.52
Convention: stated for any simplicial set, with Mathlib's homotopy category of its 2-truncation. -/
def HasLeftEquivalenceHornFillers (S : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ S),
    IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (f.app _
      (SSet.horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated) →
    ∃ g : Δ[n + 2] ⟶ S, Λ[n + 2, 0].ι ≫ g = f

/-- The *equivalence horn-filling condition* on a simplicial set `S`: it fills special left
horns, and dually, for every `n ≥ 2`, each map `Λ[n, n] ⟶ S` taking the edge `n - 1 → n` to an
equivalence extends to `Δ[n]`.

See more: lurie-htt p.52
Convention: the condition on inner horns is not part of it; it is imposed as `SSet.Quasicategory`. -/
def HasEquivalenceHornFillers (S : SSet.{u}) : Prop :=
  HasLeftEquivalenceHornFillers S ∧
    ∀ (n : ℕ) (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ S),
      IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (f.app _
        (SSet.horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)) (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated) →
      ∃ g : Δ[n + 2] ⟶ S, Λ[n + 2, Fin.last (n + 2)].ι ≫ g = f

end Export
