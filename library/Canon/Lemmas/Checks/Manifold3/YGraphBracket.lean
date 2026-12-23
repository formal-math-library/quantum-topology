/-
The alternating sum of a family of disjoint Y-graphs in an integral homology sphere.
-/
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Manifold3.YBracketExists

/-!
# The alternating sum of a family of Y-graphs

For a family `G` of disjoint Y-graphs in an integral homology 3-sphere `M` the source writes
`[M, G]` for the alternating sum over the subfamilies, without choosing solid tori around the
framed links of the Y-graphs.  The relation `Manifold3.IsYBracket` has such solid tori as data.
Here we prove that they do not matter: a family of graph claspers has an alternating sum exactly
when its members are disjoint Y-graphs in an integral homology sphere, and then it has only one,
whatever solid tori are taken.

## Main results

* `Checks.YGraphBracket.exists_isYBracket_iff`: which families have an alternating sum.
* `Checks.YGraphBracket.isYBracket_unique`: the sum does not depend on the solid tori.
* `Checks.YGraphBracket.existsUnique_isYBracket`: the element `[M, G]`.
-/

open Manifold3

open scoped Manifold

namespace Checks.YGraphBracket

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}

/-- A family of graph claspers in a closed oriented 3-manifold `M` has an alternating sum exactly
when `M` is an integral homology sphere and the members are disjoint Y-graphs. -/
theorem exists_isYBracket_iff :
    (∃ κ x, IsYBracket R S κ x) ↔ IsIntegralHomologySphere (𝓡 3) M.carrier ∧
      (∀ i, (S i).IsYGraph) ∧ Pairwise fun i j => Disjoint (S i).carrier (S j).carrier := by
  refine ⟨?_, fun h => exists_isYBracket R h.1 h.2.1 h.2.2⟩
  rintro ⟨κ, x, U, W, hW, hS, hU, hT, -⟩
  refine ⟨?_, fun i => (hS i).1, fun i j hij => (hU hij).mono
    (hS i).2.carrier_subset_tube (hS j).2.carrier_subset_tube⟩
  have : IsEmpty (Σ i : ((∅ : Finset (Fin d)) : Type), Fin (S i).numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  obtain ⟨f, -⟩ := (Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hT ∅)
  exact Clasper.isIntegralHomologySphere_of_homeomorph f.symm.toHomeomorph (hW ∅)

variable {R}

/-- The alternating sum of a family of disjoint Y-graphs does not depend on the solid tori around
their framed links. -/
theorem isYBracket_unique {κ κ' : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x x' : HomologySphereClass →₀ R} (hx : IsYBracket R S κ x) (hx' : IsYBracket R S κ' x') :
    x = x' := by
  obtain ⟨U, W, hW, hS, hU, hT, rfl⟩ := hx
  obtain ⟨U', W', hW', hS', hU', hT', rfl⟩ := hx'
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : HomologySphereClass.mk (W s) (hW s) = HomologySphereClass.mk (W' s) (hW' s) :=
    Quot.sound (Clasper.GraphClasper.diffeomorphic_of_isTubeSurgery_family
      (G := fun i : s => S i) (U := fun i : s => U i) (U' := fun i : s => U' i)
      (κ := fun i : s => κ i) (κ' := fun i : s => κ' i) (fun i => (hS i).2) (fun i => (hS' i).2)
      (fun i j hij => hU fun h => hij (Subtype.ext h))
      (fun i j hij => hU' fun h => hij (Subtype.ext h)) (hT s) (hT' s))
  rw [h]

variable (R)

/-- **The element `[M, G]`.**  A family `G` of disjoint Y-graphs in an integral homology sphere
`M` has exactly one alternating sum, over all choices of solid tori around the framed links of
its members. -/
theorem existsUnique_isYBracket (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hY : ∀ i, (S i).IsYGraph)
    (hd : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier) :
    ∃! x : HomologySphereClass →₀ R, ∃ κ, IsYBracket R S κ x := by
  obtain ⟨κ, x, hx⟩ := exists_isYBracket R hM hY hd
  exact ⟨x, ⟨κ, hx⟩, fun y ⟨_, hy⟩ => isYBracket_unique hy hx⟩

end Checks.YGraphBracket
