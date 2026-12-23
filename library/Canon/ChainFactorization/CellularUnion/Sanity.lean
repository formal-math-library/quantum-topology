/-
Tests for the disjoint union of chains of cells.
-/
import Canon.ChainFactorization.CellularUnion
import Canon.ChainFactorization.CellularChains.Sanity

/-!
# Tests for the union of chains

The union of a cap and a pairing is the disc and the pairing side by side, the slots of the first
factor even and those of the second odd, of the sum of the degrees; the union of two empty
surfaces is not zero, and a factor that is no surface makes it zero.
-/

noncomputable section

namespace ChainFactorization.CellularUnionTests

open CellList CellularChainsTests

/-- A union has the sum of the degrees. -/
theorem unionChains_mem_degree {K : Type} [CommRing K] {d : ℤ}
    {α β α' β' : OpenClosedBoundary Bool} (l : CellList α β) (r : CellList α' β') :
    unionChains K d α β α' β' (chainClass K d l) (chainClass K d r) ∈
      chainsOfDegree K d (α.union α') (β.union β') (l.degree d + r.degree d) := by
  rw [unionChains_chainClass, ← degree_disjointUnion]
  exact chainClass_mem _

/-- The cap and the pairing side by side. -/
theorem unionChains_cap_pairing (K : Type) [CommRing K] (d : ℤ) :
    unionChains K d circle nothing pair nothing (chainClass K d cap) (chainClass K d pairing) =
      chainClass K d ([.disc [(0, none)], .closedIn ⟨0, Nat.one_pos⟩ 0,
          .disc [(1, some true), (3, some true)], .openIn ⟨0, Nat.two_pos⟩ 1,
          .openIn ⟨1, Nat.one_lt_two⟩ 3] :
        CellList (circle.union pair) (nothing.union nothing)) :=
  (unionChains_chainClass cap pairing).trans rfl

/-- The chain of the empty surface on any copy of the empty boundary is not zero. -/
theorem chainClass_nil_ne_zero (d : ℤ) {β : OpenClosedBoundary Bool} (h : β = nothing) :
    chainClass ℚ d ([] : CellList β β) ≠ 0 := by
  subst h
  exact chainClass_empty_ne_zero d

/-- The union of two empty surfaces is the empty surface, which is not zero. -/
theorem unionChains_empty_ne_zero (d : ℤ) :
    unionChains ℚ d nothing nothing nothing nothing (chainClass ℚ d [])
      (chainClass ℚ d []) ≠ 0 := by
  rw [unionChains_chainClass]
  refine chainClass_nil_ne_zero d ?_
  exact congrArg₂ (fun s t => (⟨0, 0, s, t⟩ : OpenClosedBoundary Bool))
    (funext fun i => i.elim0) (funext fun i => i.elim0)

/-- With a list that is no surface the union is zero, though the other factor is not. -/
theorem unionChains_bareSlot (d : ℤ) :
    unionChains ℚ d nothing nothing nothing nothing (chainClass ℚ d [])
      (chainClass ℚ d [.disc [(0, some true)]]) = 0 := by
  rw [chainClass_bareSlot, map_zero]

end ChainFactorization.CellularUnionTests

end
