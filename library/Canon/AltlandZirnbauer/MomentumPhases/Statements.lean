import Canon.AltlandZirnbauer.MomentumPhases
import Canon.KTheory.RealK

/-!
# The periodic table
-/

noncomputable section

namespace AltlandZirnbauer

open KTheory

/-- The periodic table: the phases of class `s` in dimension `d` form the group `KR^{d-s}` of a
point for a real class and `K^{d-s}` of a point for a complex one, the degree read modulo `8` and
`2`; with the values of these groups.

Catalogue: qt-thm-w-periodic-table-free-fermion-phases-classified-by
First proved or stated (we believe): Schnyder, Ryu, Furusaki, Ludwig (2008), Classification of topological insulators and superconductors in three spatial dimensions [dimension at most three]; Kitaev (2009), Periodic table for topological insulators and superconductors [all dimensions]. -/
theorem periodic_table (d : ℕ) (L : CartanLabel) :
    (∀ s : ZMod 8, L.degree = Sum.inl s →
      Nonempty (MomentumPhases L d ≃+
        higherKR (s - (d : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _)) ∧
      ((s - (d : ZMod 8) = 0 ∨ s - (d : ZMod 8) = 4) → Nonempty (MomentumPhases L d ≃+ ℤ)) ∧
      ((s - (d : ZMod 8) = 1 ∨ s - (d : ZMod 8) = 2) →
        Nonempty (MomentumPhases L d ≃+ ZMod 2)) ∧
      ((s - (d : ZMod 8) = 3 ∨ s - (d : ZMod 8) = 5 ∨ s - (d : ZMod 8) = 6 ∨
        s - (d : ZMod 8) = 7) → Subsingleton (MomentumPhases L d))) ∧
    ∀ s : ZMod 2, L.degree = Sum.inr s →
      Nonempty (MomentumPhases L d ≃+ higherK (s - (d : ZMod 2)).val PUnit.{1} ∅) ∧
      (s - (d : ZMod 2) = 0 → Nonempty (MomentumPhases L d ≃+ ℤ)) ∧
      (s - (d : ZMod 2) = 1 → Subsingleton (MomentumPhases L d)) := sorry

end AltlandZirnbauer

end
