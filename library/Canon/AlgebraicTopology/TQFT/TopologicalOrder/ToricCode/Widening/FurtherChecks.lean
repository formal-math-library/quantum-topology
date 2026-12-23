import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode

noncomputable section

namespace ToricCodeFurtherChecks

/-- On the periodic square lattice `ℤ/L × ℤ/M` with `L ≠ 1` and `M ≠ 1` (`ℤ/0 = ℤ` included), the
boundary cycle of every plaquette `p` consists of four distinct edges: the multiset
`SquareLattice.plaquetteBoundary p` has no duplicate.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, 'Overview of the
subject', eq. (1), p. 5.
Catalogue: qt-con-z2-gauge-field-and-plaquette-variable-on-the-square-lattice. -/
theorem plaquetteBoundary_nodup :
    ∀ L M : ℕ, L ≠ 1 → M ≠ 1 → ∀ p : ZMod L × ZMod M,
      (SquareLattice.plaquetteBoundary p).Nodup := by
  intro L M hL hM p
  have := ZMod.nontrivial_iff.2 hL
  have := ZMod.nontrivial_iff.2 hM
  have h1 : ((1, 0) : ZMod L × ZMod M) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h2 : ((0, 1) : ZMod L × ZMod M) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have h1' : p + (1, 0) ≠ p := fun h => h1 (add_eq_left.mp h)
  have h2' : p ≠ p + (0, 1) := fun h => h2 (left_eq_add.mp h)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [SquareLattice.plaquetteBoundary, Multiset.insert_eq_cons, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_singleton, Multiset.nodup_singleton, Prod.mk.injEq, not_or,
    and_true]
  exact ⟨⟨fun h => h01 h.2, h2', fun h => h01 h.2⟩, ⟨fun h => h01.symm h.2, h1'⟩,
    fun h => h01 h.2⟩

end ToricCodeFurtherChecks
