import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode

noncomputable section

namespace ToricCodeFurtherChecks

/-- On the periodic square lattice `ℤ/L × ℤ/M` with `L ≠ 1` and `M ≠ 1` (`ℤ/0 = ℤ` included), the
flip pattern of the star operator at the vertex `v` is `-1` exactly on the four edges at `v`:
the edges `(v, 0)` and `(v, 1)` leaving `v` to the right and upwards, and the edges
`(v - (1, 0), 0)` and `(v - (0, 1), 1)` arriving at `v` from the left and from below.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, 'Overview of the
subject', eq. (3), pp. 5–6.
Catalogue: qt-con-toric-code. -/
theorem starField_eq_neg_one_iff {L M : ℕ} (hL : L ≠ 1) (hM : M ≠ 1)
    (v : ZMod L × ZMod M) (e : SquareLattice.Edge L M) :
    SquareLattice.starField v e = -1 ↔
      e = (v, 0) ∨ e = (v, 1) ∨ e = (v - (1, 0), 0) ∨ e = (v - (0, 1), 1) := by
  have := ZMod.nontrivial_iff.2 hL
  have := ZMod.nontrivial_iff.2 hM
  have h1 : ((1, 0) : ZMod L × ZMod M) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h2 : ((0, 1) : ZMod L × ZMod M) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have h1' : v ≠ v - (1, 0) := fun h => h1 (sub_eq_self.mp h.symm)
  have h2' : v ≠ v - (0, 1) := fun h => h2 (sub_eq_self.mp h.symm)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [SquareLattice.starField, Pi.mul_apply, Pi.mulSingle_apply]
  by_cases ha : e = (v, 0) <;> by_cases hb : e = (v, 1) <;>
    by_cases hc : e = (v - (1, 0), 0) <;> by_cases hd : e = (v - (0, 1), 1) <;>
    simp_all only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_true, not_false_eq_true, and_false,
      Fin.isValue, zero_ne_one, neg_units_ne_self, units_ne_neg_self, Prod.mk.injEq, sub_eq_self,
      and_self, sub_right_inj, ↓reduceIte, mul_one, mul_neg, or_self, or_false, or_true]

/-- The hypotheses `L ≠ 1` and `M ≠ 1` of `starField_eq_neg_one_iff` are needed: on the lattice
`ℤ/1 × ℤ/2` of width one the edges `(0, 0)` and `(0 - (1, 0), 0)` coincide, their two flips cancel,
and the flip pattern at the vertex `0` is `1`, not `-1`, on the edge `(0, 0)` of its star.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, 'Overview of the
subject', eq. (3), pp. 5–6.
Catalogue: qt-con-toric-code. -/
theorem starField_width_one_edge_eq_one :
    SquareLattice.starField (L := 1) (M := 2) 0 ((0, 0), 0) = 1 := by
  decide

end ToricCodeFurtherChecks
