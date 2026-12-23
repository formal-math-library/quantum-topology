import Canon.AltlandZirnbauer.MomentumPhases.Statements
import Canon.Lemmas.FreeFermion.Labels
import Canon.Lemmas.FreeFermion.MomentumGroups

/-!
# Proof of the periodic table

The phases of a class on momentum space and the groups of a point are both phases of a point in
the degree of the class lowered by the dimension.
-/

noncomputable section

namespace AltlandZirnbauer

open KTheory FreeFermion

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

/-- The periodic table of free-fermion phases.

Route: the source takes the table from its Lemma 9.55 and its assumption (9.74), both on massive
field theories, and from the groups of Clifford modules of Atiyah, Bott and Shapiro (its Theorem
9.63). Departure: for Hamiltonians, as stated here, none of these is needed. For them Kitaev cites
Karoubi's isomorphism, the Morita equivalences of Clifford algebras, the `(1, 1)`-periodicity and
Bott's groups of a point; these are replaced as follows. Pairs constant near infinity are pairs on a
cube relative to its boundary (`FreeFermion.momentumCubeEquiv`), and the suspension isomorphism
(`FreeFermion.suspEquiv`) trades a coordinate of the cube for one more symmetry. This symmetry
lowers the degree of the class by one if the coordinate is reversed (`FreeFermion.realShift`,
`FreeFermion.complexShift`) and raises it by one if not (`FreeFermion.undoExt`). So the phases on
momentum space (`FreeFermion.cubePhases_realClass`, `FreeFermion.cubePhases_complexClass`) and the
groups of bundles (`FreeFermion.nonempty_higherKR_point`, `FreeFermion.nonempty_higherK_point`) are
phases of a point in the same degree, with values computed from the symmetries
(`FreeFermion.pointPhases_realClass`, `FreeFermion.pointPhases_complexClass`).
-/
theorem periodic_table_proved (d : ℕ) (L : CartanLabel) :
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
      (s - (d : ZMod 2) = 1 → Subsingleton (MomentumPhases L d)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨f⟩ := momentumPhases_real hs d
    obtain ⟨g⟩ := nonempty_higherKR_point (s - (d : ZMod 8)).val
    obtain ⟨hZ, hTwo, hZero⟩ := pointPhases_realClass (s - (d : ZMod 8))
    refine ⟨⟨f.trans ((congrPoint (congrArg realClass (ZMod.natCast_zmod_val _).symm)).trans
      g.symm)⟩, fun h => (hZ h).map f.trans, fun h => (hTwo h).map f.trans, fun h => ?_⟩
    have := hZero h
    exact f.toEquiv.subsingleton
  · obtain ⟨f⟩ := momentumPhases_complex hs d
    obtain ⟨g⟩ := nonempty_higherK_point (s - (d : ZMod 2)).val
    obtain ⟨hZ, hZero⟩ := pointPhases_complexClass (s - (d : ZMod 2))
    refine ⟨⟨f.trans ((congrPoint (congrArg complexClass (ZMod.natCast_zmod_val _).symm)).trans
      g.symm)⟩, fun h => (hZ h).map f.trans, fun h => ?_⟩
    have := hZero h
    exact f.toEquiv.subsingleton

end AltlandZirnbauer

end
