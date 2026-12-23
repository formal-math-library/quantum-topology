import Canon.AlgebraicGeometry.Spectral.FormalGroup.DualizingLine

universe u

open scoped Topology Topology.Homotopy

namespace HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.DualizingLine

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- Obstruction: over a nonzero `π₀R` the grouplike point is `η ≠ 0`, so
`π₀C = π₂(C₂)` is nontrivial. A genuine augmented smooth coalgebra therefore
needs an infinite loop sequence with `π₂ ≠ 0`. -/
theorem nontrivial_homotopyGroup_two (C : R.AugmentedSmoothCoalgebra)
    [Nontrivial C.toFlatCoalgebra.pi0Ring.ring] :
    Nontrivial (π_ 2 (C.toFlatCoalgebra.toModule.seq.space 2)
      (C.toFlatCoalgebra.toModule.seq.base 2)) :=
  haveI : Nontrivial C.toFlatCoalgebra.coalg.obj :=
    ⟨⟨C.point, 0, C.isGroupLikeElem_point.ne_zero⟩⟩
  C.toFlatCoalgebra.pi0Equiv.symm.nontrivial

end HT.Witnesses.AlgebraicGeometry.Spectral.FormalGroup.DualizingLine
