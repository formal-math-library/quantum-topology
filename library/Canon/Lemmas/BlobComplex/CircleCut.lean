/-
The boundary data of the circle cut at one point.
-/
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# The circle cut at one point

The two ends of the interval are the two copies of the seam, and nothing else lies on the
boundary, before or after gluing.
-/

noncomputable section

open Set

namespace BlobComplex.ManifoldSanity

/-- No points. -/
def noPoints : Manifold 0 where
  carrier := PEmpty
  isTopologicalManifold := TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

instance : IsEmpty noPoints := inferInstanceAs (IsEmpty PEmpty)

/-- The boundary of the interval consists of the two copies of the seam. -/
def closeUpEnds : GluingSequence ((closeUp.seam.sum closeUp.seam).sum noPoints) interval.boundary :=
  .homeo (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Sum.elim (Sum.elim closeUp.fst closeUp.snd) isEmptyElim) ⟨by
        rintro (u | u) (v | v) h
        all_goals first
          | exact isEmptyElim u
          | exact isEmptyElim v
          | skip
        rcases u with u | u <;> rcases v with v | v
        · rfl
        · exact absurd h (fun h => Set.disjoint_left.1 closeUp.disjoint_range ⟨u, rfl⟩ ⟨v, h.symm⟩)
        · exact absurd h (fun h => Set.disjoint_left.1 closeUp.disjoint_range ⟨v, h.symm⟩ ⟨u, rfl⟩)
        · rfl, by
        intro ⟨(t : unitInterval), ht⟩
        have ht : t ∈ TopManifold.boundary 1 unitInterval := ht
        rw [TopManifold.boundary_unitInterval] at ht
        rcases ht with rfl | rfl
        exacts [⟨Sum.inl (Sum.inl PUnit.unit), rfl⟩, ⟨Sum.inl (Sum.inr PUnit.unit), rfl⟩]⟩)
    (continuous_sumElim.2 ⟨continuous_sumElim.2 ⟨closeUp.fst.continuous, closeUp.snd.continuous⟩,
      continuous_of_discreteTopology⟩))

theorem closeUpEnds_proj (p : closeUp.seam.sum closeUp.seam) :
    closeUpEnds.proj (Sum.inl p) = closeUp.seams p :=
  rfl

instance : IsEmpty circle.boundary :=
  ⟨fun p => notMem_empty p.1 (TopManifold.boundary_unitAddCircle ▸ p.2)⟩

/-- The circle has no boundary. -/
def noBoundary : GluingSequence noPoints circle.boundary :=
  .homeo (Continuous.homeoOfEquivCompactToT2 (f := Equiv.equivOfIsEmpty noPoints circle.boundary)
    continuous_of_discreteTopology)

end BlobComplex.ManifoldSanity

end
