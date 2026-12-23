/-
The boundary of the interval, cut open along the gluing of its ends.
-/
import Canon.BlobComplex.Assembles
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# The boundary of the interval, cut open

For the gluing of the ends of the interval the boundary is two copies of the seam and nothing
else, so the boundary value of a field that glues is cut open from that of the glued field.

## Main results

* `BlobComplex.ManifoldSanity.exists_cutOpen_closeUp`.
-/

noncomputable section

open Set

namespace BlobComplex.ManifoldSanity

/-- A field on the interval that glues has one field on both ends, and the glued field has the
boundary value of the empty rest. -/
theorem exists_cutOpen_closeUp {N : ℕ} (S : SystemOfFields N) (x : S.Field interval)
    (w : S.Field circle) (hw : S.glue closeUp x = some w) :
    ∃ (R : Manifold 0) (h : GluingSequence ((closeUp.seam.sum closeUp.seam).sum R) interval.boundary)
      (h' : GluingSequence R circle.boundary),
      (∀ p, h.proj (Sum.inl p) = closeUp.seams p) ∧
        (∀ r, (h'.proj r).1 = closeUp.proj (h.proj (Sum.inr r)).1) ∧
          ∃ a r, S.glueAlong h (S.sumEquiv _ R (S.sumEquiv closeUp.seam closeUp.seam (a, a), r)) =
              some (S.bd x) ∧
            S.glueAlong h' r = some (S.bd w) := by
  let none : Manifold 0 := Manifold.none 0
  let φ : (closeUp.seam.sum closeUp.seam).sum none → interval.boundary :=
    Sum.elim closeUp.seams fun r => PEmpty.elim r
  have hb : Function.Bijective φ := by
    refine ⟨?_, fun q => ?_⟩
    · rintro ((p | p) | r) ((q | q) | r') h
      all_goals first | exact (PEmpty.elim r) | exact (PEmpty.elim r') | skip
      · exact congrArg Sum.inl (congrArg Sum.inl (closeUp.fst_injective h))
      · exact (Set.disjoint_left.1 closeUp.disjoint_range ⟨p, rfl⟩ ⟨q, h.symm⟩).elim
      · exact (Set.disjoint_left.1 closeUp.disjoint_range ⟨q, rfl⟩ ⟨p, h⟩).elim
      · exact congrArg Sum.inl (congrArg Sum.inr (closeUp.snd_injective h))
    · have h := q.2
      change q.1 ∈ TopManifold.boundary 1 unitInterval at h
      rw [TopManifold.boundary_unitInterval] at h
      rcases h with h | h
      · exact ⟨Sum.inl (Sum.inl PUnit.unit), Subtype.ext h.symm⟩
      · exact ⟨Sum.inl (Sum.inr PUnit.unit), Subtype.ext h.symm⟩
  let h : GluingSequence ((closeUp.seam.sum closeUp.seam).sum none) interval.boundary :=
    .homeo (Manifold.homeoOfBijective φ (continuous_sumElim.2
      ⟨closeUp.seams.continuous, continuous_of_discreteTopology⟩) hb)
  let h' : GluingSequence none circle.boundary :=
    .homeo (Manifold.homeoOfBijective (fun r => PEmpty.elim r) continuous_of_discreteTopology
      ⟨fun r => PEmpty.elim r,
        fun q => (TopManifold.boundary_unitAddCircle.subset q.2).elim⟩)
  obtain ⟨a, r, hr⟩ := S.exists_split_of_isSome_glue closeUp none h (fun _ => rfl)
    (fun r => PEmpty.elim r) x (Option.isSome_iff_exists.2 ⟨w, hw⟩)
  exact ⟨none, h, h', fun _ => rfl, fun r => PEmpty.elim r, a, r, hr,
    S.bd_glue closeUp none h h' (fun _ => rfl) (fun r => PEmpty.elim r) x w a r hr hw⟩

end BlobComplex.ManifoldSanity

end
